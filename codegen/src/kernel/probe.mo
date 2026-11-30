/// `#[kernel]` runner probes: a zero-argument function that allocates and
/// fills a kernel's buffers, calls it, and returns one scalar.
///
/// `mlir-runner` cannot call a memref-taking function from the command line
/// (there is no way to build an argument for it), and it does not register the
/// `func`/`memref`/`scf` dialects at all -- the module must first go through
/// `mlir-opt`'s CPU pipeline. So a numeric assertion on a kernel needs a small
/// caller in the same module, and this module emits it.
///
/// ## The fill convention, which the expected numbers depend on
///
/// Every buffer element is `1` (`1.0` for floats) and every scalar is `2`
/// (`2.0`). Deterministic and independent of the allocator, and it makes the
/// probes' expected values hand-checkable: `saxpy` with `dst = x = y = 1` and
/// `a = 2` leaves `dst[0] = 3`, and a 4-wide matmul whose `c` starts at 1
/// leaves `c[0] = 5` (it reduces through `c`).
///
/// ## Which element is returned
///
/// A scalar-returning kernel returns its own result. A writable kernel is
/// `void` in MLIR, so the probe loads element 0 of the buffer the kernel
/// RETURNS -- `KernelShape.returned_buffer`, the boxed parameter index. Loading
/// the "last buffer" instead would assert `saxpy`'s `y`, an input, and the
/// probe would pass no matter what the kernel wrote.
///
/// ## Allocation lives here, not in `mlir/dialect/memref.mo`
///
/// That dialect deliberately cannot spell `memref.alloc`: a kernel is
/// allocation-free by construction, and an unspellable op is the cheapest
/// enforcement. A probe is not a kernel, so the one alloc it needs is composed
/// here from `MlirOp.assign`, and `memref.mo` keeps its invariant.
///
/// ## Why the text is appended to the kernel's, not re-rendered
///
/// `print_module` emits a flat sequence of top-level `func.func`s (an implicit
/// module), so the probe function is simply concatenated after the kernel's
/// rendered text. Re-rendering the kernel here would duplicate `host.mo`'s
/// assembly and could drift from the text the build actually compiled.
use lib::kernel::shape {KernelShape, ParamShape}
use mlir::dialect::arith {constant, constant_index}
use mlir::dialect::func {func_call, func_call_void, return_}
use mlir::dialect::memref {load_op, store_op}
use mlir::ir {
    MlirBlock, MlirFunction, MlirModule, MlirOp, MlirType, MlirValue, show_mlir_type,
}
use mlir::print {print_module}

/// One probe, ready to write beside the kernel's `.mlir`.
pub struct ProbeModule {
    /// The kernel's function text followed by the probe function.
    text : String,
    /// The probe's symbol -- what `mlir-runner -e` takes.
    entry : String,
    /// The `--entry-point-result=` spelling: `"f32"`, `"i32"` or `"i64"`.
    result_kind : String,
    /// `%p_<name>` of the buffer the probe reads back, or `""` for a
    /// scalar-returning kernel. The test script greps for it, so a regression
    /// to "last buffer" is visible even if the value happens to match.
    loaded_buffer : String,
}

/// A buffer parameter as the probe refers to it: its SSA name (with the `p_`
/// prefix, without `%`) and its memref type.
struct ProbeBuffer {
    name : String,
    ty : MlirType,
}

/// What one pass over a kernel's parameters accumulated, in declaration order
/// (the argument/type lists are reversed at the end, once).
struct ProbeWalk {
    ops : List MlirOp,
    args : List MlirValue,
    tys : List MlirType,
    stores : I64,
    last : Option ProbeBuffer,
    chosen : Option ProbeBuffer,
}

/// The identity walk a probe starts from.
def empty_walk : ProbeWalk :=
    { ops := List.empty, args := List.empty, tys := List.empty,
        stores := 0, last := Option.none, chosen := Option.none }

/// The probe's size guard: an unrolled fill of more than this many elements is
/// a fixture mistake, not a kernel the runner should execute.
def store_cap : I64 := 4096

/// An SSA base name for a parameter, kept distinct from the probe's own
/// `p_ret`/`p_ret_idx` names.
def ssa_name (name : String) : String := String.concat "p_" name

// ─── small type helpers ──────────────────────────────────────────────

/// The constant a buffer is filled with, or `none` for an element type the
/// probe cannot spell.
def elem_fill (elem : MlirType) : Option String := match elem {
    MlirType.float_ _s => Option.some "1.0",
    MlirType.integer _w => Option.some "1",
    _ => Option.none,
}

/// The constant a scalar argument is given.
def scalar_fill (ty : MlirType) : Option String := match ty {
    MlirType.float_ _s => Option.some "2.0",
    MlirType.integer _w => Option.some "2",
    _ => Option.none,
}

/// The `--entry-point-result` spelling for a scalar type. `f64` is absent
/// because the runner rejects it (`unsupported function type`), so such a
/// kernel simply gets no probe rather than an invocation that fails.
def result_kind_of (ty : MlirType) : Option String := match ty {
    MlirType.float_ spelling =>
        if String.beq spelling "f32" then Option.some "f32" else Option.none,
    MlirType.integer width =>
        if I64.beq width 32 then Option.some "i32"
        else if I64.beq width 64 then Option.some "i64"
        else Option.none,
    _ => Option.none,
}

/// The element type of a rank-1 memref.
def memref_elem (ty : MlirType) : Option MlirType := match ty {
    MlirType.memref_ _dims elem => Option.some elem,
    _ => Option.none,
}

/// The one dimension of a rank-1 buffer. A rank-2 `memref` is out of the
/// backend's scope (Known Limitations), so a probe refuses it rather than
/// flattening it.
def single_dim (dims : List I64) : Option I64 := match dims {
    List.empty => Option.none,
    List.cons n rest => if List.is_empty rest then Option.some n else Option.none,
}

// ─── ops ─────────────────────────────────────────────────────────────

/// `memref.alloc() : memref<NxT>`, composed here because the memref dialect
/// deliberately cannot spell it (see the header).
def alloc_op (name : String) (ty : MlirType) : MlirOp :=
    MlirOp.assign name (String.concat "memref.alloc() : " (show_mlir_type ty)) ""

/// The fill constant for one buffer.
def fill_op (name : String) (spelling : String) (elem : MlirType) : MlirOp :=
    constant (String.concat name "_fill") spelling elem ""

/// `memref.store %fill, %buf[%idx]` for every element, unrolled.
///
/// Unrolled because the probe's buffers are fixture-sized (4 and 16 in the
/// example, capped at `store_cap`) and a loop would need an `scf.for` whose
/// only job is to make the probe harder to read. The cap is what turns a
/// pathological kernel into "no probe" instead of a megabyte of MLIR.
#[terminating]
def fill_stores (name : String) (memty : MlirType) (n : I64) (k : I64)
    (acc : List MlirOp) : List MlirOp :=
    if I64.lt k n then
        let idx : String := String.concat name (String.concat "_i" (I64.to_string k)) in
        let idx_op : MlirOp := constant_index idx k "" in
        let store : MlirOp := store_op (MlirValue.named (String.concat name "_fill"))
            (MlirValue.named name) memty (List.cons (MlirValue.named idx) List.empty) "" in
        fill_stores name memty n (k + 1)
            (List.append acc (List.cons idx_op (List.cons store List.empty)))
    else acc

/// One buffer parameter's probe setup: the allocation and every store.
def buffer_ops (name : String) (memty : MlirType) (elem : MlirType) (fill : String)
    (n : I64) (acc : List MlirOp) : List MlirOp :=
    let ops : List MlirOp := List.append acc
        (List.cons (alloc_op name memty) (List.cons (fill_op name fill elem) List.empty)) in
    fill_stores name memty n 0 ops

// ─── the parameter walk ──────────────────────────────────────────────

/// Walk the parameters in declaration order, skipping `dim_` entries but
/// COUNTING them in `i`: `returned_buffer` is a boxed-parameter index, and
/// dims are still Monad parameters even though they are not MLIR ones.
///
/// The argument and type lists are built together here, in one pass, so a
/// transposition between them is not spellable; they are prepended and
/// reversed once at the end.
#[terminating]
def walk_params (params : List ParamShape) (i : I64) (want : Option I64)
    (w : ProbeWalk) : Option ProbeWalk :=
    match w {
        { ops, args, tys, stores, last, chosen, .. } =>
            match params {
                List.empty => Option.some w,
                List.cons p rest => match p {
                    ParamShape.dim_ _name => walk_params rest (i + 1) want w,
                    ParamShape.buffer_ name elem dims _noalias =>
                        match single_dim dims {
                            Option.none => Option.none,
                            Option.some n =>
                                if I64.lt 0 n then
                                    let total : I64 := I64.add stores n in
                                    if I64.lt store_cap total then Option.none
                                    else match elem_fill elem {
                                        Option.none => Option.none,
                                        Option.some fill =>
                                            let memty : MlirType := MlirType.memref_of dims elem in
                                            let ssa : String := ssa_name name in
                                            let buf : ProbeBuffer := { name := ssa, ty := memty } in
                                            let picked : Option ProbeBuffer := match want {
                                                Option.none => chosen,
                                                Option.some j =>
                                                    if I64.beq j i then Option.some buf else chosen,
                                            } in
                                            let next : ProbeWalk :=
                                                { ops := buffer_ops ssa memty elem fill n ops,
                                                    args := List.cons (MlirValue.named ssa) args,
                                                    tys := List.cons memty tys,
                                                    stores := total,
                                                    last := Option.some buf,
                                                    chosen := picked } in
                                            walk_params rest (i + 1) want next
                                    }
                                else Option.none,
                        },
                    ParamShape.scalar_ name ty _noalias =>
                        match scalar_fill ty {
                            Option.none => Option.none,
                            Option.some spelling =>
                                let ssa : String := ssa_name name in
                                let op : MlirOp := constant ssa spelling ty "" in
                                let next : ProbeWalk :=
                                    { ops := List.append ops (List.cons op List.empty),
                                        args := List.cons (MlirValue.named ssa) args,
                                        tys := List.cons ty tys,
                                        stores := stores,
                                        last := last,
                                        chosen := chosen } in
                                walk_params rest (i + 1) want next
                        },
                },
            }
    }

// ─── assembly ────────────────────────────────────────────────────────

/// The probe function's text, appended to the kernel's.
def assemble (stem : String) (kernel_text : String) (kind : String) (loaded : String)
    (ops : List MlirOp) (result_ty : MlirType) : ProbeModule :=
    let entry : String := String.concat stem "__probe" in
    let body : MlirBlock := MlirBlock.entry "" ops in
    let f : MlirFunction :=
        MlirFunction.function entry List.empty (List.cons result_ty List.empty) body in
    let module_ : MlirModule := MlirModule.of_functions (List.cons f List.empty) in
    let text : String := String.concat kernel_text
        (String.concat "\n" (print_module module_)) in
    let out : ProbeModule :=
        { text := text, entry := entry, result_kind := kind, loaded_buffer := loaded } in
    out

/// A scalar-returning kernel: call it and return its result.
def scalar_result_probe (stem : String) (shape : KernelShape) (kernel_text : String)
    (ops : List MlirOp) (args : List MlirValue) (tys : List MlirType)
    (result_ty : MlirType) : Option ProbeModule :=
    match result_kind_of result_ty {
        Option.none => Option.none,
        Option.some kind =>
            let call : MlirOp := func_call "p_ret" shape.name args tys result_ty false "" in
            let ret : MlirOp := return_ (MlirValue.named "p_ret") result_ty "" in
            let all : List MlirOp :=
                List.append ops (List.cons call (List.cons ret List.empty)) in
            Option.some (assemble stem kernel_text kind "" all result_ty)
    }

/// The `memref.load`-and-return half of a writable kernel's probe.
def buffer_kind_probe (stem : String) (shape : KernelShape) (kernel_text : String)
    (ops : List MlirOp) (args : List MlirValue) (tys : List MlirType)
    (buf : ProbeBuffer) (elem : MlirType) : Option ProbeModule :=
    match result_kind_of elem {
        Option.none => Option.none,
        Option.some kind =>
            let call : MlirOp :=
                func_call_void shape.name args tys (MlirType.opaque_ "()") false "" in
            let idx : MlirOp := constant_index "p_ret_idx" 0 "" in
            let load : MlirOp := load_op "p_ret" (MlirValue.named buf.name) buf.ty
                (List.cons (MlirValue.named "p_ret_idx") List.empty) "" in
            let ret : MlirOp := return_ (MlirValue.named "p_ret") elem "" in
            let all : List MlirOp := List.append ops
                (List.cons call (List.cons idx (List.cons load (List.cons ret List.empty)))) in
            Option.some (assemble stem kernel_text kind
                (String.concat "%" buf.name) all elem)
    }

/// A writable kernel: call it, then load element 0 of the buffer it returned.
def buffer_result_probe (stem : String) (shape : KernelShape) (kernel_text : String)
    (ops : List MlirOp) (args : List MlirValue) (tys : List MlirType)
    (picked : Option ProbeBuffer) : Option ProbeModule :=
    match picked {
        Option.none => Option.none,
        Option.some buf =>
            match memref_elem buf.ty {
                Option.none => Option.none,
                Option.some elem =>
                    buffer_kind_probe stem shape kernel_text ops args tys buf elem,
            },
    }

/// Decide the probe's shape from the kernel's result list.
def finish_probe (stem : String) (shape : KernelShape) (kernel_text : String)
    (w : ProbeWalk) : Option ProbeModule :=
    match w {
        { ops, args, tys, last, chosen, .. } =>
            let call_args : List MlirValue := List.reverse args in
            let call_tys : List MlirType := List.reverse tys in
            let picked : Option ProbeBuffer := match shape.returned_buffer {
                Option.none => last,
                Option.some _j => chosen,
            } in
            match shape.results {
                List.cons result_ty _rest =>
                    scalar_result_probe stem shape kernel_text ops call_args call_tys result_ty,
                List.empty =>
                    buffer_result_probe stem shape kernel_text ops call_args call_tys picked,
            }
    }

/// A probe for `shape`, appended to the kernel text the build rendered.
///
/// `none` means "this kernel cannot be probed" -- a non-rank-1 buffer, an
/// element/result type the runner cannot print, an over-cap fill, or a
/// returned buffer the probe cannot find. It is not an error: the caller
/// (the CLI) reports it and writes no probe file.
pub def probe_module (stem : String) (shape : KernelShape) (kernel_text : String)
    : Option ProbeModule :=
    if String.is_empty kernel_text then Option.none
    else
        match walk_params shape.params 0 shape.returned_buffer empty_walk {
            Option.none => Option.none,
            Option.some w => finish_probe stem shape kernel_text w,
        }
