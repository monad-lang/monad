/// `#[kernel]` scalar emission: a reduced `Term` -> `arith`/`scf`/`memref` ops.
///
/// ## What this module is for
///
/// `mono.mo` hands over a `KernelExtract`: a body whose helpers are inlined,
/// whose shape arithmetic is folded, and whose only remaining references are
/// natives, constructors and the kernel's own parameters. `shape.mo` hands
/// over the signature. This module turns the term into the ops of one
/// `func.func` body -- `arith` for the scalar arithmetic, `scf.if` for a
/// branch, `scf.for` for the one loop shape the subset permits.
///
/// ## The two inputs, and why this module refuses rather than guesses
///
/// A kernel is emittable only when BOTH of its predecessors are clean:
/// `KernelShape.ready` (the signature is in the subset) and
/// `KernelExtract.ready` (the body inlined to something first-order). This
/// module checks both and returns a diagnostic list otherwise. It does not
/// re-derive either fact, and it does not emit a best-effort body -- a
/// half-emitted kernel is a wrong ANSWER, and this plan's premise is that a
/// wrong answer is worse than a diagnostic.
///
/// ## What this module lowers
///
/// * **Scalars**: constants, the measured arithmetic spellings (integer AND
///   `F32`/`F64`), comparisons, and `scf.if` for a two-arm `Bool` eliminator.
/// * **Buffers**: `buf_get_*_raw` -> `memref.load`, `buf_set_*_raw` ->
///   `memref.store`, with the integer subscript cast to `index`.
/// * **Sequencing**: `IO.mk (RawIO.bind m (fn x => rest))` emits `m` then
///   `rest`; `IO.pure`/`RawIO.pure` emit their payload; a bind whose
///   continuation lambda is a `let` is handled by `emit_let`.
/// * **Erasure**: `Shared.of`/`Shared.get` are identity -- a `Shared` handle
///   has no MLIR representation, and the payload IS the memref parameter.
/// * **The counted index walk**: a call to a `CountedWalk` becomes `scf.for`.
///   The IV is `index`; it is cast to `i64` inside the body so the source's
///   arithmetic keeps its type, and the start/bound/step are cast to `index`.
///   The recursive self-call is the loop's back edge and emits nothing.
///
/// ## What is deliberately NOT here
///
/// * **No allocation.** `memref.alloc` is unspellable in
///   `mlir/dialect/memref.mo`, which is the cheapest enforcement of the
///   subset's allocation-free rule -- there is no op to emit.
/// * **No closure.** A `Term.lam` in VALUE position is a diagnostic; the one
///   shape that is not a closure (a bind's continuation, a `let`'s head
///   lambda) is consumed by `emit_bind`/`emit_let`.
/// * **No recursion other than the walk.** A reference that is neither a
///   parameter, a local, a walk nor a primitive is a diagnostic; `mono.mo`
///   reports the surviving ones.
///
/// ## SSA names
///
/// Every name is minted by `NameSupply`. That is not decoration: MLIR SSA
/// names must be unique across the WHOLE module, so a second kernel in the
/// same file must not re-mint `%t0`, and a name derived from a term's
/// structure can collide. `codegen/src/ctx.mo`'s `fresh_temp` is the same
/// idea for the LLVM backend; this is the kernel backend's own because the
/// two name spaces are independent.
///
/// ## The measured shapes this lowers
///
/// Both spellings of an operation are accepted, and that is a MEASUREMENT
/// rather than defensive coding: `mono.mo`'s header records the dictionary
/// chain (`HAdd_A_A_A_add __Dict_Add_I64 4i64 4i64`) for a def compiled
/// through `compile_input_of_modules`, while a kernel's reduced body carries
/// the class-method reference the elaborator left (`(HAdd.add n 1i64)`).
/// `mono.mo` folds the literal-literal case before this module sees it, so
/// what arrives here is the variable case, and the table below is written
/// from the observed spellings (the plan's cost item 8).
use lang::types {
    Binder, DebugName, Elim, Literal, MatchCase, NumSuffix, Term,
    show_name_path, term_peel,
}
use lib::kernel::detect {KernelDiagnostic}
use lib::kernel::loop {
    CountedWalk, bool_if_parts, find_walk, head_name, is_bind_name, is_erased_ctor,
    is_erasure_head, is_load_native, is_pure_name, is_shared_view_name, is_store_native, last_two,
    operands_of, spine_head, walk_bound_literal, walk_start_literal,
}
use lib::kernel::mono {KernelExtract, binder_text, id_text}
use lib::kernel::shape {KernelShape, ParamShape}
use mlir::ir {MlirBlock, MlirOp, MlirType, MlirValue}
use mlir::dialect::arith {
    addf, addi, cmpi, constant, constant_f32, constant_f64, constant_i64, constant_index, divf, divsi,
    extsi, extui, index_cast, index_cast_from, mulf, muli, remsi, subf, subi, trunci,
}
use mlir::dialect::func {return_, return_void}
use mlir::dialect::gpu {block_id, gpu_return, thread_id}
use mlir::dialect::memref {load_op, store_op}
use mlir::dialect::scf {for_, if_no_else, if_result, yield, yield_void}

// ─── the result ──────────────────────────────────────────────────────

/// How a kernel's counted walks become iteration.
///
/// `serial` is the CPU path: every walk is an `scf.for`. `gpu` maps the
/// OUTERMOST walk to the launch grid (one thread per iteration, guarded) and
/// leaves inner walks as loops. Block size is a parameter rather than a
/// constant here because the PTX golden is the thing that pins the chosen
/// value; `gpu.mo` owns the default.
pub type LoopMapping {
    serial,
    gpu (block_size : I64),
}

/// The grid a GPU body launches: `blocks` blocks of `block_size` threads,
/// x-dimension only.
pub struct GpuLaunch {
    block_size : I64,
    blocks : I64,
}

/// A kernel's emitted body: the ops of one function region, plus everything
/// that stopped a full emission.
pub struct KernelBody {
    /// The kernel's symbol, carried through so a caller need not thread the
    /// `KernelShape` alongside.
    name : String,
    /// The function body: one entry block, terminator already appended.
    block : MlirBlock,
    /// The launch grid, set only by a GPU emission that mapped a walk.
    launch : Option GpuLaunch,
    /// Everything that stopped a full emission. Empty means the body is
    /// emittable.
    diagnostics : List KernelDiagnostic,
}

/// Is the body free of diagnostics -- ready for `host.mo`?
pub def KernelBody.ready (b : KernelBody) : Bool := List.is_empty b.diagnostics

/// The number of ops in the body, for a caller that wants to report it.
pub def KernelBody.op_count (b : KernelBody) : I64 :=
    List.length b.block.ops

// ─── the SSA name supply ─────────────────────────────────────────────

/// A fresh-name supply, threaded through every emission step.
///
/// A record rather than a mutable counter because the rest of this module is
/// pure: `scalar.mo` produces a `KernelBody`, and `host.mo` decides when to
/// print it. Threading the supply makes emission a function of its inputs,
/// which is what lets a golden test compare bytes.
pub struct NameSupply {
    next : I64,
    prefix : String,
}

pub def NameSupply.of (prefix : String) : NameSupply := NameSupply.mk 0 prefix

/// A fresh name, and the supply advanced past it.
pub def NameSupply.fresh (s : NameSupply) : Pair String NameSupply :=
    Pair.pair (String.concat s.prefix (I64.to_string s.next)) (NameSupply.mk (s.next + 1) s.prefix)

/// `%<name>`.
def val_of (name : String) : MlirValue := MlirValue.named name

// ─── the emission state ──────────────────────────────────────────────

/// The environment an emission step runs in.
///
/// Ops accumulate in a LIST rather than being appended to a block, because
/// every step emits zero or more ops and a block-level append would make each
/// step a `List.append` at the end. The list is reversed once, at the end, by
/// `finish_block`.
///
/// `result`/`result_ty` are the value the last step produced and its MLIR
/// type. They are fields rather than a return pair because a step that emits
/// nothing (a parameter reference) still has to produce a value, and a
/// `Pair`-returning walk would make every arm of `emit_term` unwrap one.
/// One name in scope: its SSA value and its MLIR type.
///
/// The TYPE is not decoration. A `memref.load`/`memref.store` needs the
/// buffer's memref type, a float operation must emit `addf` rather than
/// `addi`, and a value read from a parameter must keep its own type instead of
/// the previous step's -- `emit_var` used to return the stale `result_ty`,
/// which every all-i64 fixture happened to hide.
pub struct Binding {
    name : String,
    value : MlirValue,
    ty : MlirType,
}

pub struct EmitState {
    ops : List MlirOp,
    names : NameSupply,
    /// The names in scope: parameters, dimension constants, loop binders, and
    /// a bind's or let's bound value. A `Term.var` not found here is an
    /// `inline` diagnostic.
    bindings : List Binding,
    diagnostics : List KernelDiagnostic,
    kernel : String,
    result : Option MlirValue,
    result_ty : MlirType,
    /// The counted walks this kernel may call (`mono.mo` carries them).
    loops : List CountedWalk,
    /// The walk whose body is being emitted: its self-call is the loop's own
    /// back edge and emits nothing. `Option.none` outside every loop.
    active : Option String,
    /// The folded dimensions by name, so the GPU mapping can turn a walk's
    /// bound PARAMETER into the literal trip count the grid needs.
    dims : List (Pair String I64),
    /// How walks become iteration (see `LoopMapping`).
    mapping : LoopMapping,
    /// Has the outermost walk already been mapped? Only the first one is; a
    /// sibling walk at the top level is a diagnostic rather than a second
    /// grid.
    mapped : Bool,
    /// The grid, once a walk has been mapped.
    launch : Option GpuLaunch,
}

#[partial]
def state_of (mapping : LoopMapping) (dims : List (Pair String I64)) (kernel : String)
    (bindings : List Binding) (loops : List CountedWalk) : EmitState :=
    EmitState.mk List.empty (NameSupply.of "t") bindings List.empty kernel Option.none
        MlirType.i64 loops Option.none dims mapping false Option.none

/// The state with one op appended.
#[partial]
def emit (st : EmitState) (op : MlirOp) : EmitState :=
    { st with ops := List.append st.ops (List.cons op List.empty) }

/// The state with a diagnostic appended.
#[partial]
def report (st : EmitState) (rule : String) (detail : String) : EmitState :=
    { st with diagnostics := List.append st.diagnostics (List.cons (KernelDiagnostic.of st.kernel rule detail) List.empty) }

/// The state with `v` as the current result value.
#[partial]
def with_result (st : EmitState) (v : MlirValue) (ty : MlirType) : EmitState :=
    { st with result := Option.some v, result_ty := ty }

/// A fresh name and the advanced state.
#[partial]
def fresh (st : EmitState) : Pair String EmitState :=
    match NameSupply.fresh st.names {
        Pair.pair n names2 => Pair.pair n { st with names := names2 },
    }

/// Look a name up among the state's bindings.
#[partial]
def lookup_binding (st : EmitState) (name : String) : Option Binding :=
    lookup_binding_in st.bindings name

#[partial]
def lookup_binding_in (bindings : List Binding) (name : String) : Option Binding := match bindings {
    List.empty => Option.none,
    List.cons b rest => if String.beq b.name name then Option.some b else lookup_binding_in rest name,
}

/// The state with one binding appended. Later bindings shadow earlier ones
/// (a loop's index binder over the call's start value).
#[partial]
def add_binding (st : EmitState) (b : Binding) : EmitState :=
    { st with bindings := List.append st.bindings (List.cons b List.empty) }

/// The state with no current result -- a store or a bare loop yields nothing
/// MLIR can name.
#[partial]
def clear_result (st : EmitState) : EmitState := { st with result := Option.none }

// ─── the top-level entry point ───────────────────────────────────────

/// Emit `extract`'s body against `shape`'s signature.
///
/// The two are checked for readiness first and their diagnostics merged, so a
/// caller that wants to report and continue can; `KernelBody.ready` is the
/// gate `host.mo` checks before printing.
#[partial]
pub def emit_kernel_body (shape : KernelShape) (extract : KernelExtract) : KernelBody :=
    emit_kernel_body_in LoopMapping.serial shape extract

/// Emit with an explicit loop mapping -- `serial` for the CPU build, `gpu`
/// for `monad kernels --gpu-dir`.
///
/// GPU emission refuses a kernel with MLIR results before it emits anything:
/// a PTX entry point is void (a preserved buffer is the host stub's
/// `returned_buffer`, not an MLIR result), so a diagnostic is the honest
/// answer rather than a launch the caller cannot read back.
#[partial]
pub def emit_kernel_body_in (mapping : LoopMapping) (shape : KernelShape) (extract : KernelExtract) : KernelBody :=
    let base : List KernelDiagnostic := List.append shape.diagnostics extract.diagnostics in
    let pre : List KernelDiagnostic :=
        if is_gpu_mapping mapping && Bool.not (List.is_empty shape.results)
        then List.append base (List.cons (KernelDiagnostic.of shape.name "gpu"
            "a GPU kernel must be void; this one returns a value") List.empty)
        else base
    in
    if Bool.not (List.is_empty pre)
    then KernelBody.mk shape.name (MlirBlock.entry "" List.empty) Option.none pre
    else
        let st0 : EmitState :=
            state_of mapping shape.dim_values shape.name (mlir_param_bindings shape.params) extract.loops in
        let st1 : EmitState := emit_dim_constants st0 shape.dim_values in
        let st2 : EmitState := emit_term st1 extract.body in
        let st3 : EmitState := finish_body st2 shape.results in
        // The block's label is EMPTY, not `"entry"`: MLIR prints a region's
        // single entry block with no `^label:` line, and `mlir-opt` re-prints
        // it that way -- a label here would make every kernel differ from the
        // tool's own output by a line. See `mlir/print.mo`'s `block_header`.
        //
        // And the ops are NOT reversed: `emit` APPENDS
        // (`List.append st.ops [op]`), so the list is already in program order
        // and a reverse would emit the terminator FIRST. Measured, not
        // theorised: the first version reversed and rendered
        // `return %t3 : i64` above the `scf.if` that defines `%t3`.
        KernelBody.mk shape.name (MlirBlock.entry "" st3.ops) st3.launch st3.diagnostics

/// One binding per MLIR parameter the shape declares, in order -- the `dim_`
/// entries are dropped because they were folded into memref types and are
/// bound as constants instead (`emit_dim_constants`).
///
/// `MlirValue.named` rather than `arg_`: a `func.func` parameter is an
/// ordinary named value in MLIR's textual form.
#[partial]
def mlir_param_bindings (params : List ParamShape) : List Binding := match params {
    List.empty => List.empty,
    List.cons p rest =>
        match p {
            ParamShape.buffer_ name elem dims _noalias =>
                List.cons (Binding.mk name (val_of name) (MlirType.memref_of dims elem))
                    (mlir_param_bindings rest),
            ParamShape.scalar_ name ty _noalias =>
                List.cons (Binding.mk name (val_of name) ty) (mlir_param_bindings rest),
            ParamShape.dim_ _name => mlir_param_bindings rest,
        },
}

/// Every folded dimension as an `arith.constant … : i64`, bound by name.
///
/// A dimension is not an MLIR parameter (it sized a memref), but the body may
/// still name it -- `n` is the loop's upper bound -- so the emitter supplies
/// the call site's literal.
#[partial]
def emit_dim_constants (st : EmitState) (dims : List (Pair String I64)) : EmitState := match dims {
    List.empty => st,
    List.cons d rest => match d {
        Pair.pair name v =>
            match fresh st {
                Pair.pair n st2 =>
                    let st3 : EmitState := emit st2 (constant_i64 n v "") in
                    emit_dim_constants (add_binding st3 (Binding.mk name (val_of n) MlirType.i64)) rest,
            },
    },
}

/// Append the body's terminator: `return %r : T` for a kernel with a result,
/// a bare `return` for a `Unit`-returning one.
///
/// A `Unit` kernel's value is discarded -- it is the `Unit` constructor's
/// address in the boxed backend, which has no MLIR meaning, so the
/// `return_void` is the honest emission rather than a cast of a value that
/// does not exist.
#[partial]
def finish_body (st : EmitState) (results : List MlirType) : EmitState :=
    if List.is_empty results
    then
        // A `gpu.func` is terminated by `gpu.return`; `return` is the
        // `func.func` spelling and `mlir-opt` rejects it inside a gpu module.
        if is_gpu_mapping st.mapping then emit st (gpu_return "") else emit st (return_void "")
    else match st.result {
        Option.none => emit st (return_void ""),
        Option.some v => emit st (return_ v st.result_ty ""),
    }

/// Does this mapping launch a grid?
pub def is_gpu_mapping (mapping : LoopMapping) : Bool := match mapping {
    LoopMapping.serial => false,
    LoopMapping.gpu _ => true,
}

// ─── the term walk ───────────────────────────────────────────────────

/// Emit `t` into `st`, setting `st.result` when the step produces a value.
#[partial]
def emit_term (st : EmitState) (t : Term) : EmitState :=
    match term_peel t {
        Term.var _idx dbg => emit_var st dbg,
        Term.ntv _n => report st "closure" "native used as a value",
        Term.lit l => emit_literal st l,
        Term.app f a => emit_spine st (spine_head (Term.app f a)) (operands_of (Term.app f a)),
        Term.lam _b _typ _body => report st "closure" "lambda",
        Term.elim e => emit_elim st e,
        Term.con c =>
            // An elaborated constructor application may CARRY its operands
            // (`Term.con` with `Con.args` filled) instead of wrapping itself in
            // `Term.app`, so an erased constructor with operands must go through
            // the spine dispatcher -- otherwise `dst` is erased to "no
            // value" rather than lowered to `dst`.
            if is_erasure_head (head_name (Term.con c))
            then
                let con_args : List Term := operands_of (Term.con c) in
                if List.is_empty con_args
                then clear_result st
                else emit_spine st (Term.con c) con_args
            else report st "alloc" "constructor application",
        Term.ctx _loc inner => emit_term st inner,
        Term.hole => report st "unsupported" "hole",
        _ => report st "unsupported" "term outside the kernel subset",
    }

/// A reference: a parameter, or an unresolvable name.
///
/// An unresolvable name is the shape a surviving top-level reference has, and
/// `mono.mo` already reports those as `inline` findings -- so this is a
/// fallback, not the primary report. It stays a diagnostic rather than a
/// guess because emitting a name MLIR does not know is a verifier error
/// pointing at a generated line.
#[partial]
def emit_var (st : EmitState) (dbg : DebugName) : EmitState := match dbg {
    DebugName.unnamed => report st "unsupported" "unnamed reference",
    DebugName.named id =>
        let name : String := id_text id in
        if is_erased_ctor name
        then clear_result st
        else match lookup_binding st name {
            Option.some b => with_result st b.value b.ty,
            Option.none => report st "inline" (String.concat "unresolved " name),
        },
}

/// A literal: an integer or float constant, a branch, or a match.
#[partial]
def emit_literal (st : EmitState) (l : Literal) : EmitState := match l {
    Literal.num v suffix => emit_int_literal st v suffix,
    Literal.flt text suffix => emit_float_literal st text suffix,
    Literal.if_ c a b => emit_if st c a b,
    Literal.match_ scrut cases => emit_match st scrut cases,
    _ => report st "unsupported" "literal outside the kernel subset",
}

/// An integer constant, typed by its suffix: a `42u8` literal is an `i8`
/// constant, not an i64 constant the state merely labels i8 (the mismatch
/// reached the MLIR verifier as a type error before this fix).
#[partial]
def emit_int_literal (st : EmitState) (v : I64) (suffix : NumSuffix) : EmitState :=
    let ty : MlirType := int_type_of_suffix suffix in
    match fresh st {
        Pair.pair n st2 => with_result (emit st2 (constant n (I64.to_string v) ty "")) (val_of n) ty,
    }

/// A float constant. The spelling is the SOURCE text, which is exactly what
/// `arith.constant` wants (`1.5 : f32`); Monad keeps a float literal as its
/// text for the reason `Literal.flt`'s own doc comment gives.
#[partial]
def emit_float_literal (st : EmitState) (text : String) (suffix : NumSuffix) : EmitState :=
    match fresh st {
        Pair.pair n st2 =>
            if is_f64_suffix suffix
            then with_result (emit st2 (constant_f64 n text "")) (val_of n) MlirType.f64
            else with_result (emit st2 (constant_f32 n text "")) (val_of n) MlirType.f32,
    }

#[partial]
def is_f64_suffix (suffix : NumSuffix) : Bool := match suffix {
    NumSuffix.f64 => true,
    _ => false,
}

/// The MLIR integer type a literal's suffix names.
#[partial]
def int_type_of_suffix (suffix : NumSuffix) : MlirType := match suffix {
    NumSuffix.i8 => MlirType.i8,
    NumSuffix.i16 => MlirType.integer 16,
    NumSuffix.i32 => MlirType.i32,
    NumSuffix.i64 => MlirType.i64,
    NumSuffix.u8 => MlirType.integer 8,
    NumSuffix.u16 => MlirType.integer 16,
    NumSuffix.u32 => MlirType.i32,
    NumSuffix.u64 => MlirType.i64,
    NumSuffix.f32 => MlirType.f32,
    NumSuffix.f64 => MlirType.f64,
}

/// An `if` reaches the compile path as an eliminator over `Bool` (the
/// LLVM backend lowers `Term.elim` directly; nothing desugars it first), so
/// a `Bool` elim with both minors is an `scf.if`. Any other elim -- a
/// `match` on a user inductive -- has no scalar lowering.
#[partial]
def emit_elim (st : EmitState) (e : Elim) : EmitState :=
    match bool_if_parts (Term.elim e) {
        Option.some parts => match parts {
            Pair.pair c branches => match branches {
                Pair.pair a b => emit_if st c a b,
            },
        },
        Option.none => report st "unsupported" (String.concat "elim over " (show_name_path e.inductive)),
    }

/// `if c then a else b` -> a result-carrying `scf.if`.
///
/// Both arms are emitted into states of their own so their ops do not
/// interleave, and each arm ends in `scf.yield` -- an `scf.if` with a result
/// must yield one value per declared result, which is what `if_result`
/// declares. The result type is the THEN arm's, and a mismatch between the
/// arms is MLIR's verifier's to report rather than a second type checker's
/// here.
#[partial]
def emit_if (st : EmitState) (c : Term) (a : Term) (b : Term) : EmitState :=
    let st_c : EmitState := emit_term st c in
    match_result_if st_c a b

/// The `if`'s arms, once the condition has a value.
#[partial]
def match_result_if (st_c : EmitState) (a : Term) (b : Term) : EmitState :=
    match st_c.result {
        Option.none => report st_c "unsupported" "if condition has no value",
        Option.some cond => emit_if_arms st_c cond a b,
    }

/// The arms of an `if`, with the condition already a value.
#[partial]
def emit_if_arms (st : EmitState) (cond : MlirValue) (a : Term) (b : Term) : EmitState :=
    let st_a : EmitState := emit_term (arm_state st) a in
    let st_b : EmitState := emit_term (arm_state st_a) b in
    let f : Pair String EmitState := fresh st_b in
    match f {
        Pair.pair n st2 => emit_if_join st st2 st_a st_b n cond,
    }

/// Join the two emitted arms into the `scf.if`, appended to `pre` -- the
/// state BEFORE the arms, whose ops hold the condition. `st2` (the else arm's
/// state, advanced by the `scf.if`'s own name) supplies only the name supply
/// and the diagnostics: building on it instead dropped the condition's ops
/// and printed the else arm above the `scf.if`, which `mlir-opt` rejects
/// (`redefinition of SSA value`).
#[partial]
def emit_if_join (pre : EmitState) (st2 : EmitState) (st_a : EmitState) (st_b : EmitState) (n : String) (cond : MlirValue) : EmitState :=
    let arm_ty : MlirType := st_a.result_ty in
    let tys : List MlirType := List.cons arm_ty List.empty in
    let then_block : MlirBlock := MlirBlock.entry "" (arm_ops st_a arm_ty) in
    let else_ops : List MlirOp := arm_ops st_b arm_ty in
    let op : MlirOp := if_result n cond tys (List.cons then_block List.empty) else_ops "" in
    with_result (emit (merge_arms pre st2) op) (val_of n) arm_ty

/// A fresh emission state for an arm: the ops restart, the names continue,
/// and the bindings carry over (an arm may read an outer parameter).
#[partial]
def arm_state (st : EmitState) : EmitState := { st with ops := List.empty }

/// An arm's ops, with its `scf.yield` terminator appended.
/// An arm's ops, with its `scf.yield` terminator appended. NOT reversed, for
/// `emit_kernel_body`'s reason: `emit` appends, so the list is already ordered.
#[partial]
def arm_ops (st : EmitState) (ty : MlirType) : List MlirOp :=
    match st.result {
        Option.none => List.append st.ops (List.cons (yield_void "") List.empty),
        Option.some v => List.append st.ops (List.cons (yield (List.cons v List.empty) (List.cons ty List.empty) "") List.empty),
    }

/// The state after both arms: `pre`'s ops (the arms' own ops are inside the
/// region now), with the name supply and diagnostics `after` accumulated --
/// each arm starts from the previous state, so `after` already holds `pre`'s
/// diagnostics and both arms'.
#[partial]
def merge_arms (pre : EmitState) (after : EmitState) : EmitState :=
    { pre with names := after.names, diagnostics := after.diagnostics }

/// `match scrut { ... }` -> an `scf.if` for a two-arm `Bool` match, or a
/// diagnostic.
///
/// Only the two-arm shape is lowered today. A general `match` needs an
/// `scf.index_switch` or a chain of `scf.if`s plus a constructor TAG the
/// kernel does not carry (there is no heap record on a device), so anything
/// wider is reported rather than guessed. `Bool` is the case the plan's
/// examples write.
#[partial]
def emit_match (st : EmitState) (scrut : Term) (cases : List MatchCase) : EmitState :=
    if I64.beq (List.length cases) 2
    then match_two_of st (List.get 0 cases) (List.get 1 cases) scrut
    else report st "unsupported" "match outside the kernel subset"

/// A two-arm match, once the arms are known to exist.
///
/// `List.get` rather than a nested `List.cons a (List.cons b _)` pattern: the
/// self-hosted parser rejects a constructor pattern whose ARGUMENT is itself a
/// constructor pattern (`expected '('`), so the length check plus two indexed
/// reads is the shape that parses.
#[partial]
def match_two_of (st : EmitState) (first : Option MatchCase) (second : Option MatchCase) (scrut : Term) : EmitState :=
    match first {
        Option.none => report st "unsupported" "match outside the kernel subset",
        Option.some f => match second {
            Option.none => report st "unsupported" "match outside the kernel subset",
            Option.some g => emit_match_two st f g scrut,
        },
    }

/// A two-arm match, with the arms extracted.
#[partial]
def emit_match_two (st : EmitState) (first : MatchCase) (second : MatchCase) (scrut : Term) : EmitState :=
    let st_s : EmitState := emit_term st scrut in
    match st_s.result {
        Option.none => report st_s "unsupported" "match scrutinee has no value",
        Option.some sv => emit_match_arms st_s first second sv,
    }

/// The two arms of a match, with the scrutinee already a value.
#[partial]
def emit_match_arms (st : EmitState) (first : MatchCase) (second : MatchCase) (sv : MlirValue) : EmitState :=
    let st_a : EmitState := emit_case (arm_state st) first in
    let st_b : EmitState := emit_case (arm_state st_a) second in
    match fresh st_b {
        Pair.pair n st2 => emit_if_join st st2 st_a st_b n sv,
    }

/// One `match` arm: emit the body. A nullary `Bool` arm binds no fields, so
/// there is nothing to bind here; a constructor arm's field binders are a
/// later item (they need the tag the diagnostic above refuses).
#[partial]
def emit_case (st : EmitState) (c : MatchCase) : EmitState :=
    match c {
        MatchCase.mk _name _args body _fp _tn => emit_term st body,
    }

// ─── applications ────────────────────────────────────────────────────

/// Emit a call spine, dispatching on its head's NAME. The order is the
/// precedence: a sequencing bind and a pure value are not arithmetic; a
/// `buf_*_raw` load/store is not a generic two-operand native; a counted walk
/// is a loop, not a call. A head that is a lambda is a `let` (the desugared
/// `let x := v in rest`), which is a binding, not a closure.
#[partial]
def emit_spine (st : EmitState) (hd : Term) (args : List Term) : EmitState :=
    let name : String := head_name hd in
    let arity : I64 := List.length args in
    if String.is_empty name
    then match term_peel hd {
        Term.lam b _typ body => emit_let st b body args,
        _ => report st "unsupported" "call to a non-lambda, non-native head",
    }
    else if is_active_call st name then clear_result st
    else if is_bind_name name then emit_bind st args
    else if is_pure_name name then emit_pure st args
    else if is_shared_view_name name then emit_identity st args
    else if String.beq name "IO.mk" && I64.beq arity 1 then emit_identity st args
    else if is_store_native name && I64.beq arity 3 then emit_store st args
    else if is_load_native name && I64.beq arity 2 then emit_load st args
    else match find_walk st.loops name {
        Option.some w => emit_loop st w args,
        Option.none =>
            if I64.beq arity 2
            then emit_binop st name args
            else if I64.beq arity 1
            then
                match cast_spec name {
                    Option.some spec => emit_cast st spec args,
                    Option.none => report st "unsupported" (String.concat name " with an unsupported arity"),
                }
            else report st "unsupported" (String.concat name " with an unsupported arity"),
    }

/// Is `name` the walk currently being emitted? Its self-call is the loop's own
/// back edge, so it emits nothing (`scf.for` carries the iteration).
#[partial]
def is_active_call (st : EmitState) (name : String) : Bool := match st.active {
    Option.some h => String.beq h name,
    Option.none => false,
}

/// `IO.mk e`, `e`, `e`: the payload IS the value. A
/// `Shared` handle has no MLIR representation, and the IO box is erased.
#[partial]
def emit_identity (st : EmitState) (args : List Term) : EmitState := match args {
    List.cons a _ => emit_term st a,
    _ => report st "unsupported" "identity call with no operand",
}

/// `IO.pure e` / `RawIO.pure e`: emit the payload; `IO.pure unit` yields no
/// MLIR value.
#[partial]
def emit_pure (st : EmitState) (args : List Term) : EmitState := match args {
    List.cons a _ => emit_term st a,
    _ => clear_result st,
}

/// `let x := v in rest` reaches the emitter as `(fn x => rest) v`. Emit the
/// value, bind the binder, emit the body. Extra spine arguments are applied to
/// the body (a curried head lambda).
#[partial]
def emit_let (st : EmitState) (b : Binder) (body : Term) (args : List Term) : EmitState := match args {
    List.cons a rest =>
        let st_a : EmitState := emit_term st a in
        let st_b : EmitState := bind_result st_a (binder_text b) in
        if List.is_empty rest then emit_term st_b body else emit_term st_b (apply_all body rest),
    _ => report st "unsupported" "lambda with no argument",
}

/// `f a b` from `f` and `[a, b]`.
#[partial]
def apply_all (f : Term) (args : List Term) : Term := match args {
    List.empty => f,
    List.cons a rest => apply_all (Term.app f a) rest,
}

/// A bind (`RawIO.bind m (fn x => rest)`): emit the action, bind its result,
/// emit the continuation. The action's result may be unnameable (`IO Unit`),
/// in which case the binder stays unbound -- a continuation that really uses
/// it reports `unresolved`, which is honest.
#[partial]
def emit_bind (st : EmitState) (args : List Term) : EmitState := match last_two args {
    Option.none => report st "unsupported" "bind with fewer than two operands",
    Option.some p => match p {
        Pair.pair action cont =>
            let st_a : EmitState := emit_term st action in
            match term_peel cont {
                Term.lam b _typ body => emit_term (bind_result st_a (binder_text b)) body,
                _ => report st_a "unsupported" "bind continuation is not a lambda",
            },
    },
}

/// Bind `name` to the state's current result, if it has one.
#[partial]
def bind_result (st : EmitState) (name : String) : EmitState := match st.result {
    Option.none => st,
    Option.some v => add_binding st (Binding.mk name v st.result_ty),
}

/// Turn a value into an MLIR `index`, casting an integer one if needed.
#[partial]
def cast_to_index (st : EmitState) (v : MlirValue) (ty : MlirType) : EmitState :=
    if is_index_type ty
    then with_result st v MlirType.index
    else match fresh st {
        Pair.pair n st2 => with_result (emit st2 (index_cast_from n v ty "")) (val_of n) MlirType.index,
    }

#[partial]
def is_index_type (ty : MlirType) : Bool := match ty {
    MlirType.index_ => true,
    _ => false,
}

#[partial]
def is_float_type (ty : MlirType) : Bool := match ty {
    MlirType.float_ _spelling => true,
    _ => false,
}

/// Emit `t` and cast it to `index` (a memref subscript).
#[partial]
def emit_as_index (st : EmitState) (t : Term) : EmitState :=
    let st1 : EmitState := emit_term st t in
    match st1.result {
        Option.none => st1,
        Option.some v => cast_to_index st1 v st1.result_ty,
    }

/// The element type of a memref, or `i64` for a non-memref (already reported).
#[partial]
def memref_elem (ty : MlirType) : MlirType := match ty {
    MlirType.memref_ _dims elem => elem,
    _ => MlirType.i64,
}

/// `buf_set_<k>_raw buf i v` -> `memref.store v, buf[i]`.
#[partial]
def emit_store (st : EmitState) (args : List Term) : EmitState := match args {
    List.cons buf rest => match rest {
        List.cons idx more => match more {
            List.cons val _ =>
                let st_buf : EmitState := emit_term st buf in
                let buf_ty : MlirType := st_buf.result_ty in
                match st_buf.result {
                    Option.none => report st_buf "unsupported" "store buffer has no value",
                    Option.some bv =>
                        let st_idx : EmitState := emit_as_index st_buf idx in
                        match st_idx.result {
                            Option.none => report st_idx "unsupported" "store index has no value",
                            Option.some iv =>
                                let st_val : EmitState := emit_term st_idx val in
                                match st_val.result {
                                    Option.none => report st_val "unsupported" "stored value has none",
                                    Option.some vv =>
                                        match fresh st_val {
                                            Pair.pair n st2 =>
                                                clear_result (emit st2 (store_op vv bv buf_ty [iv] "")),
                                        },
                                },
                        },
                },
            _ => report st "unsupported" "store with two operands",
        },
        _ => report st "unsupported" "store with one operand",
    },
    _ => report st "unsupported" "store with no operands",
}

/// `buf_get_<k>_raw buf i` -> `memref.load buf[i]`.
#[partial]
def emit_load (st : EmitState) (args : List Term) : EmitState := match args {
    List.cons buf rest => match rest {
        List.cons idx _more =>
            let st_buf : EmitState := emit_term st buf in
            let buf_ty : MlirType := st_buf.result_ty in
            match st_buf.result {
                Option.none => report st_buf "unsupported" "load buffer has no value",
                Option.some bv =>
                    let st_idx : EmitState := emit_as_index st_buf idx in
                    match st_idx.result {
                        Option.none => report st_idx "unsupported" "load index has no value",
                        Option.some iv =>
                            match fresh st_idx {
                                Pair.pair n st2 =>
                                    let op : MlirOp := load_op n bv buf_ty [iv] "" in
                                    with_result (emit st2 op) (val_of n) (memref_elem buf_ty),
                            },
                    },
            },
        _ => report st "unsupported" "load with one operand",
    },
    _ => report st "unsupported" "load with no operands",
}

// ─── the counted index walk ───────────────────────────────────────────

/// A walk call's emitted parts: the state after evaluating every argument, the
/// non-index parameter bindings, and the index argument (the loop's start).
pub struct WalkCallArgs {
    state : EmitState,
    bindings : List Binding,
    start : Pair MlirValue MlirType,
}

/// Emit every call argument once, binding each non-index one to its walk
/// parameter and keeping the index argument as the loop's start. The state is
/// threaded OUT with the result so a failure can name the argument, rather
/// than the caller guessing from an `Option.none`.
#[partial]
def collect_walk_args (st : EmitState) (helper : String) (params : List String) (index_pos : I64)
    (args : List Term) (i : I64) (acc : List Binding)
    (start : Option (Pair MlirValue MlirType)) : Pair EmitState (Option WalkCallArgs) := match args {
    List.empty => match start {
        Option.none =>
            Pair.pair (report st "unsupported"
                (String.concat helper " has no start argument")) Option.none,
        Option.some s => Pair.pair st (Option.some (WalkCallArgs.mk st acc s)),
    },
    List.cons a rest =>
        let st1 : EmitState := emit_term st a in
        match st1.result {
            Option.none =>
                Pair.pair (report st1 "unsupported"
                    (String.concat helper (String.concat " argument "
                        (String.concat (I64.to_string i) " has no value")))) Option.none,
            Option.some v =>
                if I64.beq i index_pos
                then collect_walk_args st1 helper params index_pos rest (i + 1) acc
                    (Option.some (Pair.pair v st1.result_ty))
                else match List.get i params {
                    Option.none =>
                        Pair.pair (report st1 "unsupported"
                            (String.concat helper (String.concat " has no parameter "
                                (I64.to_string i)))) Option.none,
                    Option.some name =>
                        collect_walk_args st1 helper params index_pos rest (i + 1)
                            (List.append acc [Binding.mk name v st1.result_ty]) start,
                },
        },
}

#[partial]
def bindings_with (st : EmitState) (bs : List Binding) : EmitState := match bs {
    List.empty => st,
    List.cons b rest => bindings_with (add_binding st b) rest,
}

/// Emit a call to a counted walk as an `scf.for`. The start and bound are cast
/// to `index`; the induction variable is cast back to `i64` so the body's own
/// arithmetic keeps the source's type.
#[partial]
def emit_loop (st : EmitState) (w : CountedWalk) (args : List Term) : EmitState :=
    if Bool.not (I64.beq (List.length args) (List.length w.params))
    then report st "unsupported" (String.concat w.helper " called with the wrong arity")
    else match collect_walk_args st w.helper w.params w.index_pos args 0 List.empty Option.none {
        Pair.pair st2 maybe => match maybe {
            Option.none => st2,
            Option.some wc =>
                if gpu_outer_loop st2 then emit_gpu_loop st2 w wc args
                else if gpu_stray_top_level_loop st2
                then report st2 "gpu" (String.concat w.helper
                    " is a second top-level walk; one grid per kernel is the Phase 4 mapping")
                else emit_loop_with w wc,
        },
    }

#[partial]
def emit_loop_with (w : CountedWalk) (wc : WalkCallArgs) : EmitState :=
    let st_args : EmitState := bindings_with wc.state wc.bindings in
    match wc.start {
        Pair.pair start_v start_ty =>
            let st_lb : EmitState := cast_to_index st_args start_v start_ty in
            match st_lb.result {
                Option.none => report st_lb "unsupported" "the loop start has no value",
                Option.some lb =>
                    let st_ub : EmitState := emit_as_index st_lb w.bound in
                    match st_ub.result {
                        Option.none => report st_ub "unsupported" "the loop bound has no value",
                        Option.some ub => emit_loop_step st_ub w lb ub wc.state.bindings wc.state.active,
                    },
            },
    }

#[partial]
def emit_loop_step (st : EmitState) (w : CountedWalk) (lb : MlirValue) (ub : MlirValue)
    (outer_bindings : List Binding) (outer_active : Option String) : EmitState :=
    match fresh st {
        Pair.pair step_name st2 =>
            let st3 : EmitState := emit st2 (constant_index step_name w.step "") in
            match fresh st3 {
                Pair.pair iv st4 => emit_loop_body st4 w iv lb ub (val_of step_name) outer_bindings outer_active,
            },
    }

#[partial]
def emit_loop_body (st : EmitState) (w : CountedWalk) (iv : String) (lb : MlirValue)
    (ub : MlirValue) (step : MlirValue) (outer_bindings : List Binding)
    (outer_active : Option String) : EmitState :=
    match walk_body_ops st w (val_of iv) {
        Pair.pair body_ops st_body =>
            let ops : List MlirOp := List.append body_ops [yield_void ""] in
            let loop_op : MlirOp := for_ iv lb ub step [MlirBlock.entry "" ops] "" in
            let st_outer : EmitState := { st_body with ops := st.ops } in
            let st_after : EmitState := emit st_outer loop_op in
            let merged : EmitState := { st_after with names := st_body.names, diagnostics := st_body.diagnostics } in
            clear_result { merged with bindings := outer_bindings, active := outer_active },
    }

/// The walk body shared by the serial loop and the GPU guard: cast the
/// induction value to `i64`, bind the source index name, emit the walk's
/// then-arm. Returns the body's OPS and the state that carries the advanced
/// name supply; the caller owns the surrounding `scf.for`/`scf.if`, attaches
/// it to its own op list, and restores the outer bindings.
#[partial]
def walk_body_ops (st : EmitState) (w : CountedWalk) (iv : MlirValue) : Pair (List MlirOp) EmitState :=
    match fresh st {
        Pair.pair iv64 st2 =>
            let cast : MlirOp := index_cast iv64 iv MlirType.i64 "" in
            let st_body0 : EmitState :=
                { st2 with ops := List.empty, result := Option.none, active := Option.some w.helper } in
            let idx_binding : Binding := Binding.mk w.index_name (val_of iv64) MlirType.i64 in
            let st_body1 : EmitState := add_binding (emit st_body0 cast) idx_binding in
            let st_body : EmitState := emit_walk_then st_body1 w in
            Pair.pair st_body.ops st_body,
    }

// ─── the GPU grid ────────────────────────────────────────────────────

/// Is this the outermost walk of a GPU emission?
#[partial]
def gpu_outer_loop (st : EmitState) : Bool :=
    if is_gpu_mapping st.mapping
    then match st.active {
        Option.none => Bool.not st.mapped,
        Option.some _ => false,
    }
    else false

/// A top-level walk after the mapped one. Phase 4 launches one grid per
/// kernel, so a sibling is a diagnostic rather than a silently serialised
/// body that every thread would run.
#[partial]
def gpu_stray_top_level_loop (st : EmitState) : Bool :=
    if is_gpu_mapping st.mapping
    then match st.active {
        Option.none => st.mapped,
        Option.some _ => false,
    }
    else false

/// The block size of a GPU mapping (the caller has checked `gpu_outer_loop`).
#[partial]
def gpu_block_size (mapping : LoopMapping) : I64 := match mapping {
    LoopMapping.serial => 1,
    LoopMapping.gpu n => n,
}

/// The walk's literal trip count, or `none` when the mapping cannot read
/// one: a unit step, a zero start and a literal bound are what make
/// `gid = index` and `blocks = ceil(bound / block_size)` true.
#[partial]
def gpu_trip (st : EmitState) (w : CountedWalk) (args : List Term) : Option I64 :=
    if Bool.not (I64.beq w.step 1) then Option.none
    else match walk_start_literal w args st.dims {
        Option.none => Option.none,
        Option.some start =>
            if Bool.not (I64.beq start 0) then Option.none
            else match walk_bound_literal w args st.dims {
                Option.none => Option.none,
                Option.some bound => if I64.lt bound 1 then Option.none else Option.some bound,
            },
    }

/// `ceil(trip / block_size)`, in integer arithmetic.
def blocks_for (trip : I64) (block_size : I64) : I64 :=
    I64.div (I64.add trip (I64.sub block_size 1)) block_size

/// The mapped walk's prologue: the block size, `block_id.x`, `thread_id.x`,
/// and `gid = block_id * block_size + thread_id`.
pub struct GpuPrologue {
    state : EmitState,
    gid : MlirValue,
}

#[partial]
def gpu_prologue (st : EmitState) (block_size : I64) : GpuPrologue :=
    match fresh st {
        Pair.pair bs_n s1 =>
            let s2 : EmitState := emit s1 (constant_index bs_n block_size "") in
            match fresh s2 {
                Pair.pair bid_n s3 =>
                    let s4 : EmitState := emit s3 (block_id bid_n "x" "") in
                    match fresh s4 {
                        Pair.pair tid_n s5 =>
                            let s6 : EmitState := emit s5 (thread_id tid_n "x" "") in
                            match fresh s6 {
                                Pair.pair base_n s7 =>
                                    let s8 : EmitState :=
                                        emit s7 (muli base_n (val_of bid_n) (val_of bs_n) MlirType.index "") in
                                    match fresh s8 {
                                        Pair.pair gid_n s9 =>
                                            let s10 : EmitState :=
                                                emit s9 (addi gid_n (val_of base_n) (val_of tid_n) MlirType.index "") in
                                            GpuPrologue.mk s10 (val_of gid_n),
                                    },
                            },
                    },
            },
    }

/// Lower the outermost walk to a 1-D grid: `gid = block_id*bs + thread_id`,
/// guarded by `gid < bound`, with the walk's body under the guard. Inner
/// walks keep `scf.for` (`active` is set, so `gpu_outer_loop` answers false).
#[partial]
def emit_gpu_loop (st : EmitState) (w : CountedWalk) (wc : WalkCallArgs) (args : List Term) : EmitState :=
    let st_args : EmitState := bindings_with wc.state wc.bindings in
    match gpu_trip st_args w args {
        Option.none => report st_args "gpu" (String.concat w.helper
            " cannot be mapped to a GPU grid: thread mapping needs a zero-based unit-step walk with a literal bound"),
        Option.some trip =>
            let block_size : I64 := gpu_block_size st_args.mapping in
            let blocks : I64 := blocks_for trip block_size in
            let pro : GpuPrologue := gpu_prologue st_args block_size in
            let st_ub : EmitState := emit_as_index pro.state w.bound in
            match st_ub.result {
                Option.none => report st_ub "gpu" "the mapped walk's bound has no value",
                Option.some ub =>
                    match fresh st_ub {
                        Pair.pair cond_n s_cond =>
                            let s_cond2 : EmitState :=
                                emit s_cond (cmpi cond_n "slt" pro.gid ub MlirType.index "") in
                            match walk_body_ops s_cond2 w pro.gid {
                                Pair.pair body_ops st_body =>
                                    let ifop : MlirOp :=
                                        if_no_else (val_of cond_n) [MlirBlock.entry "" body_ops] "" in
                                    let st_outer : EmitState := { st_body with ops := s_cond2.ops } in
                                    let st_after : EmitState := emit st_outer ifop in
                                    let merged : EmitState :=
                                        { st_after with names := st_body.names, diagnostics := st_body.diagnostics } in
                                    clear_result { merged with
                                        bindings := wc.state.bindings,
                                        active := wc.state.active,
                                        mapped := true,
                                        launch := Option.some (GpuLaunch.mk block_size blocks) },
                            },
                    },
            },
    }

/// The walk's `then` branch, with its self-call elided by `active`. The `else`
/// branch is the loop's exit and is not emitted.
#[partial]
def emit_walk_then (st : EmitState) (w : CountedWalk) : EmitState :=
    match bool_if_parts w.body {
        Option.none => report st "unsupported" (String.concat w.helper "'s body is not an if"),
        Option.some parts => match parts {
            Pair.pair _cond branches => match branches {
                Pair.pair then_branch _else => emit_term st then_branch,
            },
        },
    }

/// A two-operand native: `i64_add`/`HAdd.add` and friends.
#[partial]
def emit_binop (st : EmitState) (name : String) (args : List Term) : EmitState :=
    if I64.lt (List.length args) 2
    then report st "unsupported" (String.concat name " with an unsupported arity")
    else emit_binop_two st name (List.get 0 args) (List.get 1 args)

/// A binary op, once its two argument TERMS are known to exist.
#[partial]
def emit_binop_two (st : EmitState) (name : String) (a : Option Term) (b : Option Term) : EmitState :=
    match a {
        Option.none => report st "unsupported" (String.concat "non-value operand of " name),
        Option.some at => match b {
            Option.none => report st "unsupported" (String.concat "non-value operand of " name),
            Option.some bt => emit_binop_terms st name at bt,
        },
    }

/// Emit both operands, then the op.
#[partial]
def emit_binop_terms (st : EmitState) (name : String) (a : Term) (b : Term) : EmitState :=
    let st_a : EmitState := emit_term st a in
    match st_a.result {
        Option.none => report st_a "unsupported" (String.concat "non-value operand of " name),
        Option.some av => emit_binop_second st_a name av b,
    }

#[partial]
def emit_binop_second (st : EmitState) (name : String) (av : MlirValue) (b : Term) : EmitState :=
    let st_b : EmitState := emit_term st b in
    match st_b.result {
        Option.none => report st_b "unsupported" (String.concat "non-value operand of " name),
        Option.some bv => emit_binop_op st_b name av bv,
    }

/// The actual op, once both operands are values. Split out because the
/// `Option`-match nesting above is deep enough that the self-hosted checker
/// wants each stage in its own def.
#[partial]
def emit_binop_op (st : EmitState) (name : String) (a : MlirValue) (b : MlirValue) : EmitState :=
    let ty : MlirType := st.result_ty in
    if is_float_type ty
    then emit_float_binop st name a b ty
    else match fresh st {
        Pair.pair n st2 =>
            if is_add_name name
            then with_result (emit st2 (addi n a b ty "")) (val_of n) ty
            else if is_sub_name name
            then with_result (emit st2 (subi n a b ty "")) (val_of n) ty
            else if is_mul_name name
            then with_result (emit st2 (muli n a b ty "")) (val_of n) ty
            else if is_div_name name
            then with_result (emit st2 (divsi n a b ty "")) (val_of n) ty
            else if is_rem_name name
            then with_result (emit st2 (remsi n a b ty "")) (val_of n) ty
            else if is_lt_name name
            then with_result (emit st2 (cmpi n "slt" a b ty "")) (val_of n) MlirType.i1
            else if is_gt_name name
            then with_result (emit st2 (cmpi n "sgt" a b ty "")) (val_of n) MlirType.i1
            else if is_eq_name name
            then with_result (emit st2 (cmpi n "eq" a b ty "")) (val_of n) MlirType.i1
            else report st2 "unsupported" (String.concat "native " name),
    }

/// The float half: the MEASURED spellings are `init.number::F32.add` /
/// `F32.mul` (not `HAdd.add`), and integer `addi` on an `f32` operand is an
/// `mlir-opt` verifier error. Comparisons are refused rather than emitted as
/// `cmpi`.
#[partial]
def emit_float_binop (st : EmitState) (name : String) (a : MlirValue) (b : MlirValue) (ty : MlirType) : EmitState :=
    match fresh st {
        Pair.pair n st2 =>
            if is_add_name name
            then with_result (emit st2 (addf n a b ty "")) (val_of n) ty
            else if is_sub_name name
            then with_result (emit st2 (subf n a b ty "")) (val_of n) ty
            else if is_mul_name name
            then with_result (emit st2 (mulf n a b ty "")) (val_of n) ty
            else if is_div_name name
            then with_result (emit st2 (divf n a b ty "")) (val_of n) ty
            else report st2 "unsupported" (String.concat "float native " name),
    }

// ─── scalar casts (plan M4, option D) ────────────────────────────────
//
// The pixel path: a `Buf U8` read is an `i8` value that cannot enter the
// `I64` arithmetic tables, so the source spells the widening explicitly
// (`U8.to_i64`) and the narrowing on the way back (`I64.to_u32` then
// `U32.to_u8` -- no `I64.to_u8` native exists). The cast's SOURCE type is
// read off the operand's own tracked type at emission; the spec carries
// only the op and the target.

type CastOp { extui_op, extsi_op, trunci_op }

struct CastSpec {
    op : CastOp,
    to : MlirType,
}

/// The measured spellings of the scalar casts -- the `#[native]` name and
/// the def's own name, the same convention as the binop tables below.
/// Widening an unsigned read zero-extends; signed widening sign-extends;
/// narrowing truncates. Same-width casts (`I64.to_u64`) are no-ops and
/// deliberately not recognized.
def cast_spec (name : String) : Option CastSpec :=
    if String.beq name "u8_to_i64" || String.beq name "U8.to_i64"
    then Option.some (CastSpec.mk extui_op MlirType.i64)
    else if String.beq name "u16_to_i64" || String.beq name "U16.to_i64"
    then Option.some (CastSpec.mk extui_op MlirType.i64)
    else if String.beq name "u32_to_i64" || String.beq name "U32.to_i64"
    then Option.some (CastSpec.mk extui_op MlirType.i64)
    else if String.beq name "u8_to_u32" || String.beq name "U8.to_u32"
    then Option.some (CastSpec.mk extui_op MlirType.i32)
    else if String.beq name "i32_to_i64" || String.beq name "I32.to_i64"
    then Option.some (CastSpec.mk extsi_op MlirType.i64)
    else if String.beq name "i64_to_u32" || String.beq name "I64.to_u32"
    then Option.some (CastSpec.mk trunci_op MlirType.i32)
    else if String.beq name "i64_to_i32" || String.beq name "I64.to_i32"
    then Option.some (CastSpec.mk trunci_op MlirType.i32)
    else if String.beq name "u32_to_u8" || String.beq name "U32.to_u8"
    then Option.some (CastSpec.mk trunci_op (MlirType.integer 8))
    else Option.none

/// Emit a recognized cast: the operand first, then the op, installing the
/// spec's target type as the result type so downstream ops see the
/// widened or narrowed value.
#[partial]
def emit_cast (st : EmitState) (spec : CastSpec) (args : List Term) : EmitState :=
    match List.get 0 args {
        Option.none => report st "unsupported" "cast without an operand",
        Option.some at =>
            let st_a : EmitState := emit_term st at in
            match st_a.result {
                Option.none => report st_a "unsupported" "non-value operand of a cast",
                Option.some av =>
                    let from : MlirType := st_a.result_ty in
                    match fresh st_a {
                        Pair.pair n st2 => match spec.op {
                            CastOp.extui_op =>
                                with_result (emit st2 (extui n av from spec.to "")) (val_of n) spec.to,
                            CastOp.extsi_op =>
                                with_result (emit st2 (extsi n av from spec.to "")) (val_of n) spec.to,
                            CastOp.trunci_op =>
                                with_result (emit st2 (trunci n av from spec.to "")) (val_of n) spec.to,
                        },
                    },
            },
    }

// ─── the native name families ────────────────────────────────────────
//
// Three spellings of each operation, all MEASURED: the `#[native i64_add]`
// name, the class-method reference the elaborator leaves for `+`, and the
// native def's own name (`I64.mul`, what `Mul I64`'s method reduces to once
// `mono.mo` projects it out of the dictionary). `mono.mo` folds the
// literal-literal case before this module sees it, so the variable case is
// what arrives -- and an unknown native is a diagnostic rather than a
// silent no-op.

#[partial]
def is_add_name (name : String) : Bool :=
    String.beq name "i64_add" || String.beq name "HAdd.add" || String.beq name "Add.add"
        || String.beq name "I64.add" || String.beq name "F32.add" || String.beq name "F64.add"

#[partial]
def is_sub_name (name : String) : Bool :=
    String.beq name "i64_sub" || String.beq name "HSub.sub" || String.beq name "Sub.sub"
        || String.beq name "I64.sub" || String.beq name "F32.sub" || String.beq name "F64.sub"

#[partial]
def is_mul_name (name : String) : Bool :=
    String.beq name "i64_mul" || String.beq name "HMul.mul" || String.beq name "Mul.mul"
        || String.beq name "I64.mul" || String.beq name "F32.mul" || String.beq name "F64.mul"

#[partial]
def is_div_name (name : String) : Bool :=
    String.beq name "i64_div" || String.beq name "HDiv.div" || String.beq name "Div.div"
        || String.beq name "I64.div" || String.beq name "F32.div" || String.beq name "F64.div"

#[partial]
def is_rem_name (name : String) : Bool :=
    String.beq name "i64_rem" || String.beq name "HMod.mod" || String.beq name "Mod.mod" || String.beq name "I64.rem"

#[partial]
def is_lt_name (name : String) : Bool :=
    String.beq name "i64_lt" || String.beq name "I64.lt"

#[partial]
def is_gt_name (name : String) : Bool :=
    String.beq name "i64_gt" || String.beq name "I64.gt"

#[partial]
def is_eq_name (name : String) : Bool :=
    String.beq name "i64_eq" || String.beq name "I64.eq" || String.beq name "I64.beq"
