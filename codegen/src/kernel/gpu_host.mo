/// The host-side object a GPU kernel links as: the PTX blob plus a
/// function with the SAME flat C ABI the CPU kernel object defines.
///
/// This is the whole reason Phase 5 needs no change in `emit.mo`: the Monad
/// kernel stub already calls `@<name>` with `KernelAbi`'s signature (each
/// `Buf` is a bare `i8*` payload address, dims folded away), so whichever
/// object defines that symbol -- the CPU kernel, or this wrapper -- is
/// invisible to the call site.
///
/// ## Why the launch is a 34-parameter C function
///
/// `cuLaunchKernel` needs a `void *kernelParams[]` of pointers to argument
/// storage. The LLVM IR model here has no `alloca` and no array type, so the
/// wrapper cannot build that array itself; instead it passes every argument
/// as a `(kind, size, value)` triplet of `i64`s and the shim assembles the
/// array in C. Eight slots is the Phase 5 ceiling (a GPU kernel's C ABI
/// parameters -- folded dims do not count), and unused slots are zero.
///
/// ## Casts are instructions, so they get a temp
///
/// `ptrtoint`/`bitcast`/`zext` render as instruction syntax and cannot be
/// inlined into a call argument (see `LLVMValue.typed`'s doc comment for the
/// same trap in the extern wrapper). Every slot value is therefore an
/// `assign` to `%t<n>` first, and the call passes `var_` of it.
///
/// Pure: a caller renders the module with `llvm.ir.emit_module`. That keeps
/// the shape testable with no toolchain and no GPU.
use lib::kernel::scalar {GpuLaunch}
use lib::kernel::shape {KernelShape, ParamShape}
use lib::kernel::symbol {file_stem}
use llvm::ir {
    LLVMBasicBlock, LLVMDeclaration, LLVMFunction, LLVMGlobal, LLVMInstruction,
    LLVMModule, LLVMType, LLVMValue, ParamPair,
}
use mlir::ir {MlirType}

/// The C slots the shim takes; must match `max_params` in `cuda_shim.c`.
pub def max_params : I64 := 8

/// One launch parameter in the flat ABI's order: the type the wrapper
/// declares, the shim slot kind, and -- for a buffer -- the byte count to
/// copy. Scalars carry size 0.
pub struct GpuParam {
    ty : LLVMType,
    kind : I64,
    size : I64,
}

/// The ABI parameters of `shape`, or `none` when one is a type the shim
/// cannot launch. `dim_` parameters are skipped: they were folded into the
/// memref types and are not part of the C signature.
#[partial]
pub def params_of (shape : KernelShape) : Option (List GpuParam) :=
    params_go shape.params

#[partial]
def params_go (ps : List ParamShape) : Option (List GpuParam) := match ps {
    List.empty => Option.some List.empty,
    List.cons p rest => match p {
        ParamShape.dim_ _ => params_go rest,
        ParamShape.buffer_ _ elem dims _ =>
            match buffer_bytes dims elem {
                Option.some size =>
                    match params_go rest {
                        Option.none => Option.none,
                        Option.some later =>
                            Option.some (List.cons
                                (GpuParam.mk (LLVMType.ptr LLVMType.i8_) 1 size) later),
                    },
                Option.none => Option.none,
            },
        ParamShape.scalar_ _ ty _ => match scalar_slot ty {
            Option.some g => match params_go rest {
                Option.none => Option.none,
                Option.some later => Option.some (List.cons g later),
            },
            Option.none => Option.none,
        },
    },
}

/// A one-line reason the shape cannot be launched, or `none`. `gpu.mo` turns
/// this into a diagnostic; `params_of` stays the value builder.
pub def param_problem (shape : KernelShape) : Option String :=
    match (params_of shape) {
        Option.none =>
            Option.some "a parameter is a type the CUDA shim cannot launch (Phase 5 supports i8/i32/i64/f32/f64 scalars and i8/i32/i64/f32/f64 buffers)",
        Option.some ps => too_many ps 1,
    }

#[partial]
def too_many (ps : List GpuParam) (n : I64) : Option String := match ps {
    List.empty => Option.none,
    List.cons _ rest =>
        if I64.gt n max_params
        then Option.some "a GPU kernel may have at most 8 C parameters (buffers and scalars; folded dims do not count)"
        else too_many rest (n + 1),
}

// ─── bytes and slots ─────────────────────────────────────────────────

/// `product(dims) * element size`, or `none` for an element type whose
/// device copy size is not a whole number of bytes. Rank 1 today
/// (`shape.mo`'s `fill_dims`), but the product is the honest form.
#[partial]
def buffer_bytes (dims : List I64) (elem : MlirType) : Option I64 :=
    match elem_bytes elem {
        Option.none => Option.none,
        Option.some w => match dims_product dims {
            Option.none => Option.none,
            Option.some n => Option.some (n * w),
        },
    }

/// The product of a NON-EMPTY list of positive dims. Empty is `none`, not
/// 1: a buffer with no folded dimension is not a rank-0 buffer, it is a
/// shape `shape.mo` already refuses, and launching it as one element would
/// be a guess.
#[partial]
def dims_product (dims : List I64) : Option I64 := match dims {
    List.empty => Option.none,
    List.cons d rest => match dims_product rest {
        Option.none => if I64.gt d 0 then Option.some d else Option.none,
        Option.some p => if I64.gt d 0 then Option.some (d * p) else Option.none,
    },
}

#[partial]
def elem_bytes (ty : MlirType) : Option I64 := match ty {
    MlirType.integer w => int_bytes w,
    MlirType.float_ spelling => float_bytes spelling,
    _ => Option.none,
}

def int_bytes (w : I64) : Option I64 :=
    if I64.beq w 8 then Option.some 1
    else if I64.beq w 32 then Option.some 4
    else if I64.beq w 64 then Option.some 8
    else Option.none

def float_bytes (spelling : String) : Option I64 :=
    if String.beq spelling "f32" then Option.some 4
    else if String.beq spelling "f64" then Option.some 8
    else Option.none

/// The shim slot kind and LLVM type for a scalar. Kinds are
/// 2=f32, 3=f64, 4=i64, 5=i32, 6=i8; the C side reads them the same way.
/// i16/i1 are deliberately absent: `kernel_c_llvm_type` maps i16 to i64 in
/// `emit.mo`, so a declared i16 slot would silently disagree with the stub's
/// i64 call -- a diagnostic is the honest answer, not a guess.
#[partial]
def scalar_slot (ty : MlirType) : Option GpuParam := match ty {
    MlirType.float_ spelling => float_slot spelling,
    MlirType.integer w => int_slot w,
    _ => Option.none,
}

def float_slot (spelling : String) : Option GpuParam :=
    if String.beq spelling "f32" then Option.some (GpuParam.mk LLVMType.f32_ 2 0)
    else if String.beq spelling "f64" then Option.some (GpuParam.mk LLVMType.f64_ 3 0)
    else Option.none

def int_slot (w : I64) : Option GpuParam :=
    if I64.beq w 64 then Option.some (GpuParam.mk LLVMType.i64_ 4 0)
    else if I64.beq w 32 then Option.some (GpuParam.mk LLVMType.i32_ 5 0)
    else if I64.beq w 8 then Option.some (GpuParam.mk LLVMType.i8_ 6 0)
    else Option.none

// ─── the module ──────────────────────────────────────────────────────

/// The wrapper module, or `none` when a parameter cannot be launched.
/// `triple` is the host triple the object is compiled for; the module
/// carries it because `emit_module` renders `word` at its width.
#[partial]
pub def host_module (triple : String) (shape : KernelShape) (launch : GpuLaunch)
    (ptx : String) (entry : String) : Option LLVMModule :=
    match shape {
        { name, params, .. } =>
            match (params_go params) {
                Option.none => Option.none,
                Option.some ps =>
                    match slot_build ps 0 0 {
                        SlotBuild.mk instrs vals params count _ =>
                            // One object per kernel, and every kernel object is
                            // linked into the same binary: the globals carry a
                            // per-kernel suffix or two kernels would define the
                            // same symbol. (`name` is `main::saxpy`; `file_stem`
                            // makes it identifier-shaped.)
                            let ptx_g : String :=
                                String.concat "monad_ptx_" (file_stem name) in
                            let entry_g : String :=
                                String.concat "monad_entry_" (file_stem name) in
                            let body : List LLVMInstruction := List.append instrs
                                [LLVMInstruction.assign "gpu_status"
                                    (LLVMValue.call "monad_cuda_launch" LLVMType.i64_
                                        (call_args launch count vals ptx entry ptx_g entry_g) false),
                                    LLVMInstruction.ret LLVMValue.void_val] in
                            let f : LLVMFunction := LLVMFunction.mk name
                                params LLVMType.void
                                [LLVMBasicBlock.mk "entry" body] Option.none in
                            let globals : List LLVMGlobal := [
                                LLVMGlobal.mk ptx_g ptx (String.length ptx + 1) true,
                                LLVMGlobal.mk entry_g entry (String.length entry + 1) true,
                            ] in
                            Option.some (LLVMModule.mk triple globals [f]
                                [LLVMDeclaration.mk "monad_cuda_launch" launch_decl_params "i64"]
                                Option.none List.empty),
                    },
            },
    }

/// The 34-parameter declaration: ptx, ptx_len, entry, the six grid/block
/// dims, nargs, then eight `(kind, size, value)` triplets.
pub def launch_decl_params : List String :=
    List.append ["i8*", "i64", "i8*"] (List.append (i64_params 7) (i64_params 24))

#[partial]
def i64_params (n : I64) : List String :=
    if I64.gt n 0 then List.cons "i64" (i64_params (n - 1)) else List.empty

/// The call's ten fixed leading arguments, the used slots, then zero padding
/// to eight slots.
#[partial]
def call_args (launch : GpuLaunch) (count : I64) (vals : List LLVMValue)
    (ptx : String) (entry : String) (ptx_g : String) (entry_g : String) : List LLVMValue :=
    match launch {
        { block_size, blocks } =>
            List.append [
                LLVMValue.global_ ptx_g,
                LLVMValue.int_ (String.length ptx),
                LLVMValue.global_ entry_g,
                LLVMValue.int_ blocks, LLVMValue.int_ 1, LLVMValue.int_ 1,
                LLVMValue.int_ block_size, LLVMValue.int_ 1, LLVMValue.int_ 1,
                LLVMValue.int_ count,
            ] (List.append vals (pad_slots count List.empty)),
    }

#[partial]
def pad_slots (used : I64) (acc : List LLVMValue) : List LLVMValue :=
    if I64.lt used max_params
    then pad_slots (used + 1) (List.append acc [
        LLVMValue.int_ 0, LLVMValue.int_ 0, LLVMValue.int_ 0,
    ])
    else acc

def param_name (idx : I64) : String := String.concat "p" (I64.to_string idx)

// ─── slots ───────────────────────────────────────────────────────────

/// One slot's casts, its `(kind, size, value)` triplet, and the next free
/// temp index.
pub struct SlotBuild {
    /// The cast instructions each slot needs, in parameter order.
    instrs : List LLVMInstruction,
    /// The `(kind, size, value)` triplet per slot.
    vals : List LLVMValue,
    /// The function parameters, named `p0`, `p1`, ... so `parm_ i` (which
    /// renders `%p<i>`) addresses them without a name table.
    params : List ParamPair,
    count : I64,
    next_temp : I64,
}

#[partial]
def slot_build (ps : List GpuParam) (idx : I64) (temp : I64) : SlotBuild := match ps {
    List.empty => SlotBuild.mk List.empty List.empty List.empty 0 temp,
    List.cons p rest =>
        match one_slot p idx temp {
            SlotBuild.mk here hvals hparams _ next =>
                match slot_build rest (idx + 1) next {
                    SlotBuild.mk later lvals lparams n nnext =>
                        SlotBuild.mk (List.append here later) (List.append hvals lvals)
                            (List.append hparams lparams) (n + 1) nnext,
                },
        },
}

#[partial]
def one_slot (p : GpuParam) (idx : I64) (temp : I64) : SlotBuild :=
    match p {
        { ty, kind, size } =>
            let parm : LLVMValue := LLVMValue.parm_ idx in
            if I64.beq kind 1 then
                let t := temp_name temp in
                SlotBuild.mk [
                    LLVMInstruction.assign t
                        (LLVMValue.ptrtoint parm (LLVMType.ptr LLVMType.i8_) LLVMType.i64_),
                ] [LLVMValue.int_ 1, LLVMValue.int_ size, LLVMValue.var_ t] [ParamPair.mk (param_name idx) ty] 1 (temp + 1)
            else if I64.beq kind 2 then
                let a := temp_name temp in
                let b := temp_name (temp + 1) in
                SlotBuild.mk [
                    LLVMInstruction.assign a
                        (LLVMValue.bitcast parm LLVMType.f32_ LLVMType.i32_),
                    LLVMInstruction.assign b
                        (LLVMValue.zext (LLVMValue.var_ a) LLVMType.i32_ LLVMType.i64_),
                ] [LLVMValue.int_ 2, LLVMValue.int_ 0, LLVMValue.var_ b] [ParamPair.mk (param_name idx) ty] 1 (temp + 2)
            else if I64.beq kind 3 then
                let a := temp_name temp in
                SlotBuild.mk [
                    LLVMInstruction.assign a
                        (LLVMValue.bitcast parm LLVMType.f64_ LLVMType.i64_),
                ] [LLVMValue.int_ 3, LLVMValue.int_ 0, LLVMValue.var_ a] [ParamPair.mk (param_name idx) ty] 1 (temp + 1)
            else if I64.beq kind 5 then
                let a := temp_name temp in
                SlotBuild.mk [
                    LLVMInstruction.assign a
                        (LLVMValue.zext parm LLVMType.i32_ LLVMType.i64_),
                ] [LLVMValue.int_ 5, LLVMValue.int_ 0, LLVMValue.var_ a] [ParamPair.mk (param_name idx) ty] 1 (temp + 1)
            else if I64.beq kind 6 then
                let a := temp_name temp in
                SlotBuild.mk [
                    LLVMInstruction.assign a
                        (LLVMValue.zext parm LLVMType.i8_ LLVMType.i64_),
                ] [LLVMValue.int_ 6, LLVMValue.int_ 0, LLVMValue.var_ a] [ParamPair.mk (param_name idx) ty] 1 (temp + 1)
            else
                // i64: the parameter is already the slot's own type.
                SlotBuild.mk List.empty [LLVMValue.int_ 4, LLVMValue.int_ 0, parm] [ParamPair.mk (param_name idx) ty] 1 temp,
    }

def temp_name (i : I64) : String := String.concat "t" (I64.to_string i)
