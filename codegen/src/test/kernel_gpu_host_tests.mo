/// The GPU launch wrapper's LLVM module.
///
/// Rendered, not compiled: the point is the exact ABI text `llc` will see --
/// the same-symbol `define`, the 34-argument shim call, the cast temps, the
/// embedded PTX global's declared length, and the slot triplets. A test that
/// only asked "did it produce a module" would pass on every one of the
/// mistakes that make `llc` or the driver reject the object.
use lib::kernel::gpu_host {
    host_module, launch_decl_params, max_params, param_problem, params_of,
}
use lib::kernel::scalar {GpuLaunch}
use lib::kernel::shape {KernelShape, ParamShape}
use llvm::ir {emit_module}
use mlir::ir {MlirType}

def saxpy_shape : KernelShape :=
    let params : List ParamShape := [
        ParamShape.buffer_ "dst" MlirType.f32 [16] false,
        ParamShape.buffer_ "x" MlirType.f32 [16] false,
        ParamShape.buffer_ "y" MlirType.f32 [16] false,
        ParamShape.dim_ "n",
        ParamShape.scalar_ "a" MlirType.f32 false,
    ] in
    KernelShape.mk "main::saxpy" params List.empty List.empty true List.empty Option.none

def matmul_shape : KernelShape :=
    let params : List ParamShape := [
        ParamShape.buffer_ "a" MlirType.f32 [64] false,
        ParamShape.buffer_ "b" MlirType.f32 [64] false,
        ParamShape.buffer_ "c" MlirType.f32 [64] false,
    ] in
    KernelShape.mk "main::matmul" params List.empty List.empty true List.empty Option.none

/// The declaration is exactly the 34 parameters the call passes: a mismatch
/// here is what `llc` reports as a call/declaration type disagreement.
#[test]
def test_the_shim_declaration_has_34_parameters : Bool :=
    I64.beq (List.length launch_decl_params) 34

/// The wrapper defines the kernel's OWN symbol, with the flat C ABI the
/// Monad stub already calls: three bare pointers and an `f32`.
#[test]
def test_the_wrapper_defines_the_kernel_symbol : Bool :=
    match host_module "x86_64-unknown-linux-gnu" saxpy_shape (GpuLaunch.mk 128 1)
        ".entry" "main__saxpy" {
        Option.none => false,
        Option.some m =>
            String.contains (emit_module m)
                "define void @\"main::saxpy\"(i8* %p0, i8* %p1, i8* %p2, float %p3)",
    }

/// Each buffer is `ptrtoint`-ed to an `i64` value slot; the `f32` scalar is
/// bitcast then zero-extended. Casts are instructions, so they must appear as
/// their own `assign`, which is the bug a call-argument cast would produce.
#[test]
def test_the_wrapper_casts_every_parameter : Bool :=
    match host_module "x86_64-unknown-linux-gnu" saxpy_shape (GpuLaunch.mk 128 1)
        ".entry" "main__saxpy" {
        Option.none => false,
        Option.some m =>
            let ir : String := emit_module m in
            String.contains ir "%t0 = ptrtoint i8* %p0 to i64"
                && String.contains ir "%t3 = bitcast float %p3 to i32"
                && String.contains ir "%t4 = zext i32 %t3 to i64"
                && String.contains ir "ret void",
    }

/// The slot triplets: three buffers of 16 f32 (64 bytes each), then the f32
/// scalar as `(kind 2, size 0)`, then zero padding to eight slots.
#[test]
def test_the_slots_carry_sizes_kinds_and_padding : Bool :=
    match host_module "x86_64-unknown-linux-gnu" saxpy_shape (GpuLaunch.mk 128 1)
        ".entry" "main__saxpy" {
        Option.none => false,
        Option.some m =>
            let ir : String := emit_module m in
            String.contains ir "i64 4, i64 1, i64 64, i64 %t0, i64 1, i64 64, i64 %t1"
                && String.contains ir "i64 1, i64 64, i64 %t2, i64 2, i64 0, i64 %t4"
                && String.contains ir "i64 0, i64 0, i64 0, i64 0, i64 0, i64 0",
    }

/// The grid and block dimensions are the ones `scalar.mo` computed, not a
/// constant this module re-derives.
#[test]
def test_the_call_carries_the_grid_and_block : Bool :=
    match host_module "x86_64-unknown-linux-gnu" saxpy_shape (GpuLaunch.mk 128 2)
        ".entry" "main__saxpy" {
        Option.none => false,
        Option.some m =>
            String.contains (emit_module m)
                "i64 2, i64 1, i64 1, i64 128, i64 1, i64 1, i64 4",
    }

/// The PTX global's declared length is the byte count PLUS the NUL
/// `show_llvm_global` appends. A `[N x i8]` that disagrees with the literal
/// is rejected by `llc`.
#[test]
def test_the_ptx_global_length_includes_the_terminator : Bool :=
    match host_module "x86_64-unknown-linux-gnu" saxpy_shape (GpuLaunch.mk 128 1)
        ".entry" "main__saxpy" {
        Option.none => false,
        Option.some m =>
            let ir : String := emit_module m in
            String.contains ir "@monad_ptx_main__saxpy = constant [7 x i8] c\".entry\\00\""
                && String.contains ir
                    "@monad_entry_main__saxpy = constant [12 x i8] c\"main__saxpy\\00\"",
    }

/// A `matmul`-shaped kernel has three pointer slots and no scalar: the
/// launch argument order is the device function's.
#[test]
def test_a_pointer_only_kernel_has_three_slots : Bool :=
    match params_of matmul_shape {
        Option.none => false,
        Option.some ps => I64.beq (List.length ps) 3,
    }

/// `i16` is rejected rather than guessed: `emit.mo`'s `kernel_c_llvm_type`
/// maps it to `i64`, so a 16-bit slot would silently disagree with the
/// stub's call.
#[test]
def test_an_i16_scalar_is_rejected : Bool :=
    let params : List ParamShape := [ParamShape.scalar_ "x" (MlirType.integer 16) false] in
    let shape : KernelShape :=
        KernelShape.mk "k" params List.empty List.empty false List.empty Option.none in
    match param_problem shape {
        Option.some msg => String.contains msg "cannot launch",
        Option.none => false,
    }

/// A ninth ABI parameter is over the ceiling. `max_params` is the shim's
/// array size, so the diagnostic must fire before any object is built.
#[test]
def test_more_than_eight_parameters_is_rejected : Bool :=
    let params : List ParamShape := [
        ParamShape.buffer_ "a" MlirType.f32 [4] false,
        ParamShape.buffer_ "b" MlirType.f32 [4] false,
        ParamShape.buffer_ "c" MlirType.f32 [4] false,
        ParamShape.buffer_ "d" MlirType.f32 [4] false,
        ParamShape.buffer_ "e" MlirType.f32 [4] false,
        ParamShape.buffer_ "f" MlirType.f32 [4] false,
        ParamShape.buffer_ "g" MlirType.f32 [4] false,
        ParamShape.buffer_ "h" MlirType.f32 [4] false,
        ParamShape.buffer_ "i" MlirType.f32 [4] false,
    ] in
    let shape : KernelShape :=
        KernelShape.mk "k" params List.empty List.empty false List.empty Option.none in
    match param_problem shape {
        Option.some msg => String.contains msg "at most 8",
        Option.none => false,
    }

/// A zero-length buffer is rejected: `cuMemAlloc(0)` is an error, and a
/// kernel whose dimension folded to zero has nothing to launch.
#[test]
def test_a_zero_length_buffer_is_rejected : Bool :=
    let params : List ParamShape := [ParamShape.buffer_ "x" MlirType.f32 [0] false] in
    let shape : KernelShape :=
        KernelShape.mk "k" params List.empty List.empty false List.empty Option.none in
    match params_of shape {
        Option.none => true,
        Option.some _ => false,
    }

/// The ceiling the tests above rely on is the shim's own array size.
#[test]
def test_the_slot_ceiling_is_eight : Bool := I64.beq max_params 8
