/// `codegen::kernel::probe` -- the runner probe's text.
///
/// ## What this file has to prove
///
/// The probe is only useful if it can be WRONG in ways the script would not
/// notice, so the tests pin the two failure modes that matter:
///
/// 1. **The probe must read back the buffer the kernel RETURNS.** `saxpy`
///    takes `dst, x, y`; a probe that loads the last buffer asserts `y`, an
///    input, and passes no matter what the kernel wrote. The test names `dst`
///    and forbids `%p_y` explicitly.
/// 2. **A `void` kernel's call must spell `-> ()`.** MLIR has no unit type in
///    this model, so the probe passes `opaque_ "()"`; a wrong spelling is an
///    `mlir-opt` verifier error naming the callee, not a wrong number.
///
/// The refusal cases (rank-2, zero/over-cap dims, `f64`) are tests too: an
/// unsupported kernel must produce NO probe rather than a probe that fails
/// inside `mlir-runner`, where the diagnostic is far from the source.
use lib::kernel::probe {ProbeModule, probe_module}
use lib::kernel::shape {KernelShape, ParamShape}
use mlir::ir {MlirType}

// ─── fixtures ────────────────────────────────────────────────────────

/// A scalar-returning kernel of the given type: `(a x y : ty) : ty`.
def scalar_shape (ty : MlirType) : KernelShape :=
    KernelShape.mk "main::clamp"
        [ParamShape.scalar_ "a" ty false,
            ParamShape.scalar_ "x" ty false,
            ParamShape.scalar_ "y" ty false]
        (List.cons ty List.empty) List.empty false List.empty Option.none

/// `saxpy`'s REAL shape: `(dst, x, y : Buf F32) (n : I64)`, with `n` folded to
/// 4 and `dst` as the returned buffer (boxed position 0).
def saxpy_shape : KernelShape :=
    KernelShape.mk "main::saxpy"
        [ParamShape.buffer_ "dst" MlirType.f32 [4] false,
            ParamShape.buffer_ "x" MlirType.f32 [4] false,
            ParamShape.buffer_ "y" MlirType.f32 [4] false,
            ParamShape.dim_ "n"]
        List.empty List.empty false
        (List.cons (Pair.pair "n" 4) List.empty) (Option.some 0)

/// The same signature with no returned buffer: an `IO Unit` kernel.
def unit_buffer_shape : KernelShape :=
    KernelShape.mk "main::fill"
        [ParamShape.buffer_ "a" MlirType.f32 [4] false,
            ParamShape.buffer_ "b" MlirType.f32 [4] false,
            ParamShape.dim_ "n"]
        List.empty List.empty false
        (List.cons (Pair.pair "n" 4) List.empty) Option.none

/// One buffer whose dims are whatever the test needs.
def one_buffer_shape (dims : List I64) : KernelShape :=
    KernelShape.mk "main::k"
        [ParamShape.buffer_ "dst" MlirType.f32 dims false,
            ParamShape.dim_ "n"]
        List.empty List.empty false
        (List.cons (Pair.pair "n" 4) List.empty) (Option.some 0)

// ─── 1. scalar-returning kernels ─────────────────────────────────────

/// The probe calls the kernel with the fill constants and returns its result,
/// with no allocation anywhere.
#[test]
def test_a_scalar_kernel_probe_calls_and_returns : Bool :=
    match probe_module "main__clamp" (scalar_shape MlirType.i64) "KERNEL" {
        Option.none => false,
        Option.some m =>
            String.contains m.text "func.func @main__clamp__probe() -> (i64) {"
                && String.contains m.text
                    "func.call @\"main::clamp\"(%p_a, %p_x, %p_y) : (i64, i64, i64) -> i64"
                && String.contains m.text "arith.constant 2 : i64"
                && String.contains m.text "return %p_ret : i64"
                && String.contains m.text "KERNEL"
                && Bool.not (String.contains m.text "memref.alloc"),
    }

/// `f64` is not an entry-point-result kind the runner accepts, so no probe is
/// produced rather than one that fails inside the tool.
#[test]
def test_an_f64_result_is_refused : Bool :=
    match probe_module "main__clamp" (scalar_shape MlirType.f64) "KERNEL" {
        Option.none => true,
        Option.some _ => false,
    }

// ─── 2. writable kernels ─────────────────────────────────────────────

/// The call is a `void` call with the bare-pointer parameter types, and the
/// probe loads `dst` -- the buffer the kernel returns -- never `y`.
#[test]
def test_a_writable_kernel_probe_loads_the_returned_buffer : Bool :=
    match probe_module "main__saxpy" saxpy_shape "KERNEL" {
        Option.none => false,
        Option.some m =>
            String.beq m.result_kind "f32"
                && String.beq m.loaded_buffer "%p_dst"
                && String.contains m.text "memref.alloc() : memref<4xf32>"
                && String.contains m.text
                    "func.call @\"main::saxpy\"(%p_dst, %p_x, %p_y) : (memref<4xf32>, memref<4xf32>, memref<4xf32>) -> ()"
                && String.contains m.text
                    "%p_ret = memref.load %p_dst[%p_ret_idx] : memref<4xf32>"
                && String.contains m.text "return %p_ret : f32"
                && Bool.not (String.contains m.text "memref.load %p_y"),
    }

/// The every-element fill is there: four stores per buffer, and the fill
/// constant is the documented `1.0`.
#[test]
def test_the_buffers_are_filled_with_the_convention : Bool :=
    match probe_module "main__saxpy" saxpy_shape "KERNEL" {
        Option.none => false,
        Option.some m =>
            String.contains m.text "arith.constant 1.0 : f32"
                && String.contains m.text "memref.store %p_dst_fill, %p_dst[%p_dst_i3] : memref<4xf32>",
    }

/// An `IO Unit` kernel names no returned buffer, so the last buffer is the
/// only sensible read-back.
#[test]
def test_an_io_unit_kernel_loads_the_last_buffer : Bool :=
    match probe_module "main__fill" unit_buffer_shape "KERNEL" {
        Option.none => false,
        Option.some m =>
            String.beq m.loaded_buffer "%p_b"
                && String.contains m.text "%p_ret = memref.load %p_b[%p_ret_idx] : memref<4xf32>",
    }

// ─── 3. refusals ─────────────────────────────────────────────────────

/// A rank-2 buffer is out of the backend's scope; the probe must not flatten
/// it (that would silently assert the wrong element).
#[test]
def test_a_rank_two_buffer_is_refused : Bool :=
    match probe_module "main__k" (one_buffer_shape [4, 4]) "KERNEL" {
        Option.none => true,
        Option.some _ => false,
    }

/// A zero-length buffer has no element 0 to read.
#[test]
def test_a_zero_dimension_is_refused : Bool :=
    match probe_module "main__k" (one_buffer_shape [0]) "KERNEL" {
        Option.none => true,
        Option.some _ => false,
    }

/// The store cap turns a pathological fill into "no probe".
#[test]
def test_an_over_cap_buffer_is_refused : Bool :=
    match probe_module "main__k" (one_buffer_shape [5000]) "KERNEL" {
        Option.none => true,
        Option.some _ => false,
    }

/// No kernel text means the build did not render the kernel, so there is
/// nothing to append a probe to.
#[test]
def test_empty_kernel_text_is_refused : Bool :=
    match probe_module "main__saxpy" saxpy_shape "" {
        Option.none => true,
        Option.some _ => false,
    }

// ─── 4. the transposition guard ──────────────────────────────────────

/// The call's argument types are the kernel's MLIR parameters, in order --
/// `mlir_params` drops the `dim_` entry exactly as the walk does.
#[test]
def test_the_call_types_match_the_kernel_signature : Bool :=
    match probe_module "main__saxpy" saxpy_shape "KERNEL" {
        Option.none => false,
        Option.some m =>
            String.contains m.text
                " : (memref<4xf32>, memref<4xf32>, memref<4xf32>) -> ()",
    }
