/// The `linalg` dialect: the NAMED matmul over memrefs.
///
/// Phase 6's front door, and deliberately one op. `linalg.matmul` needs no
/// attribute language at all -- the generic-op surface
/// (`indexing_maps = [affine_map<(d0, d1, d2) -> (d0, d2)>, ...]`,
/// `iterator_types`, region bodies) is the part of linalg this backend
/// declines to author. The measured reason is in the plan's "Why `scf`
/// before `linalg`": named ops are generated from YAML and move between
/// releases, and `convert-linalg-to-loops` lowers them into exactly the
/// `scf`/`arith`/`memref` the scalar emitter already writes.
///
/// ## Memrefs, not tensors
///
/// Named ops work on buffers -- `ins(%a, %b : memref<…>)` -- so the
/// `tensor` dialect and its six-pass bufferization pipeline are not on this
/// path. That matters beyond size: bufferization's success mode allocates
/// inside the kernel, and this backend's allocation-free subset is the
/// guarantee kernels rest on.
///
/// ## The destination accumulates
///
/// `linalg.matmul` is `c += a · b`, not `c = a · b`. `Buf.new_f32_own` zeroes
/// its allocation, and Phase 2's scalar matmul also accumulates through `c`
/// (read-add-store), so the two arms of the differential agree element for
/// element. Do not "helpfully" zero or overwrite `c` here.
use lib::ir {MlirOp, MlirType, MlirValue, show_mlir_type, show_mlir_value}

/// `linalg.matmul ins(%a, %b : memref<MxKxf32>, memref<KxNxf32>)
///  outs(%c : memref<MxNxf32>)`.
///
/// The three memref types are the caller's, not derived from the values:
/// `MlirValue` carries no type (MLIR spells types at the use site), and a
/// matmul whose operand shapes disagree is a semantic bug the verifier
/// cannot catch -- the recogniser in `codegen/src/kernel/structured.mo` is
/// what checks `a : m×k`, `b : k×n`, `c : m×n`.
pub def matmul (a : MlirValue) (b : MlirValue) (c : MlirValue)
    (a_ty : MlirType) (b_ty : MlirType) (c_ty : MlirType) (loc : String) : MlirOp :=
    MlirOp.stmt (String.concat_all [
        "linalg.matmul ins(", show_mlir_value a, ", ", show_mlir_value b,
        " : ", show_mlir_type a_ty, ", ", show_mlir_type b_ty,
        ") outs(", show_mlir_value c, " : ", show_mlir_type c_ty, ")",
    ]) loc
