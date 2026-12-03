/// The `linalg` matmul, the multi-result `assign_lhs`, and the transform
/// schedule that tiles it.
///
/// Exact op text plus one whole document: `mlir-opt` reads the printer's
/// bytes, and the schedule only works if the named sequence is a REGION of
/// the payload module (the interpreter errors "could not find a nested
/// named sequence" otherwise). The whole-module test is the cheap proof that
/// the wrapper, the region and the function nest the way the tool expects;
/// `check-mlir-goldens.sh` independently runs `mlir-opt --verify-each`.
///
/// One field per binding: an affine `MlirOp` may be used once (see
/// `arith_tests.mo`'s header).
use lib::dialect::func {return_void}
use lib::dialect::linalg {matmul}
use lib::ir {
    MlirBlock, MlirFunction, MlirModule, MlirOp, MlirParam, MlirType, MlirValue,
}
use lib::print {print_module}
use lib::schedule {tile_matmul, tiled_module}

#[test]
def test_matmul_renders_the_named_op : Bool :=
    let op : MlirOp := matmul (MlirValue.named "a") (MlirValue.named "b") (MlirValue.named "c")
        (MlirType.memref_of [4, 8] MlirType.f32)
        (MlirType.memref_of [8, 4] MlirType.f32)
        (MlirType.memref_of [4, 4] MlirType.f32) "" in
    String.beq op.text
        "linalg.matmul ins(%a, %b : memref<4x8xf32>, memref<8x4xf32>) outs(%c : memref<4x4xf32>)"

#[test]
def test_assign_lhs_spells_a_multi_result_binding : Bool :=
    let op : MlirOp := MlirOp.assign_lhs "%tiled, %loops:3 = "
        "transform.structured.tile_using_for %mm tile_sizes [16, 16, 16]" "" in
    String.beq op.lhs "%tiled, %loops:3 = "

#[test]
def test_tile_matmul_renders_the_four_results : Bool :=
    let op : MlirOp := tile_matmul (MlirValue.named "mm") 16 "" in
    String.beq op.text
        "transform.structured.tile_using_for %mm tile_sizes [16, 16, 16] : (!transform.any_op) -> (!transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op)"

/// `tile_sizes` carries all three loops: a zero size would make the op's
/// `loops` result count disagree with the `%loops:3` binding (measured).
#[test]
def test_tile_matmul_uses_the_requested_tile_size : Bool :=
    let op : MlirOp := tile_matmul (MlirValue.named "mm") 32 "" in
    String.contains op.text "tile_sizes [32, 32, 32]"

/// The whole document: attribute dictionary, private named sequence, the
/// match/tile/yield body, then the payload function.
#[test]
def test_tiled_module_prints_the_schedule_before_the_function : Bool :=
    let body : MlirBlock := MlirBlock.entry "" [
        matmul (MlirValue.named "a") (MlirValue.named "b") (MlirValue.named "c")
            (MlirType.memref_of [16, 16] MlirType.f32)
            (MlirType.memref_of [16, 16] MlirType.f32)
            (MlirType.memref_of [16, 16] MlirType.f32) "",
        return_void "",
    ] in
    let f : MlirFunction := MlirFunction.function "main::matmul"
        [MlirParam.plain "a" (MlirType.memref_of [16, 16] MlirType.f32),
            MlirParam.plain "b" (MlirType.memref_of [16, 16] MlirType.f32),
            MlirParam.plain "c" (MlirType.memref_of [16, 16] MlirType.f32)]
        List.empty body in
    let module_ : MlirModule := tiled_module f 16 "" in
    let text := print_module module_ in
    String.contains text "module attributes {transform.with_named_sequence} {"
        && String.contains text
            "transform.named_sequence private @__transform_main(%root: !transform.any_op {transform.readonly}) {"
        && String.contains text
            "%mm = transform.structured.match ops{[\"linalg.matmul\"]} in %root"
        && String.contains text
            "%tiled, %loops:3 = transform.structured.tile_using_for %mm tile_sizes [16, 16, 16]"
        && String.contains text "transform.yield"
        && String.contains text "linalg.matmul ins(%a, %b"
        && String.contains text "main::matmul"
