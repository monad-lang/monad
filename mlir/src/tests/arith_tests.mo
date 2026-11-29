/// `arith.index_cast` in both directions.
///
/// `index_cast` (index -> iN) predates the kernel write path; the emitter
/// also needs iN -> index, for a memref subscript and for an `scf.for`
/// upper bound. Both are pinned as exact op text because the printer, not a
/// type checker, is what `mlir-opt` will read.
///
/// One field per test: an affine `MlirOp` may be used once, and a field of
/// a `Shared.get` view is a borrowed view that may not be bound.
use lib::dialect::arith {index_cast, index_cast_from}
use lib::ir {MlirOp, MlirType, MlirValue}

#[test]
def test_index_cast_from_renders_i64_to_index : Bool :=
    let op : MlirOp := index_cast_from "t0" (MlirValue.named "i") MlirType.i64 "" in
    String.beq op.text "arith.index_cast %i : i64 to index"

#[test]
def test_index_cast_from_assigns_the_lhs : Bool :=
    let op : MlirOp := index_cast_from "t0" (MlirValue.named "i") MlirType.i64 "" in
    String.beq op.lhs "%t0 = "

#[test]
def test_index_cast_still_renders_index_to_i64 : Bool :=
    let op : MlirOp := index_cast "t0" (MlirValue.named "i") MlirType.i64 "" in
    String.beq op.text "arith.index_cast %i : index to i64"

#[test]
def test_index_cast_still_assigns_the_lhs : Bool :=
    let op : MlirOp := index_cast "t0" (MlirValue.named "i") MlirType.i64 "" in
    String.beq op.lhs "%t0 = "
