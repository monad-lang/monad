/// The transform-dialect schedule that makes `linalg.matmul` worth lowering.
///
/// ## Why this file exists
///
/// `convert-linalg-to-loops` on `linalg.matmul` produces the SAME i/j/k
/// read-add-store nest as Phase 2's scalar emitter; measured 2026-12-03 at
/// 192x192, both ran in ~15 ms. The dialect alone buys nothing. Cache
/// tiling is the win: the same module with `tile_sizes [16, 16, 16]` and
/// the structured pipeline's `canonicalize` ran at ~7.7 ms (min of 3, same
/// machine). That is the "schedule worth reaching for" the plan makes the
/// phase's acceptance depend on.
///
/// ## Why the schedule lives in the payload module
///
/// `mlir-opt`'s `transform-interpreter` looks for a nested
/// `@__transform_main`; with none it fails with "could not find a nested
/// named sequence". The sequence therefore rides in the kernel's own
/// `.mlir`, marked `private`, and `symbol-dce` -- the pass immediately
/// after `transform-interpreter` in `structured_steps` -- removes it before
/// any dialect conversion sees it. The `transform.with_named_sequence`
/// module attribute is what the op verifier requires for the nested form.
///
/// ## Measured syntax
///
/// The tiling op has FOUR results (`%tiled` plus one handle per tiled
/// loop), which is why `ir.mo` grew `MlirOp.assign_lhs`: `assign` can only
/// spell one `%name = `. `%root` is spelled in the op TEXT rather than as a
/// block argument -- the printer appends block arguments after the text, so
/// using both would declare it twice.
use lib::ir {
    MlirAttr, MlirBlock, MlirFunction, MlirModule, MlirOp, MlirValue,
    show_mlir_value, symbol_ref,
}

/// `transform.with_named_sequence`, the attribute `mlir-opt` requires on a
/// module that nests a named sequence.
pub def named_sequence_attr : MlirAttr := MlirAttr.unit "transform.with_named_sequence"

/// `transform.named_sequence private @__transform_main(%root: !transform.any_op
///  {transform.readonly}) { … }`.
///
/// `private` is load-bearing: it is what lets `symbol-dce` delete the
/// sequence. A public one survives into `mlir-translate`, which rejects
/// the transform dialect.
pub def named_sequence (body : List MlirOp) (loc : String) : MlirOp :=
    MlirOp.stmt_region
        (String.concat_all [
            "transform.named_sequence private ", symbol_ref "__transform_main",
            "(%root: !transform.any_op {transform.readonly})",
        ])
        (List.cons (MlirBlock.entry "" body) List.empty) loc

/// `%mm = transform.structured.match ops{["linalg.matmul"]} in %root :
///  (!transform.any_op) -> !transform.any_op`.
pub def match_matmul (result : String) (root : MlirValue) (loc : String) : MlirOp :=
    MlirOp.assign result
        (String.concat_all [
            "transform.structured.match ops{[\"linalg.matmul\"]} in ",
            show_mlir_value root,
            " : (!transform.any_op) -> !transform.any_op",
        ]) loc

/// `%tiled, %loops:3 = transform.structured.tile_using_for %mm
///  tile_sizes [t, t, t] : (!transform.any_op) -> (…, …, …, …)`.
///
/// All three loops are tiled; a zero tile size would make the op's result
/// count disagree with `loops:3` (measured: "expected number of loops to
/// tile (2) to match number of `loops` results (3)").
pub def tile_matmul (target : MlirValue) (tile : I64) (loc : String) : MlirOp :=
    MlirOp.assign_lhs "%tiled, %loops:3 = "
        (String.concat_all [
            "transform.structured.tile_using_for ", show_mlir_value target,
            " tile_sizes [", I64.to_string tile, ", ", I64.to_string tile,
            ", ", I64.to_string tile, "] : (!transform.any_op) -> ",
            "(!transform.any_op, !transform.any_op, !transform.any_op, !transform.any_op)",
        ]) loc

/// `transform.yield` -- the named sequence's terminator.
pub def transform_yield (loc : String) : MlirOp := MlirOp.stmt "transform.yield" loc

/// The whole schedule: match the matmul, tile it, yield.
pub def matmul_schedule (tile : I64) (loc : String) : MlirOp :=
    named_sequence [
        match_matmul "mm" (MlirValue.named "root") loc,
        tile_matmul (MlirValue.named "mm") tile loc,
        transform_yield loc,
    ] loc

/// `f`'s module plus the tiling schedule. `f`'s body must hold exactly one
/// `linalg.matmul`; the schedule matches by op name, so a second one would
/// be tiled too.
pub def tiled_module (f : MlirFunction) (tile : I64) (loc : String) : MlirModule :=
    MlirModule.with_container [named_sequence_attr] [matmul_schedule tile loc] [f]
