/// The `gpu` dialect and the wrapped-module printer.
///
/// Exact op text and one whole document: the printer, not a type checker, is
/// what `mlir-opt` reads, and the document path (module attribute, nested
/// `gpu.module`, host function) is the shape no earlier golden produced.
///
/// One field per test: an affine `MlirOp` may be used once (see
/// `arith_tests.mo`'s header).
use lib::dialect::func {return_void}
use lib::dialect::gpu {
    block_id, container_attr, gpu_func, gpu_module, gpu_return, launch_func, thread_id,
}
use lib::dialect::scf {if_no_else}
use lib::ir {
    MlirBlock, MlirFunction, MlirModule, MlirOp, MlirParam, MlirType, MlirValue,
}
use lib::print {print_module}

#[test]
def test_thread_id_renders_and_binds : Bool :=
    let text_op : MlirOp := thread_id "t0" "x" "" in
    let lhs_op : MlirOp := thread_id "t1" "x" "" in
    String.beq text_op.text "gpu.thread_id x" && String.beq lhs_op.lhs "%t1 = "

#[test]
def test_block_id_renders_and_binds : Bool :=
    let text_op : MlirOp := block_id "t0" "x" "" in
    let lhs_op : MlirOp := block_id "t1" "x" "" in
    String.beq text_op.text "gpu.block_id x" && String.beq lhs_op.lhs "%t1 = "

#[test]
def test_gpu_return_is_a_statement : Bool :=
    let text_op : MlirOp := gpu_return "" in
    let lhs_op : MlirOp := gpu_return "" in
    String.beq text_op.text "gpu.return" && String.beq lhs_op.lhs ""

#[test]
def test_gpu_func_header_names_the_kernel_keyword : Bool :=
    let body : MlirBlock := MlirBlock.entry "" [gpu_return ""] in
    let op : MlirOp := gpu_func "main__saxpy"
        [MlirParam.plain "x" (MlirType.memref_1d 8 MlirType.f32)] body "" in
    String.beq op.text "gpu.func @main__saxpy(%x: memref<8xf32>) kernel"

#[test]
def test_launch_func_carries_the_grid_and_args : Bool :=
    let op : MlirOp := launch_func "kernels" "main__saxpy" (MlirValue.named "gpu_blocks")
        (MlirValue.named "gpu_bs") (MlirValue.named "gpu_one")
        [MlirParam.plain "arg0" (MlirType.memref_1d 8 MlirType.f32)] "" in
    String.beq op.text
        "gpu.launch_func @kernels::@main__saxpy blocks in (%gpu_blocks, %gpu_one, %gpu_one) threads in (%gpu_bs, %gpu_one, %gpu_one) args(%arg0 : memref<8xf32>)"

#[test]
def test_if_without_else_has_one_region_block : Bool :=
    let text_op : MlirOp := if_no_else (MlirValue.named "cond")
        [MlirBlock.entry "" [gpu_return ""]] "" in
    let body_op : MlirOp := if_no_else (MlirValue.named "cond")
        [MlirBlock.entry "" [gpu_return ""]] "" in
    String.beq text_op.text "scf.if %cond" && I64.beq (List.length body_op.body) 1

/// The container wrapper, byte for byte: the module attribute dictionary,
/// the nested `gpu.module`, and the host function at module level.
#[test]
def test_container_module_renders_its_wrapper : Bool :=
    let device : MlirOp := gpu_func "kern" List.empty (MlirBlock.entry "" [gpu_return ""]) "" in
    let host : MlirFunction :=
        MlirFunction.function "kern__launch" List.empty List.empty
            (MlirBlock.entry "" [return_void ""]) in
    let module_ : MlirModule :=
        MlirModule.with_container [container_attr] [gpu_module "mod" [device] ""] [host] in
    String.beq (print_module module_)
        "module attributes {gpu.container_module} {\n  gpu.module @mod {\n    gpu.func @kern() kernel {\n      gpu.return\n    }\n  }\n  func.func @kern__launch() {\n    return\n  }\n}\n"

/// A wrapper with top-level ops but NO attribute dictionary is plain
/// `module {` -- `module attributes {` without a dictionary is invalid.
#[test]
def test_container_without_attributes_has_no_attributes_keyword : Bool :=
    let device : MlirOp := gpu_func "kern" List.empty (MlirBlock.entry "" [gpu_return ""]) "" in
    let module_ : MlirModule :=
        MlirModule.with_container List.empty [gpu_module "mod" [device] ""] List.empty in
    String.beq (print_module module_)
        "module {\n  gpu.module @mod {\n    gpu.func @kern() kernel {\n      gpu.return\n    }\n  }\n}\n"
