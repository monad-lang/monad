/// A `#[kernel]` compiled for a GPU: the device `gpu.func`, the host launch
/// function, and the `module attributes {gpu.container_module}` around both.
///
/// Phase 4 is codegen-only: this module produces TEXT (and
/// `scripts/check-mlir-ptx.sh` lowers it to PTX through
/// `mlir::pipeline.gpu_pipeline`). Nothing here links, allocates a device
/// buffer, or calls a driver -- that is Phase 5's `cuda_shim.c`.
///
/// ## The two names
///
/// The device symbol is `file_stem shape.name` (`main::saxpy` ->
/// `main__saxpy`) because the NVPTX printer aborts on `::` in an entry point
/// (measured: `LLVM ERROR: Symbol name with unsupported characters`). The
/// host launch function is `<stem>__launch`, a plain `func.func` in the same
/// module, so the script can assert the bare-pointer ABI end to end.
///
/// The host function's parameters are RENAMED to `%arg0`, `%arg1`, ...: the
/// generated constants (`%gpu_one`, `%gpu_bs`, `%gpu_blocks`) must not
/// collide with a source parameter, and renaming the parameters makes that
/// unspellable rather than a name check.
use lib::kernel::detect {KernelDiagnostic}
use lib::kernel::gpu_host {param_problem}
use lib::kernel::mono {KernelExtract}
use lib::kernel::scalar {
    GpuLaunch, KernelBody, LoopMapping, emit_kernel_body_in,
}
use lib::kernel::shape {KernelShape}
use lib::kernel::symbol {file_stem}
use mlir::dialect::arith {constant_index}
use mlir::dialect::func {return_void}
use mlir::dialect::gpu {container_attr, gpu_func, gpu_module, launch_func}
use mlir::ir {MlirBlock, MlirFunction, MlirModule, MlirOp, MlirParam, MlirValue}
use mlir::print {print_module}

/// Threads per block. Named once because the PTX golden encodes it; a tile
/// size or a `#[gpu(block := …)]` attribute is future work.
pub def gpu_block_size : I64 := 128

/// A GPU rendering: the sanitized stem, the `.gpu.mlir` text, the grid the
/// device body was built for, and anything that stopped a full emission.
///
/// `launch` is carried out of `scalar.mo`'s emission because the host
/// wrapper this text becomes (`gpu_host.mo`) needs the same grid the
/// `gpu.launch_func` spells -- re-deriving it in the build would be a second
/// answer to the same question.
pub struct GpuKernel {
    stem : String,
    text : String,
    diagnostics : List KernelDiagnostic,
    launch : GpuLaunch,
}

/// A kernel is GPU-ready when its MLIR function is void. A preserved buffer
/// is the host stub's `returned_buffer`, not an MLIR result, so `IO (Buf E)`
/// qualifies; a scalar-returning kernel does not (a PTX entry point has no
/// way to hand the value back).
pub def gpu_ready (shape : KernelShape) : Bool := List.is_empty shape.results

/// The run-once grid a failed or walk-free emission carries.
def unit_launch : GpuLaunch := GpuLaunch.mk 1 1

/// Render one kernel's GPU module, or the diagnostics that stopped it.
///
/// Three gates, in order: the kernel must be void (a PTX entry point has no
/// result), its C ABI must be one the driver shim can launch (`gpu_host.mo`'s
/// eight slots and scalar/buffer kinds), and the body must emit cleanly.
pub def render_gpu_kernel (shape : KernelShape) (extract : KernelExtract) : GpuKernel :=
    let stem : String := file_stem shape.name in
    if Bool.not (gpu_ready shape)
    then GpuKernel.mk stem "" (List.cons (KernelDiagnostic.of shape.name "gpu"
        "a GPU kernel must be void; this one returns a value") List.empty) unit_launch
    else match param_problem shape {
        Option.some msg =>
            GpuKernel.mk stem "" (List.cons
                (KernelDiagnostic.of shape.name "gpu" msg) List.empty) unit_launch,
        Option.none =>
            let body : KernelBody :=
                emit_kernel_body_in (LoopMapping.gpu gpu_block_size) shape extract in
            if Bool.not (KernelBody.ready body)
            then GpuKernel.mk stem "" body.diagnostics unit_launch
            else
                // A void kernel with no counted walk runs once: one block,
                // one thread. A walk was mapped by `scalar.mo` and records
                // its grid.
                let launch : GpuLaunch := match body.launch {
                    Option.none => unit_launch,
                    Option.some l => l,
                } in
                GpuKernel.mk stem
                    (print_module (gpu_document stem shape body launch)) List.empty launch,
    }

/// `module attributes {gpu.container_module} { gpu.module @kernels { … } … }`.
#[partial]
def gpu_document (stem : String) (shape : KernelShape) (body : KernelBody) (launch : GpuLaunch) : MlirModule :=
    let device : MlirOp := gpu_func stem (KernelShape.mlir_params shape) body.block "" in
    let host : MlirFunction := launch_function stem shape launch in
    MlirModule.with_container [container_attr] [gpu_module "kernels" [device] ""] [host]

/// The host half: constants for the grid, one `gpu.launch_func`, a return.
#[partial]
def launch_function (stem : String) (shape : KernelShape) (launch : GpuLaunch) : MlirFunction :=
    let params : List MlirParam := named_args (KernelShape.mlir_params shape) 0 in
    let one : MlirValue := MlirValue.named "gpu_one" in
    let bs : MlirValue := MlirValue.named "gpu_bs" in
    let blocks : MlirValue := MlirValue.named "gpu_blocks" in
    let ops : List MlirOp := [
        constant_index "gpu_one" 1 "",
        constant_index "gpu_bs" launch.block_size "",
        constant_index "gpu_blocks" launch.blocks "",
        launch_func "kernels" stem blocks bs one params "",
        return_void "",
    ] in
    MlirFunction.function (String.concat stem "__launch") params List.empty (MlirBlock.entry "" ops)

/// `%arg0`, `%arg1`, ... -- the host function's parameter names. The types
/// and order are the kernel's, which is what makes the launch arguments line
/// up with the device signature.
#[partial]
def named_args (params : List MlirParam) (i : I64) : List MlirParam := match params {
    List.empty => List.empty,
    List.cons p rest =>
        List.cons (MlirParam.plain (String.concat "arg" (I64.to_string i)) p.ty)
            (named_args rest (i + 1)),
}
