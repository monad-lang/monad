/// The `gpu` dialect: the container module, a kernel function, thread/block
/// ids, the launch site, and `gpu.return`.
///
/// A `gpu.module`/`gpu.func` is an OPERATION with a region, not a top-level
/// `func.func`, so both are `MlirOp`s whose `body` holds their nested blocks.
/// That is why `MlirModule` grew an `ops` list rather than the function record
/// growing a kind: the printer already owns region nesting and indentation,
/// and a second top-level printer would have to re-derive both.
///
/// ## Two measured constraints this module does not paper over
///
/// 1. **The NVVM target is attached by the pipeline, not emitted here.**
///    `nvvm-attach-target{chip=…}` in `pipeline.mo` is what turns a
///    target-less `gpu.module` into a `#nvvm.target` one. Emitting the
///    attribute here as well produced a SECOND `gpu.object` in
///    `gpu-module-to-binary`'s output, so the chip is pinned in exactly one
///    place.
/// 2. **The caller must sanitize a device symbol.** The NVPTX printer aborts
///    (`LLVM ERROR: Symbol name with unsupported characters`) on an entry
///    point named `@"main::saxpy"`; `codegen/src/kernel/symbol.mo`'s
///    `file_stem` is the `main__saxpy` spelling this dialect expects.
///
/// `gpu.thread_id`/`gpu.block_id` have type `index`; the caller binds the
/// result and uses it as a memref index (no cast needed) or casts it to `i64`
/// for source arithmetic.
use lib::ir {
    MlirAttr, MlirBlock, MlirOp, MlirParam, MlirValue, show_mlir_type,
    show_mlir_params, show_mlir_value, symbol_ref,
}

/// `gpu.container_module`, the attribute a module carrying a
/// `gpu.launch_func` must hold.
pub def container_attr : MlirAttr := MlirAttr.unit "gpu.container_module"

/// `gpu.module @name { … }`: the device half's container.
///
/// The body is one block holding the kernel function ops; `loc` is `""` in
/// practice (a module carries no source location of its own).
pub def gpu_module (name : String) (functions : List MlirOp) (loc : String) : MlirOp :=
    MlirOp.stmt_region (String.concat "gpu.module " (symbol_ref name))
        (List.cons (MlirBlock.entry "" functions) List.empty) loc

/// `gpu.func @name(%a: memref<…>, …) kernel { … gpu.return }`.
///
/// No result list: Phase 4's PTX entry points are void (a kernel that must
/// preserve a buffer returns it host-side through `returned_buffer`, not
/// through an MLIR result). The body's terminator is the caller's
/// `gpu_return`.
pub def gpu_func (name : String) (params : List MlirParam) (body : MlirBlock) (loc : String) : MlirOp :=
    let header : String :=
        String.concat "gpu.func " (String.concat (symbol_ref name)
            (String.concat "(" (String.concat (show_mlir_params params) ") kernel")))
    in
    MlirOp.stmt_region header (List.cons body List.empty) loc

/// `%x = gpu.thread_id x` -- the thread's index within its block, type
/// `index`.
pub def thread_id (name : String) (axis : String) (loc : String) : MlirOp :=
    MlirOp.assign name (String.concat "gpu.thread_id " axis) loc

/// `%x = gpu.block_id x` -- the block's index within the grid, type `index`.
pub def block_id (name : String) (axis : String) (loc : String) : MlirOp :=
    MlirOp.assign name (String.concat "gpu.block_id " axis) loc

/// `gpu.launch_func @module::@kernel blocks in (…, 1, 1) threads in (…, 1,
/// 1) args(%a : memref<…>, …)`.
///
/// `blocks`/`threads` are the x dimensions; `one` is the same `%c1` value
/// used for y and z. `args` are the HOST function's parameters, in order --
/// `MlirParam` carries the name the host body binds and the memref type the
/// kernel signature declares, so the two cannot transpose.
pub def launch_func (module_name : String) (kernel_name : String) (blocks : MlirValue)
    (threads : MlirValue) (one : MlirValue) (args : List MlirParam) (loc : String) : MlirOp :=
    // `one` is rendered ONCE to a String (which is `Copy`) rather than used
    // as a value twice: `MlirValue` is not `Copy`, and the affine rule would
    // reject the second use.
    MlirOp.stmt (launch_text module_name kernel_name blocks threads (show_mlir_value one) args) loc

#[partial]
def launch_text (module_name : String) (kernel_name : String) (blocks : MlirValue)
    (threads : MlirValue) (one_text : String) (args : List MlirParam) : String :=
    String.concat_all
        ["gpu.launch_func ", symbol_ref module_name, "::", symbol_ref kernel_name,
            " blocks in (", xyz_text blocks one_text, ") threads in (",
            xyz_text threads one_text, ") args(", launch_args args, ")"]

/// `%x, %one, %one` -- an x/y/z extent with y and z fixed at the `%c1`
/// value.
#[partial]
def xyz_text (first : MlirValue) (one_text : String) : String :=
    show_mlir_value first ++ ", " ++ one_text ++ ", " ++ one_text

/// `%a : memref<…>, %b : memref<…>` -- launch arguments, spelled the way
/// MLIR prints them (a space on both sides of the colon, unlike a function
/// parameter).
#[partial]
def launch_args (args : List MlirParam) : String :=
    String.concat_list (List.reverse (launch_args_go args List.empty))

#[partial]
def launch_args_go (args : List MlirParam) (acc : List String) : List String := match args {
    List.empty => acc,
    List.cons p rest =>
        launch_args_go rest (List.cons (launch_arg_with_separator p (List.is_empty rest)) acc),
}

#[partial]
def launch_arg_with_separator (p : MlirParam) (last : Bool) : String := match p {
    { name, ty, .. } =>
        let body := String.concat "%" (String.concat name (String.concat " : " (show_mlir_type ty)))
        in
        if last then body else body ++ ", ",
}

/// `gpu.return` -- a `gpu.func`'s terminator.
///
/// Named `gpu_return`, not `return_`: `dialect/func.mo` already exports a
/// `return_`, and importing both into one module would be a load-time name
/// collision (the `head_name` class this repo has hit before).
pub def gpu_return (loc : String) : MlirOp := MlirOp.stmt "gpu.return" loc
