/// `codegen::kernel::gpu` -- the GPU module assembly: the device
/// `gpu.func`, the host launch function, and the container wrapper.
///
/// The fixtures are the same counted walk `kernel_gpu_tests.mo` uses; this
/// file owns the DOCUMENT shape (`module attributes {gpu.container_module}`,
/// the sanitized entry point, the launch arguments) and the void-only gate.
use lang::types {
    DebugName, Identifier, Literal, NumSuffix, Term, binder_named, sentinel,
}
use lib::kernel::detect {KernelDiagnostic}
use lib::kernel::loop {CountedWalk, counted_walk_of_body}
use lib::kernel::mono {KernelExtract}
use lib::kernel::shape {KernelShape, ParamShape}
use lib::kernel::gpu {GpuKernel, render_gpu_kernel}
use mlir::ir {MlirType}
use std::list {List.any}

def ref (name : String) : Term := Term.var sentinel (DebugName.named (Identifier.id name))

def app (f : Term) (a : Term) : Term := Term.app f a

def app2 (f : Term) (a : Term) (b : Term) : Term := Term.app (Term.app f a) b

def app3 (f : Term) (a : Term) (b : Term) (c : Term) : Term := app (app2 f a b) c

def int_lit (v : I64) : Term := Term.lit (Literal.num v NumSuffix.i64)

def lam (arg : String) (body : Term) : Term :=
    Term.lam (binder_named (Identifier.id arg)) Term.hole body

def loop_params : List String := ["dst", "i", "n"]

def store_body : Term :=
    let load : Term := app2 (ref "buf_get_f32_raw") (app (ref "Shared.get") (ref "dst")) (ref "i") in
    let store : Term := app3 (ref "buf_set_f32_raw") (app (ref "Shared.get") (ref "dst")) (ref "i") load in
    let self : Term := app3 (ref "go") (ref "dst") (app2 (ref "I64.add") (ref "i") (int_lit 1)) (ref "n") in
    let pure : Term := app (ref "IO.mk") (app (ref "RawIO.pure") (ref "Unit.unit")) in
    Term.lit (Literal.if_ (app2 (ref "I64.lt") (ref "i") (ref "n"))
        (app2 (ref "RawIO.bind") store (lam "x" self)) pure)

def loop_walk : CountedWalk :=
    match counted_walk_of_body "go" loop_params store_body {
        Result.ok w => w,
        Result.err _ => CountedWalk.mk "go" loop_params 1 "i" (ref "n") 1 store_body,
    }

def loop_shape : KernelShape :=
    KernelShape.mk "k"
        [ParamShape.buffer_ "dst" MlirType.f32 [4] false, ParamShape.dim_ "n"]
        List.empty List.empty false [Pair.pair "n" 4] Option.none

def loop_extract : KernelExtract :=
    KernelExtract.mk "k" List.empty
        (app3 (ref "go") (app (ref "Shared.of") (ref "dst")) (int_lit 0) (ref "n"))
        [loop_walk] List.empty

def report_rule (ds : List KernelDiagnostic) : Bool :=
    List.any (fn (d : KernelDiagnostic) => String.beq d.rule "gpu") ds

// ─── the module ──────────────────────────────────────────────────────

/// The document: the container attribute, the nested device module, and the
/// host launch function that references it.
#[test]
def test_gpu_module_has_both_halves : Bool :=
    let g : GpuKernel := render_gpu_kernel loop_shape loop_extract in
    let text : String := g.text in
    String.contains text "module attributes {gpu.container_module}"
        && String.contains text "gpu.module @kernels"
        && String.contains text "gpu.func @k("
        && String.contains text "gpu.return"
        && String.contains text "func.func @k__launch("
        && String.contains text "gpu.launch_func @kernels::@k "
        && String.contains text "args(%arg0 : memref<4xf32>)"

/// The device symbol is sanitized; the NVPTX printer aborts on a `::` in an
/// entry point (measured, exit 134).
#[test]
def test_gpu_symbol_is_sanitized : Bool :=
    let shape : KernelShape :=
        KernelShape.mk "main::k"
            [ParamShape.buffer_ "dst" MlirType.f32 [4] false, ParamShape.dim_ "n"]
            List.empty List.empty false [Pair.pair "n" 4] Option.none
    in
    let g : GpuKernel := render_gpu_kernel shape loop_extract in
    let text : String := g.text in
    let stem : String := g.stem in
    String.beq stem "main__k"
        && String.contains text "gpu.func @main__k("
        && String.contains text "func.func @main__k__launch("

/// A scalar-returning kernel has no PTX entry point it can hand a value back
/// through, so it is reported rather than launched.
#[test]
def test_a_scalar_result_is_not_gpu_ready : Bool :=
    let shape : KernelShape :=
        KernelShape.mk "k" [ParamShape.dim_ "n"] (List.cons MlirType.i64 List.empty)
            List.empty false [Pair.pair "n" 4] Option.none
    in
    let g : GpuKernel := render_gpu_kernel shape loop_extract in
    let text : String := g.text in
    let ds : List KernelDiagnostic := g.diagnostics in
    String.is_empty text && report_rule ds
