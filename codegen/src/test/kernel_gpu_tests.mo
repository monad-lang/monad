/// `codegen::kernel::scalar`'s grid mapping and `codegen::kernel::gpu`'s
/// module assembly.
///
/// The fixtures mirror `kernel_scalar_tests.mo`'s loop (a store in a counted
/// walk), because the GPU mapping is a property of THAT shape: the outermost
/// walk becomes `block_id*bs + thread_id` under an `scf.if` guard, an inner
/// walk stays `scf.for`, and anything the mapping cannot read a trip count off
/// reports a `gpu` diagnostic instead of guessing.
use lang::types {
    DebugName, Identifier, Literal, NumSuffix, Term, binder_named, sentinel,
}
use lib::kernel::detect {KernelDiagnostic}
use lib::kernel::loop {CountedWalk, counted_walk_of_body}
use lib::kernel::mono {KernelExtract}
use lib::kernel::shape {KernelShape, ParamShape}
use lib::kernel::scalar {KernelBody, LoopMapping, emit_kernel_body, emit_kernel_body_in}
use mlir::ir {MlirType}
use mlir::print {print_block_at}
use std::list {List.any}

// ─── fixtures ────────────────────────────────────────────────────────

def ref (name : String) : Term := Term.var sentinel (DebugName.named (Identifier.id name))

def app (f : Term) (a : Term) : Term := Term.app f a

def app2 (f : Term) (a : Term) (b : Term) : Term := Term.app (Term.app f a) b

def app3 (f : Term) (a : Term) (b : Term) (c : Term) : Term := app (app2 f a b) c

def int_lit (v : I64) : Term := Term.lit (Literal.num v NumSuffix.i64)

def lam (arg : String) (body : Term) : Term :=
    Term.lam (binder_named (Identifier.id arg)) Term.hole body

def body_text (b : KernelBody) : String := print_block_at b.block 1

def has_text (b : KernelBody) (needle : String) : Bool :=
    String.contains (body_text b) needle

// ─── the walk fixture, as in kernel_scalar_tests ─────────────────────

def loop_params : List String := ["dst", "i", "n"]

def store_body (helper : String) (index : String) : Term :=
    let load : Term := app2 (ref "buf_get_f32_raw") (app (ref "Shared.get") (ref "dst")) (ref index) in
    let store : Term := app3 (ref "buf_set_f32_raw") (app (ref "Shared.get") (ref "dst")) (ref index) load in
    let self : Term := app3 (ref helper) (ref "dst") (app2 (ref "I64.add") (ref index) (int_lit 1)) (ref "n") in
    let pure : Term := app (ref "IO.mk") (app (ref "RawIO.pure") (ref "Unit.unit")) in
    Term.lit (Literal.if_ (app2 (ref "I64.lt") (ref index) (ref "n"))
        (app2 (ref "RawIO.bind") store (lam "x" self)) pure)

def loop_walk : CountedWalk :=
    match counted_walk_of_body "go" loop_params (store_body "go" "i") {
        Result.ok w => w,
        Result.err _ => CountedWalk.mk "go" loop_params 1 "i" (ref "n") 1 (store_body "go" "i"),
    }

/// `(dst : Buf F32) (n : I64) : IO Unit`, with `n` folded to 4.
def loop_shape : KernelShape :=
    KernelShape.mk "k"
        [ParamShape.buffer_ "dst" MlirType.f32 [4] false, ParamShape.dim_ "n"]
        List.empty List.empty false [Pair.pair "n" 4] Option.none

def loop_extract : KernelExtract :=
    KernelExtract.mk "k" List.empty
        (app3 (ref "go") (app (ref "Shared.of") (ref "dst")) (int_lit 0) (ref "n"))
        [loop_walk] List.empty

/// A shape/extract whose dim table is EMPTY, so the bound `n` has no literal.
def unbound_shape : KernelShape :=
    KernelShape.mk "k"
        [ParamShape.buffer_ "dst" MlirType.f32 [4] false, ParamShape.dim_ "n"]
        List.empty List.empty false List.empty Option.none

def report_rule (ds : List KernelDiagnostic) : Bool :=
    List.any (fn (d : KernelDiagnostic) => String.beq d.rule "gpu") ds

// ─── the mapping ─────────────────────────────────────────────────────

/// The outermost walk becomes the grid id and a guard; the loop is gone.
#[test]
def test_gpu_maps_the_outermost_walk_to_the_grid : Bool :=
    let b : KernelBody := emit_kernel_body_in (LoopMapping.gpu 4) loop_shape loop_extract in
    let text : String := body_text b in
    KernelBody.ready b
        && String.contains text "gpu.block_id x"
        && String.contains text "gpu.thread_id x"
        && String.contains text "arith.muli"
        && String.contains text "arith.cmpi slt"
        && String.contains text "scf.if"
        && String.contains text "gpu.return"
        && Bool.not (String.contains text "scf.for")

/// The grid is `ceil(bound / block_size)`: 4 iterations at 2 threads -> 2
/// blocks.
#[test]
def test_gpu_grid_is_ceil_of_the_literal_bound : Bool :=
    let b : KernelBody := emit_kernel_body_in (LoopMapping.gpu 2) loop_shape loop_extract in
    match b.launch {
        Option.none => false,
        Option.some l => I64.beq l.block_size 2 && I64.beq l.blocks 2,
    }

/// The serial path is untouched: no `gpu.` op and no launch.
#[test]
def test_the_serial_body_has_no_grid : Bool :=
    let b : KernelBody := emit_kernel_body loop_shape loop_extract in
    let text : String := body_text b in
    match b.launch {
        Option.some _ => false,
        Option.none =>
            KernelBody.ready b && String.contains text "scf.for"
                && Bool.not (String.contains text "gpu."),
    }

/// A bound that is not a literal-or-dim is a `gpu` diagnostic, not a guessed
/// grid.
#[test]
def test_gpu_refuses_a_non_literal_bound : Bool :=
    let b : KernelBody := emit_kernel_body_in (LoopMapping.gpu 4) unbound_shape loop_extract in
    let ds : List KernelDiagnostic := b.diagnostics in
    Bool.not (List.is_empty ds) && report_rule ds

/// The mapping requires a zero start: the walk called at 1 is refused rather
/// than launched one element off.
#[test]
def test_gpu_refuses_a_nonzero_start : Bool :=
    let extract : KernelExtract :=
        KernelExtract.mk "k" List.empty
            (app3 (ref "go") (app (ref "Shared.of") (ref "dst")) (int_lit 1) (ref "n"))
            [loop_walk] List.empty
    in
    let b : KernelBody := emit_kernel_body_in (LoopMapping.gpu 4) loop_shape extract in
    let ds : List KernelDiagnostic := b.diagnostics in
    Bool.not (List.is_empty ds) && report_rule ds

/// The mapping requires a unit step.
#[test]
def test_gpu_refuses_a_non_unit_step : Bool :=
    let walk : CountedWalk :=
        CountedWalk.mk "go" loop_params 1 "i" (ref "n") 2 (store_body "go" "i")
    in
    let extract : KernelExtract :=
        KernelExtract.mk "k" List.empty
            (app3 (ref "go") (app (ref "Shared.of") (ref "dst")) (int_lit 0) (ref "n"))
            [walk] List.empty
    in
    let b : KernelBody := emit_kernel_body_in (LoopMapping.gpu 4) loop_shape extract in
    let ds : List KernelDiagnostic := b.diagnostics in
    Bool.not (List.is_empty ds) && report_rule ds

// ─── the inner walk stays a loop ─────────────────────────────────────

def inner_walk : CountedWalk :=
    CountedWalk.mk "go2" ["dst", "j", "n"] 1 "j" (ref "n") 1 (store_body "go2" "j")

/// The outer walk's then-branch SEQUENCES the inner walk and then recurses.
def outer_nested_body : Term :=
    let inner_call : Term := app3 (ref "go2") (ref "dst") (int_lit 0) (ref "n") in
    let self : Term := app3 (ref "go") (ref "dst") (app2 (ref "I64.add") (ref "i") (int_lit 1)) (ref "n") in
    let pure : Term := app (ref "IO.mk") (app (ref "RawIO.pure") (ref "Unit.unit")) in
    Term.lit (Literal.if_ (app2 (ref "I64.lt") (ref "i") (ref "n"))
        (app2 (ref "RawIO.bind") inner_call (lam "x" self)) pure)

def outer_nested_walk : CountedWalk :=
    CountedWalk.mk "go" loop_params 1 "i" (ref "n") 1 outer_nested_body

def count_occurrences (haystack : String) (needle : String) : I64 :=
    I64.sub (List.length (String.split haystack needle)) 1

/// One grid (one `block_id`) and one `scf.for`: the outer walk is the grid,
/// the inner walk keeps its loop.
#[test]
def test_gpu_leaves_inner_walks_as_loops : Bool :=
    let extract : KernelExtract :=
        KernelExtract.mk "k" List.empty
            (app3 (ref "go") (app (ref "Shared.of") (ref "dst")) (int_lit 0) (ref "n"))
            [outer_nested_walk, inner_walk] List.empty
    in
    let b : KernelBody := emit_kernel_body_in (LoopMapping.gpu 4) loop_shape extract in
    let text : String := body_text b in
    KernelBody.ready b
        && I64.beq (count_occurrences text "gpu.block_id") 1
        && I64.beq (count_occurrences text "scf.for") 1

/// GPU emission refuses a kernel with MLIR results itself, not only in the
/// module renderer: a `gpu.func` must be void, and a direct caller of
/// `emit_kernel_body_in` gets the diagnostic rather than a `return`.
#[test]
def test_gpu_emission_refuses_a_scalar_result : Bool :=
    let shape : KernelShape :=
        KernelShape.mk "k" [ParamShape.dim_ "n"] (List.cons MlirType.i64 List.empty)
            List.empty false [Pair.pair "n" 4] Option.none
    in
    let b : KernelBody := emit_kernel_body_in (LoopMapping.gpu 4) shape loop_extract in
    let ds : List KernelDiagnostic := b.diagnostics in
    Bool.not (List.is_empty ds) && report_rule ds
