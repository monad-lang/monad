/// `codegen::kernel::structured` -- the `linalg` front door's recogniser.
///
/// The recognised body is exact, so the tests are mostly NEGATIVE: every
/// shape that is *almost* right must be a `None`, because the scalar
/// fallback is correct and a too-loose match would silently drop an effect
/// or return the wrong buffer. The positive test pins the emitted module's
/// rank-2 memrefs and the tile schedule.
///
/// The fixtures are hand-built `Term`s in the shape `shape.mo`'s suite
/// uses (`kernel_shape_tests.mo`): a free reference, a constructor
/// application, nested `Term.app` spines. `def_param_chain_body` peels
/// zero lambdas for a fixture whose `params` list is empty, so the body is
/// the term below.
///
/// Two parser facts this file obeys (recorded by `kernel_shape_tests.mo`):
/// a numeric-literal pattern does not parse, and a constructor pattern
/// nested inside another does not either -- spines are matched with nested
/// `match`es on variables.
use lang::checked {Checked.Def, Checked.def_of_def}
use lang::types {
    Attribute, Con, DebugName, Def, Identifier, NamePath, Term,
    TypeConstraint, Visibility, binder_named, sentinel,
}
use lib::kernel::shape {KernelShape, ParamShape}
use lib::kernel::structured {structured_text}
use mlir::ir {MlirType}

def kernel_attr : List Attribute :=
    List.cons (Attribute.mk (Identifier.id "kernel") List.empty) List.empty

def bare_npath (s : String) : NamePath :=
    NamePath.mk (List.cons (Identifier.id s) List.empty)

/// A free global reference -- the shape the elaborator gives a def name.
def ref (name : String) : Term := Term.var sentinel (DebugName.named (Identifier.id name))

/// `f a1 a2 ...`.
#[terminating]
def apps (f : Term) (args : List Term) : Term := match args {
    List.empty => f,
    List.cons a rest => apps (Term.app f a) rest,
}

/// `t` as the constructor application the elaborator builds.
def shared_of (t : Term) : Term :=
    Term.con (Con.mk (Identifier.id "of") (bare_npath "Shared") 0 [Option.some t])

def pure_of (t : Term) : Term := apps (ref "IO.pure") [t]

/// `fn _u => IO.pure <target>`.
def continuation (target : Term) : Term :=
    Term.lam (binder_named (Identifier.id "_u")) Term.hole (pure_of target)

/// `Monad_IO_bind (Tensor.matmul_kernel a b (c) m k n) (fn _u =>
/// IO.pure <returned>)`.
def kernel_body (args : List Term) (returned : Term) : Term :=
    apps (ref "Monad_IO_bind") [
        apps (ref "Tensor.matmul_kernel") args,
        continuation returned,
    ]

/// `(la, lb, lc, m, k, n)` for a 2x2 matmul: all fours.
def two_by_two_dims : List (Pair String I64) := [
    Pair.pair "la" 4, Pair.pair "lb" 4, Pair.pair "lc" 4,
    Pair.pair "m" 2, Pair.pair "k" 2, Pair.pair "n" 2,
]

def buffer_param (name : String) (flat : I64) : ParamShape :=
    ParamShape.buffer_ name MlirType.f32 [flat] false

/// `(a b c : Buf F32) (la lb lc m k n : I64)` with `a` flat `la`, etc.
def params_of (a_flat : I64) (b_flat : I64) (c_flat : I64) : List ParamShape := [
    buffer_param "a" a_flat,
    buffer_param "b" b_flat,
    buffer_param "c" c_flat,
    ParamShape.dim_ "la",
    ParamShape.dim_ "lb",
    ParamShape.dim_ "lc",
    ParamShape.dim_ "m",
    ParamShape.dim_ "k",
    ParamShape.dim_ "n",
]

def shape_of (params : List ParamShape) (dims : List (Pair String I64))
    (returned : Option I64) : KernelShape :=
    { name := "main::matmul_structured",
        params := params,
        results := List.empty,
        diagnostics := List.empty,
        io_result := true,
        dim_values := dims,
        returned_buffer := returned }

def def_of (body : Term) : Checked.Def :=
    Checked.def_of_def (Def.mk (bare_npath "matmul_structured") Term.hole body
        ([] : List TypeConstraint) kernel_attr Visibility.package_private List.empty)

/// The recognised six arguments, in order.
def good_args : List Term := [
    ref "a", ref "b", shared_of (ref "c"), ref "m", ref "k", ref "n",
]

def good_shape : KernelShape :=
    shape_of (params_of 4 4 4) two_by_two_dims (Option.some 2)

def recognized (body : Term) (shape : KernelShape) : Bool :=
    match structured_text (def_of body) shape {
        Option.some text =>
            String.contains text "linalg.matmul ins(%a, %b : memref<2x2xf32>, memref<2x2xf32>) outs(%c : memref<2x2xf32>)"
                && String.contains text "tile_sizes [16, 16, 16]"
                && String.contains text "transform.named_sequence private @__transform_main",
        Option.none => false,
    }

#[test]
def test_recognizes_the_matmul_body_and_emits_rank_two_memrefs : Bool :=
    recognized (kernel_body good_args (ref "c")) good_shape

/// The owned-destination ABI: the destination argument is the parameter
/// itself, with no `Shared.of` wrapper, and the continuation returns it under
/// the parameter's own name. This is the shape `motes/tensor/src/main.mo`'s
/// `matmul_structured` writes.
#[test]
def test_recognizes_the_owned_destination_call : Bool :=
    let args : List Term := [ref "a", ref "b", ref "c", ref "m", ref "k", ref "n"]
    in
    recognized (kernel_body args (ref "c")) good_shape

/// The bare-destination acceptance is still gated on the name: a destination
/// argument naming a different buffer is refused.
#[test]
def test_rejects_a_bare_destination_naming_another_buffer : Bool :=
    let args : List Term := [ref "a", ref "b", ref "a", ref "m", ref "k", ref "n"]
    in
    Bool.not (recognized (kernel_body args (ref "c")) good_shape)

/// An extra effect before the `IO.pure` would be dropped by the structured
/// function, so it must not match.
#[test]
def test_rejects_an_extra_effect : Bool :=
    let inner : Term := kernel_body good_args (ref "c") in
    let body : Term := apps (ref "Monad_IO_bind") [inner, continuation (ref "c")] in
    Bool.not (recognized body good_shape)

/// Returning a different buffer would hand the caller a pointer the kernel
/// never wrote.
#[test]
def test_rejects_returning_a_different_buffer : Bool :=
    Bool.not (recognized (kernel_body good_args (ref "b")) good_shape)

/// The flat lengths must be the row-major products of `m`, `k`, `n`.
#[test]
def test_rejects_inconsistent_flat_lengths : Bool :=
    Bool.not (recognized (kernel_body good_args (ref "c"))
        (shape_of (params_of 5 4 4) two_by_two_dims (Option.some 2)))

/// Three buffers, not one.
#[test]
def test_rejects_a_one_buffer_signature : Bool :=
    let params : List ParamShape := [
        buffer_param "a" 4,
        ParamShape.dim_ "la",
    ] in
    Bool.not (recognized (kernel_body good_args (ref "c"))
        (shape_of params two_by_two_dims (Option.some 0)))

/// `c` must name the third buffer.
#[test]
def test_rejects_a_shared_view_of_another_buffer : Bool :=
    let args : List Term := [
        ref "a", ref "b", shared_of (ref "a"), ref "m", ref "k", ref "n",
    ] in
    Bool.not (recognized (kernel_body args (ref "c")) good_shape)

/// A body that is not a bind at all.
#[test]
def test_rejects_a_non_bind_body : Bool :=
    Bool.not (recognized (pure_of (ref "c")) good_shape)

/// The result list must be empty: an `IO (Buf E)` kernel has no MLIR result.
#[test]
def test_rejects_a_value_returning_shape : Bool :=
    match good_shape {
        { name, params, diagnostics, io_result, dim_values, returned_buffer, .. } =>
            let dirty : KernelShape := {
                name := name,
                params := params,
                results := [MlirType.f32],
                diagnostics := diagnostics,
                io_result := io_result,
                dim_values := dim_values,
                returned_buffer := returned_buffer,
            } in
            Bool.not (recognized (kernel_body good_args (ref "c")) dirty),
    }
