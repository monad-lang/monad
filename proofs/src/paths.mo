// Path combinators (univalence.md, Part D step 3).
//
// Each def is checked against its DECLARED type -- by the
// path-abstraction rule, which checks the body against the path's LINE and
// its two boundaries against the type's endpoints. Reaching that rule at
// all is what this branch had to buy: a path type SPELLED as a def
// (`Path A a b`) delta-unfolds to an application SPINE of the `pathp`
// primitive's name, not a `Term.cubical`, and `path_parts_of` only
// recognizes the latter. `whnf` now canonicalizes a saturated primitive
// spine (`as_cubical_type`, `lang/typecheck/whnf.mo`), so the
// abstraction dispatch, the boundary rewrite and `unify` all see one shape.
//
// The def-boundary comparison PR #133 added is still SKIPPED for these
// defs: `mentions_uninstantiated_typevar` treats a SKOLEMIZED local (a
// def's own type variable) as uninstantiated. Fixing that was built and
// corpus-run, and it turns `motes/shuttle/src/agent.mo` red on a
// pre-existing `solve_typevars` imprecision, so it is deferred and
// recorded in univalence.md rather than forced through here.
//
// The binders are written `(i : Cubical.I)` deliberately: `body_type_error`
// skips a body containing a `Term.hole` anywhere, and an UNANNOTATED
// `fn i => ...` carries one in its binder-type position. Measured, not
// assumed: with `fn i => ...` a deliberately wrong `refl` body
// (`fn i => Cubical.i0`) is still accepted. Recorded as an open hole in
// univalence.md rather than fixed here.
//
// The `funext` family (`funext`, `funext_dep`, `funext_inv`), `ap_refl` and
// `sym_sym` land on top of lambda conversion AND eta in `unify` (K2/K4),
// plus the applied-path boundary rewrite (`h x i0`, K5), all recorded in
// univalence.md. `funext`/`funext_dep` need all three; `ap_refl` and
// `sym_sym` compare a boundary against the unfold of a def (`ap`, `sym`),
// and `funext_inv` applies a path under an argument. The inner binder of
// `sym_sym` is named `i` to match `sym`'s own binder: `Similar` compares a
// bound variable's debug name, not only its index.
//
// `ap2` and `path_pair` apply TWO paths at the same dimension
// (`g (p i) (q i)`). `proofs/` has no `[affine] mode` table, so the affine
// rule is enforced as an ERROR there and that second use is rejected --
// unless `Cubical.I` is `Copy`. It now is: `init/src/copy.mo` carries
// `instance Copy Cubical.I`, which is admissible only because a QUALIFIED
// name is no longer recovered as an unquantified instance type variable
// (`filter_unknown_types`, `lang/src/scope.mo`). A dimension is a
// compile-time index, so duplicating one costs a register move; that is the
// whole reason the interval gets an instance and, say, `Nat`'s neighbours do
// not get a blanket one.

use init::equiv {Path}

/// The reflexivity path: the constant path at `a`.
pub def refl {A : Type} (a : A) : Path A a a :=
    fn (i : Cubical.I) => a

/// Path inversion: `sym p` walks `p` backwards by negating the dimension.
pub def sym {A : Type} {a : A} {b : A} (p : Path A a b) : Path A b a :=
    fn (i : Cubical.I) => p (Cubical.ineg i)

/// Path COMPOSITION (`trans`, or HoTT's `••`): `p` then `q`.
///
/// This is the combinator `proofs/src/lawful.mo` names as the one missing piece
/// blocking `LawfulMonad List` -- associativity of `bind` needs two append
/// lemmas CHAINED in one step, and `proofs/` had no way to say "chain".
///
/// The construction is a `hcomp` of the constant tube `q` over the base `p i`:
/// at a dimension `i` the tube ignores `i` and traces all of `q`, and the base
/// is `p`'s point at that same `i`. On face `i0` the base is `a` (so the result
/// is `a -> c`'s left endpoint), and at `i1` the base is `p`'s own `i1`, which
/// is `b` -- where the tube already sits. Both boundaries therefore land on
/// `c`, which is the composite.
///
/// The tube's second parameter is the FACE proof `is_one i`; it is ignored
/// because the tube is constant, and `hcomp`'s own face law is what lets a
/// caller drop it (`Cubical.hcomp`'s generated form, `prelude.mo`).
///
/// MEASURED 2026-12-16: this def type-checks on the tree after `Nat`'s Peano
/// bodies were restored (ISSUE-19; the delegating body `e9824fea` installed had
/// taken `monad check proofs` red, and this file was one of the things that
/// could not be measured while it was).
/// It is checked, not exercised at run time -- applying a `Path` at a dimension
/// needs `refl`'s body at codegen, which is ISSUE-18 -- so no `#[test]` applies
/// it.
pub def trans {A : Type} {a : A} {b : A} {c : A} (p : Path A a b) (q : Path A b c) : Path A a c :=
    fn (i : Cubical.I) =>
        Cubical.hcomp A i (fn (j : Cubical.I) => fn (_h : Cubical.is_one i) => q j) (p i)

/// Application of a function to a path (`cong`).
///
/// The implicit clauses come FIRST: the self-hosted parser restarts a def's
/// param list at every `{...}` clause, so an explicit param written before one
/// is dropped (and then auto-wrapped as an implicit forall by elaboration,
/// which silently changes the def's arity). `ap`/`apd` were the two defs that
/// had it the other way round.
pub def ap {A : Type} {B : Type} {a : A} {b : A}
    (f : A -> B) (p : Path A a b) : Path B (f a) (f b) :=
    fn (i : Cubical.I) => f (p i)

/// Dependent application: the result path lies over the line `B (p i)`.
pub def apd {A : Type} {B : A -> Type} {a : A} {b : A}
    (f : (x : A) -> B x) (p : Path A a b) :
    Cubical.PathP (fn x => B (p x)) (f a) (f b) :=
    fn (i : Cubical.I) => f (p i)

/// Two-place application (`cong₂`): both paths are applied at the SAME
/// dimension, which is why the interval must be `Copy` (see the header).
pub def ap2 {A : Type} {B : Type} {C : Type} {a0 : A} {a1 : A} {b0 : B} {b1 : B}
    (f : A -> B -> C) (p : Path A a0 a1) (q : Path B b0 b1) :
    Path C (f a0 b0) (f a1 b1) :=
    fn (i : Cubical.I) => f (p i) (q i)

/// A path between dependent pairs, built pointwise: the second component is a
/// path OVER the line the first one traces, so it is a `PathP`, not a `Path`.
/// Also two uses of the dimension (see the header).
pub def path_pair {A : Type} {B : A -> Type} {a0 : A} {a1 : A}
    {b0 : B a0} {b1 : B a1}
    (p : Path A a0 a1)
    (q : Cubical.PathP (fn i => B (p i)) b0 b1) :
    Path (Sigma A B) (Sigma.dpair a0 b0) (Sigma.dpair a1 b1) :=
    fn (i : Cubical.I) => Sigma.dpair (p i) (q i)

/// Function extensionality: pointwise paths give a path between functions.
pub def funext {A : Type} {B : Type} {f : A -> B} {g : A -> B}
    (h : (x : A) -> Path B (f x) (g x)) : Path (A -> B) f g :=
    fn (i : Cubical.I) => fn (x : A) => h x i

/// Dependent function extensionality: the codomain varies with the argument.
pub def funext_dep {A : Type} {B : A -> Type}
    {f : (x : A) -> B x} {g : (x : A) -> B x}
    (h : (x : A) -> Path (B x) (f x) (g x)) :
    Path ((x : A) -> B x) f g :=
    fn (i : Cubical.I) => fn (x : A) => h x i

/// The inverse direction: applying a path of functions pointwise.
pub def funext_inv {A : Type} {B : Type} {f : A -> B} {g : A -> B}
    (p : Path (A -> B) f g) : (x : A) -> Path B (f x) (g x) :=
    fn (x : A) => fn (i : Cubical.I) => p i x

/// `ap f` sends `refl a` to `refl (f a)`.
pub def ap_refl {A : Type} {B : Type} (f : A -> B) (a : A) :
    Path (Path B (f a) (f a)) (ap f (refl a)) (refl (f a)) :=
    fn (i : Cubical.I) => fn (j : Cubical.I) => f a

/// Double inversion is the identity. The INNER binder is deliberately named
/// `i`: the boundary comparison reaches `sym`'s own binder, also named `i`,
/// and `Similar` compares bound-variable names.
pub def sym_sym {A : Type} {a : A} {b : A} (p : Path A a b) :
    Path (Path A a b) (sym (sym p)) p :=
    fn (k : Cubical.I) => fn (i : Cubical.I) =>
        p (Cubical.ineg (Cubical.ineg i))

// ── Transport (univalence.md Stage 3's deferred half) ────────────────
//
// `transp` itself landed in Stage 3 with only its CONSTANT-family reduction
// rule, and the library-level `transport`/`subst` pair was deferred with
// this file. What unblocked them is the def-body signature checking that
// `paths.mo` landed against: these are ordinary parameterised defs, and the
// checker now compares a body against its declared type, so the pins below
// assert something.
//
// The reduction is still the constant-family rule ONLY, and that is what
// `transport_const` pins: for a genuinely varying family `transp` stays
// STUCK (deliberate -- see `whnf_transp`), which makes conversion less
// defined, never wrong. `transport`/`subst` therefore state the
// TRANSPORTATION LAW rather than computing it, which is the honest form
// available today.

/// `transport`: a path between types moves a value across it.
///
/// `l` is the line, written out rather than built from `p` because
/// `transp` takes an `I -> Type` family and `p` is a `Path Type A B`. The
/// two agree by construction at the endpoints (`l i0` is `A`, `l i1` is
/// `B`), which is what the declaration states.
pub def transport {A : Type} {B : Type} (l : (i : Cubical.I) -> Type)
    (p : Path Type A B) (a : l Cubical.i0) : l Cubical.i1 :=
    Cubical.transp l a

/// `transport` over a CONSTANT family is the identity -- the one case the
/// reducer decides. This is the computation rule, not an axiom: `whnf`
/// substitutes both endpoints and compares them, so it holds by reduction.
pub def transport_const {A : Type} {B : Type} (b : B) (a : A) : Path B b b :=
    fn (i : Cubical.I) => Cubical.transp (fn (_j : Cubical.I) => B) b

/// `subst`: transport along a path IN an index, not in the universe.
///
/// The dependent-elimination workhorse -- `P x` to `P y` given `Path A x y`.
/// `P` applied to the path is the line `transp` needs, and it is genuinely
/// varying, so this is the shape that stays stuck when applied.
pub def subst {A : Type} {x : A} {y : A} (P : A -> Type) (p : Path A x y)
    (px : P x) : P y :=
    Cubical.transp (fn (i : Cubical.I) => P (p i)) px

/// `subst` along `refl` is the identity: the line is constant, so the
/// constant-family rule fires.
pub def subst_refl {A : Type} {x : A} (P : A -> Type) (px : P x) : P x :=
    Cubical.transp (fn (i : Cubical.I) => P x) px
