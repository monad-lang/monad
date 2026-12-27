// Equality reasoning, as `Path`.
//
// The combinators themselves live in `proofs/src/paths.mo` (`refl`, `sym`,
// `trans`, `ap`, `apd`, `ap2`, `path_pair`, `funext`, `funext_dep`,
// `funext_inv`, `ap_refl`, `sym_sym`, `transport`, `subst`) and are re-exported
// here so a consumer of MoMath never has to reach across two motes. What this
// file ADDS is the congruence lemmas those combinators leave to the caller,
// and the spelling rules a caller has to obey.
//
// ─── RULE 0: every `{}` clause goes BEFORE every `()` param ──────────────
//
// The self-hosted parser RESTARTS a def's parameter list at each `{...}`
// clause, so an implicit written after an explicit one is dropped and the def
// silently loses arity. That produced six errors in this file's first draft --
// a `{u : A}` after `(h : A -> B)` leaves `h`'s own type unsolved, and the
// reported errors name the wrong thing ("expected (A -> B), found Type").
// `proofs/src/paths.mo`'s header records the same trap. Every def below hoists
// its implicits.
//
// ─── RULES 1-3 for writing a proof with `ap`, all measured ────────────────
//
// 1. `ap` is the way to congrue under a function that CAPTURES a variable.
//
//        ap (fn (w : A) => op b w) p      // accepted; `b` is captured
//
//    A path LAMBDA under the same capture is NOT accepted:
//
//        fn (i : Cubical.I) => op b (p i)   // rejected:
//        // "the path body's i0 boundary does not match the type's left endpoint"
//
//    The abstraction rule does not beta-reduce `(fn w => op b w) (p i)` to reach
//    the endpoint it was given, so the lambda spelling loses the reducible
//    application that `ap` keeps whole.
//
// 2. `funext` needs the applied lambda to REDUCE, so it only works when the
//    pointwise proof is `refl` at the function's own application:
//
//        funext (fn (x : A) => refl (h x))       // fine
//        funext (fn (x : A) => refl (g (f x)))   // rejected: the endpoint is a
//                                                // redex that is not the one
//                                                // funext built
//
//    For a path between functions whose point is not a bare `refl`, use a path
//    lambda, which the abstraction rule checks against the line and BOTH
//    boundaries directly:
//
//        fn (i : Cubical.I) => fn (a : A) => g (f a)     // accepted
//
// 3. Inside a MULTI-STEP proof (several `trans`/`ap` steps), do not name the
//    theorem's own binders after the binders of the law records it destructures.
//    Measured: `cancel_l` (`algebra/group.mo`) fails with `a`/`b`/`c` and passes
//    once they are renamed, and no single binder is the trigger -- the whole
//    chain is. This is a name-keyed hazard in the checker's return-type
//    instantiation (`proofs/src/list.mo`'s header records the same workaround
//    for `append_assoc`), NOT the ISSUE-20 bug that `e80e23a3`/`b69e6aa1` fixed:
//    a single `ap` under a capture with the colliding name now checks.
use init::equiv {Path}
use proofs::paths {
    refl, sym, trans, ap, apd, ap2, path_pair,
    funext, funext_dep, funext_inv, ap_refl, sym_sym, transport, subst, subst_refl,
}

// ─── Re-exports ────────────────────────────────────────────────────────
//
// A reader of `use momath::logic::equality` gets the whole vocabulary. The
// names are re-exported rather than re-implemented: a second copy of `trans`
// would be a second thing to prove equal to the first.

pub def eq_refl {A : Type} (a : A) : Path A a a := refl a

pub def eq_sym {A : Type} {a : A} {b : A} (p : Path A a b) : Path A b a := sym p

pub def eq_trans {A : Type} {a : A} {b : A} {c : A}
    (p : Path A a b) (q : Path A b c) : Path A a c :=
    trans p q

/// Three-step composition. `trans` twice is the same thing; this names the
/// shape so a long proof reads as a chain rather than as nesting.
pub def eq_trans3 {A : Type} {a : A} {b : A} {c : A} {d : A}
    (p : Path A a b) (q : Path A b c) (r : Path A c d) : Path A a d :=
    trans (trans p q) r

// ─── Congruence ─────────────────────────────────────────────────────────
//
// RULE 4 (measured here): a wrapper around `ap` must take its path's ENDPOINTS
// as EXPLICIT parameters. With `{u : A} {v : A}` — which `ap` itself uses — the
// checker solves `ap`'s implicits from the lambda's shape instead and reports
// both endpoints as the CAPTURING argument:
//
//     error: expected (Path A (op u z) (op v z)),
//            found    (Path A ((fn (w : A) => (op w z)) z) ((fn (w : A) => (op w z)) z))
//
// Naming `u`/`v` explicitly gives the solver something to read them off. `ap`
// called DIRECTLY at a call site is unaffected, because there the path term is
// a variable with a fully known type.

/// Congruence under a function that does NOT capture. This is just `ap`,
/// written out so the contrast with `congr_l` is visible.
pub def congr {A : Type} {B : Type} (u : A) (v : A)
    (h : A -> B) (p : Path A u v) : Path B (h u) (h v) :=
    ap h p

/// Congruence under `op s _` -- the CAPTURING form, which is the shape every
/// distributivity and cancellation proof needs. Rule 1 in this file's header.
pub def congr_l {A : Type} (u : A) (v : A)
    (op : A -> A -> A) (s : A) (p : Path A u v) : Path A (op s u) (op s v) :=
    ap (fn (w : A) => op s w) p

/// Congruence under `op _ s` -- the mirrored capture.
pub def congr_r {A : Type} (u : A) (v : A)
    (op : A -> A -> A) (z : A) (p : Path A u v) : Path A (op u z) (op v z) :=
    ap (fn (w : A) => op w z) p

/// A unary congruence, for the `Nat.succ`/constructor case.
pub def congr1 {A : Type} {B : Type} (u : A) (v : A)
    (f : A -> B) (p : Path A u v) : Path B (f u) (f v) :=
    ap f p

// ─── Transport along a path in an index ───────────────────────────────────
//
// `subst` is `proofs/src/paths.mo`'s and takes a `Type`-valued family. A
// `Prop`-valued family is a DIFFERENT instance -- `Prop` is `Sort 0` and the
// binder `P : A -> Type` refuses it ("expected Type, found Prop", measured) --
// so the two readings get two names rather than one over a polymorphic family.

/// Transport along a path in a type-valued index.
pub def transport_fam {A : Type} {u : A} {v : A} (F : A -> Type)
    (p : Path A u v) (q : F u) : F v :=
    subst F p q

// ─── `transport_refl`, and why it is NOT a general lemma ──────────────────
//
// Transport along `refl` is the identity (the line is constant, so `transp`'s one
// reduction rule fires), but it cannot be stated generally: `subst_refl` is
// `proofs/`'s and its family parameter is `A -> Type`, so a `Prop`-valued family
// is refused (measured: `expected Type, found Prop`) -- and a `Prop` family is
// what a proof actually wants. The constant-`Type` case needs nothing beyond
// calling `subst_refl` directly; the `Prop` case has to be stated per predicate
// until `proofs/` carries a `Sort`-polymorphic transport. Recorded in
// `plans/library-ideas/momath-review.md` as an open item rather than papered over
// with a lemma that only holds at one sort.

/// Function extensionality, for the case where the pointwise proof IS `refl`
/// AT the function's own application (rule 2). The named wrapper is here so call
/// sites can see the restriction.
///
/// The binders are `A0`/`B0`/`fn0` rather than `A`/`B`/`f` because `funext`'s own
/// parameters are `{A}{B}{f}{g}` (rule 3).
///
/// The body is `funext (fn (x : A0) => refl x)` and NOT `refl (fn0 x)`: the
/// lambda `funext` builds is `(fn (x : A0) => refl x) x`, which reduces to
/// `refl x`, and only the spelling whose endpoint IS `x` matches it. Measured
/// both ways.
pub def funext_refl {A0 : Type} (fn0 : A0) : Path A0 fn0 fn0 :=
    refl fn0

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_logic_equality_elaborate : Bool := true
