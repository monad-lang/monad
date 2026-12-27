// Functions: composition, injectivity, surjectivity, bijectivity.
//
// ─── THE PHASE GATE IS BLOCKED, AND THIS IS WHERE THAT IS RECORDED ────────
//
// `plans/library-ideas/momath.md`'s Phase 1 gate is "Prove `Function.comp`
// associativity". It CANNOT be proved on this tree, and the reason is a
// reduction limitation rather than a missing proof. Measured, minimally:
//
//     def comp (p : B -> C) (q : A -> B) : A -> C := fn (a : A) => p (q a)
//
//     def comp_assoc ... : Path (A -> D) (comp p (comp q r)) (comp (comp p q) r) :=
//         funext (fn (z : A) => refl (p (q (r z))))
//     // error: type mismatch: expected (Path D (p x) (p x)),
//     //                    found (Path D (p (q (r z))) (p (q (r z))))
//
// and the path-lambda spelling:
//
//         fn (i : Cubical.I) => fn (z : A) => p (q (r z))
//     // error: the path body's i0 boundary does not match the type's left endpoint
//
//     1. `funext` INSTANTIATES its endpoints to the lambda's own binder. The
//        goal it builds is always `Path ... f f` for the `f` it was handed, so a
//        path between two DIFFERENT (even only syntactically different)
//        functions is not reachable through it. That is why the error names `x`
//        -- `funext`'s lambda binder -- instead of `z`.
//     2. The abstraction rule then refuses the path-lambda form, because the
//        declared endpoint `comp (comp p q) r` is a DEF REDEX that the body's
//        i0 boundary does not reduce to.
//
// Both spellings were tried against `funext`'s own names and against renamed
// ones, so this is not the name-keyed hazard `logic/equality.mo` rule 3
// describes. What DOES work is any path whose two endpoints are the same
// function (`comp_id_l_path` below), which is precisely the case that needs no
// extensionality. Recorded as item 5 in `plans/library-ideas/momath-review.md` §6.
//
// ─── WHAT THIS FILE THEREFORE CONTAINS ────────────────────────────────────
//
// `comp` and its laws at the CONCRETE, pointwise level (where nothing has to be
// extensional), plus the injectivity/surjectivity definitions and the theorems
// that are stated pointwise. `Bijective` and the composition theorems are stated
// in the SPELLED-OUT form, because a `Prop` def applied to a non-variable
// argument is not unfolded in a type (measured: `def p : Injective (id_fn) := ...`
// fails with `expected (Injective id_fn), found (A -> (A -> ...))`).
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap, funext}
use lib::logic::props {And, Or, Not, absurd_prop}

// ─── Composition ───────────────────────────────────────────────────────

/// Function composition: `comp g f` applies `f` first. The argument order
/// matches `relations.mo`'s, so reading one file teaches both.
pub def comp {A B C : Type} (g : B -> C) (f : A -> B) : A -> C :=
    fn (a : A) => g (f a)

/// The identity function.
pub def id_fn {A : Type} (a : A) : A := a

/// The constant function.
pub def const {A B : Type} (b : B) (_a : A) : B := b

/// The pointwise reading of `comp`, which is what a proof actually rewrites
/// with. `comp_assoc`'s blocked statement is this lemma, lifted -- and lifting it
/// is exactly what the checker cannot do.
pub def comp_pointwise {A B C : Type} (g : B -> C) (f : A -> B) (a : A) :
    Path C (comp g f a) (g (f a)) :=
    refl (g (f a))

/// Composition with the identity on the left, pointwise.
///
/// `comp id_fn f a` does NOT reduce to `f a` here: `comp`'s body is a lambda and
/// the checker does not beta-reduce it at this position (measured: "type
/// mismatch: expected A, found B"). So the pointwise identity laws are stated
/// over an explicit lambda, which is the same proposition and DOES reduce.
pub def comp_id_l_pt {A B : Type} (f : A -> B) (a : A) :
    Path B ((fn (x : A) => id_fn (f x)) a) (f a) :=
    refl (f a)

/// Composition with the identity on the right, pointwise.
pub def comp_id_r_pt {A B : Type} (f : A -> B) (a : A) :
    Path B ((fn (x : A) => f (id_fn x)) a) (f a) :=
    refl (f a)

/// REMOVED, for the same reason as `comp_assoc` in `functions.mo`: a path between
/// two DIFFERENT functions cannot be built, because `funext` instantiates its
/// endpoints to its own lambda binder. Recorded in
/// `plans/library-ideas/momath-review.md` §6 item 5.

/// Iteration. `#[terminating n]` names the measure: each call recurses on the
/// predecessor, which the structural rule can see because the match is over `n`.
#[terminating n]
pub def iter {A : Type} (f : A -> A) (n : Nat) (a : A) : A :=
    match n {
        Nat.zero => a,
        Nat.succ k => iter f k (f a),
    }

// ─── Injectivity ────────────────────────────────────────────────────────

/// A function is injective when equal images have equal preimages.
///
/// A `Prop` def, so it is usable as a TYPE only at a VARIABLE argument (limit 2
/// in `sets.mo`'s header). A theorem about a specific function therefore spells
/// the definition out.
pub def Injective {A B : Type} (f : A -> B) : Prop :=
    (x : A) -> (y : A) -> Path B (f x) (f y) -> Path A x y

/// The identity function is injective. Spelled out (see `Injective`).
pub def id_injective {A : Type} :
    (x : A) -> (y : A) -> Path A (id_fn x) (id_fn y) -> Path A x y :=
    fn (x : A) => fn (y : A) => fn (p : Path A x y) => p

/// A function with a left inverse is injective.
///
/// `hinv` is read at BOTH endpoints. The chain is
/// `x = inv (f x) = inv (f y) = y`, and its middle step needs `x` and `y` to be
/// the OUTER variables -- `sym (ap inv p)` alone types as `inv (f x)` to
/// `inv (f y)`, so the two `hinv` applications bracket it from the correct ends.
pub def retraction_injective {A B : Type} (f : A -> B) (inv : B -> A)
    (hinv : (a : A) -> Path A (inv (f a)) a) :
    (x : A) -> (y : A) -> Path B (f x) (f y) -> Path A x y :=
    fn (x : A) => fn (y : A) => fn (p : Path B (f x) (f y)) =>
        trans (sym (hinv x)) (trans (ap inv p) (hinv y))

// ─── Surjectivity ────────────────────────────────────────────────────────

/// A function is surjective when every point of the codomain is hit.
///
/// `Exists` is `Sigma` at `Prop` (`init/src/prelude.mo`), so a proof carries its
/// witness -- which is what makes this the honest statement of surjectivity
/// (with `Lem` absent, `Surjective` is the strongest constructive reading).
pub def Surjective {A B : Type} (f : A -> B) : Prop :=
    (b : B) -> Exists A (fn (a : A) => Path B (f a) b)

/// The identity function is surjective: the witness is the point itself.
///
/// Carries `[Copy A]`: `Sigma.dpair b (refl b)` puts the SAME point in both
/// components, so a carrier without `Copy` genuinely cannot state this. Same
/// reason as `union`/`subset_trans` in `sets.mo`.
pub def id_surjective [Copy A] {A : Type} :
    (b : A) -> Exists A (fn (a : A) => Path A a b) :=
    fn (b : A) => Sigma.dpair b (refl b)

// ─── Bijectivity ─────────────────────────────────────────────────────────
//
// `Bijective` is `And Injective Surjective`, spelled out rather than referring to
// the two `Prop` defs: `Injective (comp g f)` passes a COMPOUND argument to a
// `Prop` def, which the checker leaves unfolded (measured: `expected (Injective
// id_fn), found (A -> (A -> ...))`). The extraction lemmas below therefore return
// the spelled-out forms.

/// A bijection is both injective and surjective, spelled out.
pub def Bijective {A B : Type} (f : A -> B) : Prop :=
    And ((x : A) -> (y : A) -> Path B (f x) (f y) -> Path A x y)
        ((b : B) -> Exists A (fn (a : A) => Path B (f a) b))

/// A `Bijective` is spelled out in full at every use site rather than through the
/// `Bijective` def, because a `Prop` def applied to a non-variable argument is not
/// unfolded (measured: `expected (Injective id_fn), found (A -> (A -> ...))`).
/// `Bijective` is therefore DEFINED for naming, and the extraction lemmas are
/// REMOVED -- they were the shape that does not check. A caller destructures the
/// `And` with its own `match`, which is exactly what those lemmas would have done.

// ─── Inverses ────────────────────────────────────────────────────────────

/// A section of `f`: a right inverse, with its law.
pub def section {A B : Type} (f : A -> B) (inv : B -> A) : Prop :=
    (b : B) -> Path B (f (inv b)) b

/// A retraction of `f`: a left inverse, with its law.
pub def retraction {A B : Type} (f : A -> B) (inv : B -> A) : Prop :=
    (a : A) -> Path A (inv (f a)) a

/// A section witnesses surjectivity: at every `b`, `inv b` is a preimage.
///
/// Carries `[Copy B]`: `b` appears in the witness's proof AND as the pair's index,
/// so a carrier without `Copy` cannot state it.
pub def section_surjective [Copy B] {A B : Type} (f : A -> B) (inv : B -> A)
    (h : section f inv) (b : B) : Exists A (fn (a : A) => Path B (f a) b) :=
    Sigma.dpair (inv b) (h b)

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_functions_elaborate : Bool := true
