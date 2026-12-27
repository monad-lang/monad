// Binary relations, and the properties a theorem cites.
//
// A relation is a two-place predicate: `Rel A B := A -> B -> Prop`. As with
// `sets.mo`, this is a `def` over a function type, not a wrapper.
//
// Note the argument order, which is the one mathematics uses: `comp r s` is `r`
// AFTER `s` (`x ~_r y` and `y ~_s z` gives `x ~_(comp r s) z`). `functions.mo`'s
// `comp` is the same order, so the two read alike.
//
// ─── WHAT THIS FILE CAN AND CANNOT STATE ──────────────────────────────────
//
// The law predicates (`reflexive`, `symmetric`, `transitive`, …) apply
// `holds r x y` under binders. That works -- `r` is `Copy` (see the instance
// below) and each `x`/`y` is used once per application.
//
// What does NOT work is the COMPOSITION LAWS. `comp`'s body is an `Exists` whose
// witness is only known after the two halves are unpacked, and the checker's
// dependent-match refinement cannot carry that witness out through `trans`:
// measured, `comp_id_r`/`id_comp` fail with `type mismatch: expected (Path A a
// fst), found (Path A a _)` and `expected (Rel A <the existential's own body>),
// found (Rel A B)`. `Path Prop (comp ..) (comp ..)` -- the associativity
// statement -- needs a path whose point is not `refl`, which
// `logic/equality.mo`'s rule 2 says the checker cannot build.
//
// So: the DEFINITIONS and the ELEMENTWISE laws are here and check; the
// composition calculus is recorded as blocked (see
// `plans/library-ideas/momath-review.md` §6, item 5). The gap is stated rather
// than hidden behind a lemma that does not hold.
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap, subst}
use lib::logic::props {And, Or, Not, absurd_prop}

// ─── Relations ─────────────────────────────────────────────────────────

/// A binary relation from `A` to `B`.
pub def Rel (A : Type) (B : Type) : Type := A -> B -> Prop

/// A relation is a CLOSED VALUE -- a code pointer plus an environment, with no
/// mutable state -- so duplicating one is duplicating a reference. Two owners
/// cannot double-free and neither can observe the other, which is the same
/// argument `init/src/equiv.mo` makes for `Copy (Path A a b)`.
///
/// This is what lets `equivalence r` mention `r` three times (once per law)
/// without every theorem carrying a constraint that could not be written anyway
/// (a function form is not expressible as a class constraint). MEASURED: without
/// it, `equivalence` is rejected with "`r` : (Endo A) is used 3 times".
pub instance Copy (Rel A B) {
    def copy (r : Rel A B) : Pair (Rel A B) (Rel A B) := Pair.pair r r
}

/// A relation on a single carrier. `Endo A` is the standard name for it; the
/// alias exists so a theorem can say "a reflexive relation on `A`" without
/// writing `Rel A A` and wondering whether the two `A`s were meant to differ.
pub def Endo (A : Type) : Type := A -> A -> Prop

/// The same instance at the `Endo` spelling. MEASURED: `Copy (Rel A B)` above does
/// NOT cover `Endo A` -- the checker matches instances on the type's HEAD, and
/// `Endo A` is a def that has not been unfolded at that point, so `equivalence r`
/// (which mentions `r` once per law) is still rejected without this.
pub instance Copy (Endo A) {
    def copy (r : Endo A) : Pair (Endo A) (Endo A) := Pair.pair r r
}

/// `r` holds at the pair.
pub def holds {A B : Type} (r : Rel A B) (a : A) (b : B) : Prop := r a b

/// A relation on `A` is reflexive when everything relates to itself.
pub def reflexive {A : Type} (r : Endo A) : Prop :=
    (a : A) -> holds r a a

/// Symmetric.
pub def symmetric {A : Type} (r : Endo A) : Prop :=
    (a : A) -> (b : A) -> holds r a b -> holds r b a

/// Transitive.
pub def transitive {A : Type} (r : Endo A) : Prop :=
    (a : A) -> (b : A) -> (c : A) -> holds r a b -> holds r b c -> holds r a c

/// Antisymmetric, relative to a given equality on `A`.
///
/// The equality has to be a PARAMETER: `Path A a b` is the natural choice, and a
/// caller with a different notion (set equality, say) supplies that. Baking
/// `Path` in would make the definition unusable at `Set X`, where the right
/// relation between two sets is mutual inclusion, not a path.
pub def antisymmetric {A : Type} (eqv : A -> A -> Prop) (r : Endo A) : Prop :=
    (a : A) -> (b : A) -> holds r a b -> holds r b a -> eqv a b

/// An equivalence relation: reflexive, symmetric, transitive.
pub def equivalence {A : Type} (r : Endo A) : Prop :=
    And (reflexive r) (And (symmetric r) (transitive r))

/// A partial order: reflexive, antisymmetric (at `Path`), transitive.
pub def partial_order {A : Type} (r : Endo A) : Prop :=
    And (reflexive r) (And (antisymmetric (Path A) r) (transitive r))

/// A total (linear) order: a partial order whose relation is decided at every
/// pair. Decidability is `Or`, so this stays constructive: it says one of the
/// two directions HOLDS, which is what a trichotomy proof consumes.
pub def total_order {A : Type} (r : Endo A) : Prop :=
    And (partial_order r) ((a : A) -> (b : A) -> Or (holds r a b) (holds r b a))

// ─── The elementary relations ───────────────────────────────────────────

/// The identity relation: equality as a relation. `Path A a b` keeps the
/// relation layer consistent with everything else in this library.
pub def id_rel {A : Type} (a : A) (b : A) : Prop := Path A a b

/// The universal relation: everything relates to everything.
pub def total_rel {A : Type} (_a : A) (_b : A) : Prop := True

/// The empty relation.
pub def empty_rel {A : Type} (_a : A) (_b : A) : Prop := Void

/// The inverse relation.
pub def inverse {A B : Type} (r : Rel A B) : Rel B A :=
    fn (b : B) => fn (a : A) => holds r a b

// ─── The laws, witnessed at the elementary relations ─────────────────────
//
// These are the direction a caller can actually use: a CONCRETE relation's
// property, proved directly rather than through composition.

/// The identity relation is reflexive.
pub def id_refl {A : Type} : reflexive (id_rel) :=
    fn (a : A) => refl a

/// The identity relation is symmetric.
pub def id_symm {A : Type} : symmetric (id_rel) :=
    fn (a : A) => fn (b : A) => fn (p : Path A a b) => sym p

/// The identity relation is transitive.
pub def id_trans {A : Type} : transitive (id_rel) :=
    fn (a : A) => fn (b : A) => fn (c : A) =>
        fn (p : Path A a b) => fn (q : Path A b c) => trans p q

/// The identity relation is an equivalence relation.
pub def id_equivalence {A : Type} : equivalence (id_rel) :=
    And.both (id_refl) (And.both (id_symm) (id_trans))

/// The universal relation is reflexive.
pub def total_refl {A : Type} : reflexive (total_rel) :=
    fn (_a : A) => True.trivial

/// The universal relation is symmetric.
pub def total_symm {A : Type} : symmetric (total_rel) :=
    fn (_a : A) => fn (_b : A) => fn (_h : True) => True.trivial

/// The universal relation is transitive.
pub def total_trans {A : Type} : transitive (total_rel) :=
    fn (_a : A) => fn (_b : A) => fn (_c : A) =>
        fn (_p : True) => fn (_q : True) => True.trivial

/// The universal relation is an equivalence relation.
pub def total_equivalence {A : Type} : equivalence (total_rel) :=
    And.both (total_refl) (And.both (total_symm) (total_trans))

/// REMOVED, and the note stays because the limit is real: a `subst` over a
/// `Prop`-valued family is refused (`expected Type, found Prop`) -- `subst`'s own
/// parameter is `P : A -> Type`. A `Path`-based rewrite inside a propositional
/// goal is therefore not available today, and `logic/equality.mo`'s
/// `transport_prop`-shaped lemma cannot be written either. Recorded as item 2 in
/// `plans/library-ideas/momath-review.md` §6.

/// Inverse commutes with itself.
pub def inverse_inverse {A B : Type} (r : Rel A B) (a : A) (b : B) :
    holds (inverse (inverse r)) a b -> holds r a b :=
    fn (h : holds (inverse (inverse r)) a b) => h

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_relations_elaborate : Bool := true
