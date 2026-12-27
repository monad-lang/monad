// Set theory, over `Prop`.
//
// A set is a predicate: `Set A := A -> Prop`. Membership is application. This is
// the formulation that makes the rest of the library work; a `struct` wrapper
// would put every membership test behind a projection and buy nothing.
//
// ─── TWO LIMITS THAT SHAPE EVERY SIGNATURE IN THIS FILE ──────────────────
//
// (1) THE AFFINE RULE COUNTS A SET'S ELEMENT BINDER TWICE. `union` has to apply
//     BOTH `s` and `t` to the same `a`:
//
//         def union (s t : Set A) : Set A := fn (a : A) => Or (s a) (t a)
//         // error: `a` : A is used 2 times but is affine
//
//     So `union`/`inter` carry `[Copy A]`. That is not a workaround: passing the
//     SAME element to two predicates really does require the element twice, and a
//     carrier without `Copy` genuinely cannot support a pointwise union. (A
//     `Copy` instance on the function type does not help here -- it covers the
//     PREDICATE binding, not the element.)
//
// (2) A `Prop`-VALUED DEF APPLIED TO A NON-VARIABLE IS NOT UNFOLDED IN A TYPE.
//     Measured minimally:
//
//         def P1 (s : Set A) : Prop := (a : A) -> s a
//         def Q (s : Set A) : Set A := fn (a : A) => s a
//         def t (s : Set A) : P1 (Q s) := fn (a : A) => fn (h : s a) => h
//         // error: expected (P1 (Q s)), found (A -> ((s a) -> (s a)))
//
//     The body checks against the UNFOLDED form but the declared `P1 (Q s)` stays
//     opaque, so the two do not meet. `P1 s` at a bare VARIABLE is fine. Every
//     lemma below that would naturally be stated as `subset (inter s t) s`
//     therefore SPELLS THE BODY TYPE OUT instead:
//
//         (a : A) -> inter s t a -> s a
//
//     The `subset` spelling is kept for the lemmas where its argument is a
//     variable, which is most of them.
//
// ─── RULE 0 ───────────────────────────────────────────────────────────────
//
// Every `{...}` clause precedes every `()` param, and a class CONSTRAINT
// precedes both. The self-hosted parser restarts a def's param list at each
// `{...}`, so `{A : Type} [Copy A]` and `(x : A) {B : Type}` are parse errors or
// silently-lost binders. `logic/equality.mo` states the rule and its siblings.
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap}
use lib::logic::props {And, Or, Not, absurd_prop}

// ─── Sets ───────────────────────────────────────────────────────────────

/// A set over `A` is a predicate on `A`.
///
/// `A -> Prop` lands in `Sort 1`, so `Type` is the honest kind: writing `Prop`
/// would claim the SET is a proposition, which it is not.
pub def Set (A : Type) : Type := A -> Prop

/// A set is a CLOSED VALUE -- a code pointer plus an environment, with no
/// mutable state -- so duplicating one is duplicating a reference. Two owners
/// cannot double-free and neither can observe the other, which is the same
/// argument `init/src/equiv.mo` makes for `Copy (Path A a b)`.
///
/// This is what lets `set_eq s t` mention `s` and `t` twice each (once per
/// inclusion) without every such theorem carrying `[Copy (Set A)]`. MEASURED:
/// without it, `set_eq` is rejected with "`s` : (Set A) is used 2 times".
pub instance Copy (Set A) {
    def copy (s : Set A) : Pair (Set A) (Set A) := Pair.pair s s
}

/// Membership: `a ∈ s` is `s a`.
pub def mem {A : Type} (s : Set A) (a : A) : Prop := s a

/// The empty set: the constantly-`Void` predicate. `Void` is the prelude's empty
/// type, and it is what `False` is in this library -- there is no separate
/// `False` proposition, and writing one would be a second name for `Void`.
pub def empty_set {A : Type} : Set A := fn (_ : A) => Void

/// The full set: the constantly-true predicate.
pub def full_set {A : Type} : Set A := fn (_ : A) => True

/// Subset. A `Prop`, because it quantifies into `Prop`.
pub def subset {A : Type} (s : Set A) (t : Set A) : Prop :=
    (a : A) -> mem s a -> mem t a

/// Set equality as mutual inclusion.
///
/// Deliberately NOT `Path (Set A) s t`: that is function extensionality, which
/// is a strictly stronger statement and not available without a pointwise path
/// between predicates. Mutual inclusion is what a theorem can be built from.
pub def set_eq {A : Type} (s : Set A) (t : Set A) : Prop :=
    And (subset s t) (subset t s)

/// Union. Carries `[Copy A]` for the reason this file's header gives: the
/// element is handed to two predicates.
pub def union [Copy A] {A : Type} (s : Set A) (t : Set A) : Set A :=
    fn (a : A) => Or (s a) (t a)

/// Intersection, same constraint and same reason.
pub def inter [Copy A] {A : Type} (s : Set A) (t : Set A) : Set A :=
    fn (a : A) => And (s a) (t a)

/// Complement, relative to the full set. No `[Copy A]`: `s` is applied once.
pub def compl {A : Type} (s : Set A) : Set A :=
    fn (a : A) => Not (s a)

// ─── The basic laws ─────────────────────────────────────────────────────
//
// Statements whose argument is a VARIABLE use `subset`/`set_eq`; statements that
// would pass a COMPOUND set to `subset` spell the body out (limit 2 above).

/// Every set is a subset of itself.
pub def subset_refl {A : Type} (s : Set A) : subset s s :=
    fn (a : A) => fn (h : mem s a) => h

/// Subset is transitive.
///
/// Carries `[Copy A]`, and the reason is not stylistic: the point `a` appears in
/// BOTH `hst a h` and `htu a (...)`, i.e. the same element is handed to two
/// hypotheses. A carrier without `Copy` genuinely cannot express transitivity of
/// a pointwise relation. This is the same constraint `union`/`inter` carry.
pub def subset_trans [Copy A] {A : Type} (s : Set A) (t : Set A) (u : Set A)
    (hst : subset s t) (htu : subset t u) : subset s u :=
    fn (a : A) => fn (h : mem s a) => htu a (hst a h)

/// Every set contains the empty set. Spelled out rather than as
/// `subset empty_set s`: `empty_subset`'s argument is the DEFINED name
/// `empty_set`, i.e. a non-variable, which limit 2 in this file's header says is
/// not unfolded in a type.
pub def empty_subset {A : Type} (s : Set A) : (a : A) -> mem empty_set a -> s a :=
    fn (a : A) => fn (h : mem empty_set a) => absurd_prop h

/// Mutual inclusion packaged as `set_eq`.
pub def subset_antisym {A : Type} (s : Set A) (t : Set A)
    (hst : subset s t) (hts : subset t s) : set_eq s t :=
    And.both hst hts

/// Union is commutative.
///
/// `s` and `t` are each read twice (once per direction of the inclusion), which
/// is what `Copy (Set A)` above licenses; `a` is read once per point.
pub def union_comm [Copy A] {A : Type} (s : Set A) (t : Set A) :
    set_eq (union s t) (union t s) :=
    And.both
        (fn (a : A) => fn (h : Or (s a) (t a)) =>
            match h { Or.inl l => Or.inr l, Or.inr r => Or.inl r })
        (fn (a : A) => fn (h : Or (t a) (s a)) =>
            match h { Or.inl l => Or.inr l, Or.inr r => Or.inl r })

/// Union is idempotent.
pub def union_self [Copy A] {A : Type} (s : Set A) : set_eq (union s s) s :=
    And.both
        (fn (a : A) => fn (h : Or (s a) (s a)) =>
            match h { Or.inl l => l, Or.inr r => r })
        (fn (a : A) => fn (h : s a) => Or.inl h)

/// Intersection is commutative.
pub def inter_comm [Copy A] {A : Type} (s : Set A) (t : Set A) :
    set_eq (inter s t) (inter t s) :=
    And.both
        (fn (a : A) => fn (h : And (s a) (t a)) =>
            match h { And.both l r => And.both r l })
        (fn (a : A) => fn (h : And (t a) (s a)) =>
            match h { And.both l r => And.both r l })

/// Intersection is below its left component. Spelled out (limit 2).
pub def inter_subset_l [Copy A] {A : Type} (s : Set A) (t : Set A) :
    (a : A) -> inter s t a -> s a :=
    fn (a : A) => fn (h : And (s a) (t a)) => match h { And.both l _ => l }

/// Intersection is below its right component. Spelled out (limit 2).
pub def inter_subset_r [Copy A] {A : Type} (s : Set A) (t : Set A) :
    (a : A) -> inter s t a -> t a :=
    fn (a : A) => fn (h : And (s a) (t a)) => match h { And.both _ r => r }

/// A set is below its union, left. Spelled out (limit 2).
pub def subset_union_l [Copy A] {A : Type} (s : Set A) (t : Set A) :
    (a : A) -> s a -> union s t a :=
    fn (a : A) => fn (h : s a) => Or.inl h

/// A set is below its union, right. Spelled out (limit 2).
pub def subset_union_r [Copy A] {A : Type} (s : Set A) (t : Set A) :
    (a : A) -> t a -> union s t a :=
    fn (a : A) => fn (h : t a) => Or.inr h

/// `s ⊆ t` gives `s ∪ u ⊆ t ∪ u`.
pub def union_subset_congr [Copy A] {A : Type} (s : Set A) (t : Set A) (u : Set A)
    (h : subset s t) : (a : A) -> union s u a -> union t u a :=
    fn (a : A) => fn (ho : Or (s a) (u a)) =>
        match ho {
            Or.inl l => Or.inl (h a l),
            Or.inr r => Or.inr r,
        }

/// A set is equal to itself, so `set_eq` is reflexive.
pub def set_eq_refl {A : Type} (s : Set A) : set_eq s s :=
    And.both (subset_refl s) (subset_refl s)

/// `set_eq` is symmetric.
pub def set_eq_sym {A : Type} (s : Set A) (t : Set A) (h : set_eq s t) : set_eq t s :=
    match h { And.both hst hts => And.both hts hst }

/// `set_eq` is transitive.
pub def set_eq_trans [Copy A] {A : Type} (s : Set A) (t : Set A) (u : Set A)
    (hst : set_eq s t) (htu : set_eq t u) : set_eq s u :=
    match hst { And.both hst_l hst_r =>
        match htu { And.both htu_l htu_r =>
            And.both (subset_trans s t u hst_l htu_l) (subset_trans u t s htu_r hst_r)
        }
    }

// ─── A set equality as a `Path`, where it IS available ───────────────────

/// A `Path` between two sets exists when they are the SAME function, which is
/// the only shape a proof can build without extensionality. Everything else goes
/// through `set_eq` above. Kept named so a caller sees the boundary.
pub def set_path_refl {A : Type} (s : Set A) : Path (Set A) s s :=
    refl s

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_sets_elaborate : Bool := true
