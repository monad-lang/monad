// Propositional logic: the connectives, their introduction/elimination
// lemmas, and the `Copy` instances that make a proof value shareable.
//
// ─── Why these are INDUCTIVES and not `Prop`-valued defs ─────────────────
//
// A `Prop`-valued `def` whose body is a `match` cannot be used as a TYPE. It
// reduces at a canonical scrutinee and stays opaque AND unusable at a
// variable:
//
//     def IsZero (n : Nat) : Prop :=
//         match n { Nat.zero => True, Nat.succ _ => True }
//
//     def p (n : Nat) : And (IsZero n) True := ...   // error
//     // type mismatch: expected True, found (IsZero n)
//
// Every connective here is therefore an ordinary inductive, which IS a type.
// MEASURED on the tree at 222dda12.
//
// ─── Why `Not` is the one def and not an inductive ──────────────────────
//
// `Not A := A -> Void` mentions nothing that has to reduce, so the def form is
// fine and it is what makes `absurd` and `contradiction` type-check.
//
// ─── Ex falso, and the ONE spelling that parses ──────────────────────────
//
// There is no empty-arm match: `match v { }` is a parse error (`expected
// '('`). `Void` has no constructor to name, so the eliminator is a wildcard
// arm, which the checker accepts only when the scrutinee type has no
// constructors at all -- a non-vacuous control (`match b { _ => trivial }` at
// return type `A` for a `Bool` scrutinee) is correctly REJECTED, so this is
// principle elimination and not a hole.
use init::equiv {Path}

/// Conjunction. Both components are `Prop`, so the type is a `Prop`: a proof of
/// `And A B` is erased and cannot leak into a computation.
pub type And (A : Prop) (B : Prop) : Prop {
    both (left : A) (right : B)
}

/// Disjunction.
pub type Or (A : Prop) (B : Prop) : Prop {
    inl (left : A),
    inr (right : B)
}

/// Negation, as the implication into the empty type.
pub def Not (A : Prop) : Prop := A -> Void

// ─── `Copy` instances: a proof value is shareable ────────────────────────
//
// A proof is ERASED at run time -- `Prop` has no representation -- so two
// owners cannot double-free and sharing costs nothing. This is the identical
// argument `init/src/equiv.mo` makes for `Copy (Path A a b)`, applied to the
// connectives.
//
// It is not optional polish. This mote carries no `[affine]` table, so the
// usage rule is an ERROR: without these, `And.both p q` with `p` named twice
// -- which is most interesting theorems -- is rejected with
// "`p` : (And A B) is moved 2 times". MEASURED both ways.
pub instance Copy (And A B) {
    def copy (p : And A B) : Pair (And A B) (And A B) := Pair.pair p p
}

pub instance Copy (Or A B) {
    def copy (p : Or A B) : Pair (Or A B) (Or A B) := Pair.pair p p
}

/// A NEGATION is a function into the empty type -- proof-erased like any other
/// `Prop` value -- so it is shareable too. This is the instance that makes
/// `Not (Or A B)` usable from both branches of a De Morgan proof. MEASURED:
/// without it, `not_or` below is rejected (``v` : (Not (Or A B)) is used 2
/// times but is affine`).
pub instance Copy (Not A) {
    def copy (n : Not A) : Pair (Not A) (Not A) := Pair.pair n n
}

// ─── Introduction ──────────────────────────────────────────────────────

/// `And` introduction, as a def rather than the constructor so a call site
/// reads as a rule. The constructor is `And.both` and is equally usable.
pub def and_intro {A B : Prop} (a : A) (b : B) : And A B := And.both a b

/// `Or` introduction, left.
pub def or_intro_l {A B : Prop} (a : A) : Or A B := Or.inl a

/// `Or` introduction, right.
pub def or_intro_r {A B : Prop} (b : B) : Or A B := Or.inr b

// ─── Elimination ───────────────────────────────────────────────────────

/// Left projection. The wildcard on the right component is what keeps the
/// other proof from being used, so this is affine-clean without a `Copy`.
pub def and_left {A B : Prop} (p : And A B) : A :=
    match p { And.both a _ => a }

/// Right projection.
pub def and_right {A B : Prop} (p : And A B) : B :=
    match p { And.both _ b => b }

/// The uncurried eliminator: the shape a proof composing two sub-goals needs.
pub def and_elim {A B C : Prop} (p : And A B) (k : A -> B -> C) : C :=
    match p { And.both a b => k a b }

/// `Or` elimination: both branches must reach the same target type.
pub def or_elim {A B C : Prop} (p : Or A B) (l : A -> C) (r : B -> C) : C :=
    match p { Or.inl a => l a, Or.inr b => r b }

// ─── Ex falso ──────────────────────────────────────────────────────────

/// From the empty type, anything follows. See this file's header for why the
/// arm is a wildcard and why that is not a hole.
pub def absurd {A : Type} (v : Void) : A :=
    match v { _ => trivial }

/// The `Prop`-sorted form, which is the one a proof usually wants.
pub def absurd_prop {A : Prop} (v : Void) : A :=
    match v { _ => trivial }

// ─── The laws of the connectives ────────────────────────────────────────

/// Conjunction is commutative.
pub def and_comm {A B : Prop} (p : And A B) : And B A :=
    match p { And.both a b => And.both b a }

/// Conjunction is associative, left-to-right.
pub def and_assoc_l {A B C : Prop} (p : And (And A B) C) : And A (And B C) :=
    match p { And.both ab c => match ab { And.both a b => And.both a (And.both b c) } }

/// Conjunction is associative, right-to-left.
pub def and_assoc_r {A B C : Prop} (p : And A (And B C)) : And (And A B) C :=
    match p { And.both a bc => match bc { And.both b c => And.both (And.both a b) c } }

/// Disjunction is commutative.
pub def or_comm {A B : Prop} (p : Or A B) : Or B A :=
    match p { Or.inl a => Or.inr a, Or.inr b => Or.inl b }

/// Disjunction is associative, left-to-right.
pub def or_assoc_l {A B C : Prop} (p : Or (Or A B) C) : Or A (Or B C) :=
    match p {
        Or.inl ab => match ab { Or.inl a => Or.inl a, Or.inr b => Or.inr (Or.inl b) },
        Or.inr c => Or.inr (Or.inr c),
    }

/// Disjunction is associative, right-to-left.
pub def or_assoc_r {A B C : Prop} (p : Or A (Or B C)) : Or (Or A B) C :=
    match p {
        Or.inl a => Or.inl (Or.inl a),
        Or.inr bc => match bc { Or.inl b => Or.inl (Or.inr b), Or.inr c => Or.inr c },
    }

/// De Morgan, one direction: `Not (Or A B)` gives both negations.
///
/// `and_intro` would need the SAME `v` twice, so the two halves are built
/// separately -- each is a distinct function of `v`, which makes this
/// affine-clean. (With the `Copy` instances above a shared `v` would be legal
/// too; this spelling is the one that does not depend on them.)
pub def not_or {A B : Prop} (v : Not (Or A B)) : And (Not A) (Not B) :=
    And.both (fn (a : A) => v (Or.inl a)) (fn (b : B) => v (Or.inr b))

/// De Morgan, the other direction: both negations give `Not (Or A B)`.
pub def not_or_intro {A B : Prop} (p : And (Not A) (Not B)) : Not (Or A B) :=
    match p {
        And.both na nb =>
            fn (o : Or A B) => match o { Or.inl a => na a, Or.inr b => nb b },
    }

/// `Not (And A B)` does NOT give `Or (Not A) (Not B)` constructively. Recorded
/// as `classical` in `logic/quantifiers.mo` where the opt-in axiom lives.
pub def not_and_intro {A B : Prop} (p : Or (Not A) (Not B)) : Not (And A B) :=
    match p {
        Or.inl na => fn (ab : And A B) => match ab { And.both a _ => na a },
        Or.inr nb => fn (ab : And A B) => match ab { And.both _ b => nb b },
    }

// ─── Double negation (the constructive half) ─────────────────────────────

/// `A` implies `Not (Not A)`. The converse is classical; see
/// `logic/quantifiers.mo`.
pub def not_not_intro {A : Prop} (a : A) : Not (Not A) := fn (na : Not A) => na a

/// Triple negation collapses: `Not (Not (Not A))` is `Not A`, constructively.
pub def not_not_not_elim {A : Prop} (n : Not (Not (Not A))) : Not A :=
    fn (a : A) => n (not_not_intro a)

/// Contraposition, the constructive direction: `(A -> B)` gives
/// `Not B -> Not A`.
pub def contrapositive {A B : Prop} (f : A -> B) (nb : Not B) : Not A :=
    fn (a : A) => nb (f a)

/// A contradiction gives anything (`Not A` and `A` together).
pub def contradiction {A B : Prop} (na : Not A) (a : A) : B :=
    absurd_prop (na a)

// ─── Presence pin ──────────────────────────────────────────────────────

/// The connectives' lemmas are checked even though no `#[test]` can run a proof
/// (a `Path` is erased; there is nothing to observe at run time). This test
/// exists so the module participates in `monad test` and the whole file is
/// elaborated on that path too, and it is trivially `true` on purpose: what is
/// being verified is the TYPE CHECKING above, not a value.
#[test]
def test_logic_props_elaborate : Bool := true
