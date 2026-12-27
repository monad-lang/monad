// Semigroups, as LAW RECORDS.
//
// ─── WHY RECORDS AND NOT CLASSES ──────────────────────────────────────────
//
// `plans/library-ideas/momath.md`'s Phase 2 specifies a type-class hierarchy
// (`class [Semigroup A] Monoid A`, …). It is not writable on this tree, and the
// measurement is in `plans/library-ideas/momath-review.md` §2.3: a class method
// may not return a `Prop`-valued record (`def laws : GroupLaw A op e inv` is
// rejected with `expected (A -> A -> A), found Prop`), and a method whose type
// nests two function-typed class parameters (`Path A (op (inv a) a) e`) is
// rejected with `expected A, found Prop`. Every shape a hierarchy needs is one
// of those two.
//
// So each structure is a `Prop`-sorted INDUCTIVE over its EXPLICIT operations,
// and a theorem takes the record as a hypothesis:
//
//     public def cancel_l (l : GroupLaw A op e inv) (g p q : A) … : Path A p q
//
// The operations are explicit parameters rather than a class method, which is
// exactly `proofs/src/lawful.mo`'s shape for `LawfulMonad`: it is the one
// algebraic form the checker accepts.
//
// ─── WHY AN INDUCTIVE AND NOT A `struct` ──────────────────────────────────
//
// `struct` takes NO parameter list (`struct_parser` in `lang/src/parser.mo`
// parses `struct Name { fields }` only), so `struct SemigroupLaw (A : Type)
// (op : …)` is a parse error. An inductive takes parameters and a result sort,
// which is what a law record needs.
//
// ─── WHY `Copy` ON EVERY LAW RECORD ───────────────────────────────────────
//
// This mote carries no `[affine]` table, so the usage rule is an ERROR. A
// theorem like `cancel_l` reads its law record four times (once per
// projection), and the affine rule counts the BINDER, not the projection. The
// instance is honest for the same reason `Copy (And A B)` is: a `Prop`-sorted
// value is erased at run time, so sharing one costs nothing.

use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap}
use lib::logic::equality {congr_l, congr_r}

// ─── The laws ───────────────────────────────────────────────────────────

/// Associativity of a binary operation. The whole structure is this one law:
/// there is nothing else a semigroup says.
pub type SemigroupLaw (A : Type) (op : A -> A -> A) : Prop {
    mk_semigroup (assoc : (x : A) -> (y : A) -> (z : A)
        -> Path A (op (op x y) z) (op x (op y z)))
}

/// A semigroup is a `Prop` value, so it is erased and shareable.
pub instance Copy (SemigroupLaw A op) {
    def copy (l : SemigroupLaw A op) : Pair (SemigroupLaw A op) (SemigroupLaw A op) :=
        Pair.pair l l
}

/// A commutative semigroup: associativity plus commutativity.
///
/// The `semi` field is the ASSOCIATIVITY record rather than a repeated
/// `assoc` field, so a theorem about commutative semigroups is also a theorem
/// about semigroups and the projection `cs_semi` says so in one step.
pub type CommSemigroupLaw (A : Type) (op : A -> A -> A) : Prop {
    mk_comm_semigroup (semi : SemigroupLaw A op)
        (comm : (x : A) -> (y : A) -> Path A (op x y) (op y x))
}

pub instance Copy (CommSemigroupLaw A op) {
    def copy (l : CommSemigroupLaw A op)
        : Pair (CommSemigroupLaw A op) (CommSemigroupLaw A op) :=
        Pair.pair l l
}

// ─── The projections ─────────────────────────────────────────────────────
//
// A law field is reached by matching the record. These named projections exist
// so a proof reads as `semi_assoc l a b c` rather than as a `match` in the
// middle of a `trans` chain -- and because a `match` in a chain is what the
// positional-arm hazard makes fragile.

/// Associativity, as a function.
pub def semi_assoc {A : Type} {op : A -> A -> A} (l : SemigroupLaw A op) :
    (x : A) -> (y : A) -> (z : A) -> Path A (op (op x y) z) (op x (op y z)) :=
    match l { mk_semigroup h => h }

/// The associativity half of a commutative semigroup.
pub def cs_semi {A : Type} {op : A -> A -> A} (l : CommSemigroupLaw A op) :
    SemigroupLaw A op :=
    match l { mk_comm_semigroup s c => s }

/// Associativity, for a commutative semigroup.
pub def cs_assoc {A : Type} {op : A -> A -> A} (l : CommSemigroupLaw A op) :
    (x : A) -> (y : A) -> (z : A) -> Path A (op (op x y) z) (op x (op y z)) :=
    semi_assoc (cs_semi l)

/// Commutativity.
pub def cs_comm {A : Type} {op : A -> A -> A} (l : CommSemigroupLaw A op) :
    (x : A) -> (y : A) -> Path A (op x y) (op y x) :=
    match l { mk_comm_semigroup s c => c }

// ─── The theorems ───────────────────────────────────────────────────────

/// Four-fold bracketing: `((a b) c) d = a (b (c d))`.
///
/// Three `trans` steps: one associativity under a right capture, one at the
/// top, then one associativity under a LEFT capture. The right-hand side of the
/// last step is `op a (op b (op c d))` only after the middle step has produced
/// `op a (op (op b c) d)` -- which is why the bracketing has to be threaded
/// through rather than collapsed into two steps. Pointwise, like everything
/// else here (see `momath-review.md` §6.1).
pub def assoc4 [Copy A] {A : Type} {op : A -> A -> A} (l : SemigroupLaw A op)
    (a : A) (b : A) (c : A) (d : A) :
    Path A (op (op (op a b) c) d) (op a (op b (op c d))) :=
    trans (congr_r (op (op a b) c) (op a (op b c)) op d (semi_assoc l a b c))
        (trans (semi_assoc l a (op b c) d)
            (congr_l (op (op b c) d) (op b (op c d)) op a (semi_assoc l b c d)))

/// The middle swap: `(a b) c = (a c) b`. Commutativity alone does not give
/// this -- it needs associativity on BOTH sides to move `b` past `c` in the
/// middle of a product.
pub def cs_swap_mid [Copy A] {A : Type} {op : A -> A -> A} (l : CommSemigroupLaw A op)
    (a : A) (b : A) (c : A) :
    Path A (op (op a b) c) (op (op a c) b) :=
    trans (cs_assoc l a b c)
        (trans (congr_l (op b c) (op c b) op a (cs_comm l b c))
            (sym (cs_assoc l a c b)))

/// `(a b)(c d) = (a c)(b d)`: the four-element regrouping a distributivity
/// proof needs.
///
/// Carries `[Copy A]`: the chain mentions `a`, `b`, `c` and `d` twice each
/// (once as the capture, once inside the argument being rewritten). That is a
/// genuine requirement, in the sense `sets.mo`'s header gives for `union`: the
/// same element has to be handed to two positions.
pub def cs_op4_swap_mid [Copy A] {A : Type} {op : A -> A -> A}
    (l : CommSemigroupLaw A op) (a : A) (b : A) (c : A) (d : A) :
    Path A (op (op a b) (op c d)) (op (op a c) (op b d)) :=
    trans (cs_assoc l a b (op c d))
        (trans (congr_l (op b (op c d)) (op (op b c) d) op a (sym (cs_assoc l b c d)))
            (trans (congr_l (op (op b c) d) (op (op c b) d) op a
                (congr_r (op b c) (op c b) op d (cs_comm l b c)))
                (trans (congr_l (op (op c b) d) (op c (op b d)) op a (cs_assoc l c b d))
                    (sym (cs_assoc l a c (op b d))))))

// ─── Presence pin ──────────────────────────────────────────────────────
//
// A `Path` is erased, so there is no run-time value to assert on. The test
// exists so this module participates in `monad test` (the whole file is
// elaborated on that path too); what is verified is the TYPE CHECKING above.

#[test]
def test_algebra_semigroup_elaborate : Bool := true
