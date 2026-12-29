// Monoids, as LAW RECORDS over explicit operations.
//
// A monoid is a semigroup with a two-sided identity, so `MonoidLaw` carries a
// `SemigroupLaw` FIELD rather than repeating `assoc`. That is what lets
// `mono_semi` hand a semigroup theorem a monoid's associativity in one step,
// and it is why `assoc4` (written once, in `semigroup.mo`) is immediately
// available at every monoid.
//
// `proofs/src/nat.mo` carries the `Nat` arithmetic these instances need:
// `add_assoc`, `add_zero`, `zero_add`, and (for `*`) `add_succ`/`mul_zero`.
// Whatever this file records as a VALUE of a law record is proved there or
// here, never assumed.
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap, ap2}
use lib::algebra::semigroup {SemigroupLaw, CommSemigroupLaw, semi_assoc, cs_semi, cs_assoc, cs_comm}

// ─── The law record ────────────────────────────────────────────────────

/// A monoid: an associative operation with a two-sided identity.
///
/// Both identity laws are fields, not one plus a symmetry argument: `op` is not
/// assumed commutative, so neither law follows from the other.
pub type MonoidLaw (A : Type) (op : A -> A -> A) (e : A) : Prop {
    mk_monoid (semi : SemigroupLaw A op)
        (id_l : (x : A) -> Path A (op e x) x)
        (id_r : (x : A) -> Path A (op x e) x)
}

/// Erased, therefore shareable -- see `semigroup.mo`'s header. MEASURED: without
/// it, `cancel_l` is rejected with "`l` is used 4 times but is affine".
pub instance Copy (MonoidLaw A op e) {
    def copy (l : MonoidLaw A op e) : Pair (MonoidLaw A op e) (MonoidLaw A op e) :=
        Pair.pair l l
}

/// A commutative monoid. The commutativity field is the only thing added: it
/// does not imply associativity, so the `CommSemigroupLaw` field carries both.
pub type CommMonoidLaw (A : Type) (op : A -> A -> A) (e : A) : Prop {
    mk_comm_monoid (csemi : CommSemigroupLaw A op)
        (id_l : (x : A) -> Path A (op e x) x)
        (id_r : (x : A) -> Path A (op x e) x)
}

pub instance Copy (CommMonoidLaw A op e) {
    def copy (l : CommMonoidLaw A op e) : Pair (CommMonoidLaw A op e) (CommMonoidLaw A op e) :=
        Pair.pair l l
}

// ─── Projections ───────────────────────────────────────────────────────

/// The semigroup half.
pub def mono_semi {A : Type} {op : A -> A -> A} {e : A} (m : MonoidLaw A op e) :
    SemigroupLaw A op :=
    match m { mk_monoid s il ir => s }

/// Associativity, in monoid terms.
pub def mono_assoc {A : Type} {op : A -> A -> A} {e : A} (m : MonoidLaw A op e) :
    (x : A) -> (y : A) -> (z : A) -> Path A (op (op x y) z) (op x (op y z)) :=
    semi_assoc (mono_semi m)

/// Left identity.
pub def mono_id_l {A : Type} {op : A -> A -> A} {e : A} (m : MonoidLaw A op e) :
    (x : A) -> Path A (op e x) x :=
    match m { mk_monoid s h ir => h }

/// Right identity.
pub def mono_id_r {A : Type} {op : A -> A -> A} {e : A} (m : MonoidLaw A op e) :
    (x : A) -> Path A (op x e) x :=
    match m { mk_monoid s il h => h }

/// The `CommSemigroupLaw` half of a commutative monoid.
pub def cm_csemi {A : Type} {op : A -> A -> A} {e : A} (m : CommMonoidLaw A op e) :
    CommSemigroupLaw A op :=
    match m { mk_comm_monoid s il ir => s }

/// Commutativity.
pub def cm_comm {A : Type} {op : A -> A -> A} {e : A} (m : CommMonoidLaw A op e) :
    (x : A) -> (y : A) -> Path A (op x y) (op y x) :=
    cs_comm (cm_csemi m)

/// The `MonoidLaw` half of a commutative monoid -- the forgetful direction a
/// theorem that does not need commutativity takes.
///
/// The `cs_semi` coercion is not optional: `mk_comm_monoid` holds a
/// `CommSemigroupLaw`, while `mk_monoid` wants a `SemigroupLaw`. Passing the
/// field straight through is the mistake the Rust host caught
/// (`CommSemigroupLaw` vs. `SemigroupLaw`); the self-hosted checker accepts it,
/// because a constructor application of a parameterized family does not compare
/// its arguments (the same hole as `plans/implementations/
/// eq-refl-inhabits-anything.md`).
pub def cm_mono {A : Type} {op : A -> A -> A} {e : A} (m : CommMonoidLaw A op e) :
    MonoidLaw A op e :=
    match m { mk_comm_monoid s il ir => mk_monoid (cs_semi s) il ir }

// ─── Theorems ──────────────────────────────────────────────────────────

/// The identity is unique: any `f` that is a right identity is `e`.
///
/// `trans (sym (id_r f)) (h e)` -- `op f e = e` by `h` at `e`, and `op f e = f`
/// by the monoid's own right-identity law.
pub def id_unique {A : Type} {op : A -> A -> A} {e : A} (m : MonoidLaw A op e)
    (f : A) (h : (x : A) -> Path A (op f x) x) : Path A f e :=
    trans (sym (mono_id_r m f)) (h e)

/// The same, for a LEFT identity.
pub def id_unique_l {A : Type} {op : A -> A -> A} {e : A} (m : MonoidLaw A op e)
    (f : A) (h : (x : A) -> Path A (op x f) x) : Path A f e :=
    trans (sym (mono_id_l m f)) (h e)

/// Congruence in BOTH arguments at once: one path in each factor gives a path
/// between the products.
///
/// This is `ap2` (`proofs/src/paths.mo`) with the operation named, and it is
/// the shape a `trans` chain needs when two rewrites happen at the same
/// `trans` step. `ap2` applies both paths at the SAME dimension, which is why
/// `Cubical.I` is `Copy` in `init/src/copy.mo`.
pub def op_congr {A : Type} (op : A -> A -> A)
    (a0 : A) (a1 : A) (b0 : A) (b1 : A)
    (p : Path A a0 a1) (q : Path A b0 b1) : Path A (op a0 b0) (op a1 b1) :=
    ap2 op p q

/// Left multiplication is injective when the monoid is a group; in a bare monoid
/// what holds is the CONVERSE direction, so it is stated as the implication it
/// is: a proof of equal products gives nothing, but the congruence does. Kept
/// named so callers do not mistake `congr_l` for `cancel_l` (`group.mo` has the
/// real cancellation, and it needs an inverse).
pub def op_left_congr {A : Type} (op : A -> A -> A) (s : A)
    (u : A) (v : A) (p : Path A u v) : Path A (op s u) (op s v) :=
    ap (fn (w : A) => op s w) p

/// Right multiplication is a congruence.
pub def op_right_congr {A : Type} (op : A -> A -> A) (s : A)
    (u : A) (v : A) (p : Path A u v) : Path A (op u s) (op v s) :=
    ap (fn (w : A) => op w s) p

/// An identity element absorbs: `op e e = e` -- the smallest instance of the
/// laws, kept because it is the sanity check a new instance is written against.
pub def id_absorb {A : Type} {op : A -> A -> A} {e : A} (m : MonoidLaw A op e) :
    Path A (op e e) e :=
    mono_id_l m e

// ─── Presence pin ──────────────────────────────────────────────────────
//
// The concrete carriers and their law VALUES live in `instances.mo`: a record
// here is a hypothesis, and discharging it is that file's job.

#[test]
def test_algebra_monoid_elaborate : Bool := true
