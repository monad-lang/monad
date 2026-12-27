// Groups, as LAW RECORDS over explicit operations.
//
// ─── WHAT A GROUP RECORD IS ───────────────────────────────────────────────
//
// `GroupLaw A op e inv` carries a `MonoidLaw` FIELD plus the two inverse laws.
// Both inverse laws are fields for the same reason both identity laws are: `op`
// is not assumed commutative, so `op (inv x) x = e` and `op x (inv x) = e` are
// independent.
//
// ─── THE THEOREM SET, AND WHY THE PROOFS LOOK THE WAY THEY DO ─────────────
//
// The group theorems (cancellation, unique identity, unique inverse, `inv_op`)
// are the first place in this library where a proof is a real `trans` CHAIN of
// six to eight steps. Two things decide their shape:
//
// 1. `congr_l`/`congr_r` (`logic/equality.mo`) rather than `ap` at the call
//    site. A bare `ap (fn (w : A) => op a w) p` DOES check here (measured on
//    `cancel_l`), so this is a readability choice, not a requirement: the named
//    wrappers take the path's two endpoints as EXPLICIT parameters, so each step
//    of a long chain states the pair of terms it moves between. With `ap` the
//    endpoints are implicit and the step's intent is only visible by reading the
//    lambda. `proofs/src/nat.mo`'s `add_left_congr` uses `ap` for the same job at
//    the leaf; both are fine, and this file uses the explicit one.
//
// 2. Each step's endpoints must line up with its neighbours LITERALLY. The
//    checker compares consecutive `trans` steps without beta-reducing a lambda
//    application at the boundary, so a step whose right side is "the same up to
//    reduction" as the next step's left side is rejected with a message naming a
//    `(fn ...)` application. Every chain below therefore threads the intermediate
//    forms through, which is why `grp_assoc` appears once per direction of
//    bracketing rather than once per proof.
//
// The associativity lemma goes LEFT-TO-RIGHT (`op (op x y) z` to `op x (op y z)`)
// and a chain that needs the other direction writes `sym (grp_assoc …)`. Both
// directions appear below; which one a given step needs is decided by where the
// bracketing has to end up, never by convenience.
//
// `[Copy A]` on most theorems is a genuine requirement: cancellation hands the
// same group element (`g`) to both `inv g` and the two products, and the affine
// rule counts the binder. See `sets/sets.mo`'s header for the same point about
// `union`.
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap}
use lib::logic::equality {congr_l, congr_r}
use lib::algebra::semigroup {semi_assoc}
use lib::algebra::monoid {MonoidLaw, mk_monoid, mono_semi, mono_assoc, mono_id_l, mono_id_r}

// ─── The law records ───────────────────────────────────────────────────

/// A group: a monoid in which every element has a two-sided inverse.
pub type GroupLaw (A : Type) (op : A -> A -> A) (e : A) (inv : A -> A) : Prop {
    mk_group (mono : MonoidLaw A op e)
        (inv_l : (x : A) -> Path A (op (inv x) x) e)
        (inv_r : (x : A) -> Path A (op x (inv x)) e)
}

/// A group is a `Prop` value, so it is erased and shareable. MEASURED: without
/// it, `cancel_l` is rejected with "`l` is used 4 times but is affine".
pub instance Copy (GroupLaw A op e inv) {
    def copy (l : GroupLaw A op e inv) : Pair (GroupLaw A op e inv) (GroupLaw A op e inv) :=
        Pair.pair l l
}

/// An abelian group: a group whose operation also commutes. The commutativity
/// field is added over `GroupLaw` rather than reusing `CommMonoidLaw`, because
/// reusing it would make the record's `mono` field a `CommMonoidLaw` and every
/// group theorem below would have to re-project through it.
pub type AbelianGroupLaw (A : Type) (op : A -> A -> A) (e : A) (inv : A -> A) : Prop {
    mk_abelian_group (grp : GroupLaw A op e inv)
        (comm : (x : A) -> (y : A) -> Path A (op x y) (op y x))
}

pub instance Copy (AbelianGroupLaw A op e inv) {
    def copy (l : AbelianGroupLaw A op e inv)
        : Pair (AbelianGroupLaw A op e inv) (AbelianGroupLaw A op e inv) :=
        Pair.pair l l
}

// ─── Projections ───────────────────────────────────────────────────────

/// The monoid half.
pub def grp_mono {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) : MonoidLaw A op e :=
    match l { mk_group m il ir => m }

/// Associativity, in group terms.
pub def grp_assoc {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) :
    (x : A) -> (y : A) -> (z : A) -> Path A (op (op x y) z) (op x (op y z)) :=
    mono_assoc (grp_mono l)

/// Left identity.
pub def grp_id_l {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) : (x : A) -> Path A (op e x) x :=
    mono_id_l (grp_mono l)

/// Right identity.
pub def grp_id_r {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) : (x : A) -> Path A (op x e) x :=
    mono_id_r (grp_mono l)

/// The left-inverse law.
pub def grp_inv_l {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) : (x : A) -> Path A (op (inv x) x) e :=
    match l { mk_group m il ir => il }

/// The right-inverse law.
pub def grp_inv_r {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) : (x : A) -> Path A (op x (inv x)) e :=
    match l { mk_group m il ir => ir }

/// The group half of an abelian group.
pub def ag_grp {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : AbelianGroupLaw A op e inv) : GroupLaw A op e inv :=
    match l { mk_abelian_group g c => g }

/// Commutativity, for an abelian group.
pub def ag_comm {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : AbelianGroupLaw A op e inv) :
    (x : A) -> (y : A) -> Path A (op x y) (op y x) :=
    match l { mk_abelian_group g c => c }

// ─── Cancellation ────────────────────────────────────────────────────────

/// Left cancellation: `op g p = op g q` gives `p = q`.
///
/// The chain is `p = e p = (g⁻¹ g) p = g⁻¹ (g p) = g⁻¹ (g q) = (g⁻¹ g) q = e q
/// = q`. The middle step is the HYPOTHESIS `hw` under `congr_l`, which is the
/// only place `hw` is used -- once, so this is affine-clean in `hw`.
///
/// `[Copy A]` because `g` appears three times: under `inv`, as the left factor
/// of the product being rewritten, and as `inv g` again on the way out.
pub def cancel_l [Copy A] {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) (g : A) (p : A) (q : A)
    (hw : Path A (op g p) (op g q)) : Path A p q :=
    trans (sym (grp_id_l l p))
        (trans (congr_r e (op (inv g) g) op p (sym (grp_inv_l l g)))
            (trans (grp_assoc l (inv g) g p)
                (trans (congr_l (op g p) (op g q) op (inv g) hw)
                    (trans (sym (grp_assoc l (inv g) g q))
                        (trans (congr_r (op (inv g) g) e op q (grp_inv_l l g))
                            (grp_id_l l q))))))

/// Right cancellation: `op p g = op q g` gives `p = q`. The mirror image, with
/// the inverse on the RIGHT: `p = p e = p (g g⁻¹) = (p g) g⁻¹ = (q g) g⁻¹ =
/// q (g g⁻¹) = q e = q`.
///
/// `grp_inv_r` is used at both `g` (inside `grp_assoc`) and `q` (the last
/// step). MEASURED: using `grp_inv_l` at the `q` step -- which is the tempting
/// copy from `cancel_l` -- is rejected, because the final product is `q g g⁻¹`
/// and its inverse half is on the right.
pub def cancel_r [Copy A] {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) (g : A) (p : A) (q : A)
    (hw : Path A (op p g) (op q g)) : Path A p q :=
    trans (sym (grp_id_r l p))
        (trans (congr_l e (op g (inv g)) op p (sym (grp_inv_r l g)))
            (trans (sym (grp_assoc l p g (inv g)))
                (trans (congr_r (op p g) (op q g) op (inv g) hw)
                    (trans (grp_assoc l q g (inv g))
                        (trans (congr_l (op g (inv g)) e op q (grp_inv_r l g))
                            (grp_id_r l q))))))

// ─── Unique identity ─────────────────────────────────────────────────────

/// Any `f` that acts as a LEFT identity is the group's identity.
///
/// `f = f e` (right identity at `f`, reversed) `= e` (`h` at `e`). Only ONE law
/// of the group is used, so this holds in any monoid -- `monoid.mo`'s
/// `id_unique_l` is the same theorem; this spelling is the one the group
/// theorems cite, and it is stated over `GroupLaw` so a caller with a group
/// does not have to project.
pub def id_unique_l {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) (f : A) (h : (x : A) -> Path A (op x f) x) : Path A f e :=
    trans (sym (grp_id_l l f)) (h e)

/// Any `f` that acts as a RIGHT identity is the group's identity.
pub def id_unique_r {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) (f : A) (h : (x : A) -> Path A (op f x) x) : Path A f e :=
    trans (sym (grp_id_r l f)) (h e)

// ─── Unique inverse ─────────────────────────────────────────────────────

/// If `y` is a two-sided inverse of `x`, then `y = inv x`.
///
/// Only the LEFT half of `y`'s inverse law is used -- `hyx` is taken so the
/// statement is symmetric and so a caller does not have to prove the direction
/// it does not need, but the proof below does not consume it. That is
/// deliberate: it means the theorem stays true in a monoid where every element
/// has only a left inverse, which is the honest hypothesis strength.
///
/// The chain is `y = e y = (x⁻¹ x) y = x⁻¹ (x y) = x⁻¹ e = x⁻¹`.
pub def unique_inverse [Copy A] {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) (x : A) (y : A)
    (hxy : Path A (op x y) e) (hyx : Path A (op y x) e) : Path A y (inv x) :=
    trans (sym (grp_id_l l y))
        (trans (congr_r e (op (inv x) x) op y (sym (grp_inv_l l x)))
            (trans (grp_assoc l (inv x) x y)
                (trans (congr_l (op x y) e op (inv x) hxy)
                    (grp_id_r l (inv x)))))

/// The inverse of the identity is the identity: `e` is its own inverse.
pub def inv_id [Copy A] {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) : Path A (inv e) e :=
    sym (unique_inverse l e e (grp_id_l l e) (grp_id_l l e))

/// Double inversion is the identity: `x⁻¹⁻¹ = x`.
///
/// `unique_inverse` at `(inv x, x)`: `x` is a two-sided inverse of `inv x`
/// exactly because `inv`'s laws are the two sides of `x`'s, swapped.
pub def inv_inv [Copy A] {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) (x : A) : Path A (inv (inv x)) x :=
    sym (unique_inverse l (inv x) x (grp_inv_l l x) (grp_inv_r l x))

// ─── The inverse of a product ────────────────────────────────────────────
//
// `inv_op` is the one theorem here that needs both halves of the inverse law in
// one proof: `(x y)(y⁻¹ x⁻¹) = e` consumes `y y⁻¹ = e` and then `x x⁻¹ = e`,
// while `(y⁻¹ x⁻¹)(x y) = e` consumes `x⁻¹ x = e` and then `y⁻¹ y = e`. Each half
// is its own def, because a single eight-step `trans` chain reads as one wall
// and because the checker's step-by-step boundary comparison prefers the
// shorter chains.

/// `(x y)(y⁻¹ x⁻¹) = e`.
pub def xy_inv_xy_inv [Copy A] {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) (x : A) (y : A) :
    Path A (op (op x y) (op (inv y) (inv x))) e :=
    trans (grp_assoc l x y (op (inv y) (inv x)))
        (trans (congr_l (op y (op (inv y) (inv x))) (op (op y (inv y)) (inv x)) op x
            (grp_assoc l y (inv y) (inv x)))
            (trans (congr_l (op (op y (inv y)) (inv x)) (op e (inv x)) op x
                (congr_r (op y (inv y)) e op (inv x) (grp_inv_r l y)))
                (trans (congr_l (op e (inv x)) (inv x) op x (grp_id_l l (inv x)))
                    (grp_inv_r l x))))

/// `(y⁻¹ x⁻¹)(x y) = e`.
pub def inv_xy_inv_xy [Copy A] {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) (x : A) (y : A) :
    Path A (op (op (inv y) (inv x)) (op x y)) e :=
    trans (grp_assoc l (inv y) (inv x) (op x y))
        (trans (congr_l (op (inv x) (op x y)) (op (op (inv x) x) y) op (inv y)
            (grp_assoc l (inv x) x y))
            (trans (congr_l (op (op (inv x) x) y) (op e y) op (inv y)
                (congr_r (op (inv x) x) e op y (grp_inv_l l x)))
                (trans (congr_l (op e y) y op (inv y) (grp_id_l l y))
                    (grp_inv_l l y))))

/// `(x y)⁻¹ = y⁻¹ x⁻¹`: inversion reverses a product.
pub def inv_op [Copy A] {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    (l : GroupLaw A op e inv) (x : A) (y : A) :
    Path A (inv (op x y)) (op (inv y) (inv x)) :=
    sym (unique_inverse l (op x y) (op (inv y) (inv x))
        (xy_inv_xy_inv l x y) (inv_xy_inv_xy l x y))

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_algebra_group_elaborate : Bool := true
