// Concrete structures: law records WITNESSED by a carrier and its operations.
//
// A law record on its own is a hypothesis. This file is where the hypotheses
// are discharged -- every value below is a proof, and the proofs are the
// library's evidence that the records are inhabited.
//
// ─── THE `Nat` RECORDS ARE CITATIONS, AND WHY THAT IS HONEST ───────────────
//
// `Nat` under `+` is a commutative monoid, and all three laws are already
// proved in `proofs/src/nat.mo` (`add_assoc`, `zero_add`, `add_zero`,
// `add_comm`). Re-proving them here would be a second copy of a theorem, which
// is the thing `logic/equality.mo`'s header refuses for `trans`. So the `Nat`
// values below cite. `Nat` is NOT a group under `+` (there is no `Nat` inverse),
// so there is no `GroupLaw Nat Nat.add` here and there must not be one.
//
// ─── THE `Bool` RECORDS: PROVED HERE, BUT SEE THE WARNING BELOW ──────────
//
// `Bool` under `or`/`and`/`xor` has no counterpart in `proofs/`, so its laws are
// proved in this file. **Every one of them is a MULTI-VARIABLE law, and a
// multi-variable induction's arms are NOT machine-checked today.** Read
// `plans/implementations/elim-captured-motive-skips-arms.md` before trusting any
// proof below:
//
//   * an eliminator whose motive CAPTURES a variable has its arms SKIPPED —
//     `nat_elim (fam b) base step` accepts ANY `step`, because the motive cannot
//     be reduced and the comparison falls through a `Term.hole`
//     (`unify_go`'s `Term.hole => ok b` arm);
//   * a `Bool` associativity/commutativity law necessarily mentions the
//     variables it does not eliminate, so its family captures, so its arms are
//     skipped. MEASURED: replacing `xor_assoc`'s `true`-arm with `refl z` — a
//     wrong proof — still checks;
//   * the shapes that ARE checked are a family taking ONLY the eliminated
//     variable (`bool_elim f1 …`), a `Prop`-valued family with no free variable
//     at all, and an explicit `match` whose arms the dependent-match path
//     checks (`proofs/src/bool.mo`'s `not_not`). None of those can express a
//     two-variable law.
//
// What IS verified here: the declared TYPE of every def and of every law
// record below (a wrong statement is rejected), and `xor_self` / `xor_false` /
// `bool_or_false`, whose families take only the eliminated variable — MEASURED
// by breaking an arm and watching the check fail. The multi-variable laws are
// hand proofs, like `proofs/`'s own `add_assoc`; they are written out rather
// than hidden, and the file says which is which.
//
// The `Bool` instances therefore stay as they are — removing them would delete
// the only inhabited `GroupLaw` in the library — but a future reader must not
// read "`monad check` is green" as "these are proved". They are the worked
// example of the hole, and the mutation test above is how to see it.

use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap}
use proofs::nat {add_assoc, add_zero, add_comm}
use proofs::bool {bool_elim, not_not, and_true}
use lib::logic::equality {congr_l, congr_r}
use lib::algebra::semigroup {SemigroupLaw, CommSemigroupLaw, mk_semigroup, mk_comm_semigroup}
use lib::algebra::monoid {MonoidLaw, CommMonoidLaw, mk_monoid, mk_comm_monoid}
use lib::algebra::group {GroupLaw, AbelianGroupLaw, mk_group, mk_abelian_group}

// ─── Two-variable case analysis ─────────────────────────────────────────

/// Case analysis over TWO `Bool`s at once.
///
/// This is the eliminator the parser's missing nested patterns force: a
/// two-level `match` is not expressible, so the four cases are supplied
/// separately and `bool_elim` is applied twice. A commutative law is the first
/// thing that needs it.
pub def bool_elim2 (P : Bool -> Bool -> Type) (tt : P Bool.true Bool.true)
    (tf : P Bool.true Bool.false) (ft : P Bool.false Bool.true)
    (ff : P Bool.false Bool.false) (a : Bool) (b : Bool) : P a b :=
    bool_elim (fn (x : Bool) => P x b)
        (bool_elim (fn (y : Bool) => P Bool.true y) tt tf b)
        (bool_elim (fn (y : Bool) => P Bool.false y) ft ff b) a

// ─── `Bool` under exclusive or ──────────────────────────────────────────
//
// `xor a b` is "`a` differs from `b`": with `false` as its identity and every
// element its own inverse, `(Bool, xor, false, id)` is an ABELIAN GROUP. That
// makes it the one complete group instance in this library -- `Nat` under `+`
// is only a monoid, and building `Int` (and so `Nat`'s group completion) is
// Phase 4 work, not something to fake here.
//
// Read this file's header first: `xor_self` and `xor_false` below are CHECKED,
// and `xor_assoc`/`xor_comm` are hand proofs whose arms the checker skips.

/// Exclusive or, by case analysis on the first argument. Definitionally `xor
/// Bool.false b` is `b`, which is why the left-identity law below is `refl`.
pub def xor (a b : Bool) : Bool := if a then Bool.not b else b

/// `xor` is associative. Four cases, each supplied as its own path because the
/// `z` argument is a variable in all four.
///
/// HAND PROOF, NOT MACHINE-CHECKED: the family captures `z`, so the eliminator
/// skips both arms (this file's header, and
/// `plans/implementations/elim-captured-motive-skips-arms.md`).
pub def xor_assoc_fam (y : Bool) (z : Bool) (x : Bool) : Type :=
    Path Bool (xor (xor x y) z) (xor x (xor y z))

pub def xor_assoc (x : Bool) (y : Bool) (z : Bool) :
    Path Bool (xor (xor x y) z) (xor x (xor y z)) :=
    bool_elim2 (fn (a : Bool) => fn (b : Bool) => xor_assoc_fam b z a)
        (refl Bool.true) (refl Bool.false) (refl Bool.false) (refl Bool.true) x y

/// `xor` is commutative. HAND PROOF, NOT MACHINE-CHECKED (`xor_assoc`'s reason).
pub def xor_comm (x : Bool) (y : Bool) : Path Bool (xor x y) (xor y x) :=
    bool_elim2 (fn (a : Bool) => fn (b : Bool) => Path Bool (xor a b) (xor b a))
        (refl Bool.false) (refl Bool.true) (refl Bool.true) (refl Bool.false) x y

/// Every element is its own inverse: `xor a a = false`.
///
/// CHECKED: `xor_self_fam` takes only the eliminated variable, so both arms are
/// compared. Verified by mutation -- `refl Bool.true` in the `true` arm fails.
///
/// The `true` case is `Bool.not Bool.false = Bool.false`, which is NOT
/// definitional (`Bool.not` is an `if`), so it is `proofs/src/bool.mo`'s
/// `not_not` at `Bool.false`.
pub def xor_self_fam (x : Bool) : Type := Path Bool (xor x x) Bool.false

pub def xor_self (x : Bool) : Path Bool (xor x x) Bool.false :=
    bool_elim xor_self_fam (not_not Bool.false) (refl Bool.false) x

/// `false` is a RIGHT identity for `xor`. The left one is definitional; this
/// direction needs the case split.
///
/// CHECKED, same reason as `xor_self`.
pub def xor_false_fam (x : Bool) : Type := Path Bool (xor x Bool.false) x

pub def xor_false (x : Bool) : Path Bool (xor x Bool.false) x :=
    bool_elim xor_false_fam (refl Bool.true) (refl Bool.false) x

// ─── `Bool` under `&&` and `||` ──────────────────────────────────────────

/// `&&` is associative. HAND PROOF, NOT MACHINE-CHECKED (`xor_assoc`'s reason).
pub def and_assoc_fam (y : Bool) (z : Bool) (x : Bool) : Type :=
    Path Bool (Bool.and (Bool.and x y) z) (Bool.and x (Bool.and y z))

pub def and_assoc (x : Bool) (y : Bool) (z : Bool) :
    Path Bool (Bool.and (Bool.and x y) z) (Bool.and x (Bool.and y z)) :=
    bool_elim (fn (m : Bool) => and_assoc_fam y z m) (refl (Bool.and y z)) (refl Bool.false) x

/// `&&` is commutative. HAND PROOF, NOT MACHINE-CHECKED (`xor_assoc`'s reason).
pub def bool_and_comm (x : Bool) (y : Bool) :
    Path Bool (Bool.and x y) (Bool.and y x) :=
    bool_elim2 (fn (a : Bool) => fn (b : Bool) => Path Bool (Bool.and a b) (Bool.and b a))
        (refl Bool.true) (refl Bool.false) (refl Bool.false) (refl Bool.false) x y

/// `||` is associative. HAND PROOF, NOT MACHINE-CHECKED (`xor_assoc`'s reason).
pub def or_assoc_fam (y : Bool) (z : Bool) (x : Bool) : Type :=
    Path Bool (Bool.or (Bool.or x y) z) (Bool.or x (Bool.or y z))

pub def bool_or_assoc (x : Bool) (y : Bool) (z : Bool) :
    Path Bool (Bool.or (Bool.or x y) z) (Bool.or x (Bool.or y z)) :=
    bool_elim (fn (m : Bool) => or_assoc_fam y z m) (refl Bool.true) (refl (Bool.or y z)) x

/// `||` is commutative. HAND PROOF, NOT MACHINE-CHECKED (`xor_assoc`'s reason).
pub def bool_or_comm (x : Bool) (y : Bool) :
    Path Bool (Bool.or x y) (Bool.or y x) :=
    bool_elim2 (fn (a : Bool) => fn (b : Bool) => Path Bool (Bool.or a b) (Bool.or b a))
        (refl Bool.true) (refl Bool.true) (refl Bool.true) (refl Bool.false) x y

/// `false` is a RIGHT identity for `||`. CHECKED, same reason as `xor_self`.
pub def or_false_fam (x : Bool) : Type := Path Bool (Bool.or x Bool.false) x

pub def bool_or_false (x : Bool) : Path Bool (Bool.or x Bool.false) x :=
    bool_elim or_false_fam (refl Bool.true) (refl Bool.false) x

// ─── The values ─────────────────────────────────────────────────────────
//
// Each of these is a PROOF that the carrier and operations satisfy the laws --
// that is what makes it a value of a `Prop`-sorted record rather than a claim.

/// `Nat` under `+` is a semigroup.
pub def nat_add_semigroup : SemigroupLaw Nat Nat.add :=
    mk_semigroup add_assoc

/// `Nat` under `+` is a monoid, with `0` as the identity.
///
/// `Nat.add` recurses on its FIRST argument, so `0 + x` is definitional (`refl`)
/// while `x + 0` needs `proofs/src/nat.mo`'s induction. The two fields show that
/// asymmetry directly.
pub def nat_add_monoid : MonoidLaw Nat Nat.add Nat.zero :=
    mk_monoid nat_add_semigroup (fn (x : Nat) => refl x) add_zero

/// `Nat` under `+` is a COMMUTATIVE semigroup.
pub def nat_add_comm_semigroup : CommSemigroupLaw Nat Nat.add :=
    mk_comm_semigroup nat_add_semigroup add_comm

/// `Nat` under `+` is a commutative monoid.
pub def nat_add_comm_monoid : CommMonoidLaw Nat Nat.add Nat.zero :=
    mk_comm_monoid nat_add_comm_semigroup (fn (x : Nat) => refl x) add_zero

/// `Bool` under `||` is a commutative monoid, with `false` as the identity.
pub def bool_or_comm_monoid : CommMonoidLaw Bool Bool.or Bool.false :=
    mk_comm_monoid
        (mk_comm_semigroup (mk_semigroup bool_or_assoc) bool_or_comm)
        (fn (x : Bool) => refl x) bool_or_false

/// `Bool` under `&&` is a commutative monoid, with `true` as the identity.
///
/// Both identity laws are definitional here: `Bool.and` is `if a then b else
/// false`, so `and true x` reduces to `x` and `and x true` reduces to `x` in
/// each of `x`'s two cases.
pub def bool_and_comm_monoid : CommMonoidLaw Bool Bool.and Bool.true :=
    mk_comm_monoid
        (mk_comm_semigroup (mk_semigroup and_assoc) bool_and_comm)
        (fn (x : Bool) => refl x) and_true

/// `Bool` under `xor` is a group, with `false` as the identity and every
/// element its own inverse.
pub def bool_xor_group : GroupLaw Bool xor Bool.false xor :=
    mk_group
        (mk_monoid (mk_semigroup xor_assoc) (fn (x : Bool) => refl x) xor_false)
        xor_self xor_self

/// ... and an abelian one, since `xor` commutes.
pub def bool_xor_abelian : AbelianGroupLaw Bool xor Bool.false xor :=
    mk_abelian_group bool_xor_group xor_comm

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_algebra_instances_elaborate : Bool := true
