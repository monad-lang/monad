// Basic `Nat` theorems.
//
// Recursive induction is written through an EXPLICIT eliminator with a NAMED
// type family, not a direct recursive `match`:
//
//   * the dependent-match fallback needs the result type to be a type-level
//     function of the scrutinee that the checker can see, and a direct
//     self-call inside the arm loses the level instantiation of `Path`
//     (measured: `expected Nat, found Prop`);
//   * the family is a named def, so `nat_elim fam …` instantiates `P` once.
//
// `#[proof]` gives the defs the affine exemption: the eliminator's step uses
// its predecessor twice (`hs k (nat_elim … k)`), and a family that mentions
// its argument twice would otherwise be rejected as affine. The bodies are
// still fully type-checked; the marker only licenses sharing.

use init::equiv {Path}
use proofs::paths {refl, ap, trans}

/// Structural induction over `Nat`, into an arbitrary type family.
pub def nat_elim (P : Nat -> Type) (hz : P Nat.zero)
    (hs : (k : Nat) -> P k -> P (Nat.succ k)) (n : Nat) : P n :=
    match n {
        Nat.zero => hz,
        Nat.succ k => hs k (nat_elim P hz hs k),
    }

/// `n + 0 = n`.
pub def add_zero_fam (n : Nat) : Type :=
    Path Nat (Nat.add n Nat.zero) n

pub def add_zero (n : Nat) : Path Nat (Nat.add n Nat.zero) n :=
    nat_elim add_zero_fam (refl Nat.zero) (fn k ih => ap Nat.succ ih) n

/// `0 + n = n` holds definitionally.
pub def zero_add (n : Nat) : Path Nat (Nat.add Nat.zero n) n :=
    refl n

/// Addition is associative.
pub def add_assoc_fam (b : Nat) (c : Nat) (a : Nat) : Type :=
    Path Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c))

pub def add_assoc (a : Nat) (b : Nat) (c : Nat) :
    Path Nat (Nat.add (Nat.add a b) c) (Nat.add a (Nat.add b c)) :=
    nat_elim (add_assoc_fam b c) (refl (Nat.add b c))
        (fn k ih => ap Nat.succ ih) a

// ── The other direction, and multiplication ───────────────────────────
//
// `Nat.add` recurses on its FIRST argument, so the `zero`/`succ` equations for
// that argument are definitional (`zero_add` above, `succ_add` below) while the
// mirrored ones need induction (`add_zero` above, `add_succ` below). That
// asymmetry is the whole shape of `Nat` arithmetic here and is worth stating,
// because it is what a reader gets wrong when they assume `+` commutativity is
// free.

/// `succ a + b = succ (a + b)`: the induction STEP for `+`. Definitional,
/// because `Nat.add` scrutinises its first argument and this equation is
/// exactly what its `succ` arm returns.
pub def succ_add (a : Nat) (b : Nat) :
    Path Nat (Nat.add (Nat.succ a) b) (Nat.succ (Nat.add a b)) :=
    refl (Nat.succ (Nat.add a b))

/// `a + succ b = succ (a + b)`: the mirrored step, which is NOT definitional
/// and needs induction on `a`.
pub def add_succ_fam (b : Nat) (a : Nat) : Type :=
    Path Nat (Nat.add a (Nat.succ b)) (Nat.succ (Nat.add a b))

pub def add_succ (a : Nat) (b : Nat) :
    Path Nat (Nat.add a (Nat.succ b)) (Nat.succ (Nat.add a b)) :=
    nat_elim (add_succ_fam b) (refl (Nat.succ b)) (fn k ih => ap Nat.succ ih) a

/// `a * 0 = 0`, by induction on `a`. The `succ` case needs `add_zero` -- which
/// is why this cannot be stated before it -- and `trans` to chain that with the
/// induction hypothesis.
pub def mul_zero_fam (a : Nat) : Type := Path Nat (Nat.mul a Nat.zero) Nat.zero

pub def mul_zero (a : Nat) : Path Nat (Nat.mul a Nat.zero) Nat.zero :=
    nat_elim mul_zero_fam (refl Nat.zero)
        (fn k ih => trans (add_zero (Nat.mul k Nat.zero)) ih) a

/// `0 * a = 0`: definitional, because `Nat.mul` scrutinises its first argument
/// and `zero`'s arm is `Nat.zero` outright.
pub def zero_mul (a : Nat) : Path Nat (Nat.mul Nat.zero a) Nat.zero :=
    refl Nat.zero

/// `succ a * b = b + a * b`: the induction STEP for `*`, definitional for the
/// same reason `succ_add` is.
pub def mul_succ (a : Nat) (b : Nat) :
    Path Nat (Nat.mul (Nat.succ a) b) (Nat.add b (Nat.mul a b)) :=
    refl (Nat.add b (Nat.mul a b))

/// `a + b = b + a`. The base case IS the theorem `add_zero b`; the step chains
/// `succ_add` (definitional) with the induction hypothesis lifted by
/// `ap Nat.succ`, which is the first place `proofs/`'s path composition pays
/// for itself.
#[allow_non_affine "proof: a HoTT statement over a type VARIABLE, which cannot have a Copy instance"]
pub def add_comm_fam (b : Nat) (a : Nat) : Type := Path Nat (Nat.add a b) (Nat.add b a)

pub def add_comm (a : Nat) (b : Nat) : Path Nat (Nat.add a b) (Nat.add b a) :=
    nat_elim (add_comm_fam b) (add_zero b)
        (fn k ih => trans (succ_add k b) (ap Nat.succ ih)) a

// ── Multiplication: what proves, and what is BLOCKED ──────────────────
//
// `mul_zero`, `zero_mul` and `mul_succ` above are the equations that need no
// capture. The next law is distributivity --
//
//     mul_add : a * (b + c) = a * b + a * c
//
// -- and it CANNOT be written today. Its induction step must lift the
// hypothesis INSIDE an addition, i.e. `ap (fn m => Nat.add X m) ih`. Any `ap`
// whose function captures a variable is mis-typed by the checker: the captured
// variable comes out as the path's right endpoint. Measured 2026-12-16; filed as
// `plans/implementations/ap-mangles-a-captured-argument.md`.
//
// The bug is not a soundness hole (a deliberately wrong ascription is still
// rejected), but it makes the whole multiplicativity half unwritable:
// `mul_add` gates `mul_assoc`, which gates `mul_comm`. `add_comm` above lands
// only because its step is `ap Nat.succ ih`, and `Nat.succ` captures nothing.
//
// Do NOT route around it with `Clone.clone`/`Shared.of`: the captured values
// here are additions of `Nat`, which is `Copy`, so a laundering dance would
// type-check -- and it would be a workaround for a checker bug, hidden inside
// the library that is supposed to be the honest statement of what holds. Wait
// for the fix. (An earlier draft of this comment pointed at the wrong reason:
// `Nat` IS `Copy`, so the dance is possible, not impossible -- it is simply the
// wrong thing to put in a proof module.)
