// `Nat` lemmas beyond `proofs/src/nat.mo`, in the MACHINE-CHECKED shapes only.
//
// `proofs/src/nat.mo` carries `add_assoc`, `add_comm`, `add_zero`, `add_succ`,
// `mul_zero`, `zero_mul`, `mul_succ`, `succ_add`. It does NOT carry `mul_add`,
// so `mul_assoc`/`mul_comm` and everything downstream of them are absent there;
// this file does not invent them.
//
// ─── WHAT IS SAFE TO WRITE HERE ──────────────────────────────────────────
//
// `plans/implementations/elim-captured-motive-skips-arms.md`: an eliminator
// whose motive CAPTURES a variable skips its arms. `proofs/src/nat.mo`'s own
// theorems are written that way (`nat_elim (add_succ_fam b) …`), so their steps
// are not certified. This file therefore only states lemmas whose family
// mentions the eliminated variable ALONE, and every def is mutation-verified.
//
// The useful consequence: a lemma about ONE `Nat` is writable, a lemma relating
// TWO is not. That is a sharper boundary than "no induction", and it is a
// property of the current checker rather than of the mathematics.
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap}
use proofs::nat {nat_elim, add_zero, succ_add}

// ─── Checked, single-variable ────────────────────────────────────────────

/// `n + 0 = n`, restated here with its family VISIBLE so the mutation pin lives
/// beside the lemmas it protects. `proofs/src/nat.mo` has the theorem; this is
/// the same proof with the family named at the call site.
///
/// MEASURED both ways: `ap Nat.succ ih` checks and `refl Nat.zero` does not.
pub def add_zero_fam (n : Nat) : Type := Path Nat (Nat.add n Nat.zero) n

pub def add_zero_recheck (n : Nat) : Path Nat (Nat.add n Nat.zero) n :=
    nat_elim add_zero_fam (refl Nat.zero)
        (fn (k : Nat) => fn (ih : add_zero_fam k) => ap Nat.succ ih)
        n

/// `0 + n = n` holds DEFINITIONALLY, because `Nat.add` scrutinises its first
/// argument. Stated so the asymmetry with `add_zero_recheck` is visible in one
/// file: one direction is `refl`, the other needs induction.
pub def zero_add_recheck (n : Nat) : Path Nat (Nat.add Nat.zero n) n :=
    refl n

// ─── `n + 1 = succ n`: BLOCKED on a conversion limit, not on the hole ─────
//
// The natural statement
//
//     def add_one_eq_succ (n : Nat) : Path Nat (Nat.add n (Nat.succ Nat.zero)) (Nat.succ n)
//
// does NOT check, and the reason is a REDUCTION limit rather than the captured
// motive. `Nat.add` scrutinises its FIRST argument, so `n + (succ 0)` should
// reduce by the `succ` arm to `succ (n + 0)` for a VARIABLE `n`. It does not:
// MEASURED, `refl (Nat.succ (Nat.add n Nat.zero))` declared at that type is
// rejected with
//
//     expected (Path Nat (succ (n + 0)) (n + (succ 0))),
//     found    (Path Nat (succ (n + 0)) (succ (n + 0)))
//
// i.e. the checker leaves `n + (succ 0)` unreduced at a variable scrutinee. The
// same limit is why `proofs/src/nat.mo`'s `add_succ` needs a FULL induction
// (`nat_elim (add_succ_fam b) …`) to prove `a + succ b = succ (a + b)` instead of
// getting it definitionally -- that file's comment calls the equation "NOT
// definitional and needs induction on `a`", and this is the underlying reason.
//
// Recorded rather than worked around: the two-variable `add_succ` induction that
// WOULD prove it is exactly the captured-family shape the hole covers, so there
// is no honest spelling here today.

// ─── Removed, with the reason ────────────────────────────────────────────
//
//   mul_add    : a * (b + c) = a * b + a * c
//                 two variables plus a capture, and `proofs/nat.mo` records that
//                 the step also needs `add_comm` woven through `add_assoc` twice.
//   mul_assoc, mul_comm
//                 downstream of `mul_add`.
//   Anything relating TWO `Nat`s.
//                 `add_comm`, `add_assoc`, `add_succ` etc. all live in
//                 `proofs/nat.mo` already; re-writing them here in their
//                 captured-family spelling would reproduce a proof the checker
//                 does not check, and re-writing them in a checked spelling is
//                 not possible while the hole stands.

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_data_nat_elaborate : Bool := true
