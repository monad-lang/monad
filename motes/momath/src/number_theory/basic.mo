// Number theory: divisibility, primes, and the facts that CHECK.
//
// ─── WHY THIS FILE IS SMALL ────────────────────────────────────────────────
//
// Number theory is almost entirely TWO-variable (`a | b` relates two numbers, a
// `GCD` relates three), and two-variable induction is exactly what the
// captured-motive hole blocks (`plans/implementations/elim-captured-motive-skips-arms.md`).
// Add to that `proofs/nat.mo`'s missing `mul_add`, and the honest boundary is:
//
//   * DEFINITIONS are free — `Divides`, `Prime`, `GCD` are `Prop`-valued defs and
//     are stated in full;
//   * a theorem is here only if its proof is machine-checked, and every def below
//     is MUTATION-verified (break the step, the check must fail);
//   * everything else is listed at the bottom with the reason it is absent.
//
// Bezout and Euclidean-algorithm correctness — the plan's Phase 4 gate — need
// `GCD` induction over a decreasing pair, i.e. a two-variable captured family,
// plus `Nat.mod`. `Nat.mod` does not exist in the prelude or `init/` at all
// (MEASURED: `grep 'Nat.mod' init/src std/src` is empty), so that gate is doubly
// blocked and this file does not pretend to reach it.
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap}
use proofs::nat {nat_elim, mul_zero, add_zero}
use lib::logic::props {And, Or, absurd_prop}

// ─── Divisibility ────────────────────────────────────────────────────────

/// `a` divides `b` when some `k` has `b = a * k`.
///
/// A `Prop`, so it is a proof-relevant statement: the witness `k` is carried.
/// Note the direction — `b = a * k`, not `a * k = b` — so that `dvd_refl`'s
/// witness proof is `sym (mul_one a)`, which is the direction `mul_one` produces.
pub def Divides (a b : Nat) : Prop :=
    Exists Nat (fn (k : Nat) => Path Nat b (Nat.mul a k))

/// `a * 1 = a`. `Nat.mul` scrutinises its FIRST argument, so `mul (succ k) 1`
/// reduces to `succ (mul k 1)` and the step is `ap Nat.succ ih`.
///
/// The family mentions `a` alone, so this is one of the CHECKED shapes (review
/// §6b.2). MEASURED: `refl Nat.zero` in the step is rejected.
pub def mul_one_fam (a : Nat) : Type :=
    Path Nat (Nat.mul a (Nat.succ Nat.zero)) a

pub def mul_one (a : Nat) : Path Nat (Nat.mul a (Nat.succ Nat.zero)) a :=
    nat_elim mul_one_fam (refl Nat.zero)
        (fn (k : Nat) => fn (ih : mul_one_fam k) => ap Nat.succ ih)
        a

// ─── `Divides` lemmas are all VACUOUS today, and this is the measurement ──
//
// `dvd_refl a : Divides a a`, `dvd_zero a : Divides a Nat.zero` and
// `dvd_one b : Divides 1 b` all check — and all three check with a GARBAGE
// witness proof too. MEASURED: replacing `dvd_refl`'s body with
// `Sigma.dpair Nat.zero (refl Nat.zero)` (witness `0`, proof of the wrong thing)
// still reports 0 errors.
//
// The cause is review §6.1b, not the eliminator hole: `Divides a a` applies a
// `Prop` def to a NON-VARIABLE argument (`a a`, `a Nat.zero`, `1 b`), and such an
// application is not unfolded in the expected type. The `Sigma`'s components are
// therefore compared against a type the checker cannot see, so nothing is
// compared. `Divides` at two VARIABLES (`dvd_trans`'s hypotheses) is fine — but
// those theorems are the two-variable ones the eliminator hole blocks anyway.
//
// So this module states the DEFINITIONS and only the lemmas whose proof is a
// genuine `Path`/`Prop` at a reducible type. `Divides`'s own algebra is recorded
// at the bottom with both blockers named; writing it today would be three more
// vacuous defs, which is exactly what this library must not ship.

// ─── Divisibility's own structure ────────────────────────────────────────
//
// `dvd_trans` (`a | b` and `b | c` give `a | c`) is the single most-used lemma in
// any number-theory development, and it is TWO-variable, so it is absent. Its
// absence is the sharpest illustration of the hole: the mathematics is three
// lines (`b = a k`, `c = b m`, so `c = a (k m)` by associativity of `*`), and
// neither `*`'s associativity (`proofs/nat.mo`'s missing `mul_assoc`) nor the
// induction shape is available.

// ─── Primes ──────────────────────────────────────────────────────────────

/// `p` is prime: it is greater than `1`, and every divisor is `1` or `p`.
///
/// `Lt` is the prelude's indexed `Prop` (`Lt a b` with constructors `lt_zero`,
/// `lt_succ`), so the `Prop`-level "greater than one" is `Lt 1 p` — a proof, not a
/// `Bool` test, which is what a `Prime` used as a hypothesis needs.
///
/// The divisor clause is an IMPLICATION with `Or` in the conclusion rather than a
/// `Not`-of-`And`: `Or` is the constructive reading, and `Not (And …)` is strictly
/// weaker (review `logic/props.mo`).
pub def Prime (p : Nat) : Prop :=
    And (Lt (Nat.succ Nat.zero) p)
        ((d : Nat) -> Divides d p ->
            Or (Path Nat d (Nat.succ Nat.zero)) (Path Nat d p))

// `two_prime : Prime 2` is NOT here. Its divisor clause needs, from `2 = d * k`,
// that `d` is `1` or `2` — a case split on `Nat.mul`'s two arguments inside a
// `Prop` goal whose conclusion is an `Or`. There is no checked shape for that
// today (the `Or` introduction needs each branch's witness, and the branches are
// on `d`, so the family captures `k`).

// ─── Removed, with the reason ────────────────────────────────────────────
//
//   dvd_refl, dvd_zero, dvd_one
//                 stated and REMOVED: each applies `Divides` to a non-variable
//                 argument, so its `Sigma` components are compared against a type
//                 the checker never unfolds (§6.1b) and a garbage witness proof
//                 passes. The measurement is above; they return once §6.1b is
//                 fixed (they do not need this file's other blocker).
//   dvd_trans   : a | b -> b | c -> a | c
//                 two-variable; also needs `mul_assoc`.
//   dvd_add     : a | b -> a | c -> a | (b + c)
//                 needs `mul_add` (distributivity), absent from `proofs/`.
//   dvd_mul     : a | b -> a | (b * c)
//                 two-variable.
//   two_prime   : Prime 2
//                 needs a case split on `Nat.mul`'s arguments inside a `Prop` goal
//                 with an `Or` conclusion; no checked shape for it today.
//   gcd_bezout  : Sigma Nat (fn g => And (Divides g a) (Divides g b))
//                 needs `Nat.mod`, which does not exist in `init/` or `std/`, plus
//                 the Euclidean recursion (two-variable).
//   euclid      : correctness of the Euclidean algorithm
//                 same two blockers as `gcd_bezout`.
//
// Each becomes writable when `elim-captured-motive-skips-arms.md` is fixed AND
// `proofs/nat.mo` gains `mul_add`/`mul_assoc`. Both are recorded; neither is
// being worked around here.

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_number_theory_basic_elaborate : Bool := true
