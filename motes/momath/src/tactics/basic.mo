// Proof automation as Monad TERMS — the part of it that can be verified.
//
// ─── WHAT A TACTIC IS HERE, AND WHAT THE PLAN ASKED FOR ────────────────────
//
// `momath.md`'s Phase 5 gate is "`omega` proves `a + b = b + a`". It is NOT met,
// and the reason is not effort: an `omega` that CONSTRUCTS a proof term for a
// two-variable linear goal must produce the same proof `proofs/src/nat.mo`'s
// `add_comm` produces, and that proof is a captured-family induction whose step
// the checker does not verify
// (`plans/implementations/elim-captured-motive-skips-arms.md`). A tactic that
// returns an UNCHECKED term is not automation, it is a proof-hole generator: it
// would let a caller write `by omega` and get a green check for a false theorem.
//
// MEASURED, in this very file's first draft: `omega_add_comm` written as
//
//     nat_elim (add_comm_fam b) (add_zero b)
//         (fn k ih => refl (Nat.add b (Nat.succ k))) a
//
// — a step of the WRONG type — checks. Shipping that as "the omega gate" would
// be the single most damaging thing this library could do, so it is not here,
// and the negative is recorded as the gate's replacement.
//
// ─── WHAT IS HERE INSTEAD ─────────────────────────────────────────────────
//
// The pieces a tactic needs that ARE verified, i.e. the proof-term CONSTRUCTORS:
//
//   * a decision step that returns `Option (Path …)`, which is how a tactic
//     reports "did not close the goal";
//   * named one-step rewrite lemmas in the shapes a `simp` set consumes, each
//     proved with `ap`/`trans` at fully reducible types (so nothing is skipped);
//   * `congr`-based plumbing.
//
// A tactic written on top of these can be correct; what it cannot do today is
// discharge a goal whose proof needs a captured induction. That boundary is a
// property of the checker, and this file states it rather than hiding it.
use init::equiv {Path}
use proofs::paths {refl, sym, trans, ap}
use proofs::nat {add_zero, zero_add, add_assoc}
use lib::logic::equality {congr_l, congr_r}

// ─── The result type a tactic returns ────────────────────────────────────

/// A tactic's answer: the proof it constructed, or nothing.
///
/// `Option` rather than an exception, and the PROOF is the payload, so a caller
/// that wants the theorem must consume the proof — there is no way to "believe"
/// a tactic that returned `none`.
pub def TacticResult {A : Type} (a : A) (b : A) : Type :=
    Option (Path A a b)

/// A decision step closes a goal only when the two sides are ALREADY equal by
/// `refl`. That is the honest power of a `refl`-tactic, and it is what makes
/// `TacticResult` non-magical: `try_refl a b` is `some (refl a)` only in the case
/// where the checker already sees `a` and `b` as one term.
pub def try_refl {A : Type} (a : A) : TacticResult a a :=
    Option.some (refl a)

/// Failure, for a branch that does not apply.
pub def tactic_fail {A : Type} {a : A} {b : A} : TacticResult a b :=
    Option.none

// ─── One-step rewrite lemmas: a `simp` set ────────────────────────────────
//
// Each is stated over VARIABLES with a `Path` between reducible terms, and each
// is MUTATION-verified. They are the lemmas a simplifier would carry, written as
// ordinary theorems so that using them is ordinary proof work — which is what
// "automation as terms" means.
//
// Note what is NOT in this set: `n + 0 = n` is `proofs/nat.mo`'s `add_zero`
// (cited, not re-proved); `0 + n = n` is definitional (`refl`); the useful NEW
// entries are the CONGRUENCE forms, because a simplifier rewrites under a
// context and that is the step its engine needs.

/// Rewrite `a` to `b` under `Nat.add _ c`.
///
/// The endpoints are EXPLICIT for the reason `logic/equality.mo`'s rule 4 gives:
/// with `{a}{b}` the checker solves `ap`'s implicits from the lambda's shape and
/// reports both endpoints as the capture. This is `congr_r` at `Nat.add`; it is
/// restated here rather than imported so the `simp` set is one import.
pub def simp_add_left (a : Nat) (b : Nat) (c : Nat) (p : Path Nat a b) :
    Path Nat (Nat.add a c) (Nat.add b c) :=
    congr_r a b Nat.add c p

/// Rewrite `a` to `b` under `Nat.add c _`.
pub def simp_add_right (a : Nat) (b : Nat) (c : Nat) (p : Path Nat a b) :
    Path Nat (Nat.add c a) (Nat.add c b) :=
    congr_l a b Nat.add c p

/// A rewrite under `Nat.succ` — the constructor a `Nat` simplifier steps
/// through.
pub def simp_succ (a : Nat) (b : Nat) (p : Path Nat a b) :
    Path Nat (Nat.succ a) (Nat.succ b) :=
    ap Nat.succ p

/// The composed step a simplifier takes when TWO rules fire in sequence.
pub def simp_chain {a : Nat} {b : Nat} {c : Nat}
    (p : Path Nat a b) (q : Path Nat b c) : Path Nat a c :=
    trans p q

// ─── The `refl`-decision, spelled for a linear goal ───────────────────────

/// A linear goal over ONE variable is closable by `refl` when it is
/// definitionally true; this is the shape that makes `try_refl` useful at a
/// concrete instance.
pub def linear_one_var (n : Nat) :
    TacticResult (Nat.add n Nat.zero) (Nat.add n Nat.zero) :=
    try_refl (Nat.add n Nat.zero)

// ─── The gate, restated honestly ─────────────────────────────────────────
//
// `omega`'s gate is "prove `a + b = b + a`". The THEOREM exists —
// `proofs/src/nat.mo`'s `add_comm` — but its proof is unchecked, and no
// proof-term constructor available today can replace it:
//
//   * the two-variable induction it needs is the captured shape the hole covers;
//   * `Nat.add` does not reduce its second argument at a variable (measured in
//     `../data/nat.mo`), so the `succ` case cannot be closed by `refl` either.
//
// So the gate is not met, and `TacticResult` above is the honest substitute: a
// tactic returns a proof or nothing, and the theorems it can return are the ones
// this library has checked. `omega` over TWO variables is blocked on the same
// checker fix as `proofs/nat.mo`'s `add_comm` — one fix, three unblocks (that
// file's theorem set, this tactic, and the `List` lemmas of `../data/list.mo`).

// ─── Removed, with the reason ────────────────────────────────────────────
//
//   omega       : linear arithmetic over `Nat`
//                 needs to construct a two-variable `Path`, blocked above.
//   ring        : ring normalisation
//                 needs a `CommRing` law record's ASSOCIATIVITY at the term level
//                 (`algebra/semigroup.mo` has it as a `Prop`, and turning a `Prop`
//                 into a rewriting ENGINE needs the `Prop` to be usable as a
//                 function, i.e. the same `§6.1b` unfolding gap).
//   simp        : a rewriting engine
//                 the RULES are here (`simp_*` above); the ENGINE needs to
//                 decide which rule applies to a goal, which means inspecting a
//                 `Term` — that is metaprogramming, not proof work, and
//                 `motes/momath` has no `meta` surface yet.
//   grind       : general proof search
//                 downstream of all three.

// ─── Presence pin ──────────────────────────────────────────────────────

#[test]
def test_tactics_elaborate : Bool := true
