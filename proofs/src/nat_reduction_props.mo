/// Pins on `Nat`'s DEFINITIONAL equations -- the property a `BigNat`-delegating
/// body broke.
///
/// This file exists because of a regression that no existing gate could see.
/// On 2026-12-11 a `bignat` feature became default and redefined `Nat.add` (and
/// `sub`/`mul`) as `nat_of_big (BigNat.add (nat_to_big a) (nat_to_big b))`. A
/// delegating body cannot step while an argument is a VARIABLE, so every `Nat`
/// equation about a variable stopped converting, and `monad check proofs` went
/// red in `nat.mo` and `vec.mo`. Neither `monad check init` (which type-checks
/// only the files named, and `proofs/` is another mote) nor `monad test init`
/// (which sweeps `init/`) reads the proof corpus, so the breakage sat outside
/// every measurement the flipping commit took. ISSUE-19 in
/// `plans/type-system/type-system-program.md`.
///
/// The flag is gone (2026-12-16): `BigNat` is `Nat`'s efficient BACKEND, and
/// backend substitution belongs in the REPRESENTATION, never in a definition's
/// body. These pins are what says so, and they are ungated -- there is no second
/// `Nat` they could be turned off for.
///
/// WHAT IS PINNED, and why in this shape. Each case below is a `Path` whose
/// proof is `refl`, i.e. it asserts that the two sides are DEFINITIONALLY EQUAL
/// -- not merely propositionally provable. That is the strong form: it fails if
/// `Nat.add` stops reducing, and it also fails if someone "fixes" `Nat` by
/// adding an axiom. And because `refl` is the whole proof, removing the
/// reduction cannot be compensated for elsewhere.
///
/// It is also the gate that would have caught the regression at once: before the
/// repair, `pin_zero_add` below WAS `proofs::nat::zero_add`, and it failed.
///
/// WHY THERE IS NO `#[test]` HERE. Every `#[test]` in `proofs/` is run by
/// `monad test`, which CODE-BUILDS the file -- and a code build elaborates every
/// reachable dependency, so `proofs::paths::refl`/`ap` are elaborated and fail
/// (`expected (Path A a a), found (Cubical.I -> A)`; ISSUE-18, pre-existing and
/// unrelated). `monad check` accepts them; only the build path does not. So a
/// file touching `Path` can be checked and not run, exactly like
/// `proofs/src/linear.mo`. The RUN-time half of these pins -- the values, which
/// need no `Path` -- lives in `proofs/src/nat_reduction_tests.mo`.
///
/// The gate is therefore `monad check proofs`, which the proof corpus already
/// runs in CI via `scripts/check-monad-tests.sh`.
use init::equiv {Path}
use proofs::paths {refl}

/// `0 + n = n`, definitionally: `Nat.add` scrutinises its FIRST argument, so
/// its `zero` arm returns the second argument outright.
pub def pin_zero_add (n : Nat) : Path Nat (Nat.add Nat.zero n) n := refl n

/// `succ a + b = succ (a + b)`, definitionally: the `succ` arm's body. This is
/// the equation an induction on `+` consumes, and the one `nat_elim` needs.
pub def pin_succ_add (a b : Nat) :
    Path Nat (Nat.add (Nat.succ a) b) (Nat.succ (Nat.add a b)) :=
    refl (Nat.succ (Nat.add a b))

/// `succ a - succ b = a - b`, definitionally: `Nat.sub` scrutinises `b` first,
/// and its `succ` arm then scrutinises `a`, so this equation is the composed
/// body rather than a computation. (`0 - n` is NOT definitional -- it is stuck
/// on `b`, which is why it is absent here; see `Nat.sub`'s declared shape.)
pub def pin_succ_succ_sub (a b : Nat) :
    Path Nat (Nat.sub (Nat.succ a) (Nat.succ b)) (Nat.sub a b) :=
    refl (Nat.sub a b)

/// `0 * n = 0` and `succ a * b = b + a * b`, definitionally.
pub def pin_zero_mul (n : Nat) : Path Nat (Nat.mul Nat.zero n) Nat.zero := refl Nat.zero

pub def pin_mul_succ (a b : Nat) :
    Path Nat (Nat.mul (Nat.succ a) b) (Nat.add b (Nat.mul a b)) :=
    refl (Nat.add b (Nat.mul a b))

/// THE MUTATION CONTROL, and it cannot be live code: a pin is worthless unless
/// the checker could have refused it, so the file states the equation that must
/// NOT be definitional. Its `refl` proof is expected to FAIL, and a failing
/// def cannot sit in a green tree -- so it is written down here, with the
/// measurement that makes the pins above evidence:
///
/// ```monad,ignore
/// pub def must_not_check (n : Nat) : Path Nat (Nat.add n Nat.zero) n := refl n
/// ```
///
/// MEASURED 2026-12-16: that def is REJECTED (`expected (Path Nat (Nat.add n
/// Nat.zero) n), found (Path Nat n n)`). The checker therefore discriminates on
/// WHICH argument `Nat.add` reduces, not merely on whether something is a `Nat`
/// -- which is what stops these pins from being tautologies. If a future change
/// makes `Nat.add` reduce on both arguments, that def starts checking and this
/// file must be revisited; `nat_reduction_tests.mo` carries the run-time
/// counterpart (`n + 0 = n` holds by COMPUTATION on a concrete `n`, just not at
/// `refl` for a variable).
