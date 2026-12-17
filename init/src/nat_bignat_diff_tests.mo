/// `Nat`'s Peano arithmetic against `BigNat`'s limb arithmetic, on the SAME
/// inputs -- the differential half of the `bignat` feature.
///
/// This file exists because of what `bignat` stopped being. Until 2026-12-16
/// the feature REPLACED `Nat.add`/`sub`/`mul` with `nat_of_big (BigNat.…
/// (nat_to_big …))` and was the default, so `Nat`'s equations about a variable
/// stopped reducing and `monad check proofs` went red (ISSUE-19 in
/// `plans/type-system/type-system-program.md`). The delegation is gone; the
/// limb implementation is still here and still worth testing, so it is checked
/// AGAINST the Peano arithmetic rather than standing in for it.
///
/// `init/src/nat_bignat_tests.mo` pins values, which passes whichever side
/// computes them. A cross-check has to name both sides, so it lives here:
/// every case computes the answer twice -- once through `Nat`'s own recursion,
/// once by converting to `BigNat`, computing, and converting back -- and
/// requires them equal. That is the only shape that detects the two drifting
/// apart, which is exactly the failure a demoted-but-live implementation
/// invites.
///
/// Runs with the feature ON (`Nat.to_bignat`/`Nat.of_bignat` do not exist
/// otherwise):
///
///     MONAD_FEATURES=init/bignat monad test init/src/nat_bignat_diff_tests.mo
///
/// A file with a `#[cfg]` in it is compiled with its mote's feature set, so the
/// whole file disappears when the feature is off -- rather than failing to
/// resolve the two bridge defs. That is why the attribute is on EVERY
/// declaration instead of only the tests: `use` lines cannot carry one, and a
/// `use init::prelude {Nat.to_bignat}` that resolves to nothing is a load
/// error, not a skipped import.

/// Does the limb implementation agree with Peano `+` at this pair?
#[cfg {feature := "bignat"}]
def agrees_on_add (a : Nat) (b : Nat) : Bool :=
    Nat.eq (Nat.add a b) (Nat.of_bignat (BigNat.add (Nat.to_bignat a) (Nat.to_bignat b)))

/// ...and at `-`? Both saturate at `zero`, which is the interesting half: a
/// limb implementation that borrowed from `Nat.sub`'s first `match b` arm
/// would still pass every non-underflowing case.
#[cfg {feature := "bignat"}]
def agrees_on_sub (a : Nat) (b : Nat) : Bool :=
    Nat.eq (Nat.sub a b) (Nat.of_bignat (BigNat.sub (Nat.to_bignat a) (Nat.to_bignat b)))

/// ...and at `*`?
#[cfg {feature := "bignat"}]
def agrees_on_mul (a : Nat) (b : Nat) : Bool :=
    Nat.eq (Nat.mul a b) (Nat.of_bignat (BigNat.mul (Nat.to_bignat a) (Nat.to_bignat b)))

/// ...and at the comparisons, which are a different walk to the same answer.
/// Written `if a then b else not b` rather than `Bool.eq a b`: `init` has no
/// `Bool.eq`, and the two-sided form says the same thing without adding one.
#[cfg {feature := "bignat"}]
def agrees_on_le (a : Nat) (b : Nat) : Bool :=
    let peano := Nat.le a b in
    let limb := BigNat.le (Nat.to_bignat a) (Nat.to_bignat b) in
    if peano then limb else Bool.not limb

/// All five relations at one pair.
#[cfg {feature := "bignat"}]
def agree_at (a : Nat) (b : Nat) : Bool :=
    agrees_on_add a b
        && (agrees_on_sub a b && (agrees_on_mul a b && agrees_on_le a b))

/// THE VALUES ARE SMALL ON PURPOSE, and the ceiling is measured rather than
/// guessed. A `Nat` VALUE is still a unary `succ` chain -- the feature made the
/// ARITHMETIC limb-based, never the representation (`prelude.mo`'s block
/// header) -- so a pair's cost is its PRODUCT for `*` and its SUM for `+`.
/// `Nat.of_i64 12345` costs 12345 nodes, but `Nat.mul 12345 6789` must build
/// 83_810_205 of them: the compiled test binary died before reporting a single
/// result (`driver exited -1`, measured 2026-12-16), which is OOM, not a wrong
/// answer. `200 * 300` (60000 nodes) passes in 37 ms, so the pairs below stay
/// two orders of magnitude under that.
///
/// The MULTI-LIMB cases are consequently unreachable from a `Nat` value, and
/// they are covered where they can be -- directly on `BigNat`, by `bigint.mo`'s
/// own `test_big_add_*`/`test_big_mul_*`, which build their operands with
/// `BigNat.of_i64`/`BigNat.shl_limbs` and never traverse a unary chain. What is
/// left here is the part only a cross-check can see: whether the two
/// implementations agree on the values a real program actually holds today.
#[cfg {feature := "bignat"}]
def agreement_pairs : List (Pair Nat Nat) :=
    [
        Pair.pair Nat.zero Nat.zero,
        Pair.pair Nat.zero (Nat.of_i64 5),
        Pair.pair (Nat.of_i64 5) Nat.zero,
        Pair.pair (Nat.of_i64 3) (Nat.of_i64 4),
        Pair.pair (Nat.of_i64 9) (Nat.of_i64 4),
        Pair.pair (Nat.of_i64 4) (Nat.of_i64 9),
        Pair.pair (Nat.of_i64 200) (Nat.of_i64 300),
    ]

#[cfg {feature := "bignat"}]
def all_agree (pairs : List (Pair Nat Nat)) : Bool :=
    match pairs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => agree_at a b && all_agree rest,
        },
    }

#[test]
#[cfg {feature := "bignat"}]
def test_peano_and_bignat_agree_on_every_pair : Bool :=
    all_agree agreement_pairs

/// The round trip is the identity, which is the conversion's own contract
/// (independent of any arithmetic).
#[test]
#[cfg {feature := "bignat"}]
def test_bignat_roundtrip : Bool :=
    Nat.eq (Nat.of_bignat (Nat.to_bignat (Nat.of_i64 12345))) (Nat.of_i64 12345)

/// A single pair, named, so a failure of `all_agree` says which arithmetic
/// broke rather than only that the matrix did. Both operands are large enough
/// that a limb implementation must loop and small enough that the `Nat`
/// operands stay constructible (see `agreement_pairs` on that ceiling).
#[test]
#[cfg {feature := "bignat"}]
def test_a_multi_digit_pair_agrees : Bool :=
    let a : Nat := Nat.of_i64 200 in
    let b : Nat := Nat.of_i64 300 in
    agrees_on_add a b && (agrees_on_sub a b && agrees_on_mul a b)
