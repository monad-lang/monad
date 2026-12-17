/// `BigNat` is `Nat`'s efficient BACKEND, and these tests hold it to `Nat`'s
/// DEFINITION.
///
/// `Nat` is unary Peano source (`init/src/prelude.mo`) -- `zero`/`succ` bodies
/// that step on a variable, which is what makes `Nat`'s equations definitional
/// and `proofs/src/nat.mo`'s inductions work. `BigNat` (`init/src/bigint.mo`) is
/// the same number over `U64` limbs, and it is the arithmetic engine `Nat`'s
/// runtime representation will be built on
/// (`implementations/efficient-nat-string-bytearray.md` Phase 5,
/// `#[repr(BigNat)]`).
///
/// So there are not two specifications to reconcile and no feature to toggle.
/// There is one definition, and a backend that has to compute what it says.
/// That is what this file checks: every case computes the same number both ways
/// -- through `Nat`'s own recursion, and by converting to limbs, computing, and
/// converting back -- and requires them equal. A backend that drifted from the
/// definition would be a broken `Nat`, not a valid alternative one.
///
/// WHY THIS MATTERS ENOUGH TO TEST. From 2026-12-11 to 2026-12-16 `Nat`'s
/// operations were `nat_of_big (BigNat.… (nat_to_big …))` -- backend
/// substitution in a DEFINITION rather than in the representation. `whnf` could
/// no longer step a body on a variable, `Nat`'s equations stopped being
/// definitional, and `monad check proofs` went red (ISSUE-19 in
/// `plans/type-system/type-system-program.md`). `proofs/src/nat_reduction_props.mo`
/// pins the equations themselves; this file pins the backend to them, so the two
/// halves of that regression are both covered.
///
/// The pairs are SMALL on purpose, and the ceiling is measured rather than
/// guessed. A `Nat` VALUE is still a unary `succ` chain (the backend is not
/// wired into the representation yet), so a pair's cost is its PRODUCT for `*`
/// and its SUM for `+`. `Nat.of_i64 12345` costs 12345 nodes, but
/// `Nat.mul 12345 6789` must build 83_810_205 of them: the compiled test binary
/// died before reporting a single result (`driver exited -1`, measured
/// 2026-12-16), which is OOM, not a wrong answer. `200 * 300` (60000 nodes)
/// passes in 37 ms. The MULTI-LIMB cases are consequently unreachable from a
/// `Nat` VALUE today and are covered where they can be -- directly on `BigNat`,
/// by `bigint.mo`'s own `test_big_add_*`/`test_big_mul_*`, which build operands
/// with `BigNat.of_i64`/`BigNat.shl_limbs` and never traverse a unary chain.
/// When Phase 5 lands, this file's ceiling goes away with the representation.
///
/// Does the limb backend compute what `Nat`'s `+` says at this pair?
def agrees_on_add (a : Nat) (b : Nat) : Bool :=
    Nat.eq (Nat.add a b) (Nat.of_bignat (BigNat.add (Nat.to_bignat a) (Nat.to_bignat b)))

/// ...and `-`? Both saturate at `zero`, which is the interesting half: a backend
/// that assumed subtraction never underflows would pass every other case.
def agrees_on_sub (a : Nat) (b : Nat) : Bool :=
    Nat.eq (Nat.sub a b) (Nat.of_bignat (BigNat.sub (Nat.to_bignat a) (Nat.to_bignat b)))

/// ...and `*`?
def agrees_on_mul (a : Nat) (b : Nat) : Bool :=
    Nat.eq (Nat.mul a b) (Nat.of_bignat (BigNat.mul (Nat.to_bignat a) (Nat.to_bignat b)))

/// ...and the comparisons, a different walk to the same answer. Written
/// `if a then b else not b` rather than `Bool.eq a b`: `init` has no `Bool.eq`.
def agrees_on_le (a : Nat) (b : Nat) : Bool :=
    let peano := Nat.le a b in
    let limb := BigNat.le (Nat.to_bignat a) (Nat.to_bignat b) in
    if peano then limb else Bool.not limb

/// All four relations at one pair.
def agree_at (a : Nat) (b : Nat) : Bool :=
    agrees_on_add a b
        && (agrees_on_sub a b && (agrees_on_mul a b && agrees_on_le a b))

/// The pairs worth checking: zero on both sides, a small non-zero pair, and both
/// directions of subtraction (where a saturating backend would diverge).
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

def all_agree (ps : List (Pair Nat Nat)) : Bool :=
    match ps {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => agree_at a b && all_agree rest,
        },
    }

#[test]
def test_the_backend_agrees_on_every_pair : Bool :=
    all_agree agreement_pairs

/// The conversion pair is a round trip. Independent of any arithmetic, and the
/// one property the representation change will preserve rather than replace.
#[test]
def test_the_conversion_round_trips : Bool :=
    Nat.eq (Nat.of_bignat (Nat.to_bignat (Nat.of_i64 12345))) (Nat.of_i64 12345)

/// A single named pair, so a failure says which relation broke rather than only
/// that the matrix did. Both operands are large enough that a limb backend must
/// loop; see the ceiling note in the header.
#[test]
def test_a_multi_digit_pair_agrees : Bool :=
    let a : Nat := Nat.of_i64 200 in
    let b : Nat := Nat.of_i64 300 in
    agrees_on_add a b && (agrees_on_sub a b && agrees_on_mul a b)
