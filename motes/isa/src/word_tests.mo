/// Tests for the pure word model (`src/word.mo`).
///
/// Two kinds, deliberately kept apart:
///   - DIFFERENTIAL: the model against the opaque `U32` natives, bit for
///     bit, over a small vector set. This is the trusted boundary -- the
///     only file in the mote that touches a native -- and it is what backs
///     the ledger's "differential" rows in docs/src/verification.md.
///   - CONCRETE LAWS: model-internal equations on small Peano values
///     (commutativity, cancellation, wraparound). Computable Bool tests
///     today; A3 restates them as `Path` theorems once the captured-motive
///     hole (plans/implementations/elim-captured-motive-skips-arms.md) is
///     fixed.
///
/// NOT re-exported by `lib.mo`: a `#[test]` inside a hub-re-exported file
/// is undiscoverable (AGENTS.md).
///
/// Shift amounts stay below 64: the two hosts' out-of-range shift
/// semantics are suspected to diverge (unmeasured), and the model's
/// iterate-to-zero answer is only meaningful in range.

use lib::word {
    Word, word_of_bits,
    nat_to_word, word_to_nat, word_replicate,
    word_beq, word_lt,
    word_add, word_sub, word_neg,
    word_and, word_or, word_xor, word_not,
    word_shl, word_shr, word_sar, word_cat,
    word_mul, word_mul_wide, word_divmod, word_take, word_drop,
}

/// The width under test.
def w32 : Nat := Nat.of_i64 32

/// The trusted boundary: native `U32` -> model bits, via the opaque
/// natives. Deliberately HERE and not in `word.mo`, which stays pure.
def u32_to_word (w : Nat) (x : U32) : Word :=
    word_of_bits (u32_to_bits w x)

def u32_to_bits (w : Nat) (x : U32) : List Bool :=
    match w {
        Nat.zero => List.empty,
        Nat.succ v =>
            List.cons (U32.beq (U32.and x 1u32) 1u32) (u32_to_bits v (U32.shr x 1u32))
    }

/// Small values only: the model's Peano conversions cost O(value), and
/// the differential point is bit-level agreement, not bignum throughput.
def vectors : List (Pair U32 U32) := [
    Pair.pair 0u32 0u32, Pair.pair 0u32 1u32, Pair.pair 1u32 0u32,
    Pair.pair 1u32 1u32, Pair.pair 2u32 3u32, Pair.pair 5u32 7u32,
    Pair.pair 13u32 21u32, Pair.pair 55u32 89u32, Pair.pair 144u32 233u32,
    Pair.pair 255u32 255u32, Pair.pair 255u32 1u32, Pair.pair 17u32 34u32,
]

/// One vector, one op. The comparison lives in a def whose parameters
/// carry the declared `U32` type: a match-pattern binder gets an
/// unresolved type variable from the affine walk, so `Copy U32` cannot
/// apply to it and reading it twice is an error (the gap `motes/system`'s
/// mote.toml records). Parameters do not have that problem.
def add_agrees (a b : U32) : Bool :=
    word_beq (word_add (u32_to_word w32 a) (u32_to_word w32 b))
        (u32_to_word w32 (U32.add a b))

def sub_agrees (a b : U32) : Bool :=
    word_beq (word_sub (u32_to_word w32 a) (u32_to_word w32 b))
        (u32_to_word w32 (U32.sub a b))

def and_agrees (a b : U32) : Bool :=
    word_beq (word_and (u32_to_word w32 a) (u32_to_word w32 b))
        (u32_to_word w32 (U32.and a b))

def or_agrees (a b : U32) : Bool :=
    word_beq (word_or (u32_to_word w32 a) (u32_to_word w32 b))
        (u32_to_word w32 (U32.or a b))

def xor_agrees (a b : U32) : Bool :=
    word_beq (word_xor (u32_to_word w32 a) (u32_to_word w32 b))
        (u32_to_word w32 (U32.xor a b))

def not_agrees (a : U32) : Bool :=
    word_beq (word_not (u32_to_word w32 a)) (u32_to_word w32 (U32.not a))

def beq_agrees (a b : U32) : Bool :=
    (word_beq (u32_to_word w32 a) (u32_to_word w32 b)) == (U32.beq a b)

def lt_agrees (a b : U32) : Bool :=
    (word_lt (u32_to_word w32 a) (u32_to_word w32 b)) == (U32.lt a b)

def check_add (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (add_agrees a b) (check_add rest)
        }
    }

def check_sub (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (sub_agrees a b) (check_sub rest)
        }
    }

def check_and (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (and_agrees a b) (check_and rest)
        }
    }

def check_or (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (or_agrees a b) (check_or rest)
        }
    }

def check_xor (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (xor_agrees a b) (check_xor rest)
        }
    }

def check_not (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a _ => Bool.and (not_agrees a) (check_not rest)
        }
    }

def check_beq (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (beq_agrees a b) (check_beq rest)
        }
    }

def check_lt (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (lt_agrees a b) (check_lt rest)
        }
    }

// ── Differential tests ────────────────────────────────────────────────

#[test]
def test_word_add_matches_u32 : Bool := check_add vectors

#[test]
def test_word_sub_matches_u32 : Bool := check_sub vectors

#[test]
def test_word_and_matches_u32 : Bool := check_and vectors

#[test]
def test_word_or_matches_u32 : Bool := check_or vectors

#[test]
def test_word_xor_matches_u32 : Bool := check_xor vectors

#[test]
def test_word_not_matches_u32 : Bool := check_not vectors

#[test]
def test_word_beq_matches_u32 : Bool := check_beq vectors

#[test]
def test_word_lt_matches_u32 : Bool := check_lt vectors

#[test]
def test_word_shl_matches_u32 : Bool :=
    (word_beq (word_shl (Nat.of_i64 0) (u32_to_word w32 5u32))
        (u32_to_word w32 (U32.shl 5u32 0u32)))
    && (word_beq (word_shl (Nat.of_i64 1) (u32_to_word w32 5u32))
        (u32_to_word w32 (U32.shl 5u32 1u32)))
    && (word_beq (word_shl (Nat.of_i64 3) (u32_to_word w32 5u32))
        (u32_to_word w32 (U32.shl 5u32 3u32)))
    && (word_beq (word_shl (Nat.of_i64 5) (u32_to_word w32 255u32))
        (u32_to_word w32 (U32.shl 255u32 5u32)))
    && (word_beq (word_shl (Nat.of_i64 32) (u32_to_word w32 7u32))
        (u32_to_word w32 (U32.shl 7u32 32u32)))

#[test]
def test_word_shr_matches_u32 : Bool :=
    (word_beq (word_shr (Nat.of_i64 0) (u32_to_word w32 5u32))
        (u32_to_word w32 (U32.shr 5u32 0u32)))
    && (word_beq (word_shr (Nat.of_i64 1) (u32_to_word w32 5u32))
        (u32_to_word w32 (U32.shr 5u32 1u32)))
    && (word_beq (word_shr (Nat.of_i64 3) (u32_to_word w32 255u32))
        (u32_to_word w32 (U32.shr 255u32 3u32)))
    && (word_beq (word_shr (Nat.of_i64 32) (u32_to_word w32 7u32))
        (u32_to_word w32 (U32.shr 7u32 32u32)))

// ── Concrete model laws (small Peano values) ─────────────────────────

#[test]
def test_word_add_commutes_on_small_values : Bool :=
    word_beq (word_add (nat_to_word w32 5) (nat_to_word w32 7))
        (word_add (nat_to_word w32 7) (nat_to_word w32 5))

#[test]
def test_word_add_zero_identity : Bool :=
    word_beq (word_add (nat_to_word w32 0) (nat_to_word w32 11)) (nat_to_word w32 11)

#[test]
def test_word_sub_cancels_add : Bool :=
    word_beq (word_sub (word_add (nat_to_word w32 5) (nat_to_word w32 7)) (nat_to_word w32 7))
        (nat_to_word w32 5)

#[test]
def test_word_xor_self_inverse : Bool :=
    word_beq (word_xor (word_xor (nat_to_word w32 9) (nat_to_word w32 4)) (nat_to_word w32 4))
        (nat_to_word w32 9)

#[test]
def test_word_neg_cancels_add : Bool :=
    word_beq (word_add (nat_to_word w32 5) (word_neg (nat_to_word w32 5)))
        (word_replicate w32 false)

#[test]
def test_word_to_nat_round_trip : Bool :=
    Nat.eq (word_to_nat (nat_to_word w32 13)) (Nat.of_i64 13)

/// Bit 31 set: 2^31 as a 32-bit word. `Word` is `Copy`, so a nullary def
/// may hand it out (P12 bars only linear returns).
def top_bit : Word :=
    word_cat (word_replicate (Nat.of_i64 31) false) (word_of_bits [true])

/// 2^31 + 2^31 wraps to 0 at width 32.
#[test]
def test_word_add_wraps_at_width : Bool :=
    word_beq (word_add top_bit top_bit) (word_replicate w32 false)

/// 0 - 1 wraps to all ones.
#[test]
def test_word_sub_wraps_at_width : Bool :=
    word_beq (word_sub (word_replicate w32 false) (nat_to_word w32 1))
        (word_replicate w32 true)

/// Arithmetic shift replicates the sign bit (the top bit).
#[test]
def test_word_sar_sign_extends : Bool :=
    word_beq (word_sar (Nat.of_i64 1) top_bit)
        (word_cat (word_replicate (Nat.of_i64 30) false) (word_of_bits [true, true]))

/// On non-negative values arithmetic and logical shift right agree.
#[test]
def test_word_sar_matches_shr_on_nonnegative : Bool :=
    (Nat.eq (word_to_nat (word_sar (Nat.of_i64 1) (nat_to_word w32 6))) (Nat.of_i64 3))
    && (Nat.eq (word_to_nat (word_sar (Nat.of_i64 2) (nat_to_word w32 6))) (Nat.of_i64 1))

// ── Multiply and divide (A4.1: the x86 imul/div/idiv model) ──────────

def mul_agrees (a b : U32) : Bool :=
    word_beq (word_mul (u32_to_word w32 a) (u32_to_word w32 b))
        (u32_to_word w32 (U32.mul a b))

def div_agrees (a b : U32) : Bool :=
    match word_divmod (u32_to_word w32 a) (u32_to_word w32 b) {
        Pair.pair q _ => word_beq q (u32_to_word w32 (U32.div a b))
    }

def rem_agrees (a b : U32) : Bool :=
    match word_divmod (u32_to_word w32 a) (u32_to_word w32 b) {
        Pair.pair _ r => word_beq r (u32_to_word w32 (U32.rem a b))
    }

/// Nonzero divisors only: the model's zero-divisor remainder is `x`
/// while the native's is 0 (both quotients are 0, checked separately).
/// Small values only -- the Peano conversions cost O(value).
def nz_vectors : List (Pair U32 U32) := [
    Pair.pair 0u32 1u32, Pair.pair 1u32 1u32, Pair.pair 2u32 3u32,
    Pair.pair 5u32 7u32, Pair.pair 13u32 21u32, Pair.pair 55u32 89u32,
    Pair.pair 144u32 233u32, Pair.pair 255u32 255u32, Pair.pair 255u32 1u32,
    Pair.pair 17u32 34u32, Pair.pair 200u32 7u32, Pair.pair 255u32 16u32,
]

def check_mul (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (mul_agrees a b) (check_mul rest)
        }
    }

def check_div (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (div_agrees a b) (check_div rest)
        }
    }

def check_rem (vs : List (Pair U32 U32)) : Bool :=
    match vs {
        List.empty => true,
        List.cons p rest => match p {
            Pair.pair a b => Bool.and (rem_agrees a b) (check_rem rest)
        }
    }

#[test]
def test_word_mul_matches_native : Bool := check_mul vectors

#[test]
def test_word_div_matches_native : Bool := check_div vectors

#[test]
def test_word_rem_matches_native : Bool := check_rem nz_vectors

/// A zero divisor yields quotient zero, matching the natives.
#[test]
def test_word_divmod_zero_divisor : Bool :=
    match word_divmod (u32_to_word w32 7u32) (u32_to_word w32 0u32) {
        Pair.pair q r =>
            Bool.and (word_beq q (word_replicate w32 false))
                (word_beq r (u32_to_word w32 7u32))
    }

/// The wide product keeps the high half: 2^4 * 2^4 = 2^8 at width 8,
/// whose low 8 bits are 0 and whose high 8 bits are 1. (Width 8 keeps
/// the Peano conversions cheap.)
#[test]
def test_word_mul_wide_keeps_high_half : Bool :=
    let w8 : Nat := Nat.of_i64 8 in
    let a : Word := nat_to_word w8 (Nat.of_i64 16) in
    let wide : Word := word_mul_wide a a in
    Bool.and (word_beq (word_take w8 wide) (word_replicate w8 false))
        (word_beq (word_drop w8 wide) (nat_to_word w8 (Nat.of_i64 1)))
