/// The pure word model: a w-bit word as a little-endian `List Bool` of
/// exactly w bits (b0 first = least significant). Every operation has a
/// body over ordinary inductive data, so equations about the model reduce
/// and can be proven -- the native `U32`/`U64` bitops are opaque and laws
/// about them do not (plans/library-ideas/pure-tls-verification.md).
///
/// INVARIANT: every word a caller passes has exactly w bits; ops truncate
/// or pad to the shorter input rather than check, so a wrong-length word
/// silently computes a wrong-length answer. A1's machine state upholds the
/// invariant by construction; A3's proofs will state it.
///
/// LINEARITY: `List` is affine (no `Copy`/`Clone` instance), so each op is
/// a single traversal consuming its inputs exactly once. `mul`/`div`/`rem`
/// re-read an operand per bit and are deferred until the M extension is in
/// scope -- RV64I base (A1) has neither. See the mote.toml header.
///
/// WRAPAROUND: the final carry/borrow out of `word_add`/`word_sub` is
/// dropped, which is exactly fixed-width modular arithmetic.

/// `xor` on booleans, which `init` does not provide.
def bool_xor (a b : Bool) : Bool := if a then Bool.not b else b

/// Peano `a mod b`, structural in the dividend. A zero divisor yields 0,
/// matching the `U32`/`U64` natives ("a zero divisor yields 0").
/// `init` has no Peano div/mod (only `BigNat`'s backend version), so the
/// model carries its own.
def nat_mod (a b : Nat) : Nat :=
    match a {
        Nat.zero => Nat.zero,
        Nat.succ k => match b {
            Nat.zero => Nat.zero,
            Nat.succ _ =>
                let r := nat_mod k b in
                if Nat.eq (Nat.succ r) b then Nat.zero else Nat.succ r
        }
    }

/// Peano `a / b`, structural in the dividend; zero divisor yields 0.
def nat_div (a b : Nat) : Nat :=
    match a {
        Nat.zero => Nat.zero,
        Nat.succ k => match b {
            Nat.zero => Nat.zero,
            Nat.succ _ =>
                let r := nat_mod k b in
                if Nat.eq (Nat.succ r) b
                then Nat.succ (nat_div k b)
                else nat_div k b
        }
    }

def nat_two : Nat := Nat.succ (Nat.succ Nat.zero)

def nat_odd (n : Nat) : Bool := Nat.eq (nat_mod n nat_two) (Nat.succ Nat.zero)

def nat_half (n : Nat) : Nat := nat_div n nat_two

/// The low w bits of `n`, least significant first. Structural in `w`;
/// each level halves `n`, so the cost is O(w * n) Peano steps -- small
/// values only, which is what the proof-facing conversions are for.
pub def nat_to_word (w : Nat) (n : Nat) : List Bool :=
    match w {
        Nat.zero => List.empty,
        Nat.succ v => List.cons (nat_odd n) (nat_to_word v (nat_half n))
    }

/// The value of a word, as a Peano `Nat`. Cost is O(value) constructor
/// nodes -- small values only; the differential tests never round-trip
/// through here at full width.
pub def word_to_nat (ws : List Bool) : Nat :=
    match ws {
        List.empty => Nat.zero,
        List.cons b t =>
            let rest := word_to_nat t in
            if b then Nat.succ (Nat.add rest rest) else Nat.add rest rest
    }

/// `w` copies of `b` -- the zero word is `word_replicate w false`.
pub def word_replicate (w : Nat) (b : Bool) : List Bool :=
    match w {
        Nat.zero => List.empty,
        Nat.succ v => List.cons b (word_replicate v b)
    }

/// Bitwise equality; length mismatch reads as unequal.
pub def word_beq (xs : List Bool) (ys : List Bool) : Bool :=
    match xs {
        List.empty => match ys {
            List.empty => true,
            _ => false
        },
        List.cons x xt => match ys {
            List.empty => false,
            List.cons y yt => Bool.and (x == y) (word_beq xt yt)
        }
    }

/// Unsigned less-than, compared most-significant bit first (the lists are
/// little-endian, so both are reversed first). A prefix reads as smaller.
pub def word_lt (xs : List Bool) (ys : List Bool) : Bool :=
    word_lt_msb (List.reverse xs) (List.reverse ys)

def word_lt_msb (xs : List Bool) (ys : List Bool) : Bool :=
    match xs {
        List.empty => match ys {
            List.empty => false,
            _ => true
        },
        List.cons x xt => match ys {
            List.empty => false,
            List.cons y yt =>
                if x == y then word_lt_msb xt yt else Bool.not x
        }
    }

/// Ripple-carry add; the carry out of the top bit is dropped (wraparound).
pub def word_add (xs : List Bool) (ys : List Bool) : List Bool :=
    word_add_carry xs ys false

def word_add_carry (xs : List Bool) (ys : List Bool) (c : Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match ys {
            List.empty => List.empty,
            List.cons y yt =>
                List.cons (bool_xor (bool_xor x y) c)
                    (word_add_carry xt yt
                        (Bool.or (Bool.and x y) (Bool.and c (bool_xor x y))))
        }
    }

/// Two's-complement negate, fused into one traversal: invert and add one.
pub def word_neg (xs : List Bool) : List Bool := word_neg_go xs true

def word_neg_go (xs : List Bool) (c : Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt =>
            List.cons (bool_xor (Bool.not x) c)
                (word_neg_go xt (Bool.and (Bool.not x) c))
    }

/// `xs - ys` as `xs + (-ys)`, wrapping at the width.
pub def word_sub (xs : List Bool) (ys : List Bool) : List Bool :=
    word_add xs (word_neg ys)

pub def word_and (xs : List Bool) (ys : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match ys {
            List.empty => List.empty,
            List.cons y yt => List.cons (Bool.and x y) (word_and xt yt)
        }
    }

pub def word_or (xs : List Bool) (ys : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match ys {
            List.empty => List.empty,
            List.cons y yt => List.cons (Bool.or x y) (word_or xt yt)
        }
    }

pub def word_xor (xs : List Bool) (ys : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match ys {
            List.empty => List.empty,
            List.cons y yt => List.cons (bool_xor x y) (word_xor xt yt)
        }
    }

pub def word_not (xs : List Bool) : List Bool := List.map Bool.not xs

/// Logical shift right by one: drop the low bit, pad a zero at the top.
def word_shr1 (xs : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons _ xt => List.append xt [false]
    }

/// Logical shift right by `n` bits, iterated from `word_shr1`.
pub def word_shr (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => xs,
        Nat.succ k => word_shr1 (word_shr k xs)
    }

/// Logical shift left by one: pad a zero at the bottom, drop the top bit.
/// Single traversal emitting each bit as its successor's predecessor.
def word_shl1_go (xs : List Bool) (prev : Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => List.cons prev (word_shl1_go xt x)
    }

def word_shl1 (xs : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => List.cons false (word_shl1_go xt x)
    }

/// Logical shift left by `n` bits.
pub def word_shl (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => xs,
        Nat.succ k => word_shl1 (word_shl k xs)
    }

/// Arithmetic shift right by one: drop the low bit, replicate the sign.
def word_sar1_go (xs : List Bool) (seen : Bool) : List Bool :=
    match xs {
        List.empty => [seen],
        List.cons x xt => List.cons x (word_sar1_go xt x)
    }

def word_sar1 (xs : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => word_sar1_go xt x
    }

/// Arithmetic shift right by `n` bits; the sign bit is the top bit.
pub def word_sar (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => xs,
        Nat.succ k => word_sar1 (word_sar k xs)
    }
