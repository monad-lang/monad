/// The pure word model: a w-bit word as a little-endian list of exactly w
/// bits (b0 first = least significant), wrapped in `Word`. Every operation
/// has a body over ordinary inductive data, so equations about the model
/// reduce and can be proven -- the native `U32`/`U64` bitops are opaque and
/// laws about them do not (plans/library-ideas/pure-tls-verification.md).
///
/// INVARIANT: every word a caller passes has exactly w bits; ops truncate
/// or pad to the shorter input rather than check, so a wrong-length word
/// silently computes a wrong-length answer. A1's machine state upholds the
/// invariant by construction; A3's proofs will state it.
///
/// WHY `Word` IS `Copy`: a machine model reads a register and keeps it in
/// the file, compares an address and keeps it in memory -- read-and-keep is
/// the natural shape of every ISA semantics, and under the affine rule it
/// is only typable when the element type is `Copy` (a single traversal can
/// capture an element and rebuild the structure only if the capture may be
/// duplicated). Words are immutable bit vectors, routinely aliased, and the
/// duplicate is the same pointer rather than a deep copy -- the type is
/// Region-classified (it holds a `List`, a handle), so the alias is never
/// freed individually. This is the same argument `motes/canebrake` makes
/// for its AST nodes and `init/src/copy.mo` makes for `Nat`. The instance
/// is scoped to `Word`; `List Bool` itself stays affine.
///
/// WRAPAROUND: the final carry/borrow out of `word_add`/`word_sub` is
/// dropped, which is exactly fixed-width modular arithmetic.
///
/// The public API below is thin wrappers over private bits-level workers;
/// the workers are what the wrappers recurse through.

pub struct Word {
    bits : List Bool
}

pub instance Copy Word {
    def copy (w : Word) : Pair Word Word := Pair.pair w w
}

/// The constructor, as a def with a declared return type: a bare struct
/// literal in argument/return position can compile to garbage self-hosted
/// (AGENTS.md gotchas), and every op below builds words.
pub def word_of_bits (bits : List Bool) : Word := { bits := bits }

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

// ── Bits-level workers ────────────────────────────────────────────────

def nat_to_bits (w : Nat) (n : Nat) : List Bool :=
    match w {
        Nat.zero => List.empty,
        Nat.succ v => List.cons (nat_odd n) (nat_to_bits v (nat_half n))
    }

def bits_to_nat (bs : List Bool) : Nat :=
    match bs {
        List.empty => Nat.zero,
        List.cons b t =>
            let rest := bits_to_nat t in
            if b then Nat.succ (Nat.add rest rest) else Nat.add rest rest
    }

def bits_replicate (w : Nat) (b : Bool) : List Bool :=
    match w {
        Nat.zero => List.empty,
        Nat.succ v => List.cons b (bits_replicate v b)
    }

def bits_beq (xs : List Bool) (ys : List Bool) : Bool :=
    match xs {
        List.empty => match ys {
            List.empty => true,
            _ => false
        },
        List.cons x xt => match ys {
            List.empty => false,
            List.cons y yt => Bool.and (x == y) (bits_beq xt yt)
        }
    }

def bits_lt_msb (xs : List Bool) (ys : List Bool) : Bool :=
    match xs {
        List.empty => match ys {
            List.empty => false,
            _ => true
        },
        List.cons x xt => match ys {
            List.empty => false,
            List.cons y yt =>
                if x == y then bits_lt_msb xt yt else Bool.not x
        }
    }

def bits_lt (xs : List Bool) (ys : List Bool) : Bool :=
    bits_lt_msb (List.reverse xs) (List.reverse ys)

def bits_add_carry (xs : List Bool) (ys : List Bool) (c : Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match ys {
            List.empty => List.empty,
            List.cons y yt =>
                List.cons (bool_xor (bool_xor x y) c)
                    (bits_add_carry xt yt
                        (Bool.or (Bool.and x y) (Bool.and c (bool_xor x y))))
        }
    }

def bits_add (xs : List Bool) (ys : List Bool) : List Bool :=
    bits_add_carry xs ys false

def bits_neg_go (xs : List Bool) (c : Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt =>
            List.cons (bool_xor (Bool.not x) c)
                (bits_neg_go xt (Bool.and (Bool.not x) c))
    }

def bits_neg (xs : List Bool) : List Bool := bits_neg_go xs true

def bits_sub (xs : List Bool) (ys : List Bool) : List Bool :=
    bits_add xs (bits_neg ys)

def bits_and (xs : List Bool) (ys : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match ys {
            List.empty => List.empty,
            List.cons y yt => List.cons (Bool.and x y) (bits_and xt yt)
        }
    }

def bits_or (xs : List Bool) (ys : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match ys {
            List.empty => List.empty,
            List.cons y yt => List.cons (Bool.or x y) (bits_or xt yt)
        }
    }

def bits_xor (xs : List Bool) (ys : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match ys {
            List.empty => List.empty,
            List.cons y yt => List.cons (bool_xor x y) (bits_xor xt yt)
        }
    }

def bits_shr1 (xs : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons _ xt => List.append xt [false]
    }

def bits_shr (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => xs,
        Nat.succ k => bits_shr1 (bits_shr k xs)
    }

def bits_shl1_go (xs : List Bool) (prev : Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => List.cons prev (bits_shl1_go xt x)
    }

def bits_shl1 (xs : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => List.cons false (bits_shl1_go xt x)
    }

def bits_shl (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => xs,
        Nat.succ k => bits_shl1 (bits_shl k xs)
    }

def bits_sar1_go (xs : List Bool) (seen : Bool) : List Bool :=
    match xs {
        List.empty => [seen],
        List.cons x xt => List.cons x (bits_sar1_go xt x)
    }

def bits_sar1 (xs : List Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => bits_sar1_go xt x
    }

def bits_sar (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => xs,
        Nat.succ k => bits_sar1 (bits_sar k xs)
    }

/// The first `n` bits (the low n bits).
def bits_take (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => List.empty,
        Nat.succ k => match xs {
            List.empty => List.empty,
            List.cons x xt => List.cons x (bits_take k xt)
        }
    }

/// Everything after the first `n` bits.
def bits_drop (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => xs,
        Nat.succ k => match xs {
            List.empty => List.empty,
            List.cons _ xt => bits_drop k xt
        }
    }

/// Bit `i`, false out of range.
def bits_get (i : Nat) (xs : List Bool) : Bool :=
    match xs {
        List.empty => false,
        List.cons x xt => match i {
            Nat.zero => x,
            Nat.succ k => bits_get k xt
        }
    }

// ── Public Word API ───────────────────────────────────────────────────

/// The low w bits of `n`, least significant first. Structural in `w`;
/// each level halves `n`, so the cost is O(w * n) Peano steps -- small
/// values only, which is what the proof-facing conversions are for.
pub def nat_to_word (w : Nat) (n : Nat) : Word := word_of_bits (nat_to_bits w n)

/// The value of a word, as a Peano `Nat`. Cost is O(value) constructor
/// nodes -- small values only; the differential tests never round-trip
/// through here at full width.
pub def word_to_nat (w : Word) : Nat := bits_to_nat w.bits

/// `w` copies of `b` -- the zero word is `word_replicate w false`.
pub def word_replicate (w : Nat) (b : Bool) : Word := word_of_bits (bits_replicate w b)

/// Bitwise equality; length mismatch reads as unequal.
pub def word_beq (x : Word) (y : Word) : Bool := bits_beq x.bits y.bits

/// Unsigned less-than, compared most-significant bit first (the lists are
/// little-endian, so both are reversed first). A prefix reads as smaller.
pub def word_lt (x : Word) (y : Word) : Bool := bits_lt x.bits y.bits

/// The sign bit: the top bit of the word.
pub def word_sign (w : Word) : Bool :=
    match List.reverse w.bits {
        List.cons b _ => b,
        List.empty => false
    }

/// Signed less-than on same-width two's-complement words: when the sign
/// bits differ the negative one is smaller; when they agree, unsigned
/// order is signed order.
pub def word_slt (x : Word) (y : Word) : Bool :=
    if word_sign x == word_sign y
    then word_lt x y
    else word_sign x

/// Ripple-carry add; the carry out of the top bit is dropped (wraparound).
pub def word_add (x : Word) (y : Word) : Word := word_of_bits (bits_add x.bits y.bits)

/// Two's-complement negate, fused into one traversal: invert and add one.
pub def word_neg (x : Word) : Word := word_of_bits (bits_neg x.bits)

/// `x - y` as `x + (-y)`, wrapping at the width.
pub def word_sub (x : Word) (y : Word) : Word := word_of_bits (bits_sub x.bits y.bits)

pub def word_and (x : Word) (y : Word) : Word := word_of_bits (bits_and x.bits y.bits)

pub def word_or (x : Word) (y : Word) : Word := word_of_bits (bits_or x.bits y.bits)

pub def word_xor (x : Word) (y : Word) : Word := word_of_bits (bits_xor x.bits y.bits)

pub def word_not (x : Word) : Word := word_of_bits (List.map Bool.not x.bits)

/// Logical shift right by `n` bits.
pub def word_shr (n : Nat) (x : Word) : Word := word_of_bits (bits_shr n x.bits)

/// Logical shift left by `n` bits.
pub def word_shl (n : Nat) (x : Word) : Word := word_of_bits (bits_shl n x.bits)

/// Arithmetic shift right by `n` bits; the sign bit is the top bit.
pub def word_sar (n : Nat) (x : Word) : Word := word_of_bits (bits_sar n x.bits)

/// The low `n` bits of `x`.
pub def word_take (n : Nat) (x : Word) : Word := word_of_bits (bits_take n x.bits)

/// `x` without its low `n` bits.
pub def word_drop (n : Nat) (x : Word) : Word := word_of_bits (bits_drop n x.bits)

/// Bits `[lo, lo + n)` of `x` -- the field extractor the decoder uses.
pub def word_slice (lo : Nat) (n : Nat) (x : Word) : Word :=
    word_take n (word_drop lo x)

/// Concatenate: `lo` in the low bits, `hi` above them. Little-endian
/// append, so `word_cat a b` is `a + 2^len(a) * b`.
pub def word_cat (lo : Word) (hi : Word) : Word :=
    word_of_bits (List.append lo.bits hi.bits)

/// Bit `i` of `x`, false out of range.
pub def word_bit (i : Nat) (x : Word) : Bool := bits_get i x.bits
