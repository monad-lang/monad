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

// ── Multiply and divide workers (A4.1: the x86 imul/div/idiv model) ──

/// The number of bits, as a Peano Nat (`List.length` returns I64).
def bits_len (xs : List Bool) : Nat :=
    match xs {
        List.empty => Nat.zero,
        List.cons _ t => Nat.succ (bits_len t)
    }

def bits_all_zero (xs : List Bool) : Bool :=
    match xs {
        List.empty => true,
        List.cons b t => Bool.and (Bool.not b) (bits_all_zero t)
    }

/// Exactly `n` bits: truncated or zero-padded at the HIGH end (the
/// list is little-endian, so the end is the most-significant side).
def bits_resize (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => List.empty,
        Nat.succ k => match xs {
            List.empty => List.cons false (bits_resize k List.empty),
            List.cons b t => List.cons b (bits_resize k t)
        }
    }

/// The full product, exactly len(x) + len(ys) bits wide -- wide enough
/// that no carry is ever dropped. Structural in `ys`:
/// x*y = b0*x + 2*(x*(y>>1)), and each level's sum is the exact
/// product so far, which fits the width. The multiplicand travels as a
/// `Word` (Copy) because shift-and-add reads it at every level -- an
/// affine `List Bool` parameter cannot be read twice on one path.
def mul_wide_go (x : Word) (ys : List Bool) : Word :=
    match ys {
        List.empty => word_replicate (bits_len x.bits) false,
        List.cons b yt =>
            let rest := mul_wide_go x yt in
            let w := Nat.succ (bits_len rest.bits) in
            let shifted := word_cat (word_replicate (Nat.succ Nat.zero) false) rest in
            let term := match b {
                true => word_of_bits (bits_resize w x.bits),
                false => word_replicate w false
            } in
            word_add shifted term
    }

/// `xs >= ys` on big-endian lists. The shorter input is zero-padded at
/// the FRONT (the MSB side) so the bit positions align, then the lists
/// are compared most-significant first and the first differing bit
/// decides. The lengths are measured in the same traversal that hands
/// the lists back, since an affine list cannot be walked twice on one
/// path.
def bits_ge_be (xs : List Bool) (ys : List Bool) : Bool :=
    match len_keep xs {
        Pair.pair lx xs1 => bits_ge_be_ys lx xs1 ys
    }

/// The match binders above carry an unresolved type variable, so Copy
/// cannot apply to them; the lengths continue as typed parameters (the
/// gap `motes/system` records).
def bits_ge_be_ys (lx : Nat) (xs1 : List Bool) (ys : List Bool) : Bool :=
    match len_keep ys {
        Pair.pair ly ys1 => bits_ge_be_len lx ly xs1 ys1
    }

def bits_ge_be_len (lx : Nat) (ly : Nat) (xs1 : List Bool) (ys1 : List Bool) : Bool :=
    if Nat.le ly lx then
        bits_ge_lex xs1 (pad_front (Nat.sub lx ly) ys1)
    else
        bits_ge_lex (pad_front (Nat.sub ly lx) xs1) ys1

/// The length and the list back, in one traversal.
def len_keep (xs : List Bool) : Pair Nat (List Bool) :=
    match xs {
        List.empty => Pair.pair Nat.zero List.empty,
        List.cons b t =>
            match len_keep t {
                Pair.pair n t1 => Pair.pair (Nat.succ n) (List.cons b t1)
            }
    }

/// `n` leading (most-significant) zeros in front of a big-endian list.
def pad_front (n : Nat) (xs : List Bool) : List Bool :=
    match n {
        Nat.zero => xs,
        Nat.succ k => List.cons false (pad_front k xs)
    }

/// `xs >= ys` on equal-length big-endian lists, most-significant bit
/// first; the first differing bit decides.
def bits_ge_lex (xs : List Bool) (ys : List Bool) : Bool :=
    match xs {
        List.empty => true,
        List.cons x xt => match ys {
            List.empty => true,
            List.cons y yt => if x == y then bits_ge_lex xt yt else x
        }
    }

/// `a >= b` on words, compared as big-endian bit lists.
def word_ge_be (a : Word) (b : Word) : Bool := bits_ge_be a.bits b.bits

/// `xs - ys` on little-endian lists, zero-padding the shorter input at
/// its high end; the result is as long as the longer input and no
/// borrow leaves the top (the caller guarantees xs >= ys).
def bits_sub_pad (xs : List Bool) (ys : List Bool) (borrow : Bool) : List Bool :=
    match xs {
        List.empty => List.empty,
        List.cons x xt => match ys {
            List.empty =>
                List.cons (bool_xor x borrow)
                    (bits_sub_pad xt List.empty (Bool.and (Bool.not x) borrow)),
            List.cons y yt =>
                List.cons (bool_xor (bool_xor x y) borrow)
                    (bits_sub_pad xt yt
                        (Bool.or (Bool.and (Bool.not x) (Bool.or y borrow))
                            (Bool.and y borrow)))
        }
    }

/// `xs - ys` on big-endian lists with `xs >= ys`, via the
/// little-endian `bits_sub_pad`.
def bits_sub_be (xs : List Bool) (ys : List Bool) : List Bool :=
    List.reverse (bits_sub_pad (List.reverse xs) (List.reverse ys) false)

/// Restoring division, one dividend bit per step, big-endian: shift
/// the running remainder up by the next bit, subtract the divisor when
/// it fits, and emit the quotient bit. Structural in `dividend`. The
/// divisor and the shifted remainder travel as `Word`s (Copy): each is
/// read by the compare and then again by the subtract on the same
/// path, which an affine list parameter forbids.
def divmod_be_go (dividend : List Bool) (divisor : Word)
    (rem : List Bool) (quot : List Bool) : Pair (List Bool) (List Bool) :=
    match dividend {
        List.empty => Pair.pair quot rem,
        List.cons b bt =>
            let rem1 : Word := word_of_bits (List.append rem [b]) in
            if word_ge_be rem1 divisor then
                divmod_be_go bt divisor (bits_sub_be rem1.bits divisor.bits)
                    (List.append quot [true])
            else
                divmod_be_go bt divisor rem1.bits (List.append quot [false])
    }

/// Unsigned `dividend / divisor` on big-endian lists of the same
/// width `w`; the quotient and remainder come back exactly `w` bits
/// each, big-endian. The divisor must be nonzero.
def bits_divmod_be (dividend : List Bool) (divisor : List Bool) (w : Nat) : Pair (List Bool) (List Bool) :=
    match divmod_be_go dividend (word_of_bits divisor) List.empty List.empty {
        Pair.pair q r =>
            Pair.pair q (List.reverse (bits_resize w (List.reverse r)))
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

/// The low w bits of the product, where w is the width of `x` (both
/// inputs are the same width, per the module invariant).
pub def word_mul (x : Word) (y : Word) : Word :=
    let wide := mul_wide_go x y.bits in
    word_of_bits (bits_resize (bits_len x.bits) wide.bits)

/// The full product, len(x) + len(y) bits wide -- what the multiply
/// instructions' overflow flags need.
pub def word_mul_wide (x : Word) (y : Word) : Word := mul_wide_go x y.bits

/// Unsigned `x / y` and `x % y`, each at the width of `x` (both inputs
/// are the same width). A zero divisor yields quotient zero and
/// remainder `x`, matching the natives' "a zero divisor yields 0"
/// convention; the machine models halt on divide-by-zero before
/// calling this.
pub def word_divmod (x : Word) (y : Word) : Pair Word Word :=
    let w := bits_len x.bits in
    match bits_all_zero y.bits {
        true => Pair.pair (word_replicate w false) x,
        false =>
            match bits_divmod_be (List.reverse x.bits) (List.reverse y.bits) w {
                Pair.pair q r =>
                    Pair.pair (word_of_bits (List.reverse q)) (word_of_bits (List.reverse r))
            }
    }
