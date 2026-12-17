/// `BigNat` -- `Nat`'s efficient BACKEND: arbitrary-precision arithmetic in pure
/// Monad.
///
/// ## Why this exists
///
/// `Nat` is unary Peano (`zero | succ n`). That is the right *type* -- it is
/// what makes `Vec (len : Nat) A` and `Lt` work, and what a `match` on an
/// index means -- and its Peano BODIES are the definition: they step on a
/// variable, which is what makes `Nat`'s equations definitional and the
/// inductions in `proofs/src/nat.mo` work. What unary Peano is wrong for is the
/// *representation*: `Nat.of_i64 1000` allocates a thousand constructor nodes,
/// and `Nat.add` walks all of them.
///
/// This module is that representation's arithmetic engine, written in Monad
/// rather than in Rust or C: the same numbers over `U64` limbs.
/// `plans/implementations/efficient-nat-string-bytearray.md` Phase 5 wires it in
/// as `Nat`'s runtime representation (`#[repr(BigNat)]`), at which point a `Nat`
/// VALUE stops being a `succ` chain and these operations stop being a separate
/// code path.
///
/// **It is not an alternative `Nat`, and nothing here should ever be used to
/// REDEFINE a `Nat` operation's body.** Doing that from 2026-12-11 to 2026-12-16
/// (`Nat.add a b := nat_of_big (BigNat.add (nat_to_big a) (nat_to_big b))`) made
/// every `Nat` equation about a variable stop being definitional, because a
/// delegating body cannot step on a variable, and `monad check proofs` went red;
/// ISSUE-19. Backend substitution belongs in the representation, never in a
/// definition. `init/src/nat_backend_tests.mo` holds this module to the
/// definition.
///
/// ## Why pure Monad and not a `#[repr]` annotation
///
/// `plans/implementations/efficient-nat-string-bytearray.md` proposes a
/// `#[repr(BigInt)]`/`#[compact]` framework whose storage is a Rust
/// `num_bigint::BigInt`. That serves the interpreter only: the compiled
/// backend is C and the self-hosted compiler is Monad, so neither can call
/// it. Building the arithmetic in Monad over the `U64` natives that already
/// exist needs **no new framework, no new C, and no new native** -- every
/// primitive below is already declared in `init/src/number.mo`.
///
/// ## Representation
///
/// Little-endian `U64` limbs: limb 0 is the least significant. The
/// representation is CANONICAL -- no high-order zero limbs, and zero itself
/// is the empty list -- so `beq` on two `BigNat`s is `cmp` == 0 and no
/// operation has to reason about trailing zeros.
///
/// Limbs are a `List U64` rather than an `Array`, for two reasons. `init`
/// may not depend on `std` (`Array` lives in `std/src/array.mo`), and a
/// persistent list is what the `Copy` discipline wants anyway: a limb list
/// can be shared between two numbers without either owning it.
///
/// ## The one limitation
///
/// `to_i64` saturates rather than failing, and `of_i64` treats a negative
/// input as zero. A bignum cannot be narrowed without a decision about
/// truncation versus error, and every current caller (a `Nat` index, a
/// `Nat.to_i64`) wants the saturating answer that `Nat.of_i64` already
/// gives for a negative literal (`init/src/number.mo:815`). Overflow is
/// therefore a clamp, never a wrap -- the same rule `Nat.sub` uses to
/// saturate at zero.
pub struct BigNat {
    limbs : List U64
}

/// The zero value. The empty limb list IS zero, which is what keeps
/// `beq`/`cmp` trivial and every loop's base case free.
pub def BigNat.zero : BigNat := BigNat.mk List.empty

/// One limb, as a number. Used everywhere a carry or a small operand is
/// lifted into the general shape.
def big_of_limb (l : U64) : BigNat :=
    if U64.beq l 0u64 then BigNat.zero else BigNat.mk [l]

// ── Normalization ───────────────────────────────────────────────────
//
// Every constructor above and below goes through `big_norm`, so the
// invariant ("no high-order zero limbs") holds by construction.

/// Drop leading zero limbs from a MOST-significant-first list.
def big_strip (limbs : List U64) : List U64 :=
    match limbs {
        List.empty => List.empty,
        List.cons h t =>
            if U64.beq h 0u64 then big_strip t else List.cons h t,
    }

/// The canonical form of a LITTLE-ENDIAN limb list: reverse to
/// most-significant-first, drop the high zero limbs, reverse back.
///
/// The earlier version reversed and stripped in one walk, which consumed
/// the HIGH end first and then rebuilt the list with cons -- dropping the
/// significant limb instead of the trailing zero and turning `2^64` into
/// `1`. Strip and reverse have to be two separate passes.
def big_norm (limbs : List U64) : BigNat :=
    BigNat.mk (List.reverse (big_strip (List.reverse limbs)))

// ── Inspection ──────────────────────────────────────────────────────

/// The number of significant limbs: 0 for zero, more otherwise. This is
/// the bignum analogue of a digit count and the first question `cmp` and
/// `sub` both ask.
#[terminating rest]
def big_limb_count_go (n : I64) (rest : List U64) : I64 :=
    match rest {
        List.empty => n,
        List.cons _ tl => big_limb_count_go (I64.add n 1) tl,
    }

pub def BigNat.limb_count (x : BigNat) : I64 :=
    match x { BigNat.mk limbs => big_limb_count_go 0 limbs }

pub def BigNat.is_zero (x : BigNat) : Bool :=
    I64.beq (BigNat.limb_count x) 0

// ── Construction from / projection to the machine word ──────────────

/// Lift an `I64` into a `BigNat`. O(1): one limb. This is the operation
/// that makes `Nat.of_i64` cheap; today it walks a `succ` chain of `n`
/// nodes (`init/src/number.mo:823`). A negative input is zero, matching
/// that function's clamp.
pub def BigNat.of_i64 (n : I64) : BigNat :=
    if I64.lt n 0 then BigNat.zero else big_of_limb (I64.to_u64 n)

/// Narrow back to an `I64`, saturating. A value that fits in 63 bits
/// (so that it is a non-negative `I64`) comes back exact; anything
/// larger is `I64`'s maximum. Callers that need the low bits regardless
/// use `BigNat.limb`-level access instead.
pub def BigNat.to_i64 (x : BigNat) : I64 :=
    match x {
        BigNat.mk limbs =>
            match limbs {
                List.empty => 0,
                List.cons l tl =>
                    if List.is_empty tl
                    then U64.to_i64 l
                    else 0x7FFFFFFFFFFFFFFF,
            },
    }

// ── Comparison ──────────────────────────────────────────────────────

/// The canonical little-endian limb list of a value: what `big_norm`
/// produces, exposed for the comparisons below.
def big_canon (limbs : List U64) : List U64 :=
    List.reverse (big_strip (List.reverse limbs))

/// Compare two MOST-significant-first limb lists of EQUAL length.
def big_cmp_be (a : List U64) (b : List U64) : I64 :=
    match a {
        List.empty => 0,
        List.cons ah at =>
            match b {
                List.empty => 0,
                List.cons bh bt =>
                    if U64.lt ah bh
                    then I64.sub 0 1
                    else if U64.gt ah bh
                    then 1
                    else big_cmp_be at bt,
            },
    }

/// Negative one, zero or one as `lt`, `eq`, `gt`. Both operands are first
/// canonicalized (which strips high zero limbs), then compared by length
/// -- a longer limb list is a larger number -- and finally limb by limb
/// from the most significant. Canonicalizing first is what makes
/// `[7]` and `[7, 0]` compare equal: they denote the same number.
pub def BigNat.cmp (a : BigNat) (b : BigNat) : I64 :=
    match a {
        BigNat.mk xa => match b {
            BigNat.mk xb =>
                let la := big_canon xa in
                let lb := big_canon xb in
                let na := big_limb_count_go 0 la in
                let nb := big_limb_count_go 0 lb in
                if I64.lt na nb
                then I64.sub 0 1
                else if I64.gt na nb
                then 1
                else big_cmp_be (List.reverse la) (List.reverse lb),
        },
    }

pub def BigNat.eq (a : BigNat) (b : BigNat) : Bool :=
    I64.beq (BigNat.cmp a b) 0

pub def BigNat.lt (a : BigNat) (b : BigNat) : Bool :=
    I64.lt (BigNat.cmp a b) 0

pub def BigNat.le (a : BigNat) (b : BigNat) : Bool :=
    Bool.not (I64.gt (BigNat.cmp a b) 0)

pub def BigNat.gt (a : BigNat) (b : BigNat) : Bool :=
    I64.gt (BigNat.cmp a b) 0

pub def BigNat.ge (a : BigNat) (b : BigNat) : Bool :=
    Bool.not (I64.lt (BigNat.cmp a b) 0)

// ── Addition ────────────────────────────────────────────────────────
//
// The carry is `sum < a` (`U64.mul`/`add` wrap), which is the portable way
// to detect overflow without a 128-bit type. `U64` is `Copy`, so `a` and
// `b` may each be used twice here.

/// The portable way to widen a product without a 128-bit type: split both
/// operands into 32-bit halves, where every partial product fits exactly in
/// a `U64`, and recombine. Returns `(high, low)` of `a * b`.
def u64_mul_wide (a : U64) (b : U64) : Pair U64 U64 :=
    let mask : U64 := 0xFFFFFFFFu64 in
    let a0 := U64.and a mask in
    let a1 := U64.shr a 32u64 in
    let b0 := U64.and b mask in
    let b1 := U64.shr b 32u64 in
    let p00 := U64.mul a0 b0 in
    let p01 := U64.mul a0 b1 in
    let p10 := U64.mul a1 b0 in
    let p11 := U64.mul a1 b1 in
    // mid = p01 + p10 + (p00 >> 32); its low 32 bits are the low half's
    // high word, its high part carries into `hi`.
    let mid1 := U64.add p01 p10 in
    let mid_c := if U64.lt mid1 p01 then U64.shl 1u64 32u64 else 0u64 in
    let mid2 := U64.add mid1 (U64.shr p00 32u64) in
    let mid2_c := if U64.lt mid2 mid1 then 1u64 else 0u64 in
    let lo := U64.or (U64.shl (U64.and mid2 mask) 32u64) (U64.and p00 mask) in
    let hi := U64.add p11 (U64.add (U64.shr mid2 32u64)
        (U64.add (U64.mul mid_c (U64.shl 1u64 32u64)) mid2_c)) in
    Pair.pair hi lo

def big_add_go (a : List U64) (b : List U64) (carry : U64) (acc : List U64) : List U64 :=
    match a {
        List.empty => big_add_b_only b carry acc,
        List.cons ah at =>
            match b {
                List.empty => big_add_a_tail (List.cons ah at) carry acc,
                List.cons bh bt =>
                    let s1 := U64.add ah bh in
                    let c1 := if U64.lt s1 ah then 1u64 else 0u64 in
                    let s2 := U64.add s1 carry in
                    let c2 := if U64.lt s2 s1 then 1u64 else 0u64 in
                    big_add_go at bt (U64.add c1 c2) (List.cons s2 acc),
            },
    }

/// `a` still has limbs and `b` is spent: ripple the carry through `a`.
/// The accumulator is MOST-significant-first, so consing each computed limb
/// as we ascend leaves the final carry at the front, which is where the
/// highest limb belongs.
def big_add_a_tail (a : List U64) (carry : U64) (acc : List U64) : List U64 :=
    match a {
        List.empty => if U64.beq carry 0u64 then acc else List.cons carry acc,
        List.cons ah at =>
            let s := U64.add ah carry in
            let c := if U64.lt s ah then 1u64 else 0u64 in
            big_add_a_tail at c (List.cons s acc),
    }

/// The same for `b` when `a` is spent. Split out so every recursion above
/// is structural in `a`.
def big_add_b_only (b : List U64) (carry : U64) (acc : List U64) : List U64 :=
    match b {
        List.empty => if U64.beq carry 0u64 then acc else List.cons carry acc,
        List.cons bh bt =>
            let s := U64.add bh carry in
            let c := if U64.lt s bh then 1u64 else 0u64 in
            big_add_b_only bt c (List.cons s acc),
    }

pub def BigNat.add (a : BigNat) (b : BigNat) : BigNat :=
    match a {
        BigNat.mk la => match b {
            BigNat.mk lb => big_norm (List.reverse (big_add_go la lb 0u64 List.empty)),
        },
    }

// ── Subtraction (saturating at zero) ────────────────────────────────
//
// Saturating is the semantics `Nat.sub` already has (`init/src/prelude.mo`
// :561 returns `zero` when the subtrahend is larger), so a `Nat` wired to
// this keeps its current behaviour.

def big_sub_go (a : List U64) (b : List U64) (borrow : U64) (acc : List U64) : List U64 :=
    match a {
        // `a` is exhausted. A borrow still owed here would mean `a < b`,
        // which `BigNat.sub` has already excluded, so this is only a
        // safety net.
        List.empty => acc,
        List.cons ah at =>
            match b {
                // `a` still has limbs and `b` is exhausted: the borrow may
                // still ripple, so keep walking `a` alone.
                List.empty => big_sub_a_tail (List.cons ah at) borrow acc,
                List.cons bh bt =>
                    let d1 := U64.sub ah bh in
                    let b1 := if U64.lt ah bh then 1u64 else 0u64 in
                    let d := U64.sub d1 borrow in
                    let b2 := if U64.lt d1 borrow then 1u64 else 0u64 in
                    big_sub_go at bt (U64.add b1 b2) (List.cons d acc),
            },
    }

/// Propagate a borrow through the remaining limbs of `a`, with `b` spent.
/// Split out so `big_sub_go`'s own recursion stays structural in `a`.
def big_sub_a_tail (a : List U64) (borrow : U64) (acc : List U64) : List U64 :=
    match a {
        List.empty => acc,
        List.cons ah at =>
            if U64.beq borrow 0u64
            then big_sub_a_tail at 0u64 (List.cons ah acc)
            else
                let d := U64.sub ah borrow in
                let b := if U64.lt ah borrow then 1u64 else 0u64 in
                big_sub_a_tail at b (List.cons d acc),
    }

/// `a - b` where `a >= b`. The guard is `BigNat.sub`'s; this is the
/// limb-level core.
def BigNat.sub (a : BigNat) (b : BigNat) : BigNat :=
    let c := BigNat.cmp a b in
    if I64.lt c 0
    then BigNat.zero
    else match a {
        // `big_sub_go` conses while ascending, so its accumulator comes out
        // MOST-significant-first; `big_norm` takes little-endian.
        BigNat.mk la => match b {
            BigNat.mk lb => big_norm (List.reverse (big_sub_go la lb 0u64 List.empty)),
        },
    }

// ── Multiplication by the machine word ──────────────────────────────

/// `x * m` for one limb `m`. Walks `limbs` least-significant first and
/// conses each product limb, so the accumulator comes out MOST-significant
/// first; `big_mul_small` reverses it back.
def big_mul_small_rev (limbs : List U64) (m : U64) (carry : U64) (acc : List U64) : List U64 :=
    match limbs {
        List.empty => if U64.beq carry 0u64 then acc else List.cons carry acc,
        List.cons l tl =>
            match u64_mul_wide l m {
                Pair.pair hi lo =>
                    let lo2 := U64.add lo carry in
                    let c := if U64.lt lo2 carry then 1u64 else 0u64 in
                    big_mul_small_rev tl m (U64.add hi c) (List.cons lo2 acc),
            },
    }

/// `x * m` for one limb `m`, little-endian in and out.
def big_mul_small_le (limbs : List U64) (m : U64) : List U64 :=
    List.reverse (big_mul_small_rev limbs m 0u64 List.empty)

/// Multiply a LITTLE-ENDIAN limb list by a single limb.
pub def BigNat.mul_small (x : BigNat) (m : U64) : BigNat :=
    if U64.beq m 0u64
    then BigNat.zero
    else match x {
        BigNat.mk limbs => big_norm (big_mul_small_le limbs m),
    }

/// `n` zero limbs.
#[partial]
def big_zeros (n : I64) (acc : List U64) : List U64 :=
    if I64.lt n 1 then acc else big_zeros (I64.sub n 1) (List.cons 0u64 acc)

/// `x * 2^(64*n)` for a LITTLE-ENDIAN list: prepend `n` zero limbs.
///
/// Appending them is what makes the orientation work. Consing zeros onto
/// the FRONT while walking gives the high limbs first (which is how this
/// used to be written, and it turned 2^64 into 1). Reversing, appending
/// the zeros at the low end of the reversed list, and reversing back puts
/// them where they belong: below the value.
def big_shift_le (limbs : List U64) (n : I64) : List U64 :=
    List.reverse (List.append (List.reverse limbs) (big_zeros n List.empty))

/// `y + x * 2^(64*shift)`, little-endian in and out.
/// `big_add_go` returns most-significant first, so the result is reversed.
def big_add_shifted_le (y : List U64) (x : List U64) (shift : I64) : List U64 :=
    List.reverse (big_add_go y (big_shift_le x shift) 0u64 List.empty)

/// Schoolbook multiply. Walks `b`'s limbs little-endian; each partial
/// product is a single-limb multiply of the whole of `a`, shifted up by
/// the position of that limb in `b`, and added into the accumulator.
#[terminating b]
def big_mul_go (acc : List U64) (a : List U64) (b : List U64) (shift : I64) : List U64 :=
    match b {
        List.empty => acc,
        List.cons m bt =>
            // `a` is used twice per step (scale it, then carry it to the next
            // row) and a `List` has no `Copy` instance, so duplicate it once,
            // visibly, with `Clone`.
            match Clone.clone a {
                Pair.pair a_scaled a_next =>
                    let part := big_mul_small_le a_scaled m in
                    big_mul_go (big_add_shifted_le acc part shift) a_next bt
                        (I64.add shift 1),
            },
    }

pub def BigNat.mul (a : BigNat) (b : BigNat) : BigNat :=
    match a {
        BigNat.mk la => match b {
            BigNat.mk lb => big_norm (big_mul_go List.empty la lb 0),
        },
    }

// ── Shift left by whole limbs ───────────────────────────────────────

/// `x * 2^(64*bits)`: prepend `bits` zero limbs.
pub def BigNat.shl_limbs (x : BigNat) (bits : I64) : BigNat :=
    if Bool.not (I64.gt bits 0) then x
    else match x {
        BigNat.mk limbs => big_norm (big_shift_le limbs bits),
    }

// ── Decimal text ────────────────────────────────────────────────────
//
// Repeated division by 10^18 (the largest power of ten in a limb) is the
// fast route, but division is not landed yet (`plans`: Knuth D), so the
// text conversion below works by repeated multiplication by ten and digit
// extraction -- O(digits) per step, exact, and independent of division.

/// A decimal digit as a `U64`.
def big_digit (n : I64) : U64 := I64.to_u64 n

/// `x * 10 + d`. Built from the already-tested multiply-by-one-limb and a
/// limb addition rather than a bespoke loop: a hand-rolled version got the
/// digit's position wrong (it added `d` after the carry had already
/// consumed the limb, so `"123"` read as `1+2+3`).
pub def BigNat.mul10_add (x : BigNat) (d : U64) : BigNat :=
    BigNat.add (BigNat.mul_small x 10u64) (big_of_limb d)

// ── Division by an arbitrary BigNat ────────────────────────────────
//
// Binary long division over bits: walk the dividend's bits from the most
// significant down, holding a partial remainder. The invariant `r < d` is
// re-established at every step, so `2r + bit <= 2d - 1` and ONE comparison
// plus one subtraction decides each quotient bit. That is why this needs no
// quotient-digit estimate and no multiply-back correction: Knuth's
// algorithm D exists to squeeze more than one bit out of each estimate, and
// it pays for that with the D3 fixup step and its rare-take branch. Doing
// one bit at a time is simpler to get right and, for the sizes this is
// reached at, fast enough; `big_divmod_small` already covers the common
// divisor-below-2^32 case in one pass per limb.
//
// Both recursion inputs are read once per iteration and then threaded on,
// so each is a borrow plus one move -- the same `(x)`
// pattern `big_mul_go` uses.

/// The limb at little-endian index `i`, or zero past the top.
def big_limb_at (limbs : List U64) (i : I64) : U64 :=
    match limbs {
        List.empty => 0u64,
        List.cons h t => if I64.beq i 0 then h else big_limb_at t (I64.sub i 1),
    }

/// Bit `bi` (0 = least significant) of a little-endian limb list.
def big_bit_at (limbs : List U64) (bi : I64) : U64 :=
    U64.and (U64.shr (big_limb_at limbs (I64.div bi 64)) (I64.to_u64 (I64.mod bi 64))) 1u64

/// `r * 2 + bit`. Used for both the running remainder and the quotient, so
/// every step needs no bit-level shift, only multiply-by-two and add.
def big_double_add (r : BigNat) (bit : U64) : BigNat :=
    BigNat.add (BigNat.mul_small r 2u64) (big_of_limb bit)

/// The bit loop. `bi` counts DOWN from the dividend's top bit, so the
/// dividend, the quotient and the remainder are all read high-to-low.
#[partial]
def big_divmod_bits (a : BigNat) (d : BigNat) (bi : I64) (q : BigNat) (r : BigNat)
    : Pair BigNat BigNat :=
    if I64.lt bi 0
    then Pair.pair q r
    else
        let dl := (d) in
        match a {
            BigNat.mk la =>
                let bit := big_bit_at la bi in
                let r2 := big_double_add r bit in
                if BigNat.lt r2 dl
                then big_divmod_bits a d (I64.sub bi 1) (big_double_add q 0u64) r2
                else big_divmod_bits a d (I64.sub bi 1) (big_double_add q 1u64) (BigNat.sub r2 dl),
        }

/// Quotient and remainder of `a / b`, as `Pair quotient remainder`.
///
/// A zero divisor is undefined; it returns `Pair BigNat.zero a` so the
/// operation stays total (quotient zero, remainder the dividend) rather
/// than raising or dividing the result by nothing.
pub def BigNat.divmod (a : BigNat) (b : BigNat) : Pair BigNat BigNat :=
    if BigNat.is_zero b
    then Pair.pair BigNat.zero a
    else big_divmod_bits a b (I64.sub (I64.mul (BigNat.limb_count a) 64) 1) BigNat.zero BigNat.zero

pub def BigNat.div (a : BigNat) (b : BigNat) : BigNat :=
    match BigNat.divmod a b { Pair.pair q _ => q }

pub def BigNat.mod (a : BigNat) (b : BigNat) : BigNat :=
    match BigNat.divmod a b { Pair.pair _ r => r }

// ── Decimal output ──────────────────────────────────────────────────
//
// Long division by ten: `rem < 10`, so `rem << 32` always fits in a `U64`
// and no 128-bit intermediate is needed. Emitting least-significant first
// and prepending keeps the whole conversion one pass per digit.

/// Divide by a SMALL divisor (`m` at most 2^32), returning
/// `(remainder, quotient)`. The input and output are most-significant
/// first; `acc` is built with cons and reversed by the caller.
def big_divmod_small_be (limbs : List U64) (m : U64) (rem : U64) (acc : List U64) : Pair U64 (List U64) :=
    match limbs {
        List.empty => Pair.pair rem acc,
        List.cons l tl =>
            let cur1 := U64.or (U64.shl rem 32u64) (U64.shr l 32u64) in
            let q_hi := U64.div cur1 m in
            let rem1 := U64.mod cur1 m in
            let cur2 := U64.or (U64.shl rem1 32u64) (U64.and l 0xFFFFFFFFu64) in
            let q_lo := U64.div cur2 m in
            let rem2 := U64.mod cur2 m in
            big_divmod_small_be tl m rem2 (List.cons (U64.or (U64.shl q_hi 32u64) q_lo) acc),
    }

/// `x / m` and `x % m` for a small `m`, over a little-endian limb list.
def big_divmod_small (limbs : List U64) (m : U64) : Pair U64 (List U64) :=
    match big_divmod_small_be (List.reverse limbs) m 0u64 List.empty {
        // The quotient must come back NORMALIZED: the long division emits a
        // quotient limb per dividend limb, so `1 / 10` otherwise yields
        // `[0]` rather than the empty list, and a caller looping on
        // `List.is_empty` never terminates.
        Pair.pair rem q => Pair.pair rem (List.reverse (big_strip (List.reverse q))),
    }

/// Peel decimal digits from the low end. `q` is used for the emptiness
/// test and for the recursion, so it goes through `Shared`: it is read, not
/// consumed, and the affine rule would otherwise count two uses.
#[partial]
def big_to_string_go (done : Bool) (limbs : List U64) (acc : String) (any : Bool) : String :=
    if done
    then (if any then acc else "0")
    else match big_divmod_small limbs 10u64 {
        Pair.pair rem q =>
            // `Clone.clone q` duplicates the limb list, so the ORIGINAL `q` is
            // still available to test for emptiness below.
            match Clone.clone q {
                Pair.pair q1 q2 =>
                    big_to_string_go (List.is_empty q1) q2
                        (U64.to_string rem ++ acc) true,
            },
    }

/// The number in decimal, high digit first.
pub def BigNat.to_string (x : BigNat) : String :=
    match x { BigNat.mk limbs => big_to_string_go (List.is_empty limbs) limbs "" false }

/// Read decimal digits. Strict: a non-digit is an error, and an empty
/// string is an error (zero has its own spelling, `"0"`).
pub def BigNat.of_string (s : String) : Option BigNat :=
    let n := String.length s in
    if I64.beq n 0 then Option.none
    else big_of_string_go s 0 n BigNat.zero

#[partial]
def big_of_string_go (s : String) (i : I64) (n : I64) (acc : BigNat) : Option BigNat :=
    if Bool.not (I64.lt i n)
    then Option.some acc
    else match String.get s i {
        Option.none => Option.none,
        Option.some b =>
            match big_digit_value b {
                Option.none => Option.none,
                Option.some d => big_of_string_go s (I64.add i 1) n (BigNat.mul10_add acc (big_digit d)),
            },
    }

/// A byte's decimal value, or `none` when it is not an ASCII digit.
def big_digit_value (b : U8) : Option I64 :=
    let v := U8.to_i64 b in
    if Bool.not (I64.lt v 48)
    then (if Bool.not (I64.gt v 57) then Option.some (I64.sub v 48) else Option.none)
    else Option.none

#[test]
def test_big_of_i64_roundtrips : Bool :=
    I64.beq (BigNat.to_i64 (BigNat.of_i64 42)) 42

#[test]
def test_big_of_i64_zero : Bool :=
    I64.beq (BigNat.to_i64 (BigNat.of_i64 0)) 0

#[test]
def test_big_of_i64_negative_clamps : Bool :=
    BigNat.is_zero (BigNat.of_i64 -5)

#[test]
def test_big_zero_is_empty : Bool :=
    BigNat.is_zero BigNat.zero

#[test]
def test_big_add_small : Bool :=
    I64.beq (BigNat.to_i64 (BigNat.add (BigNat.of_i64 3) (BigNat.of_i64 4))) 7

#[test]
def test_big_add_zero : Bool :=
    BigNat.eq (BigNat.add (BigNat.of_i64 7) BigNat.zero) (BigNat.of_i64 7)

#[test]
def test_big_sub_small : Bool :=
    I64.beq (BigNat.to_i64 (BigNat.sub (BigNat.of_i64 9) (BigNat.of_i64 4))) 5

#[test]
def test_big_sub_saturates_at_zero : Bool :=
    BigNat.is_zero (BigNat.sub (BigNat.of_i64 4) (BigNat.of_i64 9))

#[test]
def test_big_sub_to_zero : Bool :=
    BigNat.is_zero (BigNat.sub (BigNat.of_i64 7) (BigNat.of_i64 7))

#[test]
def test_big_mul_small : Bool :=
    I64.beq (BigNat.to_i64 (BigNat.mul (BigNat.of_i64 6) (BigNat.of_i64 7))) 42

#[test]
def test_big_mul_zero : Bool :=
    BigNat.is_zero (BigNat.mul (BigNat.of_i64 123) BigNat.zero)

#[test]
def test_big_cmp_ordering : Bool :=
    BigNat.lt (BigNat.of_i64 3) (BigNat.of_i64 4)
        && BigNat.gt (BigNat.of_i64 4) (BigNat.of_i64 3)
        && BigNat.eq (BigNat.of_i64 5) (BigNat.of_i64 5)

#[test]
def test_big_eq_ignores_representation : Bool :=
    BigNat.eq (BigNat.mk [7u64]) (BigNat.mk [7u64, 0u64])

#[test]
def test_big_of_string_decimal : Bool :=
    match BigNat.of_string "123" {
        Option.some x => I64.beq (BigNat.to_i64 x) 123,
        Option.none => false,
    }

#[test]
def test_big_of_string_rejects_empty : Bool :=
    match BigNat.of_string "" {
        Option.some _ => false,
        Option.none => true,
    }

// ── Copy ────────────────────────────────────────────────────────────
//
// A `BigNat` is immutable and every operation returns a fresh value, so
// duplicating one is a pointer copy with no observable alias -- the same
// argument `init/src/copy.mo:185` makes for `String`. Without this
// instance the affine rule rejects the ordinary `cmp`-then-subtract shape
// (the compare consumes its operands, and the operation then needs them
// again), which is exactly the pattern subtraction requires.
pub instance Copy BigNat {
    def copy (x : BigNat) : Pair BigNat BigNat := Pair.pair x x
}

// ── Multi-limb behaviour ────────────────────────────────────────────
//
// The small-value tests above pass trivially with one limb. These force
// real carry, borrow and 64x64 widening, which is where the arithmetic
// actually lives.

#[test]
def test_big_add_carries_across_limbs : Bool :=
    let max : U64 := 0xFFFFFFFFFFFFFFFFu64 in
    let x := BigNat.mk [max] in
    let y := BigNat.mk [1u64] in
    match BigNat.add x y {
        // max + 1 must become two limbs, not wrap to zero.
        BigNat.mk ls =>
            match ls {
                List.cons lo tl =>
                    match tl {
                        List.cons hi _ => U64.beq lo 0u64 && U64.beq hi 1u64,
                        List.empty => false,
                    },
                List.empty => false,
            },
    }

#[test]
def test_big_sub_borrows_across_limbs : Bool :=
    let x := BigNat.mk [0u64, 1u64] in
    let y := BigNat.mk [1u64] in
    // (2^64) - 1 is 0xFFFFFFFFFFFFFFFF, which fits in ONE limb, so the
    // canonical form has exactly one.
    match BigNat.sub x y {
        BigNat.mk ls =>
            match ls {
                List.cons lo tl => U64.beq lo 0xFFFFFFFFFFFFFFFFu64 && List.is_empty tl,
                List.empty => false,
            },
    }

#[test]
def test_big_widens_a_full_64x64_product : Bool :=
    // (2^32) * (2^32) == 2^64, which is exactly one limb up.
    let half : U64 := 0x100000000u64 in
    match BigNat.mul (BigNat.mk [half]) (BigNat.mk [half]) {
        BigNat.mk ls =>
            match ls {
                List.cons lo tl =>
                    match tl {
                        List.cons hi _ => U64.beq lo 0u64 && U64.beq hi 1u64,
                        List.empty => false,
                    },
                List.empty => false,
            },
    }

#[test]
def test_big_divmod_small_recovers_digits : Bool :=
    match big_divmod_small [123u64] 10u64 {
        Pair.pair rem q =>
            U64.beq rem 3u64 && match q { List.cons h _ => U64.beq h 12u64, List.empty => false },
    }

#[test]
def test_big_to_string_small : Bool :=
    String.beq (BigNat.to_string (BigNat.of_i64 123)) "123"

#[test]
def test_big_to_string_zero : Bool :=
    String.beq (BigNat.to_string BigNat.zero) "0"

#[test]
def test_big_to_string_multilimb : Bool :=
    // 2^64 exactly: one high limb, one zero low limb.
    String.beq (BigNat.to_string (BigNat.mk [0u64, 1u64])) "18446744073709551616"

#[test]
def test_big_of_string_roundtrips_multilimb : Bool :=
    let s := "18446744073709551616" in
    match BigNat.of_string s {
        Option.some x => String.beq (BigNat.to_string x) s,
        Option.none => false,
    }

#[test]
def test_big_of_string_rejects_non_digit : Bool :=
    match BigNat.of_string "12a" {
        Option.some _ => false,
        Option.none => true,
    }

// ── Limb orientation ────────────────────────────────────────────────
//
// The arithmetic helpers are written in several orientations (some walk
// little-endian, some accumulate most-significant first). Every earlier
// bug in this module was an orientation slip, so these pin the primitives
// that the composite operations are built on.

#[test]
def test_big_shl_limbs_puts_the_value_above_the_zeros : Bool :=
    // 1 << 64 is two limbs: a zero LOW limb and a one HIGH limb.
    match BigNat.shl_limbs (BigNat.of_i64 1) 1 {
        BigNat.mk ls =>
            match ls {
                List.cons lo tl =>
                    U64.beq lo 0u64
                        && match tl { List.cons hi _ => U64.beq hi 1u64, List.empty => false },
                List.empty => false,
            },
    }

#[test]
def test_big_mul_small_le_keeps_digit_order : Bool :=
    // [3, 1] little-endian is 2^64 + 3; times two is a carry out of the
    // low limb and no borrow, i.e. [6, 2].
    match big_mul_small_le [3u64, 1u64] 2u64 {
        List.cons lo tl =>
            U64.beq lo 6u64 && match tl { List.cons hi _ => U64.beq hi 2u64, List.empty => false },
        List.empty => false,
    }

/// `big_shift_le` returns LITTLE-ENDIAN limbs, so `[1] << 2` is
/// `[0, 0, 1]`: two zero limbs then the value, because the value has been
/// moved UP into a higher limb position.
#[test]
def test_big_shift_le_prepends_below : Bool :=
    match big_shift_le [1u64] 2 {
        List.cons a t1 =>
            U64.beq a 0u64
                && match t1 {
                    List.cons b t2 =>
                        U64.beq b 0u64
                            && match t2 {
                                List.cons c t3 => U64.beq c 1u64 && List.is_empty t3,
                                List.empty => false,
                            },
                    List.empty => false,
                },
        List.empty => false,
    }

/// The same value seen through the public API: `1 << 2 limbs` is 2^128, so
/// its canonical little-endian form is `[0, 0, 1]`.
#[test]
def test_big_shl_limbs_two_limbs_is_2_pow_128 : Bool :=
    match BigNat.shl_limbs (BigNat.of_i64 1) 2 {
        BigNat.mk ls =>
            match ls {
                List.cons lo t1 =>
                    U64.beq lo 0u64
                        && match t1 {
                            List.cons mid t2 =>
                                U64.beq mid 0u64
                                    && match t2 {
                                        List.cons hi t3 => U64.beq hi 1u64 && List.is_empty t3,
                                        List.empty => false,
                                    },
                            List.empty => false,
                        },
                List.empty => false,
            },
    }

#[test]
def test_big_norm_shrinks_a_high_zero_limb : Bool :=
    BigNat.is_zero (big_norm [0u64, 0u64])

#[test]
def test_big_norm_keeps_a_low_zero_limb : Bool :=
    // 2^64 must survive normalization as two limbs.
    match big_norm [0u64, 1u64] {
        BigNat.mk ls => match ls { List.cons l tl => U64.beq l 0u64 && List.is_empty tl == false, List.empty => false },
    }

#[test]
def test_big_mul_two_powers_of_two : Bool :=
    // 2^64 * 2^64 == 2^128.
    let p := BigNat.shl_limbs (BigNat.of_i64 1) 1 in
    BigNat.eq (BigNat.mul p p) (BigNat.shl_limbs (BigNat.of_i64 1) 2)

#[test]
def test_big_add_shifted_matches_a_shifted_add : Bool :=
    BigNat.eq
        (BigNat.mk (List.reverse (big_add_shifted_le [1u64] [1u64] 1)))
        (BigNat.add (BigNat.of_i64 1) (BigNat.shl_limbs (BigNat.of_i64 1) 1))

// ── Division by an arbitrary BigNat ─────────────────────────────────

#[test]
def test_big_div_exact : Bool :=
    // 100 / 7 == 14 remainder 2.
    match BigNat.divmod (BigNat.of_i64 100) (BigNat.of_i64 7) {
        Pair.pair q r =>
            I64.beq (BigNat.to_i64 q) 14 && I64.beq (BigNat.to_i64 r) 2,
    }

#[test]
def test_big_div_smaller_dividend : Bool :=
    // 3 / 7 == 0 remainder 3.
    match BigNat.divmod (BigNat.of_i64 3) (BigNat.of_i64 7) {
        Pair.pair q r =>
            BigNat.is_zero q && I64.beq (BigNat.to_i64 r) 3,
    }

#[test]
def test_big_div_by_one : Bool :=
    match BigNat.divmod (BigNat.of_i64 42) (BigNat.of_i64 1) {
        Pair.pair q r => I64.beq (BigNat.to_i64 q) 42 && BigNat.is_zero r,
    }

#[test]
def test_big_div_by_zero_is_total : Bool :=
    // Quotient zero, remainder the dividend: total, not a crash.
    match BigNat.divmod (BigNat.of_i64 42) BigNat.zero {
        Pair.pair q r => BigNat.is_zero q && I64.beq (BigNat.to_i64 r) 42,
    }

#[test]
def test_big_div_zero_dividend : Bool :=
    match BigNat.divmod BigNat.zero (BigNat.of_i64 7) {
        Pair.pair q r => BigNat.is_zero q && BigNat.is_zero r,
    }

#[test]
def test_big_div_multilimb_dividend : Bool :=
    // (2^64 + 5) / 2^32 == 2^32 remainder 5: the dividend spans two limbs.
    let a := BigNat.add (BigNat.shl_limbs (BigNat.of_i64 1) 1) (BigNat.of_i64 5) in
    // 2^32: one limb. What matters is that the DIVIDEND spans two, which
    // exercises the bit loop's limb-boundary handling.
    let b := BigNat.of_i64 4294967296 in
    match BigNat.divmod a b {
        Pair.pair q r =>
            BigNat.eq q (BigNat.of_i64 4294967296) && I64.beq (BigNat.to_i64 r) 5,
    }

#[test]
def test_big_div_large_divisor : Bool :=
    // A divisor above 2^32 exercises the general path, not divmod_small.
    // ((2^80) / (2^40 + 1)) * (2^40 + 1) + remainder == 2^80, checked by
    // round-trip rather than by hard-coded digits.
    let big := BigNat.mul (BigNat.of_i64 1099511627776) (BigNat.of_i64 1099511627776) in
    let d := BigNat.add (BigNat.of_i64 1099511627776) (BigNat.of_i64 1) in
    match BigNat.divmod big d {
        Pair.pair q r =>
            match Copy.copy r {
                Pair.pair r1 r2 =>
                    BigNat.lt r1 d && BigNat.eq (BigNat.add (BigNat.mul q d) r2) big,
            },
    }

#[test]
def test_big_div_aliases_small_divisor : Bool :=
    // The general path and the small-divisor fast path must agree.
    match big_divmod_small (big_canon [1000u64]) 7u64 {
        Pair.pair rem q =>
            match BigNat.divmod (BigNat.of_i64 1000) (BigNat.of_i64 7) {
                Pair.pair q2 r2 =>
                    U64.beq rem (I64.to_u64 (BigNat.to_i64 r2))
                        && BigNat.eq (BigNat.mk (List.reverse q)) q2,
            },
    }

#[test]
def test_big_mod_is_consistent_with_div : Bool :=
    BigNat.eq (BigNat.mod (BigNat.of_i64 100) (BigNat.of_i64 7)) (BigNat.of_i64 2)
