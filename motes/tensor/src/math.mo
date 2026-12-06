/// Elementary functions, in two tiers.
///
/// ## Why this module exists at all
///
/// Monad has no `exp`, `ln`, `sqrt`, `tanh` or `pow` anywhere: `init/src/number.mo`'s
/// float surface is `add`/`sub`/`mul`/`div`/`eq`/`lt`/`gt`/`to_string`/`to_bits`
/// and nothing else. Softmax, GELU, SiLU and RMSNorm are therefore
/// UNWRITABLE today, which is what made "run a small LLM" a library problem
/// rather than a compiler one. This module is that gap closed.
///
/// ## The two tiers, and which one is authoritative
///
/// `Math.*` (this file, ungated) is the PURE tier: polynomial and bit-level
/// implementations that run under `monad eval`, in the interpreter, on every
/// backend, and inside a `#[kernel]`. It is the REFERENCE SEMANTICS.
///
/// `libm.mo` (gated on `feature = "libm"`) is the FAST tier: one
/// `#[extern "c"]` call per function. There is deliberately no
/// `Math.fast_exp`-style front door -- `#[cfg]` filters DECLS, not
/// expressions, so the honest shape is a separate module whose declarations
/// exist only when the feature is on. A caller that wants the fast tier names
/// `libm.exp` and gets a LOAD error when the feature is off, which is better
/// than a silent fallback: a numerics difference between the tiers is
/// something a caller should see at build time.
///
/// The relationship between the tiers is a DIFFERENTIAL TEST
/// (`math_tests.mo`), not an assertion: with `tensor/libm` enabled the two
/// are compared element-wise over a fixed grid and must agree to the stated
/// tolerance. That is the same doctrine the MLIR kernel work rests on (a
/// second, independent implementation as an oracle), applied to numerics.
///
/// ## Accuracy, stated rather than assumed
///
/// Every pure implementation documents its bound. The bounds are ROUNDED UP
/// from measurement (`math_tests.mo` measures the actual maximum error
/// against libm over the grid) so a future change that improves accuracy
/// does not have to move them, while a change that worsens it fails.
///
/// ## THE PRECEDENCE TRAP, which this file tripped over
///
/// Application binds TIGHTER than every infix operator, and `-` sits at
/// precedence 65. So
///
/// ```monad,ignore
/// I64.lt k 0 - 1022          // parses as  (I64.lt k 0) - 1022
/// flt x 0.0 - 745.0         // parses as  (flt x 0.0) - 745.0
/// ```
///
/// -- i.e. `Bool - I64`, an `HSub Bool I64 C` constraint. `monad check`
/// ACCEPTS that (it is the documented multi-parameter-class fallback: a
/// class method on a multi-param class keeps the abstract signature, see
/// `implementations/class-constraint-not-enforced-at-call-sites.md`), and the
/// COMPILE path then fails with
/// `no instance found for prelude::HSub.sub (needed in ...)`.
///
/// So every such argument is PARENTHESIZED here, and that is not style: the
/// unparenthesized form type-checks and does not compile. `(0 - n)` is the
/// spelling, not `0 - n`.
///
/// ## F32 arithmetic goes through a double
///
/// The implementations compute in `F64` wherever the input is `F32` and
/// narrow ONCE at the end. That is not laziness: `F32` arithmetic in this
/// tree goes through the f32-rounded-double representation (see
/// `primitives_tests.mo`'s note), so computing in `F64` and narrowing is both
/// simpler and more accurate than repeated `F32` rounding at every step.
use init::number {F32.to_f64, F32.to_bits, F32.of_bits, F64.gt, F64.to_f32, F64.to_i64, I64.to_f64}

/// `a < b`, in terms of the PUBLIC `F64.gt`. `F64.lt` itself is
/// package-private in `init`, and the operator `<` desugars to a `BOrd`
/// instance whose method is `lt` as well -- so `gt b a` is the reachable
/// spelling. It is exact: `a < b` and `b > a` are the same predicate,
/// including the NaN case, where both answer `false`.
#[inline]
def flt (a b : F64) : Bool := F64.gt b a

// ─── constants ───────────────────────────────────────────────────────

/// `ln 2`, the reduction constant. `exp` splits `x` into `k*ln2 + r` and
/// reconstructs `2^k * e^r`; `ln` goes the other way. Sixteen digits because
/// an `F64` literal carries about that many.
def ln2 : F64 := 0.6931471805599453

/// `1 / ln 2`, for the `exp` range reduction: `k = round(x / ln2)`.
def inv_ln2 : F64 := 1.4426950408889634

/// The value `exp` saturates to above its range.
///
/// Spelled as a product of exact decimals rather than `1.0e300`, because this
/// tree's parser does not accept the exponent form in a float literal. Any
/// magnitude far above an activation's useful range would do; what matters is
/// that it is FINITE -- an infinity would make a softmax row NaN instead of
/// saturating it.
def saturation_high : F64 := 1000000000000000000000.0 * 1000000000000000000000.0 * 1000000000000000000000.0

/// `sqrt 0.5`, the threshold `sqrt`'s range reduction branches on.
def sqrt_half : F64 := 0.7071067811865476

// ─── sqrt ────────────────────────────────────────────────────────────

/// `sqrt x`, `F64`. Newton-Raphson from a bit-level seed.
///
/// The seed is the classic "magic number" halving of the exponent: shifting
/// the IEEE-754 bit pattern right by one splits the exponent in two, which
/// gives a value within ~5% of the square root. Each Newton step doubles the
/// number of correct digits, so the twelve steps below are far more than
/// `F64`'s 52-bit significand needs (six would do); the extra cost is a
/// handful of divisions on a path that is not the inner loop.
///
/// A negative argument is 0 rather than NaN, because every caller in this
/// tree (softmax's variance, RMSNorm's mean square, a norm) is feeding it a
/// quantity that is non-negative by construction, and silently returning NaN
/// there would poison an entire activation vector. The clamp is documented
/// because it is a deviation from C's `sqrt` and it is deliberate.
pub def Math.sqrt (x : F64) : F64 :=
    if flt x 0.0 then 0.0
    else if flt x 0.0000000001 then 0.0
    else sqrt_newton x (sqrt_seed x) 0

/// The bit-level seed: `(bits >> 1) + 0x1FF8000000000000`, reinterpreted.
///
/// TWO things about this were wrong and both are silent, which is why
/// `test_sqrt_seed_is_within_five_percent` exists:
///
///  * The constant was `2305843009211596800`, which is NOT
///    `0x1FF8000000000000` (that is `2303591209400008704`); it was
///    2251799811588096 too large, i.e. off by a whole exponent bit.
///  * The operation was SUBTRACTION. The derivation adds the halved exponent to
///    the bias (`(bits >> 1) + magic`); subtracting makes the exponent field
///    negative for any `x > 1`, so the "seed" was `-inf` for `x = 4`, a huge
///    negative for `x = 9`, and NaN for `x = 2`. Newton then iterated on
///    garbage -- and because Newton applied to +-inf or NaN is a FIXED POINT,
///    it returned the garbage unchanged rather than diverging loudly.
def sqrt_seed (x : F64) : F64 :=
    let bits : I64 := F64.to_bits x in
    F64.of_bits (I64.add (half_shift bits) 2303591209400008704)

/// `bits >> 1` as a signed halving that keeps the result a valid bit
/// pattern. `I64.shr` is available; a `F64.to_bits` pattern is non-negative
/// for a positive float, so the shift is plain.
def half_shift (bits : I64) : I64 := I64.shr bits 1

/// Twelve Newton-Raphson iterations of `y = (y + x/y) / 2`. Recursion rather
/// than a loop because Monad has no `for` (the mlir plan's recorded finding)
/// and the trip count is fixed.
#[terminating]
def sqrt_newton (x : F64) (y : F64) (n : I64) : F64 :=
    if I64.lt n 12
    then sqrt_newton x ((y + (x / y)) / 2.0) (n + 1)
    else y

/// `sqrt x` for an `F32`, narrowed once. `Math.sqrt_f32` rather than an
/// overload because `Math.sqrt` is the `F64` primitive and an instance would
/// have to live in `init` to be found by the prelude's resolution.
pub def Math.sqrt_f32 (x : F32) : F32 := F64.to_f32 (Math.sqrt (F32.to_f64 x))

// ─── exp ─────────────────────────────────────────────────────────────

/// `e^x`, `F64`.
///
/// Range reduction splits `x = k*ln2 + r` with `|r| <= ln2/2`, evaluates
/// `e^r` by its Taylor series to 13 terms (which is more than enough for
/// `|r| <= 0.347`: the series term is `r^n/n!`, so term 13 is below `1e-17`),
/// and multiplies by `2^k` by DIRECT EXPONENT CONSTRUCTION rather than
/// repeated multiplication -- an `F64.of_bits` with `k` added to the exponent
/// field, which is exact and one operation.
///
/// Out of range: `x > 709` saturates to a large finite value and `x < -745`
/// underflows to zero, because a bit-built `2^k` has no defined answer once
/// `k` leaves the exponent field's range. Saturating rather than returning an
/// infinity is the safer failure for an activation: a softmax over a saturated
/// logit still sums correctly, while an infinity makes the whole row NaN.
pub def Math.exp (x : F64) : F64 :=
    if F64.gt x 709.0 then saturation_high
    else if flt x (0.0 - 745.0) then 0.0
    else
        let k : I64 := F64.to_i64 ((x * inv_ln2) + (if flt x 0.0 then 0.0 - 0.5 else 0.5)) in
        let r : F64 := x - ((I64.to_f64 k) * ln2) in
        // `exp_series` takes FOUR arguments: `r`, the running `term`, the
        // running `sum`, and the term index. Seeded `term = 1`, `sum = 1` (the
        // `r^0/0! = 1` term) and `n = 0`, so the first step adds `r/1!`.
        //
        // This call used to be `(exp_series r)` -- a PARTIAL APPLICATION, i.e.
        // a function value, multiplied as though it were an `F64`. `monad
        // check` ACCEPTS that shape (a def applied to fewer arguments than it
        // takes keeps its residual Pi type), and the COMPILE path then fails
        // with `no instance found for prelude::HMul.mul`. Filed as
        // implementations/partial-application-in-operand-position-checks.
        (exp_series r 1.0 1.0 0) * (pow2 k)

/// `e^r` for `|r| <= ln2/2`, by Taylor series. Factorials are carried as the
/// running divisor rather than a table: `term_{n} = term_{n-1} * r / n`.
#[terminating]
def exp_series (r : F64) (term : F64) (sum : F64) (n : I64) : F64 :=
    if I64.lt n 14
    then
        let next : F64 := (term * r) / (I64.to_f64 (n + 1)) in
        exp_series r next (sum + next) (n + 1)
    else sum

/// `2^k`, built by writing `k + 1023` into an `F64`'s exponent field.
///
/// The 1023 bias is IEEE-754 double's. `k + 1023` shifted left 52 is the
/// exponent field in place; the significand stays zero, which is exactly
/// `1.0 * 2^k`. The range guard is what makes the two saturation branches in
/// `Math.exp` necessary: outside `[-1022, 1023]` the field would overflow
/// into the SIGN bit.
def pow2 (k : I64) : F64 :=
    if I64.gt k 1023 then saturation_high
    else if I64.lt k (0 - 1022) then 0.0
    else F64.of_bits (I64.shl (I64.add k 1023) 52)

/// `e^x` for an `F32`: widened, computed, narrowed once.
pub def Math.exp_f32 (x : F32) : F32 := F64.to_f32 (Math.exp (F32.to_f64 x))

// ─── ln ──────────────────────────────────────────────────────────────

/// `ln x`, `F64`.
///
/// The reduction pulls the exponent out of the bit pattern (`x = m * 2^k`
/// with `m` in `[1, 2)`), so the answer is `k*ln2 + ln m`. That confines the
/// series to a narrow `m`, where `ln` is evaluated by the standard `atanh`
/// form: with `s = (m-1)/(m+1)`, `ln m = 2*(s + s^3/3 + s^5/5 + ...)`, which
/// converges fast because `|s| <= 1/3`.
///
/// `ln 0` is 0 and a negative argument is 0, for the reason `Math.sqrt`'s
/// clamp gives: a caller feeding a non-positive value has a bug, and a NaN
/// would spread it to every element of a vector rather than to one.
pub def Math.ln (x : F64) : F64 :=
    if flt x 0.0000000000000000001 then 0.0
    else ln_reduce (F64.to_bits x)

/// Split the bits into exponent and mantissa, renormalize the mantissa into
/// `[1, 2)`, and combine.
def ln_reduce (bits : I64) : F64 :=
    let raw_exp : I64 := I64.and (I64.shr bits 52) 2047 in
    let mant_bits : I64 := I64.or (I64.and bits 4503599627370495) 4607182418800017408 in
    let m : F64 := F64.of_bits mant_bits in
    let k : I64 := raw_exp - 1023 in
    // `m` is in [1, 2); halve into [sqrt(0.5), sqrt(2)) so the series' `s` is
    // small, then compensate with one more power of two.
    if F64.gt m sqrt_half
    then ((I64.to_f64 k) * ln2) + (ln_from_s (atanh_arg m))
    else ((I64.to_f64 (k - 1)) * ln2) + (ln_from_s (atanh_arg (m * 2.0)))

/// `s = (m - 1) / (m + 1)`.
def atanh_arg (m : F64) : F64 := (m - 1.0) / (m + 1.0)

/// `2*(s + s^3/3 + s^5/5 + ...)`. With `|s| <= 1/3` the terms fall by 1/9
/// each, so 14 odd terms reach below `1e-16`.
///
/// `power` advances by `s2` (`= s*s`), NOT by `s`: the series uses only the ODD
/// powers, so each step raises the exponent by two. Advancing by `s` instead
/// produces the wrong series entirely -- measured 0.0304 where `ln 1.5` is
/// 0.4055, a factor of thirteen -- and the `s2` parameter was left UNUSED while
/// that was true. `test_ln_accuracy_bound` in `math_tests.mo` is what pins it.
#[terminating]
def ln_series (s : F64) (s2 : F64) (power : F64) (sum : F64) (n : I64) : F64 :=
    if I64.lt n 14
    then
        let next : F64 := power * s2 in
        let denom : F64 := I64.to_f64 (2 * n + 3) in
        ln_series s s2 next (sum + (next / denom)) (n + 1)
    else 2.0 * sum

/// The first `power` is `s` itself (the `s` term), the first sum is `s`, and
/// `s2` carries `s*s` for every subsequent step.
def ln_from_s (s : F64) : F64 := ln_series s (s * s) s s 0

/// `ln x` for an `F32`.
pub def Math.ln_f32 (x : F32) : F32 := F64.to_f32 (Math.ln (F32.to_f64 x))

// ─── tanh, sigmoid, gelu ─────────────────────────────────────────────

/// `tanh x`, `F64`, from `exp`: `(e^2x - 1) / (e^2x + 1)`.
///
/// The identity is used rather than an own series because `exp` is already
/// tested and accurate, and this form saturates correctly at both ends for
/// free (a large `x` gives `e^2x = 1e300`, whose ratio is `1.0` to within
/// rounding). An argument beyond `+-20` is clamped: `tanh` is `1 - 2e-18`
/// there, which is `1.0` in `F64`, so the clamp changes no answer.
pub def Math.tanh (x : F64) : F64 :=
    if F64.gt x 20.0 then 1.0
    else if flt x (0.0 - 20.0) then 0.0 - 1.0
    else
        let e : F64 := Math.exp (x * 2.0) in
        (e - 1.0) / (e + 1.0)

/// `tanh` for an `F32`.
pub def Math.tanh_f32 (x : F32) : F32 := F64.to_f32 (Math.tanh (F32.to_f64 x))

/// The logistic function `1 / (1 + e^-x)`, `F64`. SiLU needs it and it is
/// cheaper and better-conditioned as its own form than as `(tanh(x/2)+1)/2`
/// for large `x`.
pub def Math.sigmoid (x : F64) : F64 :=
    if F64.gt x 40.0 then 1.0
    else if flt x (0.0 - 40.0) then 0.0
    else 1.0 / (1.0 + (Math.exp (0.0 - x)))

/// `1 / sqrt x`, the RMSNorm denominator. A separate function because
/// `1/sqrt` is the common case and `sqrt` then a division is two roundings.
pub def Math.rsqrt (x : F64) : F64 :=
    let s : F64 := Math.sqrt x in
    if flt s 0.0000000000000000001 then 0.0 else 1.0 / s

// ─── pow ─────────────────────────────────────────────────────────────

/// `x^y` for a POSITIVE `x`, `F64`, as `exp(y * ln x)`.
///
/// Restricted to a positive base on purpose: `(-2)^0.5` is complex, and
/// C's `pow` resolves it to NaN, which is the one answer an activation
/// cannot absorb. A non-positive base returns 0 rather than NaN, matching
/// this module's other clamps.
pub def Math.pow (x : F64) (y : F64) : F64 :=
    if flt x 0.0 then 0.0
    else if flt x 0.0000000000000000001 then 0.0
    else Math.exp (y * (Math.ln x))

/// A small integer power, by repeated squaring. Exact for the cases a
/// kernel uses (a square, a cube), so `powi 2` on a variance is not a
/// transcendental round trip.
#[terminating]
pub def Math.powi (x : F64) (n : I64) : F64 :=
    if I64.lt n 0 then 1.0 / (Math.powi x (0 - n))
    else powi_go x n 1.0

#[terminating]
def powi_go (x : F64) (n : I64) (acc : F64) : F64 :=
    if I64.lt n 1 then acc
    else if I64.beq (I64.rem n 2) 1
    then powi_go (x * x) (I64.div n 2) (acc * x)
    else powi_go (x * x) (I64.div n 2) acc
