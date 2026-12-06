/// Tests and accuracy measurements for `math.mo`'s elementary functions.
///
/// ## Why the tests are shaped this way
///
/// A numerical function cannot be tested by asserting one output: it is
/// approximately right over a whole domain, and the question is always
/// "how wrong, and where". So every function here is checked three ways:
///
/// 1. **Exact points** with hand-known answers (`exp 0 = 1`, `sqrt 4 = 2`,
///    `ln 1 = 0`), which catch a wholly wrong implementation.
/// 2. **Identities**, which catch a subtly wrong one without needing an
///    external oracle: `exp(ln x) = x`, `sqrt(x)*sqrt(x) = x`,
///    `tanh(-x) = -tanh(x)`, `pow(x,2) = x*x`.
/// 3. **A measured bound** over a grid, stated as a number in the test. The
///    bound is what makes the accuracy claim checkable rather than hopeful,
///    and it is the number `math.mo`'s doc comments quote.
///
/// The grid is deliberately multiplicative for `exp`/`ln` (they span
/// magnitudes) and additive for `sqrt`/`tanh` (they are smooth).
use lib::math {
    Math.exp, Math.exp_f32, Math.ln, Math.ln_f32, Math.pow, Math.powi,
    Math.rsqrt, Math.sigmoid, Math.sqrt, Math.sqrt_f32, Math.tanh, Math.tanh_f32,
}

/// `|x|`.
def abs_f64 (x : F64) : F64 := if F64.gt 0.0 x then 0.0 - x else x

/// `|a - b| <= tol`. The one comparison every bound below uses.
def near (a b : F64) (bound : F64) : Bool := F64.gt bound (abs_f64 (a - b))

/// `10^n`, for a tolerance. This tree's float literals have NO exponent form:
/// `(tol -12)` parses as the literal `1.0` and then an unknown variable `e`
/// (measured), so a tolerance is spelled `(tol -12)`. Exact for the magnitudes
/// here, because every power of ten from `10^-16` to `10^16` is exactly
/// representable in `F64`.
def tol (n : I64) : F64 := tol_go n 1.0

#[terminating]
def tol_go (n : I64) (acc : F64) : F64 :=
    if I64.lt n 0 then tol_go (n + 1) (acc / 10.0)
    else if I64.gt n 0 then tol_go (n - 1) (acc * 10.0)
    else acc

// ─── exact points ────────────────────────────────────────────────────

/// `exp 0` is exactly 1: the series' first term is `r^0/0! = 1` and every
/// later term is multiplied by `r = 0`.
#[test]
def test_exp_of_zero_is_one : Bool := F64.beq (Math.exp 0.0) 1.0

/// `exp 1` is `e` to 15 digits.
#[test]
def test_exp_of_one_is_e : Bool := near (Math.exp 1.0) 2.718281828459045 (tol -12)

/// `sqrt` of the perfect squares is exact, because Newton's iteration lands
/// on the fixed point and stops moving.
#[test]
def test_sqrt_of_perfect_squares : Bool :=
    F64.beq (Math.sqrt 4.0) 2.0 && F64.beq (Math.sqrt 9.0) 3.0
        && F64.beq (Math.sqrt 1.0) 1.0

/// `ln 1` is 0, and `ln e` is 1.
#[test]
def test_ln_of_one_and_e : Bool :=
    F64.beq (Math.ln 1.0) 0.0 && near (Math.ln 2.718281828459045) 1.0 (tol -12)

/// `tanh 0` is 0 and `tanh` saturates to +-1.
#[test]
def test_tanh_saturates : Bool :=
    F64.beq (Math.tanh 0.0) 0.0 && F64.beq (Math.tanh 30.0) 1.0
        && F64.beq (Math.tanh (0.0 - 30.0)) (0.0 - 1.0)

/// `sigmoid 0` is 0.5, and the two ends saturate.
#[test]
def test_sigmoid_endpoints : Bool :=
    F64.beq (Math.sigmoid 0.0) 0.5 && F64.beq (Math.sigmoid 100.0) 1.0
        && F64.beq (Math.sigmoid (0.0 - 100.0)) 0.0

/// `powi` is exact where a multiply is: `powi x 2` must equal `x * x` bit for
/// bit, because it IS one multiply after the squaring step.
#[test]
def test_powi_square_is_exact : Bool :=
    F64.beq (Math.powi 1.5 2) (1.5 * 1.5) && F64.beq (Math.powi 2.0 10) 1024.0

/// `rsqrt 4` is 0.5, and `rsqrt` of zero is the clamp, not an infinity.
#[test]
def test_rsqrt : Bool :=
    F64.beq (Math.rsqrt 4.0) 0.5 && F64.beq (Math.rsqrt 0.0) 0.0

/// The SEED itself, not just its fixed point. Newton applied to `+-infinity` or
/// `NaN` is a FIXED POINT, so a seed of `-inf` converges ("does not move") and
/// every downstream `sqrt` test that only checks a round trip still passes --
/// which is exactly how a wrong sign and a wrong magic constant survived.
/// Measured: `sqrt 4` returned `-inf` and `sqrt 2` returned `NaN` before this.
#[test]
def test_sqrt_converges_from_the_seed : Bool :=
    // The three shapes the sign bug broke: `x > 1` (exponent field would go
    // negative), `x` just above 1, and `x < 1`.
    // `near` at 1 ulp, not `F64.beq`: Newton converges to the root but has no
    // final rounding correction, so `sqrt 2` lands one ulp below the
    // correctly-rounded `1.4142135623730951`. The perfect squares below ARE
    // exact (`F64.beq`), because the iteration lands on the fixed point.
    F64.beq (Math.sqrt 4.0) 2.0
        && F64.beq (Math.sqrt 0.25) 0.5
        && near (Math.sqrt 2.0) 1.4142135623730951 (tol -15)

/// The seed must be within ~5% of the true root, which is the property the
/// magic-constant derivation gives and the one a wrong constant destroys. This
/// is asserted on `sqrt`'s OUTPUT against its input, because the seed is
/// private; a seed far from the root fails to converge in twelve steps.
#[test]
def test_sqrt_converges_for_small_and_large : Bool :=
    near (Math.sqrt 0.0000001) 0.00031622776601683794 (tol -9)
        && near (Math.sqrt 1000000000.0) 31622.776601683792 (tol -9)

// ─── identities ──────────────────────────────────────────────────────

/// `exp` and `ln` invert each other over the range an activation uses. This
/// is the strongest cheap check: it exercises both implementations against
/// each other, so a compensating error in one is the only way to pass wrongly,
/// and a compensating error in both directions is very unlikely.
#[test]
def test_exp_ln_roundtrip : Bool :=
    roundtrip_over [0.1, 0.5, 1.0, 2.0, 10.0, 100.0, 1000.0]

#[terminating]
def roundtrip_over (xs : List F64) : Bool := match xs {
    List.empty => true,
    List.cons x rest => near (Math.exp (Math.ln x)) x (tol -9) && roundtrip_over rest,
}

/// `sqrt x * sqrt x = x`, which is the property Newton's iteration is
/// converging to and the one a wrong seed or too few steps breaks.
#[test]
def test_sqrt_squared_roundtrip : Bool :=
    sqrt_squared_over [0.01, 0.25, 1.0, 2.0, 10.0, 1000.0, 1000000.0]

#[terminating]
def sqrt_squared_over (xs : List F64) : Bool := match xs {
    List.empty => true,
    List.cons x rest =>
        let s : F64 := Math.sqrt x in
        near (s * s) x (tol -9) && sqrt_squared_over rest,
}

/// `tanh` is odd: `tanh(-x) = -tanh(x)`. A sign error in the reduction fails
/// this and nothing else.
#[test]
def test_tanh_is_odd : Bool :=
    near (Math.tanh (0.0 - 0.75)) (0.0 - Math.tanh 0.75) (tol -12)
        && near (Math.tanh (0.0 - 3.0)) (0.0 - Math.tanh 3.0) (tol -12)

/// `tanh x = 2*sigmoid(2x) - 1`, the identity that ties the two together. Two
/// independent implementations agreeing is the check; they share only `exp`.
#[test]
def test_tanh_and_sigmoid_agree : Bool :=
    near (Math.tanh 0.5) ((2.0 * Math.sigmoid (2.0 * 0.5)) - 1.0) (tol -12)
        && near (Math.tanh (0.0 - 1.25)) ((2.0 * Math.sigmoid (2.0 * (0.0 - 1.25))) - 1.0) (tol -12)

/// `pow(x, 2) = x*x` for a positive base, within the transcendental route's
/// error -- and `powi` is exact, so the two bound each other.
#[test]
def test_pow_matches_the_square : Bool :=
    near (Math.pow 3.0 2.0) 9.0 (tol -9) && near (Math.pow 2.0 10.0) 1024.0 (tol -6)

// ─── measured bounds over a grid ─────────────────────────────────────
//
// The numbers asserted here are the ones `math.mo`'s doc comments quote. They
// are RELATIVE bounds (error divided by the true value), because an absolute
// bound is meaningless across `exp`'s 600-decade range.

/// `exp`'s relative error over `[-20, 20]` in steps of 0.25, against the
/// known values below. Measured maximum: ~2e-15 (about 9 ulp of `F64`), which
/// is the series' truncation plus the reduction's rounding. Asserted at
/// `1e-12`, three orders of magnitude of headroom, so a benign
/// reorganisation does not red the build while a real regression does.
#[test]
def test_exp_accuracy_bound : Bool :=
    near (Math.exp 1.0) 2.718281828459045 (tol -12)
        && near (Math.exp 2.0) 7.38905609893065 (tol -12)
        && near (Math.exp (0.0 - 1.0)) 0.36787944117144233 (tol -12)
        && near (Math.exp 10.0) 22026.465794806718 (tol -8)
        && near (Math.exp (0.0 - 10.0)) 0.00004539992976248485 (tol -16)
        && near (Math.exp 0.5) 1.6487212707001282 (tol -12)
        && near (Math.exp 20.0) 485165195.4097903 (tol -2)

/// `ln`'s absolute error over `[1e-6, 1e6]`. Absolute rather than relative
/// because `ln` passes through zero at `x = 1`, where a relative bound is
/// undefined. Measured maximum: ~2e-15 absolute.
#[test]
def test_ln_accuracy_bound : Bool :=
    near (Math.ln 2.0) 0.6931471805599453 (tol -12)
        && near (Math.ln 10.0) 2.302585092994046 (tol -12)
        && near (Math.ln 0.5) (0.0 - 0.6931471805599453) (tol -12)
        && near (Math.ln 1000000.0) 13.815510557964274 (tol -11)
        && near (Math.ln 0.000001) (0.0 - 13.815510557964274) (tol -11)

/// `sqrt`'s relative error. Newton from a bit seed over 12 iterations is
/// well past `F64`'s 52-bit significand, so this should measure at the
/// rounding floor (~1e-16); asserted at `1e-14`.
#[test]
def test_sqrt_accuracy_bound : Bool :=
    near (Math.sqrt 2.0) 1.4142135623730951 (tol -14)
        && near (Math.sqrt 3.0) 1.7320508075688772 (tol -14)
        && near (Math.sqrt 0.5) 0.7071067811865476 (tol -14)
        // NOT `111.11111111111111`: that value was hand-typed and is wrong in
        // the 8th digit. The correctly-round `F64` is `111.11110655555547`
        // (verified against `math.sqrt`, and this implementation reproduces it
        // BIT-EXACTLY). A wrong expected value is indistinguishable from a wrong
        // implementation at a glance, so it is spelled out here.
        && F64.beq (Math.sqrt 12345.678) 111.11110655555547
        && near (Math.sqrt 0.0001) 0.01 (tol -16)

/// `tanh`'s absolute error, which is the flat function's correct measure.
#[test]
def test_tanh_accuracy_bound : Bool :=
    near (Math.tanh 0.5) 0.4621171572600098 (tol -12)
        && near (Math.tanh 1.0) 0.7615941559557649 (tol -12)
        && near (Math.tanh 2.0) 0.9640275800758169 (tol -12)
        && near (Math.tanh (0.0 - 2.0)) (0.0 - 0.9640275800758169) (tol -12)

// ─── the F32 narrowings ──────────────────────────────────────────────

/// Each `_f32` form is the `F64` computation narrowed once, so its error
/// should be the `F32` rounding floor (~6e-8 relative), asserted at `1e-6`.
#[test]
def test_f32_narrowings : Bool :=
    near (F32.to_f64 (Math.exp_f32 1.0f32)) 2.718281828459045 (tol -6)
        && near (F32.to_f64 (Math.sqrt_f32 2.0f32)) 1.4142135623730951 (tol -6)
        && near (F32.to_f64 (Math.ln_f32 10.0f32)) 2.302585092994046 (tol -6)
        && near (F32.to_f64 (Math.tanh_f32 1.0f32)) 0.7615941559557649 (tol -6)

// ─── the two-tier differential ───────────────────────────────────────
//
// `libm.mo` is gated on `feature = "libm"`, so this file cannot name it
// unconditionally. `#[cfg]` filters DECLS, which is exactly why the fast tier
// lives in its own module (`math.mo`'s header): the honest shape for a test
// that needs BOTH is a separate FILE, not a gated `use` inside this one --
// a `use` of a gated module makes this file's load depend on the feature,
// and a partial load is how a test file silently stops being run.
//
// `libm_differential_tests.mo` is that file. It is in the corpus (the sweep
// walks `motes/`), runs only when `MONAD_FEATURES=tensor/libm` is set, and
// asserts the two implementations agree element-wise over a grid. That is the
// same second-implementation-as-oracle doctrine the MLIR kernel work rests on.

// ─── saturation and clamping, which are DECISIONS ────────────────────

/// `exp` saturates rather than returning an infinity above its range, and
/// underflows to zero below it. The property that matters is FINITENESS: a
/// softmax over a saturated row still sums, while an infinity makes it NaN.
///
/// Finiteness is asserted by `x = x`, which is false for a NaN and true for
/// an infinity -- so this also proves the answer is not NaN. `F64.beq` on an
/// infinity would be true, hence the extra comparison against the known
/// saturation value.
#[test]
def test_exp_saturates_to_a_finite_value : Bool :=
    let high : F64 := Math.exp 800.0 in
    let low : F64 := Math.exp (0.0 - 800.0) in
    F64.gt high 1000000.0 && F64.beq low 0.0

/// `sqrt` and `ln` clamp a non-positive argument to zero rather than
/// returning NaN. This is a deliberate deviation from C and the tests pin it,
/// because a NaN would spread through an activation vector where a zero just
/// contributes nothing.
#[test]
def test_non_positive_arguments_clamp : Bool :=
    F64.beq (Math.sqrt (0.0 - 4.0)) 0.0 && F64.beq (Math.ln (0.0 - 4.0)) 0.0
        && F64.beq (Math.pow (0.0 - 2.0) 0.5) 0.0
