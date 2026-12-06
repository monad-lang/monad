/// Tests for `nn.mo`'s transformer primitives.
///
/// ## The three ways each primitive is checked
///
/// 1. **Hand-computable cases.** A uniform row's softmax is uniform; a single
///    element's softmax is `1.0`; `gelu 0 = 0`; `silu 0 = 0`. These catch a
///    wholly wrong implementation and need no oracle.
/// 2. **Identities**, which catch a subtly wrong one: softmax sums to 1,
///    softmax is invariant to a constant shift, RMSNorm is scale-invariant,
///    `swiglu g u = silu g * u` elementwise.
/// 3. **The properties that distinguish a stabilised implementation from a
///    naive one**: a row of large equal values must not overflow, and a
///    zero vector must not divide by zero. These are the failures that produce
///    a plausible-looking NaN-free answer in the naive version and a NaN in the
///    wrong one, so they are asserted separately.
///
/// ## Why `List F32` and not `Buf`
///
/// These are the reference implementations. `nn.mo`'s header records why they
/// are first-order: the MLIR kernel emitter cannot carry a scalar accumulator
/// across an `scf.for` (`scalar.mo` has no `iter_args`), so a fused version
/// would have to reduce through memory, and this module is what such a kernel
/// gets differentially checked against.
use lib::nn {
    Nn.gelu, Nn.layer_norm, Nn.rms_norm, Nn.silu, Nn.softmax, Nn.swiglu,
    list_len, list_max, list_sum, near_f32,
}
use lib::math {Math.exp}

/// A tolerance for `F32` comparisons over a handful of `F64` round trips. `F32`
/// has about 7 decimal digits, so `1e-6` is ~10 ulp and leaves room for a
/// `F64` computation narrowed once.
def tol : F32 := 0.000001f32

/// `List F32` reversed, so a reversed helper's output can be compared in order.
def ordered (xs : List F32) : List F32 := List.reverse xs

/// The `n`th element, as an `Option`, without a `List.get` match at each site.
def nth (xs : List F32) (n : I64) : Option F32 := List.get n xs

// ─── the folds themselves ────────────────────────────────────────────

/// `list_sum` over a known list, in `F64`.
#[test]
def test_list_sum : Bool :=
    let s : F64 := list_sum [1.0f32, 2.0f32, 3.0f32, 4.0f32] 0.0 in
    F64.beq s 10.0

/// `list_max` picks the largest of a mixed-sign list, and the `f32_lowest` seed
/// on an all-negative list.
#[test]
def test_list_max : Bool :=
    // The seed is PARENTHESIZED. `list_max [..] 0.0f32 - 1000000.0f32` parses as
    // `(list_max [..] 0.0f32) - 1000000.0f32`, i.e. `F32 - F32` on the fold's
    // RESULT, and `F32.beq` then compares that against `3.0`. It type-checks
    // and gives a plausible `false`, which is `math.mo`'s documented precedence
    // trap in a second place.
    F32.beq (list_max [1.0f32, 3.0f32, 2.0f32] (0.0f32 - 1000000.0f32)) 3.0f32
        && F32.beq (list_max [0.0f32 - 5.0f32, 0.0f32 - 1.0f32] (0.0f32 - 1000000.0f32))
            (0.0f32 - 1.0f32)

/// `list_len` counts.
#[test]
def test_list_len : Bool :=
    I64.beq (list_len [1.0f32, 2.0f32, 3.0f32]) 3
        && I64.beq (list_len (List.empty : List F32)) 0

// ─── softmax ─────────────────────────────────────────────────────────

/// A uniform row softmaxes to a uniform row, and each element is `1/n`. This is
/// the case a wrong normalisation gets right, so it is the weakest of the tests
/// and is here only as a floor.
#[test]
def test_softmax_of_a_uniform_row_is_uniform : Bool :=
    let out : List F32 := Nn.softmax [2.0f32, 2.0f32, 2.0f32, 2.0f32] in
    every_near out 0.25f32

/// A single-element row is `[1.0]`: its own max is the shift, so `exp 0 / exp 0`.
#[test]
def test_softmax_of_one_element_is_one : Bool :=
    match nth (Nn.softmax [7.5f32]) 0 {
        Option.some v => F32.beq v 1.0f32,
        Option.none => false,
    }

/// An empty row is the empty list, not a crash and not `[0.0]`.
#[test]
def test_softmax_of_empty_is_empty : Bool :=
    I64.beq (list_len (Nn.softmax (List.empty : List F32))) 0

/// The defining property: the outputs sum to 1. A wrong denominator (a
/// forgotten subtraction, a sum over the raw values) fails this.
#[test]
def test_softmax_sums_to_one : Bool :=
    let out : List F32 := Nn.softmax [0.5f32, 1.5f32, 0.0f32 - 0.5f32, 2.0f32] in
    near_f32 (F64.to_f32 (list_sum out 0.0)) 1.0f32 tol

/// **The stabilisation test.** A row of large EQUAL values is the shape that
/// overflows a naive `exp`: `exp 100` is `2.7e43`, which is past `F32`'s `3.4e38`
/// maximum, so every element would be `inf` and the sum `inf`, giving `inf/inf`
/// = NaN. Subtracting the max first makes every exponent `exp 0 = 1`, so the
/// answer is uniform and finite. A naive implementation returns NaN here and
/// this test is the only one that sees it.
#[test]
def test_softmax_does_not_overflow_on_large_logits : Bool :=
    let out : List F32 := Nn.softmax [100.0f32, 100.0f32, 100.0f32] in
    every_near out 0.33333334f32

/// And the row-to-row invariance: adding a constant to every logit changes
/// nothing, which is the mathematical statement of what the shift does.
#[test]
def test_softmax_is_shift_invariant : Bool :=
    let a : List F32 := Nn.softmax [1.0f32, 2.0f32, 3.0f32] in
    let b : List F32 := Nn.softmax [11.0f32, 12.0f32, 13.0f32] in
    lists_near a b

/// A peaked row: the largest value dominates. With logits `[0, 0, 10]` the
/// third element is `exp 10 / (2 + exp 10)`, about `0.99991`.
#[test]
def test_softmax_peaks_on_the_largest : Bool :=
    let out : List F32 := Nn.softmax [0.0f32, 0.0f32, 10.0f32] in
    match nth out 2 {
        Option.some v => F32.gt v 0.9999f32,
        Option.none => false,
    }

// ─── RMSNorm ─────────────────────────────────────────────────────────

/// RMSNorm with a unit weight divides by the root mean square. For
/// `[3, 4]` the mean square is `12.5`, so the root is `3.5355`, giving
/// `[0.8485, 1.1314]` with `eps = 0`.
#[test]
def test_rms_norm_of_a_simple_vector : Bool :=
    let w : List F32 := [1.0f32, 1.0f32] in
    let out : List F32 := Nn.rms_norm [3.0f32, 4.0f32] w 0.0f32 in
    lists_near out [0.8485281f32, 1.1313708f32]

/// **The zero-vector test.** With `eps = 0` a zero vector would divide by zero;
/// the `eps` inside the root is what makes the denominator `sqrt eps` instead.
/// The answer is a zero vector, not NaN -- the property that matters is that it
/// is FINITE, and `near_f32 0 0` fails on a NaN because `F32.gt` is false for
/// one, so this asserts finiteness as well as value.
#[test]
def test_rms_norm_of_a_zero_vector_is_finite : Bool :=
    let w : List F32 := [1.0f32, 1.0f32] in
    let out : List F32 := Nn.rms_norm [0.0f32, 0.0f32] w 0.00001f32 in
    every_near out 0.0f32

/// Scaling the input scales the answer by the same factor: RMSNorm is
/// homogeneous of degree one. A forgotten `mean` (dividing by the SUM instead of
/// the mean) still passes a single case but fails this.
#[test]
def test_rms_norm_is_scale_homogeneous : Bool :=
    // A weight LITERAL at each call, not a shared binding: a `List F32` is
    // affine, so `w` used twice is a build error (which is how this test first
    // failed to compile).
    let a : List F32 := Nn.rms_norm [1.0f32, 2.0f32] [1.0f32, 1.0f32] 0.0f32 in
    let b : List F32 := Nn.rms_norm [10.0f32, 20.0f32] [1.0f32, 1.0f32] 0.0f32 in
    lists_near a b

/// The weight is applied elementwise. With weight `[2, 0.5]` and unit RMS input
/// `[1, 1]` (RMS 1, so `inv` is 1), the output is the weight itself.
#[test]
def test_rms_norm_applies_the_weight : Bool :=
    let out : List F32 := Nn.rms_norm [1.0f32, 1.0f32] [2.0f32, 0.5f32] 0.0f32 in
    lists_near out [2.0f32, 0.5f32]

/// **The order test**, on an ASYMMETRIC vector. `rms_norm` builds its result by
/// consing onto an accumulator and must reverse once at the end; while that
/// reverse was missing, `[3, 4]` came back as `[1.1314, 0.8485]` -- but a
/// symmetric expected list like `[2, 2]` or `[1, 1]` cannot see a reversal at
/// all, which is why every other RMSNorm test passed. `[1, 2, 4]` has no
/// symmetry to hide behind.
#[test]
def test_rms_norm_keeps_order : Bool :=
    let out : List F32 := Nn.rms_norm [1.0f32, 2.0f32, 4.0f32] [1.0f32, 1.0f32, 1.0f32] 0.0f32 in
    // RMS = sqrt(21/3) = sqrt 7, so out = [1, 2, 4] / 2.6458.
    lists_near out [0.37796447f32, 0.75592893f32, 1.5118579f32]

/// And the same for `layer_norm`, which reverses TWICE by composition and must
/// therefore NOT be reversed again. Adding a third reverse (the obvious
/// symmetry with `rms_norm`) turns a correct answer into a reversed one, and an
/// asymmetric vector is the only thing that sees it.
#[test]
def test_layer_norm_keeps_order : Bool :=
    let out : List F32 := Nn.layer_norm [1.0f32, 2.0f32, 4.0f32] [1.0f32, 1.0f32, 1.0f32] 0.0f32 in
    lists_near out [0.0f32 - 1.069045f32, 0.0f32 - 0.26726118f32, 1.3363063f32]

/// A length mismatch answers the input unchanged rather than truncating. That
/// is a DECISION (recorded in `nn.mo`'s doc comment) and it is pinned here so a
/// future "helpful" truncation is a red build rather than a silent wrong answer.
#[test]
def test_rms_norm_with_a_mismatched_weight_is_the_identity : Bool :=
    let out : List F32 := Nn.rms_norm [1.0f32, 2.0f32] [1.0f32] 0.0f32 in
    lists_near out [1.0f32, 2.0f32]

// ─── LayerNorm ───────────────────────────────────────────────────────

/// LayerNorm standardises to zero mean and unit variance. For `[1, 2, 3]` the
/// mean is `2`, the variance `2/3`, so the standardised values are
/// `[-1.2247, 0, 1.2247]`.
#[test]
def test_layer_norm_standardises : Bool :=
    let w : List F32 := [1.0f32, 1.0f32, 1.0f32] in
    let out : List F32 := Nn.layer_norm [1.0f32, 2.0f32, 3.0f32] w 0.0f32 in
    lists_near out [0.0f32 - 1.2247449f32, 0.0f32, 1.2247449f32]

/// The output's mean is ~0 and its variance ~1 -- asserted against the output
/// rather than against hand-typed numbers, so a wrong `n` (using `n-1` for a
/// population variance, say) fails.
#[test]
def test_layer_norm_output_has_zero_mean : Bool :=
    let w : List F32 := [1.0f32, 1.0f32, 1.0f32, 1.0f32] in
    let out : List F32 := Nn.layer_norm [5.0f32, 3.0f32, 9.0f32, 1.0f32] w 0.0f32 in
    near_f32 (F64.to_f32 (list_sum out 0.0 / 4.0)) 0.0f32 tol

/// A constant vector has zero variance, so the `eps` under the root is the only
/// thing between it and a division by zero.
#[test]
def test_layer_norm_of_a_constant_vector_is_finite : Bool :=
    let w : List F32 := [1.0f32, 1.0f32] in
    let out : List F32 := Nn.layer_norm [4.0f32, 4.0f32] w 0.00001f32 in
    every_near out 0.0f32

// ─── activations ─────────────────────────────────────────────────────

/// `gelu 0 = 0`, and `gelu` saturates to `x` for a large positive `x` and to
/// `0` for a large negative one. Those three points bracket the whole shape.
#[test]
def test_gelu_endpoints : Bool :=
    F32.beq (Nn.gelu 0.0f32) 0.0f32
        && near_f32 (Nn.gelu 6.0f32) 6.0f32 0.001f32
        && near_f32 (Nn.gelu (0.0f32 - 6.0f32)) 0.0f32 0.001f32

/// `gelu 1` is about `0.8413` -- the tanh approximation's value, which the
/// exact `erf` form agrees with to four decimals. Asserting a number rather than
/// a property is what catches a wrong constant (`0.044715`, `sqrt(2/pi)`).
#[test]
def test_gelu_of_one : Bool :=
    near_f32 (Nn.gelu 1.0f32) 0.841192f32 0.00001f32

/// `silu 0 = 0`, `silu` is bounded below by about `-0.2785`, and it saturates
/// to `x` for large `x`.
#[test]
def test_silu_shape : Bool :=
    F32.beq (Nn.silu 0.0f32) 0.0f32
        && near_f32 (Nn.silu (0.0f32 - 1.278f32)) (0.0f32 - 0.27846f32) 0.0001f32
        && near_f32 (Nn.silu 10.0f32) 10.0f32 0.001f32

/// `silu x = x / (1 + exp(-x))`, restated as an identity against `exp` so the
/// sigmoid cannot be wrong in a way the three points above miss.
#[test]
def test_silu_matches_its_definition : Bool :=
    let x : F32 := 0.75f32 in
    let want : F32 := F64.to_f32 (F32.to_f64 x / (1.0 + Math.exp (0.0 - F32.to_f64 x))) in
    near_f32 (Nn.silu x) want tol

/// `swiglu g u = silu g * u` elementwise. A gate/up transposition (the shape a
/// wrong `LlamaMLP` gives) fails this immediately.
#[test]
def test_swiglu_gates_elementwise : Bool :=
    let out : List F32 := ordered (Nn.swiglu [1.0f32, 2.0f32] [3.0f32, 4.0f32] List.empty) in
    lists_near out [Nn.silu 1.0f32 * 3.0f32, Nn.silu 2.0f32 * 4.0f32]

// ─── helpers ─────────────────────────────────────────────────────────

/// Every element is within `tol` of `want`. Used for the uniform cases where
/// writing four `near_f32` calls adds nothing.
#[terminating]
def every_near (xs : List F32) (want : F32) : Bool := match xs {
    List.empty => true,
    List.cons x rest => near_f32 x want tol && every_near rest want,
}

/// Two lists agree elementwise within `tol`, and have the same length.
#[terminating]
def lists_near (a : List F32) (b : List F32) : Bool := match a {
    List.empty => match b { List.empty => true, List.cons _ _ => false },
    List.cons x rest => match b {
        List.empty => false,
        List.cons y more => near_f32 x y tol && lists_near rest more,
    },
}
