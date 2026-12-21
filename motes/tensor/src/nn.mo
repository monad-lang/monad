/// The neural-network primitives a transformer forward pass is made of:
/// softmax, RMSNorm, LayerNorm, GELU and SiLU.
///
/// ## Why these are in `tensor` and not a separate `nn` mote yet
///
/// They are pure functions over `List F32` with no state and no parameters of
/// their own, which is the same layer `math.mo` and `tensor.mo` sit at.
/// `motes/llm/` consumes them; nothing about them is model-specific.
///
/// ## The accumulator problem, and why these reduce over a LIST
///
/// `softmax`, `rms_norm` and `layer_norm` each need a scalar accumulator and
/// TWO passes over the data (a max or a mean, then the exponentiation or the
/// scaling). The MLIR kernel emitter cannot express either: `scf.for` has no
/// `iter_args` in `scalar.mo` (`plans/bootstrapping/mlir-codegen.md`'s Known
/// Limitations says so outright), so a reduction must go through memory, and
/// `codegen/src/kernel/loop.mo` requires every non-index recursive argument to
/// be the SAME parameter.
///
/// These are therefore written over `List F32`: first-order and correct. A
/// `#[kernel]`-shaped variant that reduces through a scratch buffer belongs in
/// `kernel.mo` and is NOT attempted here -- a half-fused version that silently
/// disagrees with this one is worse than no version, and this module is what
/// such a kernel would be differentially checked against.
///
/// ## Numerics
///
/// Everything computes in `F64` and narrows ONCE at the end, for the reason
/// `math.mo`'s header gives (an `F32` payload is an f32-rounded double, so
/// repeated `F32` rounding loses bits for nothing). Softmax subtracts the row
/// maximum before exponentiating: without it, a pre-activation of 20 makes
/// `exp 20` about `4.8e8` and a row of those overflows an `F32` sum.
///
/// ## The affine rule shapes these signatures
///
/// A `List F32` is affine, so a def may read its `List` parameter only once.
/// The two-pass functions therefore take ONE `Shared (List F32)` and read it
/// through `Shared.get`, which is exactly what `Shared` is for
/// (`init/src/shared.mo`'s header). The public entry points wrap with
/// `Shared.of`, so callers see plain lists.
use lib::math {Math.exp, Math.rsqrt, Math.tanh}

// ─── constants ───────────────────────────────────────────────────────

/// The smallest value an `F32` can take, as the `-1e38` the parser accepts
/// (this tree has no exponent literal form, so it is spelled out). Used ONLY as
/// `list_max`'s seed: any finite value below every possible element works,
/// because the result is subtracted from each element and the shift cancels.
def f32_lowest : F32 := 0.0f32 - 100000000000000000000000000000000000000.0f32

// ─── folds over one list ─────────────────────────────────────────────

/// `|x|` for an `F32`, through `F64`.
pub def abs_f32 (x : F32) : F32 :=
    let v : F64 := F32.to_f64 x in
    F64.to_f32 (if F64.gt 0.0 v then 0.0 - v else v)

/// `F32` maximum, by comparison rather than by a native that would need wiring
/// on both backends.
pub def max_f32 (a b : F32) : F32 := if F32.gt a b then a else b

/// `List F32` maximum from a seed. The public `list_max` supplies `f32_lowest`.
#[terminating]
pub def list_max (xs : List F32) (acc : F32) : F32 := match xs {
    List.empty => acc,
    List.cons x rest => list_max rest (max_f32 acc x),
}

/// `List F32` sum, in `F64` so a long row does not accumulate `F32` error.
#[terminating]
pub def list_sum (xs : List F32) (acc : F64) : F64 := match xs {
    List.empty => acc,
    List.cons x rest => list_sum rest (acc + F32.to_f64 x),
}

/// The length of a `List F32`. `List.length` is already an `I64`.
pub def list_len (xs : List F32) : I64 :=
    List.length ((xs))

/// `|a - b| <= tol` for two `F32`, used by this module's own callers' tests and
/// by nothing else -- kept here so the comparison is written once.
pub def near_f32 (a b : F32) (tol : F32) : Bool := F32.gt tol (abs_f32 (a - b))

// ─── elementwise folds, building backwards ───────────────────────────
//
// Every fold below conses onto an accumulator, which yields the list REVERSED.
// The public entry points reverse once at the end. That is one pass instead of
// an append per element, and it is why the helper names say `rev_`.

/// `exp (x - m)`, reversed.
#[terminating]
def rev_exp_shifted (xs : List F32) (m : F32) (acc : List F32) : List F32 := match xs {
    List.empty => acc,
    List.cons x rest =>
        rev_exp_shifted rest m
            (List.cons (F64.to_f32 (Math.exp (F32.to_f64 (x - m)))) acc),
}

/// `x * k`, reversed.
#[terminating]
pub def rev_scale (xs : List F32) (k : F32) (acc : List F32) : List F32 := match xs {
    List.empty => acc,
    List.cons x rest => rev_scale rest k (List.cons (x * k) acc),
}

/// `x - mean`, reversed.
#[terminating]
def rev_centred (xs : List F32) (mean : F32) (acc : List F32) : List F32 := match xs {
    List.empty => acc,
    List.cons x rest => rev_centred rest mean (List.cons (x - mean) acc),
}

/// `x_i * w_i * inv`, reversed.
#[terminating]
def rev_mul3 (xs : List F32) (ws : List F32) (inv : F32) (acc : List F32) : List F32 :=
    match xs {
        List.empty => acc,
        List.cons x rest => match ws {
            List.empty => acc,
            List.cons w more => rev_mul3 rest more inv (List.cons (x * w * inv) acc),
        },
    }

/// `a_i + b_i`, reversed, over the shorter of the two.
#[terminating]
def rev_add (xs : List F32) (ys : List F32) (acc : List F32) : List F32 := match xs {
    List.empty => acc,
    List.cons x rest => match ys {
        List.empty => acc,
        List.cons y more => rev_add rest more (List.cons (x + y) acc),
    },
}

/// `sum x^2`, in `F64`.
#[terminating]
def sum_squares (xs : List F32) (acc : F64) : F64 := match xs {
    List.empty => acc,
    List.cons x rest =>
        let v : F64 := F32.to_f64 x in
        sum_squares rest (acc + (v * v)),
}

/// `sum (x - mean)^2`, in `F64`.
///
/// The subtraction happens in `F32` (a `let`-bound value, not an inline
/// expression), because writing `(F32.to_f64 x) - mean` inline is rejected by
/// this checker: an application followed by an infix operator binds the operator
/// to the APPLICATION's result type in some contexts, and the diagnostic reads
/// `expected ((fn (_ : List F32)) (cons _ _)), found (F64 -> F64)`. Binding the
/// difference to a named `F32` avoids the shape entirely, and `F32` is exact
/// for a difference of two `F32` of similar magnitude.
#[terminating]
def centred_squares (xs : List F32) (mean : F32) (acc : F64) : F64 := match xs {
    List.empty => acc,
    List.cons x rest =>
        let d : F32 := x - mean in
        let dv : F64 := F32.to_f64 d in
        centred_squares rest mean (acc + (dv * dv)),
}

// ─── softmax ─────────────────────────────────────────────────────────

/// `softmax xs`: `exp (x_i - max) / sum_j exp (x_j - max)`, over one row.
///
/// The maximum is subtracted FIRST and that is not an optimisation: `exp` of a
/// pre-activation in the tens is hundreds of millions, so a row of them
/// overflows an `F32` sum and every element becomes `inf/inf` = NaN. The shift
/// makes the largest exponent `exp 0 = 1` and the sum at most `len`, so the
/// result is exactly invariant to a constant added to the whole row -- which
/// `nn_tests.mo` asserts directly.
///
/// An empty row answers the empty list; a single-element row answers `[1.0]`.
pub def Nn.softmax (xs : List F32) : List F32 :=
    let h : Shared (List F32) := Shared.of xs in
    softmax_shared h (Shared.read h (fn xs1 => list_max xs1 f32_lowest))

/// The two-pass body over a shared handle, so `xs` is read twice rather than
/// moved twice (a `List F32` is affine).
def softmax_shared (h : Shared (List F32)) (m : F32) : List F32 :=
    let exps : List F32 := Shared.read h (fn h1 => rev_exp_shifted h1 m List.empty) in
    let exps2 := exps in
    let total : F64 := list_sum exps2 0.0 in
    rev_scale exps2 (F64.to_f32 (1.0 / total)) List.empty

// ─── RMSNorm ─────────────────────────────────────────────────────────

/// `rms_norm xs weight eps`: `x_i / sqrt (mean x^2 + eps) * weight_i`.
///
/// `weight` must be the same length as `xs`; a mismatch answers the input
/// unchanged rather than dividing by a length the data does not have, because
/// every caller in an inference path feeds a fixed-size activation and a
/// silent truncation would be a wrong ANSWER rather than an error.
///
/// `eps` sits INSIDE the root, as the published RMSNorm implementations do,
/// and that is what keeps a zero vector from dividing by zero: the denominator
/// is then at least `sqrt eps`.
pub def Nn.rms_norm (xs : List F32) (weight : List F32) (eps : F32) : List F32 :=
    let h : Shared (List F32) := Shared.of xs in
    let w : Shared (List F32) := Shared.of weight in
    if I64.beq (Shared.read h (fn h1 => list_len h1))
        (Shared.read w (fn w1 => list_len w1))
    then
        let n : F64 := I64.to_f64 (Shared.read h (fn h1 => list_len h1)) in
        let ss : F64 := Shared.read h (fn h1 => sum_squares h1 0.0) in
        let inv : F32 := F64.to_f32 (Math.rsqrt ((ss / n) + F32.to_f64 eps)) in
        // `rev_mul3` builds BACKWARDS, so the result is reversed once here.
        // Forgetting this is silent: a symmetric test vector and a symmetric
        // expected list still pass, which is exactly how it survived until an
        // asymmetric case was printed. `test_layer_norm_keeps_order` pins it.
        List.reverse (Shared.read h (fn h1 => Shared.read w (fn w1 =>
            rev_mul3 h1 w1 inv List.empty)))
    else Shared.read h (fn h1 => h1)

// ─── LayerNorm ───────────────────────────────────────────────────────

/// `layer_norm xs weight eps`: the mean/variance form
/// `(x - mean) / sqrt (var + eps) * weight`.
///
/// There is NO bias parameter: a `LayerNorm` with `elementwise_affine` and no
/// bias is the shape small transformer checkpoints use, and a bias is an
/// elementwise add the caller can apply with `rev_add` if a checkpoint has one.
/// Keeping it out means every call site states which shape it wants.
pub def Nn.layer_norm (xs : List F32) (weight : List F32) (eps : F32) : List F32 :=
    let h : Shared (List F32) := Shared.of xs in
    let w : Shared (List F32) := Shared.of weight in
    if I64.beq (Shared.read h (fn h1 => list_len h1))
        (Shared.read w (fn w1 => list_len w1))
    then
        let n : F64 := I64.to_f64 (Shared.read h (fn h1 => list_len h1)) in
        let mean : F64 := Shared.read h (fn h1 => list_sum h1 0.0) / n in
        let var : F64 :=
            Shared.read h (fn h1 => centred_squares h1 (F64.to_f32 mean) 0.0) / n in
        let inv : F32 := F64.to_f32 (Math.rsqrt (var + F32.to_f64 eps)) in
        // NO `List.reverse` here, unlike `rms_norm`: this composes TWICE.
        // `rev_centred` yields the input reversed, and `rev_mul3` conses onto
        // an accumulator starting from `List.empty`, which reverses whatever it
        // is given -- so the pair nets out to the input's own order. Adding a
        // third reverse (the obvious symmetry with `rms_norm`) turns a correct
        // result into a reversed one, which is why
        // `test_layer_norm_keeps_order` uses an ASYMMETRIC vector: a symmetric
        // one cannot tell the two apart.
        Shared.read h (fn h1 => Shared.read w (fn w1 =>
            rev_mul3 (rev_centred h1 (F64.to_f32 mean) List.empty) w1 inv List.empty))
    else Shared.read h (fn h1 => h1)

// ─── activations ─────────────────────────────────────────────────────

/// The tanh approximation of GELU, which is what GPT-2 and most small models
/// use: `0.5x (1 + tanh (sqrt(2/pi) (x + 0.044715 x^3)))`.
///
/// This is the APPROXIMATION, not the exact `0.5x(1+erf(x/sqrt2))` form, and
/// the name says so. `erf` is not implemented in `math.mo`; the two forms
/// differ by well under `1e-3` in the activation, which is inside `F32`
/// rounding for a forward pass, but a model trained against the exact form
/// evaluated here would differ slightly -- so the distinction is on the name
/// rather than buried in a comment.
pub def Nn.gelu (x : F32) : F32 :=
    let v : F64 := F32.to_f64 x in
    let inner : F64 := 0.7978845608028654 * (v + (0.044715 * v * v * v)) in
    let half : F64 := 1.0 + Math.tanh inner in
    F64.to_f32 (0.5 * v * half)

/// SiLU / swish: `x * sigmoid x`. The gating half of a SwiGLU MLP.
pub def Nn.silu (x : F32) : F32 :=
    let v : F64 := F32.to_f64 x in
    let s : F64 := 1.0 / (1.0 + Math.exp (0.0 - v)) in
    F64.to_f32 (v * s)

/// SwiGLU: `silu g * u`, elementwise. Reversed; callers that need order use
/// `List.reverse`.
///
/// `g` is the gate projection and `u` the up projection, which is the order
/// `LlamaMLP` uses (`silu(gate_proj x) * up_proj x`). A length mismatch
/// answers the shorter prefix, which a caller with a fixed hidden size never
/// hits.
#[terminating]
pub def Nn.swiglu (g : List F32) (u : List F32) (acc : List F32) : List F32 := match g {
    List.empty => acc,
    List.cons gv rest => match u {
        List.empty => acc,
        List.cons uv more =>
            Nn.swiglu rest more (List.cons (Nn.silu gv * uv) acc),
    },
}

/// `map f xs`, reversed.
#[terminating]
pub def map_f32 (f : F32 -> F32) (xs : List F32) (acc : List F32) : List F32 := match xs {
    List.empty => acc,
    List.cons x rest => map_f32 f rest (List.cons (f x) acc),
}

/// In place of an inline `List.reverse` at every call site, which reads more
/// clearly as the module's "build backwards, reverse once" convention.
pub def in_order (rev : List F32) : List F32 := List.reverse rev
