/// The row-vector arithmetic a forward pass composes.
///
/// Kept separate from `forward.mo` so each primitive can be TESTED before
/// anything composes it. That split is deliberate: the first attempt at the
/// forward pass wrote ~400 lines of index arithmetic and then debugged twenty
/// type errors at once, which is how a transposed index survives to production.
/// Here every function is small, pure, and checked against a hand-computed
/// value before a caller sees it.
///
/// ## The conventions both sides must agree on
///
/// * A MATRIX is `List (List F32)`, rows outer, so `[2][3]` is two rows of
///   three. The outer length is the row count and each inner length is the
///   column count -- there is no separate ``rows`/`cols` pair to disagree with
///   the data.
/// * A WEIGHT is `[out][in]`: output `i`'s coefficients are `w[i]`, contiguous.
///   That is what a trainer stores, so `matvec` is a dot product per row with
///   NO transpose -- and therefore no place for a transposition to be wrong.
/// * Every function returns in the same order it was given. Where an
///   accumulator would reverse, the reversal happens exactly once, at the end,
///   and there is a test for it (`nn.mo`'s header records why this matters: a
///   misplaced reverse passes every symmetric fixture).
use std::derive {}

use tensor::math {Math.rsqrt}
use tensor::lib {Nn.softmax}

// ─── single rows ─────────────────────────────────────────────────────

/// `xs[start .. start+len)`, or SHORT if the range runs past the end.
///
/// A short row rather than a padded one is deliberate: a caller with a length
/// bug then gets a LENGTH it can measure (`List.length`), instead of a full row
/// whose tail is silent zeroes. Zeroes are the worst possible filler here --
/// they look like real activations.
///
/// The recursion stops at the END OF THE INPUT as well as at `len`, which is
/// what makes that true; the first version stopped only at `len` and padded
/// with `0.0`, and `test_slice_past_the_end_is_short` caught it.
#[terminating]
pub def take_row (xs : Shared (List F32)) (start : I64) (len : I64) (j : I64)
    (acc : List F32) : List F32 :=
    if I64.lt j len
    then Shared.read xs (fn xs1 => match List.get (start + j) xs1 {
        Option.none => List.reverse acc,
        Option.some x => take_row xs start len (j + 1) (List.cons x acc),
    })
    else List.reverse acc

/// `a + b`, elementwise. The shorter one wins, so a length mismatch cannot
/// read out of range.
#[terminating]
pub def vadd_go (a b : List F32) (acc : List F32) : List F32 := match a {
    List.empty => List.reverse acc,
    List.cons x rest => match b {
        List.empty => List.reverse acc,
        List.cons y more => vadd_go rest more (List.cons (x + y) acc),
    },
}

pub def vadd (a b : List F32) : List F32 := vadd_go a b List.empty

/// `a · b`. The shorter one wins, for the same reason as `vadd`.
#[terminating]
pub def dot_go (a b : List F32) (acc : F32) : F32 := match a {
    List.empty => acc,
    List.cons x rest => match b {
        List.empty => acc,
        List.cons y more => dot_go rest more (acc + (x * y)),
    },
}

pub def dot (a b : List F32) : F32 := dot_go a b 0.0f32

/// `xs * k`, elementwise.
#[terminating]
pub def vscale_go (k : F32) (xs : List F32) (acc : List F32) : List F32 := match xs {
    List.empty => List.reverse acc,
    List.cons x rest => vscale_go k rest (List.cons (x * k) acc),
}

pub def vscale (k : F32) (xs : List F32) : List F32 := vscale_go k xs List.empty

// ─── matrices ────────────────────────────────────────────────────────

/// A flat row-major buffer as rows of `cols` each.
#[terminating]
pub def rows_of (flat : Shared (List F32)) (cols : I64) (n_rows : I64) (i : I64)
    (acc : List (List F32)) : List (List F32) :=
    if I64.lt i n_rows
    then rows_of flat cols n_rows (i + 1)
        (List.cons (take_row flat (i * cols) cols 0 List.empty) acc)
    else List.reverse acc

/// Rows, flattened back to a row-major buffer. Appends each row's tail, so no
/// reversal is involved and order cannot be lost.
#[terminating]
pub def flatten (rows : Shared (List (List F32))) (i : I64) (n : I64)
    (acc : List F32) : List F32 :=
    if I64.lt i n
    then
        let row : List F32 := Shared.read rows (fn rs => match List.get i rs {
            Option.some r => r,
            Option.none => List.empty,
        }) in
        flatten rows (i + 1) n (List.append ((acc)) row)
    else acc

// ─── matrix × vector ─────────────────────────────────────────────────

/// `w · x` for `w : [out][in]` and `x : [in]`: the linear map a checkpoint's
/// natural `[out, in]` row-major weight performs.
///
/// NO TRANSPOSE. Output `i` is `x` dotted with `w[i]`, which is a contiguous
/// row of a `[out, in]` weight -- so there is no index swap here for a
/// transposition to be wrong in. `test_matvec` uses a NON-SQUARE weight
/// (`[2][3]`), because a square one makes a transposed map indistinguishable.
#[terminating]
pub def matvec (w : Shared (List (List F32))) (x : Shared (List F32)) (i : I64)
    (n_out : I64) (acc : List F32) : List F32 :=
    if I64.lt i n_out
    then
        let row : List F32 := Shared.read w (fn ws => match List.get i ws {
            Option.some r => r,
            Option.none => List.empty,
        }) in
        matvec w x (i + 1) n_out
            (List.cons (Shared.read x (fn xs => dot row xs)) acc)
    else List.reverse acc

/// `matvec` over every row of `xs`.
#[terminating]
pub def apply_rows (w : Shared (List (List F32))) (x : Shared (List (List F32)))
    (n_rows : I64) (n_out : I64) (i : I64) (acc : List (List F32)) : List (List F32) :=
    if I64.lt i n_rows
    then
        let row : List F32 := Shared.read x (fn xs => match List.get i xs {
            Option.some r => r,
            Option.none => List.empty,
        }) in
        apply_rows w x n_rows n_out (i + 1)
            (List.cons (matvec w (Shared.of row) 0 n_out List.empty) acc)
    else List.reverse acc

// ─── causal attention, one head ──────────────────────────────────────

/// The causal mask's fill.
///
/// A large NEGATIVE FINITE value, not `-inf`: `softmax` subtracts the row
/// maximum, and `-inf - -inf` is NaN, which would poison every element of that
/// row rather than just the masked one.
pub def mask_value : F32 := 0.0f32 - 1000000000.0f32

/// The score for query `i` against key `j`: a dot product, scaled, and MASKED
/// when `j > i`.
///
/// The mask is the whole reason this is not a plain matmul. Without it every
/// position attends to the future -- so a model trained this way has a fine
/// loss and generates nonsense, because it is reading its own answer.
pub def score (q_row k_row : Shared (List F32)) (scale : F32) (i : I64) (j : I64) : F32 :=
    if I64.lt i j
    then mask_value
    else (Shared.read q_row (fn q => Shared.read k_row (fn k => dot q k))) * scale

/// One query row's output: `softmax(masked scores) @ v`.
///
/// `v` is `[seq][hd]`, so the result's column `c` is
/// `sum_t probs[t] * v[t][c]`. Written as a per-column fold rather than as a
/// matvec because `probs` is a ROW of the score matrix, not a weight.
#[terminating]
pub def attend_row_out (v : Shared (List (List F32))) (probs : Shared (List F32))
    (n_keys : I64) (hd : I64) (c : I64) (acc : List F32) : List F32 :=
    if I64.lt c hd
    then
        attend_row_out v probs n_keys hd (c + 1)
            (List.cons (column_dot v probs n_keys c 0 0.0f32) acc)
    else List.reverse acc

#[terminating]
def column_dot (v : Shared (List (List F32))) (probs : Shared (List F32))
    (n_keys : I64) (c : I64) (t : I64) (acc : F32) : F32 :=
    if I64.lt t n_keys
    then
        let p : F32 := Shared.read probs (fn ps => match List.get t ps {
            Option.some x => x,
            Option.none => 0.0f32,
        }) in
        let row : List F32 := Shared.read v (fn vs => match List.get t vs {
            Option.some r => r,
            Option.none => List.empty,
        }) in
        let x : F32 := match List.get c ((row)) {
            Option.some y => y,
            Option.none => 0.0f32,
        } in
        column_dot v probs n_keys c (t + 1) (acc + (p * x))
    else acc

// ─── attention, assembled ────────────────────────────────────────────

/// The scores and softmax for one query row, as the probabilities over keys.
///
/// `softmax` is applied to the MASKED row, so masked positions get probability
/// `~0` rather than being filtered out -- the standard formulation, and the one
/// that keeps the row summing to 1.
#[terminating]
pub def probs_row (q : Shared (List (List F32))) (k : Shared (List (List F32)))
    (scale : F32) (qi : I64) (n_keys : I64) (j : I64) (acc : List F32) : List F32 :=
    if I64.lt j n_keys
    then
        let q_row : List F32 := Shared.read q (fn qs => match List.get qi qs {
            Option.some r => r,
            Option.none => List.empty,
        }) in
        let k_row : List F32 := Shared.read k (fn ks => match List.get j ks {
            Option.some r => r,
            Option.none => List.empty,
        }) in
        probs_row q k scale qi n_keys (j + 1)
            (List.cons (score (Shared.of q_row) (Shared.of k_row) scale qi j) acc)
    else Nn.softmax (List.reverse acc)

/// Every query row's attended output: `[seq][hd]`.
#[terminating]
pub def attend_all (q : Shared (List (List F32))) (k v : Shared (List (List F32)))
    (scale : F32) (seq : I64) (hd : I64) (i : I64) (acc : List (List F32))
    : List (List F32) :=
    if I64.lt i seq
    then
        let probs : List F32 := probs_row q k scale i seq 0 List.empty in
        let row : List F32 :=
            attend_row_out v (Shared.of probs) seq hd 0 List.empty in
        attend_all q k v scale seq hd (i + 1) (List.cons row acc)
    else List.reverse acc

/// `1 / sqrt hd`, the standard attention scale.
pub def scale_of (hd : I64) : F32 := Math.rsqrt (I64.to_f64 hd) |> F64.to_f32
