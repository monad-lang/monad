/// The transformer forward pass.
///
/// Composes `rows.mo`'s VERIFIED primitives (`slice`, `dot`, `matvec`,
/// `rows_of`, `flatten`, `score`, `attend_all`) into one pass. Every piece
/// below is a few lines of composition; the arithmetic that could be wrong in
/// an interesting way already has a test with a hand-computed value.
///
/// That ordering is the lesson from the first attempt: ~400 lines written at
/// once, then twenty type errors debugged together, is how a transposed index
/// survives.
///
/// ## The architecture
///
///     x = embed(token)
///     for each layer:
///         x = x + attention(rms_norm(x, attn_norm))
///         x = x + down(swiglu(gate(rms_norm(x, mlp_norm)), up(...)))
///     logits = (rms_norm(x, final_norm)) @ lm_head^T
///
/// Pre-norm, and both residuals add against the layer's OWN value -- never
/// against the normed copy. A residual against `h` discards `x`, turning a
/// refinement into a replacement; the model then runs and says nothing
/// sensible, which is the most damaging sign error in a transformer.
///
/// ## Not here
///
/// No position encoding, no KV cache, no sampling -- see `model.mo`'s header.
use std::derive {}

use tensor::lib {
    ModelConfig, Tensor, Tensor.to_list, Tensor.from_list,
    Nn.rms_norm, Nn.swiglu, Nn.silu, in_order,
}
use lib::model {Model, Layer, ModelError}
use lib::rows {
    take_row, vadd, dot, vscale, rows_of, flatten, matvec, apply_rows,
    probs_row, attend_row_out, attend_all, scale_of, mask_value,
}

// ─── weights, opened once ────────────────────────────────────────────

/// A `Tensor` as `[n_rows][n_cols]`. CONSUMES the tensor.
pub def weight_rows (t : Tensor) (n_rows : I64) (n_cols : I64) : List (List F32) :=
    rows_of (Shared.of (Tensor.to_list t)) n_cols n_rows 0 List.empty

/// A `Tensor` as one flat list. CONSUMES the tensor.
pub def weight_flat (t : Tensor) : List F32 := Tensor.to_list t

// ─── row maps ────────────────────────────────────────────────────────

/// `map f` over rows, keeping ORDER.
#[terminating]
pub def map_rows (f : List F32 -> List F32) (xs : Shared (List (List F32))) (i : I64)
    (n : I64) (acc : List (List F32)) : List (List F32) :=
    if I64.lt i n
    then
        let row : List F32 := match List.get i (Shared.get xs) {
            Option.some r => r,
            Option.none => List.empty,
        } in
        map_rows f xs (i + 1) n (List.cons (f row) acc)
    else List.reverse acc

/// `zipWith f` over two row lists. A row-count mismatch is REFUSED: two
/// activations of different heights means a shape bug upstream, and taking the
/// shorter prefix would hide it.
#[terminating]
def zip_rows (f : List F32 -> List F32 -> List F32) (xs ys : Shared (List (List F32)))
    (i : I64) (n : I64) (acc : List (List F32)) : Result ModelError (List (List F32)) :=
    if I64.lt i n
    then match List.get i (Shared.get xs) {
        Option.none => Result.err (ModelError.bad_shape "row counts disagree"),
        Option.some x => match List.get i (Shared.get ys) {
            Option.none => Result.err (ModelError.bad_shape "row counts disagree"),
            Option.some y => zip_rows f xs ys (i + 1) n (List.cons (f x y) acc),
        },
    }
    else Result.ok (List.reverse acc)

// ─── the pass ────────────────────────────────────────────────────────

/// The logits: one `[vocab_size]` row per input token.
pub def logits (m : Model) (tokens : List I64) : Result ModelError Tensor :=
    match m {
        { cfg, embed, layers, final_norm, lm_head } =>
            run cfg embed layers final_norm lm_head tokens,
    }

def run (cfg : ModelConfig) (embed : Tensor) (layers : List Layer)
    (final_norm : Tensor) (lm_head : Tensor) (tokens : List I64)
    : Result ModelError Tensor :=
    let ws : List (List F32) := weight_rows embed cfg.vocab_size cfg.d_model in
    let n : I64 := List.length (Shared.get (Shared.of tokens)) in
    match embed_tokens cfg (Shared.get (Shared.of ws)) tokens 0 n List.empty {
        Result.err e => Result.err e,
        Result.ok rows =>
            match each_layer cfg (Shared.get (Shared.of layers)) rows {
                Result.err e => Result.err e,
                Result.ok hidden => finish cfg final_norm lm_head hidden,
            },
    }

def finish (cfg : ModelConfig) (final_norm : Tensor) (lm_head : Tensor)
    (xs : List (List F32)) : Result ModelError Tensor :=
    let ws : List F32 := weight_flat final_norm in
    let n : I64 := List.length (Shared.get (Shared.of xs)) in
    let normed : List (List F32) :=
        map_rows (fn row => Nn.rms_norm row (Shared.get (Shared.of ws)) cfg.norm_eps)
            (Shared.of xs) 0 n List.empty in
    project cfg lm_head normed

/// Look every token's row up. An id outside the table is REFUSED: it would
/// read another row and produce a plausible embedding for a token that does
/// not exist.
#[terminating]
def embed_tokens (cfg : ModelConfig) (w : List (List F32)) (tokens : List I64)
    (i : I64) (n : I64) (acc : List (List F32)) : Result ModelError (List (List F32)) :=
    if I64.lt i n
    then match List.get i (Shared.get (Shared.of tokens)) {
        Option.none => Result.err (ModelError.bad_token "ran off the end of the token list"),
        Option.some tok =>
            let id : I64 := tok in
            if I64.lt id 0
            then Result.err (ModelError.bad_token ("negative token id " ++ I64.to_string id))
            else if I64.gt id (cfg.vocab_size - 1)
            then Result.err (ModelError.bad_token
                ("token id " ++ I64.to_string id ++ " is outside [0, "
                    ++ I64.to_string cfg.vocab_size ++ ")"))
            else match List.get id (Shared.get (Shared.of w)) {
                Option.none => Result.err (ModelError.bad_token "embedding table is too short"),
                Option.some row =>
                    embed_tokens cfg w tokens (i + 1) n (List.cons row acc),
            },
    }
    else Result.ok (List.reverse acc)

#[terminating]
def each_layer (cfg : ModelConfig) (layers : List Layer) (xs : List (List F32))
    : Result ModelError (List (List F32)) := match layers {
    List.empty => Result.ok xs,
    List.cons l rest =>
        match one_layer cfg l xs {
            Result.err e => Result.err e,
            Result.ok ys => each_layer cfg rest ys,
        },
}

def one_layer (cfg : ModelConfig) (l : Layer) (xs : List (List F32))
    : Result ModelError (List (List F32)) :=
    match l {
        { attn_norm, wq, wk, wv, wo, mlp_norm, w_gate, w_up, w_down } =>
            match attn_stage cfg attn_norm wq wk wv wo xs {
                Result.err e => Result.err e,
                Result.ok after_attn => mlp_stage cfg mlp_norm w_gate w_up w_down after_attn,
            },
    }

/// `x + attention(rms_norm(x))`.
def attn_stage (cfg : ModelConfig) (norm wq wk wv wo : Tensor) (x : List (List F32))
    : Result ModelError (List (List F32)) :=
    let ws : List F32 := weight_flat norm in
    let n : I64 := List.length (Shared.get (Shared.of x)) in
    let h : List (List F32) :=
        map_rows (fn row => Nn.rms_norm row (Shared.get (Shared.of ws)) cfg.norm_eps)
            (Shared.of x) 0 n List.empty in
    match attention cfg wq wk wv wo h {
        Result.err e => Result.err e,
        Result.ok att => zip_rows vadd (Shared.of x) (Shared.of att) 0 n List.empty,
    }

/// `x + down(swiglu(gate(rms_norm(x)), up(rms_norm(x))))`.
def mlp_stage (cfg : ModelConfig) (norm w_gate w_up w_down : Tensor) (x : List (List F32))
    : Result ModelError (List (List F32)) :=
    let ws : List F32 := weight_flat norm in
    let n : I64 := List.length (Shared.get (Shared.of x)) in
    let h : List (List F32) :=
        map_rows (fn row => Nn.rms_norm row (Shared.get (Shared.of ws)) cfg.norm_eps)
            (Shared.of x) 0 n List.empty in
    match gate_up (cfg) w_gate w_up h {
        Result.err e => Result.err e,
        Result.ok a =>
            match down_project cfg w_down a {
                Result.err e => Result.err e,
                Result.ok o => zip_rows vadd (Shared.of x) (Shared.of o) 0 n List.empty,
            },
    }

def gate_up (cfg : ModelConfig) (w_gate w_up : Tensor) (h : List (List F32))
    : Result ModelError (List (List F32)) :=
    let n : I64 := List.length (Shared.get (Shared.of h)) in
    let g : List (List F32) :=
        apply_rows (Shared.of (weight_rows w_gate cfg.d_ff cfg.d_model))
            (Shared.of h) n cfg.d_ff 0 List.empty in
    let u : List (List F32) :=
        apply_rows (Shared.of (weight_rows w_up cfg.d_ff cfg.d_model))
            (Shared.of h) n cfg.d_ff 0 List.empty in
    zip_rows (fn a b => in_order (Nn.swiglu a b List.empty)) (Shared.of g) (Shared.of u)
        0 n List.empty

def down_project (cfg : ModelConfig) (w_down : Tensor) (a : List (List F32))
    : Result ModelError (List (List F32)) :=
    let n : I64 := List.length (Shared.get (Shared.of a)) in
    Result.ok (apply_rows (Shared.of (weight_rows w_down cfg.d_model cfg.d_ff))
        (Shared.of a) n cfg.d_model 0 List.empty)

/// Multi-head CAUSAL attention. Each head is a column range `[g*hd, g*hd+hd)`;
/// query head `g` reads KV head `g / (n_heads / n_kv_heads)`, which is
/// grouped-query attention (the divisor is 1 for plain multi-head).
def attention (cfg : ModelConfig) (wq wk wv wo : Tensor) (h : List (List F32))
    : Result ModelError (List (List F32)) :=
    let n : I64 := List.length (Shared.get (Shared.of h)) in
    let q : List (List F32) :=
        apply_rows (Shared.of (weight_rows wq cfg.d_model cfg.d_model))
            (Shared.of h) n cfg.d_model 0 List.empty in
    let k : List (List F32) :=
        apply_rows (Shared.of (weight_rows wk (cfg.n_kv_heads * (I64.div cfg.d_model cfg.n_heads)) cfg.d_model))
            (Shared.of h) n (cfg.n_kv_heads * (I64.div cfg.d_model cfg.n_heads)) 0 List.empty in
    let v : List (List F32) :=
        apply_rows (Shared.of (weight_rows wv (cfg.n_kv_heads * (I64.div cfg.d_model cfg.n_heads)) cfg.d_model))
            (Shared.of h) n (cfg.n_kv_heads * (I64.div cfg.d_model cfg.n_heads)) 0 List.empty in
    let out : List (List F32) := heads cfg q k v 0 cfg.n_heads n List.empty in
    Result.ok (apply_rows (Shared.of (weight_rows wo cfg.d_model cfg.d_model))
        (Shared.of out) n cfg.d_model 0 List.empty)

/// Every head's `[seq][hd]` block, concatenated per ROW in head order, so the
/// result is `[seq][d_model]` again.
#[terminating]
def heads (cfg : ModelConfig) (q k v : List (List F32)) (g : I64) (n_heads : I64)
    (seq : I64) (acc : List (List F32)) : List (List F32) :=
    if I64.lt g n_heads
    then
        let hd : I64 := I64.div cfg.d_model cfg.n_heads in
        let group : I64 := I64.div n_heads cfg.n_kv_heads in
        let kv_g : I64 := I64.div g group in
        let qg : List (List F32) := head_cols (Shared.of q) g hd seq 0 List.empty in
        let kg : List (List F32) := head_cols (Shared.of k) kv_g hd seq 0 List.empty in
        let vg : List (List F32) := head_cols (Shared.of v) kv_g hd seq 0 List.empty in
        let out : List (List F32) :=
            attend_all (Shared.of qg) (Shared.of kg) (Shared.of vg) (scale_of hd)
                seq hd 0 List.empty in
        heads cfg q k v (g + 1) n_heads seq (zip_append acc out 0 seq hd List.empty)
    else acc

/// Append each row of `out` to the matching row of `acc`, so head blocks
/// accumulate ROW-WISE rather than as separate groups.
#[terminating]
pub def zip_append (acc out : List (List F32)) (i : I64) (n : I64) (hd : I64)
    (result : List (List F32)) : List (List F32) :=
    if I64.lt i n
    then
        let a : List F32 := match List.get i (Shared.get (Shared.of acc)) {
            Option.some r => r,
            Option.none => List.empty,
        } in
        let b : List F32 := match List.get i (Shared.get (Shared.of out)) {
            Option.some r => r,
            Option.none => List.empty,
        } in
        zip_append acc out (i + 1) n hd
            (List.cons (List.append (Shared.get (Shared.of a)) (Shared.get (Shared.of b))) result)
    else List.reverse result

/// Columns `[g*hd, g*hd + hd)` of every row.
#[terminating]
pub def head_cols (xs : Shared (List (List F32))) (g : I64) (hd : I64) (seq : I64)
    (i : I64) (acc : List (List F32)) : List (List F32) :=
    if I64.lt i seq
    then
        let row : List F32 := match List.get i (Shared.get xs) {
            Option.some r => r,
            Option.none => List.empty,
        } in
        let row_view : Shared (List F32) := Shared.of row in
        head_cols xs g hd seq (i + 1)
            (List.cons (take_row row_view (g * hd) hd 0 List.empty) acc)
    else List.reverse acc

/// `[seq][d_model] @ lm_head^T` -> `[seq][vocab_size]`.
def project (cfg : ModelConfig) (lm_head : Tensor) (xs : List (List F32))
    : Result ModelError Tensor :=
    let n : I64 := List.length (Shared.get (Shared.of xs)) in
    let out : List (List F32) :=
        apply_rows (Shared.of (weight_rows lm_head cfg.vocab_size cfg.d_model))
            (Shared.of xs) n cfg.vocab_size 0 List.empty in
    // `Tensor.from_list` is total: it allocates `n * vocab` and fills from the
    // list, so there is no `Result` to unwrap. `flatten` already guarantees the
    // length (it is `n` rows of `vocab` each).
    Result.ok (Tensor.from_list n cfg.vocab_size (flatten (Shared.of out) 0 n List.empty))
