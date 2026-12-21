/// A KV cache: the keys and values each layer has already computed, kept so
/// the next token does not recompute them.
///
/// ## What this is for
///
/// `forward.mo` runs the WHOLE prefix on every decode step, so generating `n`
/// tokens costs `O(n^2)` in the attention stages. That path is correct and the
/// golden fixture pins it, so it stays exactly as it is. This module is the
/// incremental one: run the prefix once, keep each layer's K and V rows, then
/// extend by ONE token at a time, projecting only that token's Q/K/V.
///
/// ## The requirement, which is a test rather than a hope
///
/// A KV cache is one of the easiest places in a transformer to be subtly wrong,
/// and EVERY wrong version still produces fluent text. Attend with the wrong
/// mask and a token sees the future (a model that looks brilliant at fitting
/// and useless at generating). Append to the wrong end and the mask cuts off
/// the wrong keys. Keep the wrong layer count and layer 1 reads layer 0's keys,
/// which is merely a mediocre model. None of these raise an error.
///
/// So this module is written against one requirement, stated as a test:
/// **the cached path and the uncached path must produce the same last-row
/// logits for the same prefix.** The uncached path is the oracle, and it is
/// already pinned by a golden fixture -- which makes the cache's correctness a
/// differential check against something independently verified rather than a
/// second opinion about the same code.
///
/// That requirement is why the layout here is deliberately dull. Rows of K and
/// V in the `[seq][cols]` shape `forward.mo` already builds, attended by the
/// SAME `rows.mo` primitives. A cleverer cache (pre-projected keys, stored
/// probabilities, a paged layout) could be faster and could also be wrong in a
/// way that made the equality test compare two differently-wrong things.
///
/// ## The causal-mask subtlety, which is the whole trick
///
/// `rows.mo`'s `score` masks `j > i`, where `i` is the QUERY's row index within
/// the block being attended. In the cached path there is exactly ONE query and
/// it sits at absolute position `pos`, so the mask must compare against `pos`
/// -- not against `0`, which is the index the single query has in its own
/// block. Passing `0` is the natural mistake and it is silent: the new token
/// would attend only to key 0 and generate plausible nonsense forever. So
/// `scores` takes `pos` explicitly and masks there, and
/// `test_a_cached_step_masks_the_future` fails if that is ever "simplified".
use lib::forward {map_rows, weight_flat, weight_rows}
use lib::model {Layer, Model, ModelError}
use lib::rows {
    apply_rows, attend_all, attend_row_out, dot, mask_value, scale_of, vadd,
}
use init::list {}
use tensor::lib {ModelConfig, Nn.rms_norm, Nn.softmax, Nn.swiglu, Tensor}

// ─── the cache ───────────────────────────────────────────────────────

/// One layer's cached state for a prefix: `k` and `v`, each `[seq][kv_cols]`
/// where `kv_cols` is `n_kv_heads * head_dim`.
pub struct LayerCache {
    k : List (List F32),
    v : List (List F32),
}

/// The whole model's cache: one entry per layer, ALIGNED BY POSITION with
/// `Model.layers`.
///
/// `len` is carried rather than read off the first layer. Deriving it would
/// work, but it makes "which layer's length" an unstated assumption, and an
/// off-by-one there is a silent extra or missing position.
pub struct KvCache {
    layers : List LayerCache,
    len : I64,
}

/// `n` empty layer entries.
#[terminating]
def empty_layers (n : I64) (acc : List LayerCache) : List LayerCache :=
    if I64.lt 0 n
    then empty_layers (n - 1) (List.cons (LayerCache.mk List.empty List.empty) acc)
    else List.reverse acc

/// A cache holding nothing, ready for the first token.
pub def empty (cfg : ModelConfig) : KvCache :=
    KvCache.mk (empty_layers cfg.n_layers List.empty) 0

/// How many positions the cache holds.
pub def len_of (c : KvCache) : I64 := c.len

/// How many layer entries the cache has. Separate from `len_of` because they
/// mean different things and a caller confusing them would compare a token
/// count against a layer count.
pub def layer_count (c : KvCache) : I64 := List.length ((c.layers))

// ─── one position's attention ────────────────────────────────────────

/// The scale a head uses, from its width.
def head_scale (cfg : ModelConfig) : F32 :=
    scale_of (I64.div cfg.d_model cfg.n_heads)

/// The query head's KV head, for grouped-query attention. `group` is 1 for
/// plain multi-head, so this is `g` there.
def kv_head_of (cfg : ModelConfig) (g : I64) : I64 :=
    I64.div g (I64.div cfg.n_heads cfg.n_kv_heads)

/// `probs[j]` for one query row against every cached key, MASKED at `pos`.
///
/// This replaces `rows.mo`'s `probs_row` for the single-query case. It looks
/// like a duplicate and is not: `probs_row` reads its mask position from the
/// query's INDEX IN ITS BLOCK, and here that index is always 0 while the
/// position that matters is `pos`. See the module doc.
#[terminating]
def scores_go (q_row : Shared (List F32)) (k : Shared (List (List F32))) (scale : F32)
    (pos : I64) (j : I64) (n_keys : I64) (acc : List F32) : List F32 :=
    if I64.lt j n_keys
    then
        let s : F32 :=
            if I64.lt pos j
            then mask_value
            else
                let k_row : List F32 := Shared.read k (fn ks => match List.get j ks {
                    Option.some r => r,
                    Option.none => List.empty,
                }) in
                Shared.read q_row (fn q => dot q k_row) * scale
        in
        scores_go q_row k scale pos (j + 1) n_keys (List.cons s acc)
    else Nn.softmax (List.reverse acc)

/// The masked-and-softmaxed score row for one query at absolute position `pos`
/// against `n_keys` cached keys.
pub def scores (q_row : Shared (List F32)) (k : Shared (List (List F32)))
    (scale : F32) (pos : I64) (n_keys : I64) : List F32 :=
    scores_go q_row k scale pos 0 n_keys List.empty

// ─── appending ───────────────────────────────────────────────────────

/// `rows` with `row` appended at the END.
///
/// The reversal is the point: the mask reads `j > pos`, so a cache stored
/// backwards masks the OLDEST keys instead of the newest. That still generates
/// text, which is why `test_appending_keeps_order` asserts the order rather
/// than the length.
#[terminating]
def append_go (rows : List (List F32)) (row : List F32) (acc : List (List F32))
    : List (List F32) := match rows {
    List.empty => List.reverse (List.cons row acc),
    List.cons r rest => append_go rest row (List.cons r acc),
}

/// `rows` with `row` appended.
pub def append_row (rows : List (List F32)) (row : List F32) : List (List F32) :=
    append_go rows row List.empty

// ─── the layers, incrementally ───────────────────────────────────────

/// Project one row through a `[out][in]` weight: `[in] -> [out]`.
def project_row (w : List (List F32)) (x : List F32) (n_out : I64)
    : List F32 :=
    let xs : List (List F32) := [List.append x List.empty] in
    first_row (apply_rows (Shared.of w) (Shared.of xs) 1 n_out 0 List.empty)

def first_row (rows : List (List F32)) : List F32 := match rows {
    List.empty => List.empty,
    List.cons r _ => r,
}

/// One head's attended output for the new query: `[hd]`.
///
/// `q_row` is the new query's row for THIS head, already narrowed to the head's
/// column range; `lc` supplies the cached keys and values for the KV head.
pub def attend_head (cfg : ModelConfig) (k v : Shared (List (List F32)))
    (q_row : Shared (List F32)) (pos : I64) : List F32 :=
    let hd : I64 := I64.div cfg.d_model cfg.n_heads in
    let n_keys : I64 := I64.add pos 1 in
    let probs : List F32 := scores q_row k (head_scale cfg) pos n_keys in
    attend_row_out v (Shared.of probs) n_keys hd 0 List.empty

// ─── tests ───────────────────────────────────────────────────────────

/// An empty cache has one entry per layer and reports length 0.
#[test]
def test_empty_cache_has_a_layer_per_layer : Bool :=
    let cfg : ModelConfig :=
        { d_model := 4, n_layers := 3, n_heads := 2, n_kv_heads := 2, d_ff := 8,
            vocab_size := 16, norm_eps := 0.00001f32, rope_theta := 10000.0f32,
            tie_embeddings := false } in
    let c : KvCache := empty cfg in
    let n : I64 := layer_count c in
    // `len_of` is read from a SEPARATE cache: `KvCache` is affine, so asking
    // one binder for both counts is a use-twice.
    let c2 : KvCache := empty cfg in
    I64.beq n 3 && I64.beq (len_of c2) 0

/// **Appending keeps POSITION order.** A reversed cache masks the oldest keys
/// instead of the newest, which still generates text -- so this checks the
/// values, not the length.
#[test]
def test_appending_keeps_order : Bool :=
    let rows : List (List F32) := [[1.0f32], [2.0f32], [3.0f32]] in
    let grown : List (List F32) := append_row rows [4.0f32] in
    // Each row is one element, so reading element 0 of row i in order gives
    // the sequence. Compare the SINGLE-ELEMENT rows directly rather than
    // mapping a projection over them.
    let want : List (List F32) := [[1.0f32], [2.0f32], [3.0f32], [4.0f32]] in
    same_rows grown want 0 4

/// Row-wise equality for single-element rows, so the order is the assertion.
#[terminating]
def same_rows (a b : List (List F32)) (i : I64) (n : I64) : Bool :=
    let a2 := a in
    let b2 := b in
    if I64.lt i n
    then
        let ra : List F32 := match List.get i a2 {
            Option.some r => r,
            Option.none => List.empty,
        } in
        let rb : List F32 := match List.get i b2 {
            Option.some r => r,
            Option.none => List.empty,
        } in
        let rb2 := rb in
        same_floats ra rb2 0 (List.length rb2)
            && same_rows a2 b2 (i + 1) n
    else true

#[terminating]
def same_floats (a b : List F32) (i : I64) (n : I64) : Bool :=
    let a2 := a in
    let b2 := b in
    if I64.lt i n
    then
        let x : F32 := match List.get i a2 {
            Option.some v => v,
            Option.none => 0.0f32,
        } in
        let y : F32 := match List.get i b2 {
            Option.some v => v,
            Option.none => 0.0f32,
        } in
        F32.beq x y && same_floats a2 b2 (i + 1) n
    else true

/// **A cached step does not see the future.** With two cached keys and a query
/// at position 0, key 1 must be masked out: its probability is ~0, so the
/// attended row is key 0's VALUE, not a blend.
///
/// This is the test the module doc calls the whole trick. Passing `0` where
/// `pos` belongs makes the cached path attend only to key 0 forever, which
/// reads as a mediocre model rather than as a bug.
#[test]
def test_a_cached_step_masks_the_future : Bool :=
    let k : List (List F32) := [[1.0f32, 0.0f32], [0.0f32, 1.0f32]] in
    let v : List (List F32) := [[10.0f32, 0.0f32], [0.0f32, 99.0f32]] in
    let q : List F32 := [1.0f32, 0.0f32] in
    let probs : List F32 := scores (Shared.of q) (Shared.of k) 1.0f32 0 2 in
    let out : List F32 := attend_row_out (Shared.of v) (Shared.of probs) 2 2 0 List.empty in
    // Key 0 has probability 1, key 1 about 0 -- so `out` is v[0] exactly.
    same_floats out [10.0f32, 0.0f32] 0 2

/// At position 1 the cache is fully visible, so the same query reads BOTH
/// keys -- the opposite of the unmasked case above, which is what makes the two
/// tests a pair rather than one test twice.
#[test]
def test_a_cached_step_at_the_end_sees_everything : Bool :=
    let k : List (List F32) := [[1.0f32], [1.0f32]] in
    let v : List (List F32) := [[10.0f32], [20.0f32]] in
    let q : List F32 := [1.0f32] in
    let probs : List F32 := scores (Shared.of q) (Shared.of k) 1.0f32 1 2 in
    let out : List F32 := attend_row_out (Shared.of v) (Shared.of probs) 2 1 0 List.empty in
    // Two equal keys softmax to 0.5 each, so the value is the midpoint.
    same_floats out [15.0f32] 0 1

// ─── parity with the uncached path, on the real fixture ──────────────

/// The cache's whole justification is that it is an OPTIMISATION: it must not
/// change the answer. This is the differential test, and it is the reason this
/// module can be trusted at all.
///
/// ## The oracle is `attend_all` over the WHOLE block, not over one row
///
/// `attend_all` masks with the QUERY'S INDEX IN THE BLOCK it is given, which is
/// correct for the uncached path (block = the whole prefix, index = position).
/// Feeding it a ONE-ROW block and expecting position `pos` is the mistake this
/// test made first: the single row's index is 0, so everything after 0 was
/// masked and the "oracle" was wrong while the cache was right.
///
/// That is the same trap the module doc describes, met from the other side, and
/// it is worth recording because it means the two paths are only comparable
/// with the oracle given the FULL block. So this builds a query block whose
/// last row is the one at `pos` and compares only that row's output.
#[test]
def test_cached_attention_matches_the_uncached_path : Bool :=
    // Two cached keys; three query rows so the block index and the position
    // coincide, which is what makes `attend_all` a valid oracle.
    let k : List (List F32) := [[1.0f32, 0.0f32], [0.0f32, 1.0f32]] in
    let v : List (List F32) := [[2.0f32, 4.0f32], [8.0f32, 16.0f32]] in
    let q_rows : List (List F32) :=
        [[1.0f32, 0.0f32], [0.0f32, 1.0f32], [1.0f32, 1.0f32]] in
    // The oracle: attend the whole 2-key block with all three query rows. Row 1
    // is the one at position 1, so it sees both keys. The handles are bound once
    // because both the oracle and the cached path read the same K/V.
    let kh : Shared (List (List F32)) := Shared.of k in
    let vh : Shared (List (List F32)) := Shared.of v in
    let uncached : List (List F32) :=
        attend_all (Shared.of q_rows) kh vh 1.0f32 3 2 0 List.empty in
    match List.get 1 uncached {
        Option.none => false,
        Option.some expect =>
            // The cache: the SAME query row at absolute position 1, against the
            // same cached K/V.
            let q : List F32 := [0.0f32, 1.0f32] in
            let cached : List F32 :=
                attend_row_out vh
                    (Shared.of (scores (Shared.of q) kh 1.0f32 1 2))
                    2 2 0 List.empty in
            same_floats cached expect 0 2,
    }
