/// A small transformer's inference path.
///
/// The mote split, and why: `motes/tensor/` is the NUMERICS (a matmul knows
/// nothing about attention) and this is the MODEL (one architecture shape,
/// spelled out). Everything model-specific lives here so a second architecture
/// is a new module rather than a rewrite of the numerics.
///
/// What is implemented, exactly:
///
/// * `model.mo` -- load a `safetensors` checkpoint beside its `config.json`,
///   and run a full forward pass (embed -> N x [RMSNorm, attention, residual,
///   RMSNorm, SwiGLU, residual] -> final norm -> logits).
/// * `kv_cache.mo` -- a growable per-layer key/value cache. Linear, because a
///   cache is a thing that grows and two live handles to one would be an
///   aliasing bug the type should prevent.
/// * `sample.mo` -- greedy decoding (argmax), which is what proves the numerics.
/// * `tokenizer.mo` -- a byte-level fallback, with the BPE increment named
///   rather than faked.
///
/// What is NOT implemented, and is recorded in
/// `plans/library-ideas/llm-inference.md` rather than here: RoPE, the KV-cached
/// incremental forward pass, and a real BPE tokenizer. Each is a named
/// increment, not a silent omission.
pub use lib::model {
    Model, Layer, ModelError, ModelError.to_string, Model.load,
}

/// The forward pass. `logits model tokens` produces `[n_tokens, vocab_size]`.
///
/// `rows.mo` is exported too: its primitives (`take_row`, `matvec`,
/// `probs_row`, ...) are the arithmetic a caller measuring part of a pass would
/// want to reach, and each one has a hand-computed test.
pub use lib::forward {logits, weight_flat, weight_rows, head_cols, zip_append}

/// The incremental (cached) path. `forward.logits` stays the uncached oracle
/// and the golden fixture pins it; this is the optimisation, checked against
/// that oracle rather than instead of it.
pub use lib::kv {
    KvCache, LayerCache, append_row, empty, layer_count, len_of, scores,
}
pub use lib::rows {
    take_row, vadd, dot, vscale, rows_of, flatten, matvec, apply_rows,
    probs_row, attend_row_out, attend_all, scale_of, mask_value,
}

/// Greedy decoding.
///
/// `next_token` reads the LAST position's logits -- the only row that predicts
/// the token after the prefix. `generate` runs a fixed number of tokens;
/// `generate_until` stops at a caller-supplied EOS id, because the id belongs to
/// the TOKENIZER rather than to the model and baking in a guess would make every
/// model stop at whatever that guess meant.
pub use lib::sample {next_token, generate, generate_until}
