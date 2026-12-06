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
