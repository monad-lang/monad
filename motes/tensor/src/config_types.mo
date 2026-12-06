// The model config's value type -- declarations only.
//
// This file holds no function bodies on purpose, and that is load-bearing: the
// Rust bootstrap host's meta-capture path fails a file that mixes a
// `#[derive]` with ordinary defs, reporting every later constructor reference
// as an `unbound variable`. `safetensors_types.mo` records the measurement and
// `motes/ply/src/types.mo` the same rule. The self-hosted compiler has no such
// limitation, so the split is purely a bootstrap-host accommodation.
//
// The doc comment for the CONFIG lives on `config.mo`, which owns the parser.

use std::derive {derive_copy}

/// A parsed model config.
///
/// `#[derive Copy]` so a forward pass can read it once per layer without the
/// affine rule forcing a re-parse; every field is `I64`, `F32` or `Bool`, all
/// of which are `Copy` themselves.
#[derive Copy]
pub struct ModelConfig {
    d_model : I64,
    n_layers : I64,
    n_heads : I64,
    n_kv_heads : I64,
    d_ff : I64,
    vocab_size : I64,
    norm_eps : F32,
    rope_theta : F32,
    tie_embeddings : Bool,
}
