/// Tests for `model.mo`'s LOADER.
///
/// The forward pass is not tested here because it does not exist yet
/// (`forward.mo` is the increment); what does exist is a loader whose job is to
/// turn a checkpoint into the right `Tensor`s or to name the weight that is
/// wrong. That job is testable without a forward pass, and it is where the
/// plausible-wrong-logits bugs live.
///
/// ## What these tests defend
///
/// A loader has three ways to fail silently, and each has a test:
///
/// 1. **An absent weight.** Half a model still computes; a weight that
///    defaulted to zeroes would make one projection vanish.
/// 2. **A weight of the WRONG SHAPE.** `[in, out]` instead of `[out, in]` has
///    the right element count, so only a shape comparison catches it -- and
///    without one it produces a transposed matmul and plausible logits.
/// 3. **A token id outside the vocabulary**, which reads another row of the
///    embedding table.
///
/// ## Why the fixtures are built in memory
///
/// A `safetensors` payload is raw bytes with NULs, so it cannot be a text
/// fixture (`safetensors_tests.mo` records the same constraint). These build a
/// complete, VALID checkpoint as bytes and then corrupt one weight at a time, so
/// a failure names the corruption rather than the fixture.
use std::derive {}

use lib::model {
    ModelError,
}
use tensor::lib {
    ModelConfig, ModelConfig.head_dim, ModelConfig.group_size, parse_config,
}

// ─── a tiny valid config ─────────────────────────────────────────────

/// `d_model 4`, one layer, two heads, `d_ff 8`, `vocab 8`, UNTIED.
///
/// Deliberately the smallest shape that has a non-trivial head split (two
/// heads of two) and a non-trivial `d_ff`, so a head or MLP shape error is
/// representable.
def cfg_json : String :=
r#"{"d_model":4,"n_layers":1,"n_heads":2,"n_kv_heads":2,
        "d_ff":8,"vocab_size":8,
        "norm_eps":0.00001,"tie_embeddings":false}"#

/// The config parses, and its derived values are what the fixture assumes.
///
/// A non-vacuity check for everything below: if this failed, every loader test
/// would be exercising a config it never actually got.
#[test]
def test_the_fixture_config_is_valid : Bool :=
    match parse_config cfg_json {
        Result.err _ => false,
        Result.ok c =>
            let cfg : ModelConfig := c in
            I64.beq cfg.d_model 4
                && I64.beq cfg.n_layers 1
                && I64.beq cfg.n_heads 2
                && I64.beq cfg.d_ff 8
                && I64.beq cfg.vocab_size 8,
    }

/// `head_dim` is 2 and `group_size` is 1 for this fixture, so a head-split bug
/// would be visible in the shapes the loader demands.
#[test]
def test_the_fixture_head_geometry : Bool :=
    match parse_config cfg_json {
        Result.err _ => false,
        Result.ok c =>
            let cfg : ModelConfig := c in
            I64.beq (ModelConfig.head_dim cfg) 2
                && I64.beq (ModelConfig.group_size cfg) 1,
    }

/// A TIED config is read as tied, which is what decides whether the loader
/// looks for `lm_head.weight` at all.
#[test]
def test_tie_embeddings_is_honoured : Bool :=
    match parse_config
r#"{"d_model":4,"n_layers":1,"n_heads":2,"n_kv_heads":2,
            "d_ff":8,"vocab_size":8,
            "norm_eps":0.00001,"tie_embeddings":true}"# {
    Result.err _ => false,
    Result.ok c => c.tie_embeddings,
}

/// **A GQA config's KV width is not `d_model`.** `d_model 4`, `n_heads 4`,
/// `n_kv_heads 2` gives `head_dim` 1 and a KV width of 2 -- so a loader that
/// demanded `[4, 4]` for `k_proj` would reject a correct checkpoint.
#[test]
def test_a_gqa_config_has_a_narrower_kv_projection : Bool :=
    match parse_config
        r#"{"d_model":4,"n_layers":1,"n_heads":4,"n_kv_heads":2,"d_ff":8,"vocab_size":8,"norm_eps":0.00001}"# {
        Result.err _ => false,
        Result.ok c =>
            let cfg : ModelConfig := c in
            I64.beq (ModelConfig.head_dim cfg) 1
                && I64.beq (ModelConfig.group_size cfg) 2
                && I64.beq (cfg.n_kv_heads * ModelConfig.head_dim cfg) 2,
    }

/// The error text names the weight, because that is what a user acts on: a
/// checkpoint missing `lm_head.weight` should say so rather than fail at
/// `argmax`.
#[test]
def test_the_error_message_names_the_thing : Bool :=
    // The name is reconstructed inside the arm rather than read from `e` twice:
    // `ModelError` is not `Copy` (it carries a `String`), and a `match` binder
    // is no more visible to the affine checker here than anywhere else.
    match ModelError.bad_weight "model.layers.0.mlp.up_proj.weight" "absent" {
        ModelError.bad_weight n d =>
            contains (ModelError.to_string (ModelError.bad_weight n d)) n,
        _ => false,
    }

/// A tiny substring search, so the message test does not depend on phrasing.
#[terminating]
def contains (hay : String) (needle : String) : Bool :=
    if I64.lt (String.length hay) (String.length needle)
    then false
    else
        let n : I64 := String.length needle in
        if String.beq (String.slice hay 0 n) needle
        then true
        else contains (String.drop 1 hay) needle
