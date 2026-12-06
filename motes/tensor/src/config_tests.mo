/// Tests for `config.mo`.
///
/// ## Why the negative cases ARE the test suite
///
/// A config parser's happy path is three lines: parse, project, compare. Its
/// job is refusing the configs that would make a model silently wrong, and a
/// positive test cannot distinguish "validates" from "does not validate". So
/// every constructor of `ConfigError` has a test here, and each fixture is a
/// config a real file could plausibly contain:
///
/// * `n_heads` absent -- the field most likely to be defaulted by a lenient
///   reader, and the one whose default silently attends over the wrong number
///   of heads.
/// * `d_model` not divisible by `n_heads` -- `head_dim` becomes a fraction and
///   every head boundary shifts.
/// * `n_heads` not divisible by `n_kv_heads` -- grouped-query replication is not
///   an integer.
/// * `norm_eps` of zero -- the first normalization divides by zero.
/// * a string where a number belongs -- the classic hand-edited-file mistake.
///
/// ## Why the defaults ARE tested
///
/// `rope_theta` and `tie_embeddings` are the two fields with a fallback, so
/// their ABSENCE is a documented behaviour rather than a missing test. Both get
/// one, because an accidental change from "absent means 10000.0" to "absent
/// means 0" would otherwise be invisible.
// Two imports, and the split is deliberate.
//
// The TYPE comes from the file that DECLARES it, and the PARSER comes as a
// free function (`parse_config`) rather than as `ModelConfig.parse`. Importing
// the type from one module and one of its methods under the type's own name
// from another poisons resolution in this compiler: the `match` binder on the
// parsed value comes back as an opaque `A`, so every field read counts as a use
// and any two-field assertion is a use-twice error. Measured 2026-12-06, and
// `parse_config` exists precisely so a consumer never has to write that pair.
use lib::config {ConfigError, parse_config, ModelConfig.head_dim, ModelConfig.group_size}
use lib::config_types {ModelConfig}

// ─── fixtures ────────────────────────────────────────────────────────

/// A complete, valid config. Every other fixture is this one with ONE edit,
/// so a failure names the edit rather than the fixture.
def good : String :=
    r#"{"d_model":64,"n_layers":2,"n_heads":4,"n_kv_heads":4,"d_ff":176,"vocab_size":512,"norm_eps":0.00001}"#

/// `good` with a field removed, by rewriting the whole document.
///
/// Spelled out rather than spliced, because a splice helper would itself be
/// untested string arithmetic -- and a fixture builder with a bug reports as a
/// parser bug (`safetensors_tests.mo` records the same trap).
def no_heads : String :=
    r#"{"d_model":64,"n_layers":2,"n_kv_heads":4,"d_ff":176,"vocab_size":512,"norm_eps":0.00001}"#

def bad_divisible : String :=
    r#"{"d_model":65,"n_layers":2,"n_heads":4,"n_kv_heads":4,"d_ff":176,"vocab_size":512,"norm_eps":0.00001}"#

/// `d_model 64` divides by `n_heads 4` (`head_dim` 16) but NOT by `n_kv_heads 3`
/// -- so the only refusal this fixture can trigger is the grouped-query one.
/// A first version used `n_heads 6, n_kv_heads 4` and failed on `d_model`
/// instead, because `64 / 6` is not an integer either: the checks run in a fixed
/// order, so a fixture for the SECOND one has to satisfy the first.
def bad_group : String :=
    r#"{"d_model":64,"n_layers":2,"n_heads":4,"n_kv_heads":3,"d_ff":176,"vocab_size":512,"norm_eps":0.00001}"#

def zero_eps : String :=
    r#"{"d_model":64,"n_layers":2,"n_heads":4,"n_kv_heads":4,"d_ff":176,"vocab_size":512,"norm_eps":0}"#

def string_heads : String :=
    r#"{"d_model":64,"n_layers":2,"n_heads":"four","n_kv_heads":4,"d_ff":176,"vocab_size":512,"norm_eps":0.00001}"#

def zero_layers : String :=
    r#"{"d_model":64,"n_layers":0,"n_heads":4,"n_kv_heads":4,"d_ff":176,"vocab_size":512,"norm_eps":0.00001}"#

// ─── the happy path ──────────────────────────────────────────────────

/// Every field round-trips, and the derived values agree with the config.
///
/// The `let cfg : ModelConfig := c` is load-bearing, not style. A `match`
/// arm's binder carries NO written type (QTT Known Gap #2, the same one
/// `std/derive.mo`'s `derive_copy_meta` documents), so the affine checker sees
/// `c` as an unconstrained variable and cannot see the `#[derive Copy]`
/// instance. Reading two fields off the binder is then a "used 2 times but is
/// affine" error -- while reading ONE field is fine, which is what makes the
/// failure look so arbitrary. Re-binding through an annotated `let` gives the
/// checker the type, and the instance applies.
#[test]
def test_good_config_parses : Bool :=
    match parse_config good {
        Result.err _ => false,
        Result.ok c =>
            let cfg : ModelConfig := c in
            I64.beq cfg.d_model 64
                && I64.beq cfg.n_layers 2
                && I64.beq cfg.n_heads 4
                && I64.beq cfg.n_kv_heads 4
                && I64.beq cfg.d_ff 176
                && I64.beq cfg.vocab_size 512
                && F32.beq cfg.norm_eps 0.00001f32
                && Bool.not cfg.tie_embeddings,
    }

/// `head_dim` is `64 / 4 = 16`, and `group_size` is `4 / 4 = 1`.
#[test]
def test_derived_values : Bool :=
    match parse_config good {
        Result.err _ => false,
        Result.ok c =>
            let cfg : ModelConfig := c in
            I64.beq (ModelConfig.head_dim cfg) 16 && I64.beq (ModelConfig.group_size cfg) 1,
    }

/// A grouped-query config (`n_heads` 8, `n_kv_heads` 2) has `group_size` 4.
#[test]
def test_group_size_for_gqa : Bool :=
    match parse_config
        r#"{"d_model":64,"n_layers":2,"n_heads":8,"n_kv_heads":2,"d_ff":176,"vocab_size":512,"norm_eps":0.00001}"# {
        Result.err _ => false,
        Result.ok c =>
            let cfg : ModelConfig := c in
            I64.beq (ModelConfig.head_dim cfg) 8 && I64.beq (ModelConfig.group_size cfg) 4,
    }

// ─── the optional fields' defaults ───────────────────────────────────

/// `rope_theta` absent is `10000.0`, the published default.
#[test]
def test_rope_theta_defaults : Bool :=
    match parse_config good {
        Result.err _ => false,
        Result.ok c => F32.beq c.rope_theta 10000.0f32,
    }

/// `rope_theta` present is USED, not overridden by the default.
#[test]
def test_rope_theta_is_read_when_present : Bool :=
    match parse_config
        r#"{"d_model":64,"n_layers":2,"n_heads":4,"n_kv_heads":4,"d_ff":176,
            "vocab_size":512,"norm_eps":0.00001,"rope_theta":500000.0}"# {
        Result.err _ => false,
        Result.ok c => F32.beq c.rope_theta 500000.0f32,
    }

/// `tie_embeddings` absent is `false`.
#[test]
def test_tie_embeddings_defaults_off : Bool :=
    match parse_config good {
        Result.err _ => false,
        Result.ok c => Bool.not c.tie_embeddings,
    }

/// `tie_embeddings: true` is read.
#[test]
def test_tie_embeddings_is_read_when_present : Bool :=
    match parse_config
        r#"{"d_model":64,"n_layers":2,"n_heads":4,"n_kv_heads":4,"d_ff":176,
            "vocab_size":512,"norm_eps":0.00001,"tie_embeddings":true}"# {
        Result.err _ => false,
        Result.ok c => c.tie_embeddings,
    }

// ─── the refusals ────────────────────────────────────────────────────

/// A missing `n_heads` NAMES the field. This is the whole reason the parser has
/// no defaults.
#[test]
def test_missing_field_names_it : Bool :=
    match parse_config no_heads {
        Result.err e => match e {
            ConfigError.missing f => String.beq f "n_heads",
            _ => false,
        },
        Result.ok _ => false,
    }

/// `d_model` not divisible by `n_heads` is refused, rather than truncating to
/// `16` from `65 / 4`.
#[test]
def test_indivisible_d_model_is_refused : Bool :=
    match parse_config bad_divisible {
        Result.err e => match e {
            ConfigError.bad_value f _ => String.beq f "d_model",
            _ => false,
        },
        Result.ok _ => false,
    }

/// `n_heads` not divisible by `n_kv_heads` is refused.
#[test]
def test_indivisible_group_is_refused : Bool :=
    match parse_config bad_group {
        Result.err e => match e {
            ConfigError.bad_value f _ => String.beq f "n_kv_heads",
            _ => false,
        },
        Result.ok _ => false,
    }

/// `norm_eps` of zero is refused: it is a division by zero on the first layer,
/// not a harmless default.
#[test]
def test_zero_eps_is_refused : Bool :=
    match parse_config zero_eps {
        Result.err e => match e {
            ConfigError.bad_value f _ => String.beq f "norm_eps",
            _ => false,
        },
        Result.ok _ => false,
    }

/// A string where an integer belongs is a TYPE error naming the field.
#[test]
def test_wrong_type_names_the_field : Bool :=
    match parse_config string_heads {
        Result.err e => match e {
            ConfigError.bad_type f _ => String.beq f "n_heads",
            _ => false,
        },
        Result.ok _ => false,
    }

/// A zero layer count is refused: an empty model is not a small model.
#[test]
def test_zero_layers_is_refused : Bool :=
    match parse_config zero_layers {
        Result.err e => match e {
            ConfigError.bad_value f _ => String.beq f "n_layers",
            _ => false,
        },
        Result.ok _ => false,
    }

/// A non-JSON document is a `not_json`, not a crash or a half-parsed config.
#[test]
def test_non_json_is_refused : Bool :=
    match parse_config "not json at all" {
        Result.err e => match e {
            ConfigError.not_json _ => true,
            _ => false,
        },
        Result.ok _ => false,
    }

/// A JSON ARRAY is not a config object, and is refused rather than read
/// positionally.
#[test]
def test_a_json_array_is_refused : Bool :=
    match parse_config "[1,2,3]" {
        Result.err e => match e {
            ConfigError.not_json _ => true,
            _ => false,
        },
        Result.ok _ => false,
    }

/// **Non-vacuity of the refusal tests.** `good` must parse, so a suite of
/// passing refusals cannot be a parser that refuses everything.
#[test]
def test_the_good_fixture_really_is_good : Bool :=
    match parse_config good {
        Result.err _ => false,
        Result.ok _ => true,
    }

/// The error TEXT names the field, because that is what a user acts on.
#[test]
def test_the_message_names_the_field : Bool :=
    match parse_config no_heads {
        Result.err e => contains (ConfigError.to_string e) "n_heads",
        Result.ok _ => false,
    }

/// A tiny substring search, so the message test does not depend on the exact
/// phrasing around the field name.
#[terminating]
def contains (hay : String) (needle : String) : Bool :=
    if I64.lt (String.length hay) (String.length needle)
    then false
    else
        let n : I64 := String.length needle in
        if String.beq (String.slice hay 0 n) needle
        then true
        else contains (String.drop 1 hay) needle
