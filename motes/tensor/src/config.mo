/// A model's hyperparameters, read from the `config.json` that ships beside a
/// `safetensors` checkpoint.
///
/// ## Why every field is REQUIRED, and none has a default
///
/// A model config is the one place where a silent default is indistinguishable
/// from a correct value. `n_heads` defaulted to `1` produces a model that
/// loads, runs, allocates, and computes -- and attends over the wrong number of
/// heads, so every output is plausible nonsense. `norm_eps` defaulted to `0`
/// divides by zero on the first layer. `vocab_size` defaulted too small makes
/// `argmax` return a valid-looking token id that means nothing.
///
/// So a missing field is an ERROR NAMING THE FIELD, and this file has no
/// `Option`-with-default path at all. That costs a caller nothing -- a real
/// `config.json` carries all of these -- and it makes the failure mode a
/// message instead of a wrong answer.
///
/// ## The optional two
///
/// `tie_embeddings` and `rope_theta` are the ONLY fields with a documented
/// fallback, because the format itself gives them one:
///
/// * `tie_embeddings` absent means "not tied", which is what a checkpoint
///   without an `lm_head.weight` tensor implies anyway. Absent is not
///   ambiguous here.
/// * `rope_theta` absent means the RoPE base is `10000.0`, which is the value
///   in every published config that omits it (`llama`'s own default). A
///   config that means something else SAYS so.
///
/// Neither can make a model silently wrong in the way `n_heads` can, so
/// neither earns the strictness the others get.
///
/// ## `head_dim` is derived, and checked
///
/// There is no `head_dim` field: it is `d_model / n_heads`, and a `d_model`
/// that is not divisible by `n_heads` is a `bad_value` rather than a
/// truncation. Making the division derived is what makes the check possible at
/// all -- two independent fields could disagree, and a `head_dim` that is
/// quietly `d_model / n_heads` rounded down shifts every head boundary.
use json::json {Json, Json.parse, Json.ParseError.to_string}
use std::map {BTreeMap}

// The config VALUE lives in `config_types.mo`, which holds no defs on
// purpose: the Rust bootstrap host's meta-capture path fails a file that mixes
// a `#[derive]` with ordinary defs (recorded in `safetensors_types.mo` and
// `motes/ply/src/types.mo`). The self-hosted compiler has no such limitation.
//
// This is a PLAIN `use`, not `pub use`, and that is deliberate. Re-exporting
// the type from here gives it a SECOND name path, and the `#[derive Copy]`
// instance does not follow that path: a module importing `ModelConfig` from
// this file and something else from `config_types` gets the type bound as an
// opaque `A` in a `match` arm, so every field read counts as a use and a
// two-field check is a use-twice error. Measured 2026-12-06. Consumers should
// name `lib::config_types` for the type and `lib::config` for the parser.
use lib::config_types {ModelConfig}

/// A config failure, named so a caller can distinguish "absent" from "wrong".
pub type ConfigError {
    /// A required field is absent. Names it.
    missing (field : String),
    /// A field is present with the wrong JSON type, or a non-integer where an
    /// integer is required.
    bad_type (field : String) (detail : String),
    /// A field is present and well-typed but not a usable value (zero, or a
    /// `d_model` that `n_heads` does not divide).
    bad_value (field : String) (detail : String),
    /// The file is not JSON at all.
    not_json (detail : String),
}

/// One line, naming the field so a reader can fix the file rather than the
/// parser.
pub def ConfigError.to_string (e : ConfigError) : String := match e {
    ConfigError.missing f => "model config: missing required field '" ++ f ++ "'",
    ConfigError.bad_type f d => "model config: field '" ++ f ++ "': " ++ d,
    ConfigError.bad_value f d => "model config: field '" ++ f ++ "': " ++ d,
    ConfigError.not_json d => "model config: not JSON: " ++ d,
}

/// Parse a JSON document into a `ModelConfig`.
///
/// One def per field, threaded rather than collected into a record of
/// `Result`s, because this checker reads a `match` arm whose body is itself a
/// `match` over a `Result` as a parse error (`expected '('` at the OUTER
/// `match`). One small def per stage, per AGENTS.md.
pub def ModelConfig.parse (text : String) : Result ConfigError ModelConfig :=
    match Json.parse text {
        Result.err pe => Result.err (ConfigError.not_json (Json.ParseError.to_string pe)),
        Result.ok j => match j {
            Json.object o => ModelConfig.from_object (Shared.of o),
            _ => Result.err (ConfigError.not_json "the config is not a JSON object"),
        },
    }

/// `ModelConfig.parse` as a FREE function, because importing a method under its
/// type's own name (`use lib::config {ModelConfig.parse}`) in a module that
/// also imports the TYPE from its defining file poisons type resolution:
/// the `match` binder comes back as an opaque `A`, so every field read counts
/// as a use and a two-field check is a use-twice error. Measured 2026-12-06.
/// A caller that needs the parser names this instead, and gets a fully
/// resolved `ModelConfig` back.
pub def parse_config (text : String) : Result ConfigError ModelConfig :=
    ModelConfig.parse text

/// Parse from an already-parsed object. Separate so a caller (or a test) can
/// build the object in memory.
pub def ModelConfig.from_object (h : Shared (BTreeMap String Json)) : Result ConfigError ModelConfig :=
    match req_int h "d_model" {
        Result.err e => Result.err e,
        Result.ok d_model => with_d_model h d_model,
    }

def with_d_model (h : Shared (BTreeMap String Json)) (d_model : I64) : Result ConfigError ModelConfig :=
    match req_int h "n_layers" {
        Result.err e => Result.err e,
        Result.ok n_layers => with_n_layers h d_model n_layers,
    }

def with_n_layers (h : Shared (BTreeMap String Json)) (d_model : I64) (n_layers : I64)
    : Result ConfigError ModelConfig :=
    match req_int h "n_heads" {
        Result.err e => Result.err e,
        Result.ok n_heads => with_n_heads h d_model n_layers n_heads,
    }

def with_n_heads (h : Shared (BTreeMap String Json)) (d_model : I64) (n_layers : I64)
    (n_heads : I64) : Result ConfigError ModelConfig :=
    match req_int h "n_kv_heads" {
        Result.err e => Result.err e,
        Result.ok n_kv_heads => with_n_kv_heads h d_model n_layers n_heads n_kv_heads,
    }

def with_n_kv_heads (h : Shared (BTreeMap String Json)) (d_model : I64) (n_layers : I64)
    (n_heads : I64) (n_kv_heads : I64) : Result ConfigError ModelConfig :=
    match req_int h "d_ff" {
        Result.err e => Result.err e,
        Result.ok d_ff => with_d_ff h d_model n_layers n_heads n_kv_heads d_ff,
    }

def with_d_ff (h : Shared (BTreeMap String Json)) (d_model : I64) (n_layers : I64)
    (n_heads : I64) (n_kv_heads : I64) (d_ff : I64) : Result ConfigError ModelConfig :=
    match req_eps h {
        Result.err e => Result.err e,
        Result.ok norm_eps => with_eps h d_model n_layers n_heads n_kv_heads d_ff norm_eps,
    }

def with_eps (h : Shared (BTreeMap String Json)) (d_model : I64) (n_layers : I64)
    (n_heads : I64) (n_kv_heads : I64) (d_ff : I64) (norm_eps : F32)
    : Result ConfigError ModelConfig :=
    match req_int h "vocab_size" {
        Result.err e => Result.err e,
        Result.ok vocab_size =>
            with_theta h d_model n_layers n_heads n_kv_heads d_ff norm_eps vocab_size,
    }

def with_theta (h : Shared (BTreeMap String Json)) (d_model : I64) (n_layers : I64)
    (n_heads : I64) (n_kv_heads : I64) (d_ff : I64) (norm_eps : F32) (vocab_size : I64)
    : Result ConfigError ModelConfig :=
    match opt_theta h {
        Result.err e => Result.err e,
        Result.ok rope_theta =>
            with_tied h d_model n_layers n_heads n_kv_heads d_ff norm_eps vocab_size rope_theta,
    }

def with_tied (h : Shared (BTreeMap String Json)) (d_model : I64) (n_layers : I64)
    (n_heads : I64) (n_kv_heads : I64) (d_ff : I64) (norm_eps : F32) (vocab_size : I64)
    (rope_theta : F32) : Result ConfigError ModelConfig :=
    match opt_tied h {
        Result.err e => Result.err e,
        Result.ok tie_embeddings => check_shape d_model n_layers n_heads n_kv_heads d_ff
            norm_eps rope_theta vocab_size tie_embeddings,
    }

/// The whole-config checks, run after every field is read.
///
/// These are the checks a per-field reader cannot make, and each one is a
/// shape that would otherwise load and compute nothing sensible:
///
/// * `d_model % n_heads != 0` -- `head_dim` is not an integer, so the attention
///   walk reads across head boundaries and produces a plausible wrong number.
/// * `n_heads % n_kv_heads != 0` -- grouped-query attention replicates each KV
///   head `n_heads / n_kv_heads` times, which is not an integer.
/// * any of the extents `<= 0` -- an empty model is not a small model.
def check_shape (d_model : I64) (n_layers : I64) (n_heads : I64) (n_kv_heads : I64)
    (d_ff : I64) (norm_eps : F32) (rope_theta : F32) (vocab_size : I64)
    (tie_embeddings : Bool) : Result ConfigError ModelConfig :=
    if I64.lt d_model 1
    then Result.err (ConfigError.bad_value "d_model" "must be at least 1")
    else if I64.lt n_layers 1
    then Result.err (ConfigError.bad_value "n_layers" "must be at least 1")
    else if I64.lt n_heads 1
    then Result.err (ConfigError.bad_value "n_heads" "must be at least 1")
    else if I64.lt n_kv_heads 1
    then Result.err (ConfigError.bad_value "n_kv_heads" "must be at least 1")
    else if I64.lt d_ff 1
    then Result.err (ConfigError.bad_value "d_ff" "must be at least 1")
    else if I64.lt vocab_size 1
    then Result.err (ConfigError.bad_value "vocab_size" "must be at least 1")
    else if I64.rem d_model n_heads != 0
    then Result.err (ConfigError.bad_value "d_model"
        ("d_model " ++ I64.to_string d_model ++ " is not divisible by n_heads "
            ++ I64.to_string n_heads))
    else if I64.rem n_heads n_kv_heads != 0
    then Result.err (ConfigError.bad_value "n_kv_heads"
        ("n_heads " ++ I64.to_string n_heads ++ " is not divisible by n_kv_heads "
            ++ I64.to_string n_kv_heads))
    // `norm_eps > 0`, spelled through the PUBLIC `F32.gt`: `F32.lt` is
    // package-private in `init`, so the reachable form is `gt 0.0 eps`
    // negated -- NOT `gt eps 0.0`, which reads as "zero exceeds epsilon" and
    // rejects every valid config.
    else if Bool.not (F32.gt norm_eps 0.0)
    then Result.err (ConfigError.bad_value "norm_eps" "must be greater than 0")
    else
        let cfg : ModelConfig := {
            d_model := d_model,
            n_layers := n_layers,
            n_heads := n_heads,
            n_kv_heads := n_kv_heads,
            d_ff := d_ff,
            vocab_size := vocab_size,
            norm_eps := norm_eps,
            rope_theta := rope_theta,
            tie_embeddings := tie_embeddings,
        } in
        Result.ok cfg

// ─── field readers ───────────────────────────────────────────────────

/// A required integer field. Absent names the field; present-but-wrong says
/// what was found.
def req_int (h : Shared (BTreeMap String Json)) (field : String) : Result ConfigError I64 :=
    match Shared.read_with (fn m => Json.object_get field m) h {
        Option.none => Result.err (ConfigError.missing field),
        Option.some j => match j {
            Json.num n => match n {
                Json.Number.int i =>
                    if I64.lt i 0
                    then Result.err (ConfigError.bad_value field "must not be negative")
                    else Result.ok i,
                Json.Number.float _ => Result.err (ConfigError.bad_type field "expected an integer"),
            },
            _ => Result.err (ConfigError.bad_type field "expected a number"),
        },
    }

/// `norm_eps`, accepted as either an integer or a float.
///
/// A real config writes `0.00001`, which is a JSON float; a hand-written
/// fixture may write `1`. Accepting both is not laxity -- the value is an
/// epsilon and its TYPE carries no meaning -- while rejecting a string is
/// still an error.
def req_eps (h : Shared (BTreeMap String Json)) : Result ConfigError F32 :=
    match Shared.read_with (fn m => Json.object_get "norm_eps" m) h {
        Option.none => Result.err (ConfigError.missing "norm_eps"),
        Option.some j => match j {
            Json.num n => match n {
                Json.Number.float f => Result.ok (F64.to_f32 f),
                Json.Number.int i => Result.ok (F64.to_f32 (I64.to_f64 i)),
            },
            _ => Result.err (ConfigError.bad_type "norm_eps" "expected a number"),
        },
    }

/// `rope_theta`, optional, defaulting to `10000.0` -- see the header.
def opt_theta (h : Shared (BTreeMap String Json)) : Result ConfigError F32 :=
    match Shared.read_with (fn m => Json.object_get "rope_theta" m) h {
        Option.none => Result.ok 10000.0f32,
        Option.some j => match j {
            Json.num n => match n {
                Json.Number.float f =>
                    if F64.gt f 0.0
                    then Result.ok (F64.to_f32 f)
                    else Result.err (ConfigError.bad_value "rope_theta" "must be greater than 0"),
                Json.Number.int i =>
                    if I64.gt i 0
                    then Result.ok (F64.to_f32 (I64.to_f64 i))
                    else Result.err (ConfigError.bad_value "rope_theta" "must be greater than 0"),
            },
            _ => Result.err (ConfigError.bad_type "rope_theta" "expected a number"),
        },
    }

/// `tie_embeddings`, optional, defaulting to `false` -- see the header.
def opt_tied (h : Shared (BTreeMap String Json)) : Result ConfigError Bool :=
    match Shared.read_with (fn m => Json.object_get "tie_embeddings" m) h {
        Option.none => Result.ok false,
        Option.some j => match j {
            Json.bool b => Result.ok b,
            _ => Result.err (ConfigError.bad_type "tie_embeddings" "expected a boolean"),
        },
    }

// ─── derived values ──────────────────────────────────────────────────

/// `d_model / n_heads`. A def rather than a field so the two can never
/// disagree.
///
/// Destructured through a struct pattern rather than projected twice
/// (`c.d_model`, `c.n_heads`): the two projections cost two *uses* of the
/// config, and whether that is accepted depends on the `Copy` instance being
/// visible at this reference -- which, for a type defined in another module, it
/// is not. Binding the fields locally sidesteps the question entirely, and both
/// binders are `I64`, which is `Copy`.
pub def ModelConfig.head_dim (c : ModelConfig) : I64 := match c {
    { d_model, n_heads, .. } => I64.div d_model n_heads,
}

/// How many query heads share one KV head. `1` for a plain multi-head model.
pub def ModelConfig.group_size (c : ModelConfig) : I64 := match c {
    { n_heads, n_kv_heads, .. } => I64.div n_heads n_kv_heads,
}
