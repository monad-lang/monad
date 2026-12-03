/// `GrepArgs`/`GlobArgs` -- split from `search.mo` for the same
/// capture-pass reason `file_args.mo` is split from `file.mo`.
use json::serde_backend {derive_json_serialize, derive_json_deserialize}
use shale::derive {JsonSchema}
// The vocabulary a GENERATED body names: the derive emits `Shale.Schema` as a
// return type and `Shale.s_*` constructors, and a generated def cannot spell a
// qualified path -- so the deriving file imports them (`shale/derive.mo`'s
// call-surface note).
use shale::schema {Shale.Schema}
use json::json {Json}

pub struct GrepArgs {
    pattern : String,
    path : String,
    follow_links : Option Bool,
}

derive_json_serialize! GrepArgs
derive_json_deserialize! GrepArgs

/// The tool's `input_schema`, REFLECTED from the very struct the decoder
/// reads: one declaration, so the contract the model sees and the keys the
/// implementation accepts cannot drift (which is what the hand-written
/// `params_schema` lists allowed, and once did -- live-verified against Ollama
/// sending `file_path` where the decoder wanted `path`).
///
/// What a reflection cannot say is the per-field PROSE, so the one description
/// that carries behaviour the names do not ("follow_links is depth-bounded and
/// loop-safe") stays in the TOOL description, which the model reads either way.
JsonSchema! (GrepArgs)

/// `follow_links` is read off the RAW JSON with a default of `true`
/// (`search.mo`'s `bool_of_key`), not through the decoder, so the STRUCT's
/// value is unused -- the field exists so the reflected schema names the
/// parameter. `Option Bool` is how the schema says "present and boolean or
/// absent", which is exactly that rule, and an absent key decodes to
/// `Option.none`, so declaring it cannot make the decode stricter.
pub struct GlobArgs {
    pattern : String,
    path : String,
    follow_links : Option Bool,
}

derive_json_serialize! GlobArgs
derive_json_deserialize! GlobArgs

JsonSchema! (GlobArgs)
