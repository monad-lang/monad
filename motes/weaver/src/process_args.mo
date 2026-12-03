/// The background-process tools' argument structs -- split from the
/// implementation (`process_tools.mo`) for the same derive/capture reason
/// `shell_args.mo` records.
///
/// Each tool's `input_schema` is REFLECTED from its struct (`JsonSchema!`), so
/// the keys the model is given are the keys the decoder accepts -- the drift a
/// hand-written keyword list allowed (`plans/library-ideas/shale.md` phase 4).
use json::serde_backend {derive_json_serialize, derive_json_deserialize}
use shale::derive {JsonSchema}
// The vocabulary a GENERATED body names (`shale/derive.mo`'s call-surface note).
use shale::schema {Shale.Schema}
use json::json {Json}

/// `wait_seconds` is OPTIONAL and clamped by `process_tools.mo`'s `wait_of`:
/// `Option I64` is how this file says "present and integer, or absent", and it
/// is what leaves the key out of the reflected schema's `required`.
pub struct ReadProcessArgs {
    id : String,
    wait_seconds : Option I64,
}

derive_json_serialize! ReadProcessArgs
derive_json_deserialize! ReadProcessArgs

JsonSchema! (ReadProcessArgs)

pub struct KillProcessArgs {
    id : String,
}

derive_json_serialize! KillProcessArgs
derive_json_deserialize! KillProcessArgs

JsonSchema! (KillProcessArgs)
