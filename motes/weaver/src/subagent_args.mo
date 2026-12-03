/// The `task` tool's arguments -- split from subagent.mo for the derive
/// capture rule the other tool arg modules record.
use json::serde_backend {derive_json_serialize, derive_json_deserialize}
use shale::derive {JsonSchema}
// The vocabulary a GENERATED body names (`shale/derive.mo`'s call-surface note).
use shale::schema {Shale.Schema}
use json::json {Json}

/// `max_turns` is OPTIONAL: the tool's own rule is "0 (or absent) uses 24", and
/// the hand-written schema this replaces already left it out of `required`
/// while the DECODER demanded it -- exactly the drift reflecting the struct
/// removes. `Option I64` states the optional half to both sides.
pub struct TaskArgs {
    prompt : String,
    max_turns : Option I64,
}

derive_json_serialize! TaskArgs
derive_json_deserialize! TaskArgs

JsonSchema! (TaskArgs)
