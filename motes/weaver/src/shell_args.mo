/// `weaver`'s `shell` tool arguments -- split from `shell_tool.mo` for the
/// derive/capture reason `process_args.mo` records (a top-level function in the
/// same file as a `reflect_type_info!` cannot reference the derived names).
///
/// The tool's `input_schema` is REFLECTED from this struct (`JsonSchema!`), so
/// the arguments the model is offered are the ones the tool reads. `command` is
/// required; `wait_seconds` is OPTIONAL (`Option I64`), because
/// `shell_tool.mo` falls back to its own default and clamps the value.
use json::serde_backend {derive_json_serialize, derive_json_deserialize}
use shale::derive {JsonSchema}
// The vocabulary a GENERATED body names (`shale/derive.mo`'s call-surface note).
use shale::schema {Shale.Schema}
use json::json {Json}

pub struct ShellArgs {
    command : String,
    wait_seconds : Option I64,
}

derive_json_serialize! ShellArgs
derive_json_deserialize! ShellArgs

JsonSchema! (ShellArgs)
