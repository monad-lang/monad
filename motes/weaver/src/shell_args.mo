/// `weaver`'s `shell` tool arguments -- split from `shell_tool.mo` for the
/// derive/capture reason `process_args.mo` records (a top-level function in the
/// same file as a `reflect_type_info!` cannot reference the derived names).
///
/// The tool's `input_schema` is REFLECTED from this struct (`JsonSchema!`), so
/// the arguments the model is offered are the ones the tool reads. `command` is
/// required; `wait_seconds` is OPTIONAL (`Option I64`), because
/// `shell_tool.mo` falls back to its own default and clamps the value.
///
/// `WeaverShellArgs`, NOT `ShellArgs`. `shuttle` already has its own
/// `ShellArgs` (`motes/shuttle/src/tools/shell_args.mo`) and also reflects
/// it, and the reflection registry resolves a reflected type by its SHORT
/// name across the whole load. Two motes declaring `ShellArgs` and both
/// reflecting it collide: weaver's entry wins, and shuttle's derived
/// decoder stops elaborating --
///
///     error: cannot resolve `{ .. }`: the matched value's type isn't
///     known here in shuttle.tools.shell_args::ShellArgs.deserialize_json
///
/// -- which surfaces as `shuttle.tools.shell::shell_run_bounded` failing to
/// elaborate and as `motes/weaver/src/tests/dumb_e2e_tests.mo` red at 0/1
/// (measured 2026-12-12; renaming to this name is the whole fix). Keep the
/// name mote-distinct from any other reflected type.
use json::serde_backend {derive_json_serialize, derive_json_deserialize}
use shale::derive {JsonSchema}
// The vocabulary a GENERATED body names (`shale/derive.mo`'s call-surface note).
use shale::schema {Shale.Schema}
use json::json {Json}

pub struct WeaverShellArgs {
    command : String,
    wait_seconds : Option I64,
}

derive_json_serialize! WeaverShellArgs
derive_json_deserialize! WeaverShellArgs

JsonSchema! (WeaverShellArgs)
