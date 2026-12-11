/// Every migrated tool's `input_schema`, pinned BYTE FOR BYTE.
///
/// Phase 4 of `plans/library-ideas/shale.md` replaced the hand-written keyword
/// lists with `JsonSchema!` reflection over the argument struct each tool
/// DECODES (`process_args.mo`, `shell_args.mo`, `subagent_args.mo`,
/// `monad_args.mo`). These goldens are what makes that safe: a field added,
/// renamed or made optional changes the model-facing contract, and that has to
/// be a deliberate edit here rather than a silent drift from the decoder --
/// which is exactly the bug the hand-built lists kept producing (`max_turns`
/// was optional in one and required in the other; `follow_links` existed only
/// in the schema).
///
/// The per-field PROSE these schemas used to carry now lives in each tool's
/// `description`, which the model reads either way -- so a description that
/// stops naming an argument is a REGRESSION this file cannot catch. Keeping
/// the two honest is what `spec_mentions_its_arguments` is for.
use weaver::process_tools {ReadProcessTool.spec, KillProcessTool.spec, ListProcessesTool.spec}
use weaver::shell_tool {WeaverShell.spec}
use weaver::subagent {Subagent.spec}
use weaver::monad_tools {MonadCheck.spec, MonadEval.spec}
use shuttle::tool {ToolSpec}
use json::json {Json, Json.to_string}
use std::list {List.all}
def test_read_process_schema_spec : ToolSpec := ReadProcessTool.spec

def test_kill_process_schema_spec : ToolSpec := KillProcessTool.spec

def test_list_processes_schema_spec : ToolSpec := ListProcessesTool.spec

def test_shell_schema_spec : ToolSpec := WeaverShell.spec

def test_task_schema_spec : ToolSpec := Subagent.spec

def test_monad_check_schema_spec : ToolSpec := MonadCheck.spec

def test_monad_eval_schema_spec : ToolSpec := MonadEval.spec

/// The spec's schema, as the canonical text a golden compares.
def same_json (j : Json) (expected : String) : Bool :=
    String.beq (Json.to_string j) expected

/// `spec.schema` for a spec passed as an ARGUMENT. The projection cannot be
/// written at the call site as `SomeDef.spec.schema`: the bootstrap host
/// resolves field access through a binder, so a dotted path chained onto a
/// `def` name is `unbound variable` (measured on `1a615b74` -- one error per
/// spec read). Binding the spec to a parameter here is the same fix a `let`
/// would be, in one place.
def schema_of_spec (s : ToolSpec) : Json := s.schema

/// AN OPTIONAL FIELD REFLECTS AS `type: [T, "null"]`, not as a missing
/// `required` entry alone: `JsonSchema!` reads `Option I64` as `s_nullable
/// s_integer`, which is `shale`'s 3.1-style nullability. Both halves matter --
/// the field is absent from `required` (so the model may omit it) AND accepts
/// an explicit `null` (which the decoders' `Option` field then reads as
/// "absent"). The goldens below pin both.
#[test]
def test_read_process_schema : Bool :=
    same_json (schema_of_spec test_read_process_schema_spec)
        "{\"properties\":{\"id\":{\"type\":\"string\"},\"wait_seconds\":{\"type\":[\"integer\",\"null\"]}},\"required\":[\"id\"],\"type\":\"object\"}"

#[test]
def test_kill_process_schema : Bool :=
    same_json (schema_of_spec test_kill_process_schema_spec)
        "{\"properties\":{\"id\":{\"type\":\"string\"}},\"required\":[\"id\"],\"type\":\"object\"}"

/// `list_processes` takes no arguments, so the schema says only that it is an
/// object -- the hand-built form also emitted an empty `required`, which
/// constrains nothing.
#[test]
def test_list_processes_schema : Bool :=
    same_json (schema_of_spec test_list_processes_schema_spec) "{\"type\":\"object\"}"

#[test]
def test_shell_schema : Bool :=
    same_json (schema_of_spec test_shell_schema_spec)
        "{\"properties\":{\"command\":{\"type\":\"string\"},\"wait_seconds\":{\"type\":[\"integer\",\"null\"]}},\"required\":[\"command\"],\"type\":\"object\"}"

#[test]
def test_task_schema : Bool :=
    same_json (schema_of_spec test_task_schema_spec)
        "{\"properties\":{\"max_turns\":{\"type\":[\"integer\",\"null\"]},\"prompt\":{\"type\":\"string\"}},\"required\":[\"prompt\"],\"type\":\"object\"}"

/// `monad_check` takes `path` OR `source`, so NEITHER is required.
#[test]
def test_monad_check_schema : Bool :=
    same_json (schema_of_spec test_monad_check_schema_spec)
        "{\"properties\":{\"path\":{\"type\":[\"string\",\"null\"]},\"source\":{\"type\":[\"string\",\"null\"]}},\"type\":\"object\"}"

#[test]
def test_monad_eval_schema : Bool :=
    same_json (schema_of_spec test_monad_eval_schema_spec)
        "{\"properties\":{\"reset\":{\"type\":[\"boolean\",\"null\"]},\"source\":{\"type\":\"string\"}},\"required\":[\"source\"],\"type\":\"object\"}"

// ─── The prose that moved into `description` ───

/// A description that stops naming an argument leaves the model without the
/// hint the schema used to carry, so every migrated tool's description is
/// checked for the names of its own properties.
#[test]
def test_descriptions_name_their_arguments : Bool :=
    let read_p : ToolSpec := ReadProcessTool.spec in
    let kill_p : ToolSpec := KillProcessTool.spec in
    let shell_p : ToolSpec := WeaverShell.spec in
    let task_p : ToolSpec := Subagent.spec in
    let check_p : ToolSpec := MonadCheck.spec in
    let eval_p : ToolSpec := MonadEval.spec in
    Bool.and (describes read_p.description ["id", "wait_seconds"])
        (Bool.and (describes kill_p.description ["id"])
            (Bool.and (describes shell_p.description ["command", "wait_seconds"])
                (Bool.and (describes task_p.description ["prompt", "max_turns"])
                    (Bool.and (describes check_p.description ["path", "source"])
                        (describes eval_p.description ["source", "reset"])))))

def describes (description : String) (names : List String) : Bool :=
    List.all (fn (n : String) => String.contains description n) names
