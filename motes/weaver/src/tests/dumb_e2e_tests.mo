/// Weaver's offline e2e -- weaver.md Phase 3: the whole dumb loop against
/// the scripted mock wire, through `Dumb.run`'s own read/write seams. The
/// input stream is a JSON array of lines served one per read through a
/// read-modify-write cursor file (no `IORef`; the single-threaded race is
/// moot, shuttle's tap pattern); the gate answers through the SAME seam
/// the loop reads, so approvals are scriptable without a tty.
///
/// One scripted session exercises the Phase 3 spine end to end: a
/// manual-mode approval answered `y` (the tool runs, `STAMPED` lands in
/// the transcript), one answered `n` (a `denied:` tool_result the model
/// sees), `/mode plan` mid-session, and a plan-mode pick refused by the
/// POLICY before any input is consumed -- the cursor is the proof it
/// never reached the read seam.
use std::test {Test.write_fixture, Test.append_fixture, Test.read_fixture_or}
use init::transformers {ResultT}
use shuttle::agent {RunState, silent_sleep, silent_usage, silent_stop, silent_inbox, silent_side_spend}
use shuttle::context {usage_zero}
use shuttle::gate {Capability, Gate}
use shuttle::message {Message, Usage, Turn}
use shuttle::message_types {Role, Content, StopReason}
use shuttle::provider {ProviderConfig, Wire}
use shuttle::registry {ToolRegistry}
use shuttle::session {Session}
use shuttle::tool {ToolSpec, ToolImpl}
use shuttle::tools::file_tools {EditTool.impl, WriteTool.impl}
use shuttle::tools::shell_tools {ShellTool.impl}
use weaver::commands {WeaverState}
use weaver::store {StoreState, Store.new_session}
use weaver::plan_file {PlanRepo, PlanEntry, PlanRepo.list, PlanRepo.capture, PlanDoc, PlanMeta, PlanFile.read, PlanFile.render, PlanFile.linked}
use weaver::dumb {Dumb.run, Dumb.status_fields, Dumb.cache_share}
use weaver::policy {Mode, AutoDanger}
use json::json {Json, Json.parse, Json.get_array, Json.get_str, Json.make_str, Json.make_array, Json.make_object, Json.make_null, Json.make_num_int, Json.to_string}
use parsec::number {parse_i64}
use std::map {Map, BTreeMap}
use std::list {}
use std::io {IO.file_exists}
use std::path {Path, Path.of}
use weaver::place {SessionPlace}
use weaver::providers {Providers.default_table}
use std::process {process_id, exec_cmd}

// ── The PID-qualified file set ─────────────────────────────────────────
// Same contract as shuttle's mock tests: a test process cannot set its
// own environment, so the wire's PID-default script path is the one this
// file writes.

def pid : String := I64.to_string process_id

def script_path : String :=
    String.concat "/tmp/shuttle_mock_turns_" (String.concat pid ".json")

def inputs_path : String :=
    String.concat "/tmp/weaver_inputs_" (String.concat pid ".json")

def cursor_path : String :=
    String.concat "/tmp/weaver_cursor_" (String.concat pid ".txt")

def tap_path : String :=
    String.concat "/tmp/weaver_tap_" (String.concat pid ".txt")

def write_text (path : String) (text : String) : IO Unit :=
    do { let _w <- Test.write_fixture (Path.path path) text; return unit }

// ── The scripted wire: three tool asks, three answers ─────────────────

def scripted_input : Json := Json.make_str "payload"

def usage_n (n : I64) : Usage := { input_tokens := n, output_tokens := n * 10, cached_tokens := 0 }

def tool_turn_message (call_id : String) : Message :=
    { role := Role.assistant, content := [Content.tool_use call_id "stamp" scripted_input] }

def text_turn_message (s : String) : Message :=
    { role := Role.assistant, content := [Content.text s] }

def tool_turn (call_id : String) (n : I64) : Turn :=
    { message := tool_turn_message call_id, usage := usage_n n, stop := StopReason.tool_use_stop }

def text_turn (s : String) (n : I64) : Turn :=
    { message := text_turn_message s, usage := usage_n n, stop := StopReason.end_turn }

/// Six turns, indexed by assistant count: each `go` is one tool ask plus
/// one final answer, and the whole session spans three inputs.
def write_wire_script : IO Unit :=
    write_text script_path (Json.to_string (Json.make_array [
        Turn.serialize_json (tool_turn "call_1" 1),
        Turn.serialize_json (text_turn "done one" 2),
        Turn.serialize_json (tool_turn "call_3" 3),
        Turn.serialize_json (text_turn "done two" 4),
        Turn.serialize_json (tool_turn "call_5" 5),
        Turn.serialize_json (text_turn "done three" 6),
    ]))

// ── The scripted input stream ──────────────────────────────────────────
// Lines in file order: user text, gate answers and slash commands all
// ride the one seam, so "what the user typed" and "what they answered"
// are indistinguishable to the loop -- exactly as a tty is.

def input_lines : List String := ["go", "y", "again", "n", "/mode plan", "go"]

def write_inputs : IO Unit :=
    write_text inputs_path
        (Json.to_string (Json.make_array (List.map (fn (s : String) => Json.make_str s) input_lines)))

/// The read seam: serve line `cursor`, then store `cursor + 1`. Past the
/// end is EOF (`Option.none`), the loop's own session end. The `Unit`
/// parameter is load-bearing: a naked `IO (Option String)` value is
/// performed ONCE, at the point it is passed (the compiled backend's
/// `RawIO.io` is a strict box), so the parameterized def re-evaluates
/// this body on every call.
def scripted_read (u : Unit) : IO (Option String) := do {
    let idx <- read_cursor;
    serve idx
}

def read_cursor : IO I64 :=
    match Path.of cursor_path {
        Result.ok p => read_cursor_at p,
        Result.err _ => IO.pure 0,
    }

def read_cursor_at (p : Path) : IO I64 := do {
    let exists <- IO.file_exists p;
    cursor_step p exists
}

def cursor_step (p : Path) (exists : Bool) : IO I64 :=
    if Bool.not exists then IO.pure 0 else read_cursor_text p

def read_cursor_text (p : Path) : IO I64 := do {
    let text <- Test.read_fixture_or (Path.path (Path.to_string p)) "";
    return (cursor_of_text text)
}

def cursor_of_text (text : String) : I64 :=
    match parse_i64 (String.trim text) {
        Option.some n => n,
        Option.none => 0,
    }

def serve (idx : I64) : IO (Option String) :=
    match Path.of inputs_path {
        Result.ok p => serve_at p idx,
        Result.err _ => IO.pure Option.none,
    }

def serve_at (p : Path) (idx : I64) : IO (Option String) := do {
    let text <- Test.read_fixture_or (Path.path (Path.to_string p)) "";
    serve_input text idx
}

def serve_input (text : String) (idx : I64) : IO (Option String) :=
    match input_of text idx {
        Option.none => IO.pure Option.none,
        Option.some s => advance idx s,
    }

def advance (idx : I64) (s : String) : IO (Option String) := do {
    let _ <- write_text cursor_path (I64.to_string (idx + 1));
    IO.pure (Option.some s)
}

def input_of (text : String) (idx : I64) : Option String :=
    match Json.parse text {
        Result.err _ => Option.none,
        Result.ok j => match Json.get_array j {
            Result.err _ => Option.none,
            Result.ok xs => input_at_walk xs 0 idx,
        },
    }

#[partial]
def input_at_walk (xs : List Json) (pos : I64) (idx : I64) : Option String :=
    match xs {
        List.empty => Option.none,
        List.cons j rest =>
            if pos == idx
            then match Json.get_str j { Result.ok s => Option.some s, Result.err _ => Option.none }
            else input_at_walk rest (pos + 1) idx,
    }

// ── The write seam: one tap file ───────────────────────────────────────

/// Everything the loop prints -- prompt lines, approval prompts, command
/// output, streamed turn text -- appended to one file, read whole at the
/// end. The same read-modify-write pattern as the cursor.
def tap_write (s : String) : IO Unit :=
    match Path.of tap_path {
        Result.ok p => tap_at p s,
        Result.err _ => IO.pure unit,
    }

def tap_at (p : Path) (s : String) : IO Unit := do {
    let _w <- Test.append_fixture (Path.path (Path.to_string p)) s;
    return unit
}

def read_tap : IO String :=
    Test.read_fixture_or (Path.path tap_path) "TAP-READ-FAILED"

// ── The `stamp` tool: write-cap, side-effect-free (shuttle gate_tests') ──

def stamp_spec : ToolSpec := { name := "stamp", description := "stamps its input", schema := Json.make_null }

def stamp_run (id : String) (input : Json) : ResultT String IO Content :=
    ResultT.mk (return (Result.ok (Content.tool_result id "STAMPED" false)))

def stamp_impl : ToolImpl := { spec := stamp_spec, cap := Capability.write, run := stamp_run }

def stamp_registry : ToolRegistry := ToolRegistry.register stamp_impl ToolRegistry.empty

def mock_config : ProviderConfig :=
    { base_url := "mock", model := "mock", api_key_env := "WEAVER_UNUSED_KEY", max_tokens := 8, wire := Wire.mock, thinking := false }

// ── The initial state (main.mo's shape, offline) ───────────────────────

def budget : I64 := 6

/// The offline twin of main.mo's `initial_state`, parameterized by the
/// registry: test 1 stamps with a side-effect-free `write`-cap tool,
/// test 2 runs shuttle's real `edit` against a real file.
def state_of (reg : ToolRegistry) : WeaverState := {
    run := run_of reg,
    mode := Mode.manual,
    provider := "mock",
    budget := budget, context_window := 128000, compact_at := 80, plan := Option.none, last_context := 0, grants := Option.none, place := Option.none,
    mcps := List.empty,
    keys := BTreeMap.empty, providers := Providers.default_table,
    catalog := BTreeMap.empty,
    quit := false,
    fatal := Option.none,
    colors := true,
    name := Option.none, trusted := false, instructions := List.empty, instr_seen := Option.none,
    store := Option.none,
    auto_start := false,
    auto_failures := Option.none,
    mounted := Option.none, auto_on_danger := AutoDanger.refuse_it, verdicts := Option.none, plan_repo := Option.none, skills := List.empty, auto_safety := true, auto_progress := Option.none, fatal_out := Option.none, cancel_slot := Option.none, }

def run_of (reg : ToolRegistry) : RunState := {
    session := session_of reg,
    reg := reg,
    turns_left := budget,
    emit := tap_write,
    gate := Gate.auto,
    always := List.empty,
    retries := 1,
    sleep_ms := silent_sleep,
    on_usage := silent_usage,
    should_stop := silent_stop,
    inbox := silent_inbox, side_spend := silent_side_spend, stopped := false, last_stop := Option.none,
}

def session_of (reg : ToolRegistry) : Session := {
    config := mock_config,
    system_prompt := "You are a test harness.",
    tools := ToolRegistry.specs reg,
    history := List.empty,
    turns := 0,
    spent := usage_zero,
}

// ── Assertions ─────────────────────────────────────────────────────────

def content_mentions (needle : String) (c : Content) : Bool :=
    match c {
        Content.text s => String.contains s needle,
        Content.tool_result _ output _ => String.contains output needle,
        _ => false,
    }

def message_mentions (needle : String) (m : Message) : Bool :=
    match m { { content, .. } => any_mentions needle content }

#[partial]
def any_mentions (needle : String) (cs : List Content) : Bool :=
    match cs {
        List.empty => false,
        List.cons c rest => content_mentions needle c || any_mentions needle rest,
    }

#[partial]
def history_mentions (needle : String) (history : List Message) : Bool :=
    match history {
        List.empty => false,
        List.cons m rest => message_mentions needle m || history_mentions needle rest,
    }

def mode_is_plan (m : Mode) : Bool :=
    match m { Mode.plan => true, _ => false }

/// The whole session's shape: the `/mode` took, EOF ended it (not
/// `/quit`), six model calls across three inputs (the session and its
/// accounting persisted), every final answer arrived, both gate answers
/// reached the transcript as `denied:`/`STAMPED` tool_results, the plan
/// refusal is the policy's own reason, the cursor proves the plan pick
/// consumed no input, and the tap proves the gate actually prompted.
def final_state_ok (st : WeaverState) (cursor : I64) (tap : String) : Bool :=
    mode_is_plan st.mode
        && Bool.not st.quit
        && st.run.session.turns == budget
        && st.run.session.spent.input_tokens == 21
        && st.run.session.spent.output_tokens == 210
        && history_mentions "STAMPED" st.run.session.history
        && history_mentions "denied: declined by user" st.run.session.history
        && history_mentions "denied: plan mode: only read tools run" st.run.session.history
        && history_mentions "done one" st.run.session.history
        && history_mentions "done two" st.run.session.history
        && history_mentions "done three" st.run.session.history
        && cursor == 6
        && String.contains tap "[approve]"
        && String.contains tap "mode: plan"
        && String.contains tap "refused: plan mode: only read tools run"

// ── The test ────────────────────────────────────────────────────────────

#[test]
def test_dumb_e2e_manual_approval_and_plan_refusal : IO Bool := do {
    let _ <- write_wire_script;
    let _ <- write_inputs;
    let _ <- write_text cursor_path "0";
    let _ <- write_text tap_path "";
    let st <- Dumb.run Option.none scripted_read tap_write (state_of stamp_registry);
    let cursor <- read_cursor;
    let tap <- read_tap;
    return (final_state_ok st cursor tap)
}

// ── The Phase 5 e2e: a real `edit`, diff in the approval ───────────────

def edit_target_path : String :=
    String.concat "/tmp/weaver_edit_target_" (String.concat pid ".txt")

def edit_registry : ToolRegistry := ToolRegistry.register EditTool.impl ToolRegistry.empty

def edit_input (target : String) : Json :=
    Json.make_object
        (Map.insert "path" (Json.make_str target)
            (Map.insert "expected_content" (Json.make_str "line one\nline two\n")
                (Map.insert "new_content" (Json.make_str "line one\nline two changed\n")
                    BTreeMap.empty)))

def edit_turn_message (target : String) : Message :=
    { role := Role.assistant, content := [Content.tool_use "call_1" "edit" (edit_input target)] }

def edit_turn (target : String) : Turn :=
    { message := edit_turn_message target, usage := usage_n 1, stop := StopReason.tool_use_stop }

def write_wire_script_edit (target : String) : IO Unit :=
    write_text script_path (Json.to_string (Json.make_array [
        Turn.serialize_json (edit_turn target),
        Turn.serialize_json (text_turn "edited it" 2),
    ]))

def write_edit_inputs : IO Unit :=
    write_text inputs_path (Json.to_string (Json.make_array [
        Json.make_str "go",
        Json.make_str "y",
    ]))

def read_target (path : String) : IO String :=
    Test.read_fixture_or (Path.path path) "TARGET-READ-FAILED"

def mode_is_manual (m : Mode) : Bool :=
    match m { Mode.manual => true, _ => false }

/// The diff e2e (weaver.md Phase 5): a real `edit` pick through the
/// whole loop -- the approval prompt shows the old -> new diff, the
/// approved tool actually changes the file, and the transcript carries
/// the tool's own result.
def diff_session_ok (st : WeaverState) (cursor : I64) (tap : String) (file : String) : Bool :=
    mode_is_manual st.mode
        && Bool.not st.quit
        && st.run.session.turns == 2
        && cursor == 2
        && String.contains tap "@@"
        && String.contains tap "| line two"
        && String.contains tap "| line two changed"
        && history_mentions "edited file" st.run.session.history
        && file == "line one\nline two changed\n"

#[test]
def test_dumb_e2e_edit_approval_shows_diff : IO Bool := do {
    let _ <- write_text edit_target_path "line one\nline two\n";
    let _ <- write_wire_script_edit edit_target_path;
    let _ <- write_edit_inputs;
    let _ <- write_text cursor_path "0";
    let _ <- write_text tap_path "";
    let st <- Dumb.run Option.none scripted_read tap_write (state_of edit_registry);
    let cursor <- read_cursor;
    let tap <- read_tap;
    let file <- read_target edit_target_path;
    return (diff_session_ok st cursor tap file)
}

// ── The Phase 9 e2e: failures classified, not ad-hoc ────────────────────

def fatal_is_none (st : WeaverState) : Bool :=
    match st.fatal { Option.none => true, Option.some _ => false }

def fatal_is_some (st : WeaverState) : Bool :=
    match st.fatal { Option.some _ => true, Option.none => false }

/// A wire failure MID-SESSION (the script runs out on the second
/// input): the turn surfaces as a RECOVERABLE `provider` error --
/// `error: provider: ...` on the tap, the loop continues (the second
/// input was consumed, not the end of the run), the session keeps
/// everything it had, and no fatal error is recorded.
#[test]
def test_dumb_e2e_wire_failure_is_recoverable : IO Bool := do {
    let _ <- write_text script_path (Json.to_string (Json.make_array [
        Turn.serialize_json (text_turn "first answer" 1),
    ]));
    let _ <- write_text inputs_path (Json.to_string (Json.make_array [
        Json.make_str "go",
        Json.make_str "go",
    ]));
    let _ <- write_text cursor_path "0";
    let _ <- write_text tap_path "";
    let st <- Dumb.run Option.none scripted_read tap_write (state_of stamp_registry);
    let cursor <- read_cursor;
    let tap <- read_tap;
    return (Bool.not st.quit
        && fatal_is_none st
        && st.run.session.turns == 1
        && history_mentions "first answer" st.run.session.history
        && cursor == 2
        && String.contains tap "error: provider: mock wire:")
}

/// A mid-session provider typo (a config-class misspelling) is a
/// session-local refusal since the review round: the loop CONTINUES
/// (the typo's message prints, the next input is served). The startup
/// path keeps a config misspelling fatal (main_plan's own exit 1); a
/// live session's argument typo must not be one.
#[test]
def test_dumb_e2e_provider_typo_refuses_keeps_session : IO Bool := do {
    let _ <- write_text inputs_path (Json.to_string (Json.make_array [
        Json.make_str "/provider bogus",
        Json.make_str "go",
    ]));
    let _ <- write_wire_script;
    let _ <- write_text cursor_path "0";
    let _ <- write_text tap_path "";
    let st <- Dumb.run Option.none scripted_read tap_write (state_of stamp_registry);
    let tap <- read_tap;
    return (fatal_is_none st
        && String.contains tap "unknown provider: bogus"
        && history_mentions "done one" st.run.session.history)
}

// ── The plan -> approve -> implement -> run device test ────────────────
// The acceptance flow on a Monad coding task: plan mode produces a plan,
// the user reads it with `/plan` and approves, the agent writes a real
// .mo file, and a shell turn runs it. Offline (the mock wire), so it is
// deterministic and CI-safe; the live variant is a manual run.

def plan_exec_target : String :=
    String.concat "/tmp/weaver_plan_exec_" (String.concat pid ".mo")

def plan_exec_text : String := "PLAN: 1) write the file 2) run it"

def plan_exec_write_input : Json :=
    Json.make_object
        (Map.insert "path" (Json.make_str plan_exec_target)
            (Map.insert "content" (Json.make_str "def main : I64 := 7 * 6\n") BTreeMap.empty))

def plan_exec_shell_input : Json :=
    Json.make_object (Map.insert "command" (Json.make_str (String.concat "cat " plan_exec_target)) BTreeMap.empty)

def tool_turn_named (id : String) (name : String) (input : Json) (n : I64) : Turn :=
    { message := { role := Role.assistant, content := [Content.tool_use id name input] }, usage := usage_n n, stop := StopReason.tool_use_stop }

def write_plan_exec_script : IO Unit :=
    write_text script_path (Json.to_string (Json.make_array [
        Turn.serialize_json (text_turn plan_exec_text 1),
        Turn.serialize_json (tool_turn_named "call_w" "write" plan_exec_write_input 2),
        Turn.serialize_json (text_turn "wrote the file" 3),
        Turn.serialize_json (tool_turn_named "call_s" "shell" plan_exec_shell_input 4),
        Turn.serialize_json (text_turn "ran it" 5),
    ]))

def plan_exec_inputs : List String := [
    "/mode plan", "make a plan", "/plan", "/plan approve allow_edit",
    "implement it", "run it", "y",
]

def write_plan_exec_inputs : IO Unit :=
    write_text inputs_path
        (Json.to_string (Json.make_array (List.map (fn (s : String) => Json.make_str s) plan_exec_inputs)))

def in_tmp (st : WeaverState) : WeaverState :=
    let place : SessionPlace := { cwd := Path.path "/tmp", repo := Path.path "/tmp" } in
    let st2 : WeaverState := { st with place := Option.some place } in
    st2

def plan_exec_registry : ToolRegistry :=
    ToolRegistry.register ShellTool.impl (ToolRegistry.register WriteTool.impl ToolRegistry.empty)

def mode_is_allow_edit (m : Mode) : Bool :=
    match m { Mode.allow_edit => true, _ => false }

def plan_captured (p : Option String) : Bool :=
    match p {
        Option.some text => String.contains text "PLAN:",
        Option.none => false,
    }

/// The whole flow: plan read, approved to allow_edit, the write landed
/// (no write prompt in that mode), the shell ask consumed the `y`, the
/// run's output is in the history, and the plan is still captured.
def plan_exec_ok (st : WeaverState) (cursor : I64) (tap : String) (file : String) : Bool :=
    mode_is_allow_edit st.mode
        && Bool.not st.quit
        && st.run.session.turns == 5
        && cursor == 7
        && file == "def main : I64 := 7 * 6\n"
        && history_mentions "wrote the file" st.run.session.history
        && history_mentions "ran it" st.run.session.history
        && history_mentions "7 * 6" st.run.session.history
        && plan_captured st.plan
        && String.contains tap "PLAN: 1) write the file 2) run it"
        && String.contains tap "mode: allow_edit"

#[test]
def test_dumb_e2e_plan_then_execute : IO Bool := do {
    let _ <- exec_cmd "rm" ["-f", plan_exec_target];
    let _ <- write_plan_exec_script;
    let _ <- write_plan_exec_inputs;
    let _ <- write_text cursor_path "0";
    let _ <- write_text tap_path "";
    // The plan writes under /tmp: that is the workspace here, so
    // allow_edit lets the write through without asking.
    let st <- Dumb.run Option.none scripted_read tap_write (in_tmp (state_of plan_exec_registry));
    let cursor <- read_cursor;
    let tap <- read_tap;
    let file <- read_target plan_exec_target;
    let _ <- exec_cmd "rm" ["-f", plan_exec_target];
    return (plan_exec_ok st cursor tap file)
}

// ── A plan-mode turn lands in the plan repo ────────────────────────────
// Dumb mode stores the captured plan as a draft, `/plan approve` marks
// it approved, and `/plans` lists it -- the record a later session loads.

def stored_base : String := String.concat "/tmp/weaver_dumb_plans_" pid

def stored_inputs : List String := ["/mode plan", "make a plan", "/plan approve manual", "/plans"]

def write_stored_inputs : IO Unit :=
    write_text inputs_path
        (Json.to_string (Json.make_array (List.map (fn (s : String) => Json.make_str s) stored_inputs)))

def stored_repo : PlanRepo :=
    let r : PlanRepo := { root := String.concat stored_base "/plans", dir := String.concat stored_base "/plans/app", commit := false } in
    r

def with_store_and_repo (st : WeaverState) : IO WeaverState := do {
    let _ <- exec_cmd "rm" ["-rf", stored_base];
    let r <- Store.new_session (Path.path (String.concat stored_base "/sessions")) Option.none st.run.session;
    IO.pure (with_store_of st r)
}

def with_store_of (st : WeaverState) (r : Result String StoreState) : WeaverState :=
    match r {
        Result.err _ => st,
        Result.ok s =>
            let st2 : WeaverState := { st with store := Option.some s, plan_repo := Option.some stored_repo } in
            st2,
    }

def stored_status (es : List PlanEntry) : String :=
    match es {
        List.cons e _ => match e.doc { Option.some d => d.meta.status, Option.none => "" },
        List.empty => "",
    }

#[test]
def test_dumb_e2e_a_plan_is_stored_and_approved : IO Bool := do {
    let _ <- write_plan_exec_script;
    let _ <- write_stored_inputs;
    let _ <- write_text cursor_path "0";
    let _ <- write_text tap_path "";
    let st0 <- with_store_and_repo (in_tmp (state_of plan_exec_registry));
    let _ <- Dumb.run Option.none scripted_read tap_write st0;
    let tap <- read_tap;
    let es <- PlanRepo.list stored_repo;
    return (List.length es == 1
        && stored_status es == "approved"
        && String.contains tap "1. PLAN: 1) write the file 2) run it · approved")
}

// ── Auto-continue runs turn after turn until the linked plan is done ───

def plan_input (status : String) (pct : I64) (next : String) : Json :=
    Json.make_object (Map.insert "status" (Json.make_str status)
        (Map.insert "completion" (Json.make_num_int pct)
            (Map.insert "next_action" (Json.make_str next) BTreeMap.empty)))

def plan_turn (id : String) (status : String) (pct : I64) (next : String) (n : I64) : Turn :=
    let m : Message := { role := Role.assistant, content := [Content.tool_use id "plan" (plan_input status pct next)] } in
    let t : Turn := { message := m, usage := usage_n n, stop := StopReason.tool_use_stop } in
    t

/// One input line, then no more: the second turn must start on its own.
def write_auto_script : IO Unit :=
    write_text script_path (Json.to_string (Json.make_array [
        Turn.serialize_json (plan_turn "p1" "in-progress" 50 "step two" 1),
        Turn.serialize_json (text_turn "step one" 2),
        Turn.serialize_json (plan_turn "p2" "done" 100 "" 3),
        Turn.serialize_json (text_turn "all done" 4),
    ]))

def write_auto_input : IO Unit :=
    write_text inputs_path (Json.to_string (Json.make_array [Json.make_str "go"]))

def link_auto_plan (st : WeaverState) : IO Unit :=
    match st.store {
        Option.none => IO.pure unit,
        Option.some s => do {
            let _ <- PlanRepo.capture stored_repo s "m" "" "# Auto plan\n";
            IO.pure unit
        },
    }

/// A captured plan carries an EMPTY `next_action` (that is what the plan
/// tool fills in on its first turn), and `AutoContinue.next` refuses one:
/// auto-continue has no instruction to send, so it does not invent a turn
/// (the 2026-11-14 silent-stop fix). A fixture that wants the chain to
/// start says what the first step is.
def plan_with_next (d : PlanDoc) (next : String) : PlanDoc :=
    let m : PlanMeta := { d.meta with next_action := next } in
    let out : PlanDoc := { meta := m, body := d.body } in
    out

def give_plan_a_next_action (path : String) (next : String) : IO Unit := do {
    let doc <- PlanFile.read path;
    match doc {
        Option.none => IO.pure unit,
        Option.some d => do {
            let d2 : PlanDoc := plan_with_next d next;
            let _ <- Test.write_fixture (Path.path path) (PlanFile.render d2);
            IO.pure unit
        },
    }
}

def link_auto_plan_with (st : WeaverState) (next : String) : IO Unit :=
    match st.store {
        Option.none => IO.pure unit,
        Option.some s => do {
            let _ <- link_auto_plan st;
            let linked <- PlanFile.linked s;
            match linked {
                Option.none => IO.pure unit,
                Option.some path => give_plan_a_next_action path next,
            }
        },
    }

#[test]
def test_dumb_e2e_auto_continues_until_the_plan_is_done : IO Bool := do {
    let _ <- write_auto_script;
    let _ <- write_auto_input;
    let _ <- write_text cursor_path "0";
    let _ <- write_text tap_path "";
    let st1 <- with_store_and_repo (in_tmp (state_of plan_exec_registry));
    let st0 : WeaverState := { st1 with mode := Mode.auto };
    let _ <- link_auto_plan st0;
    let _ <- Dumb.run Option.none scripted_read tap_write st0;
    let cursor <- read_cursor;
    let tap <- read_tap;
    let es <- PlanRepo.list stored_repo;
    return (cursor == 1
        && stored_status es == "done"
        && String.contains tap "all done")
}

// ── the status bar and auto-start ──────────────────────────────────────

/// Auto mode's chip is the trust cue; there is no warning prefix.
#[test]
def test_auto_status_has_no_warning : Bool :=
    let st : WeaverState := { (state_of stamp_registry) with mode := Mode.auto } in
    let line : String := Dumb.status_fields st in
    Bool.and (String.contains line "[auto]") (Bool.not (String.contains line "WARNING"))

/// The cache share: cached tokens over all prompt tokens, hidden before
/// the first hit.
#[test]
def test_cache_share_is_the_cached_fraction : Bool :=
    let hit : Usage := { input_tokens := 1000, output_tokens := 10, cached_tokens := 870 } in
    let cold : Usage := { input_tokens := 1000, output_tokens := 10, cached_tokens := 0 } in
    Dumb.cache_share hit == " (87%)" && Dumb.cache_share cold == "" && Dumb.cache_share usage_zero == ""

/// `--mode auto --plan` starts the plan's first turn with no input line
/// at all (the scripted read has nothing to give).
#[test]
def test_auto_start_runs_the_plan_without_input : IO Bool := do {
    let _ <- write_auto_script;
    let _ <- write_text inputs_path "[]";
    let _ <- write_text cursor_path "0";
    let _ <- write_text tap_path "";
    let st2 <- with_store_and_repo (in_tmp (state_of plan_exec_registry));
    let st1 : WeaverState := { st2 with mode := Mode.auto, auto_start := true };
    let _ <- link_auto_plan_with st1 "step one";
    let _ <- Dumb.run Option.none scripted_read tap_write st1;
    let cursor <- read_cursor;
    let tap <- read_tap;
    let es <- PlanRepo.list stored_repo;
    return (cursor == 0
        && String.contains tap "all done"
        && stored_status es == "done")
}

/// The other half of the same rule: a linked plan with NO `next_action`
/// starts nothing. Auto-start must not send an empty instruction, and it
/// must not invent input -- zero turns, the plan untouched.
#[test]
def test_auto_start_refuses_a_plan_without_a_next_action : IO Bool := do {
    let _ <- write_auto_script;
    let _ <- write_text inputs_path "[]";
    let _ <- write_text cursor_path "0";
    let _ <- write_text tap_path "";
    let st2 <- with_store_and_repo (in_tmp (state_of plan_exec_registry));
    let st1 : WeaverState := { st2 with mode := Mode.auto, auto_start := true };
    let _ <- link_auto_plan st1;
    let st3 <- Dumb.run Option.none scripted_read tap_write st1;
    let cursor <- read_cursor;
    let tap <- read_tap;
    let es <- PlanRepo.list stored_repo;
    return (cursor == 0
        && st3.run.session.turns == 0
        && Bool.not (String.contains tap "all done")
        && Bool.not (stored_status es == "done")
    )
}
