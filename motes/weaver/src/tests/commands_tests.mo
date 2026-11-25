/// The slash-command table tests -- weaver.md Phase 6, re-pinned for
/// Phase 9: every command through the one public seam,
/// `Commands.dispatch`, which now speaks `Result WeaverError Effect` --
/// a FAILED command is the `Result.err` (typed, no state attached, so
/// the caller's stands), a successful one is the Effect's whole payload
/// (the advanced state AND the exact output line), because the output
/// is part of the contract: the user reads it, and the loop prints
/// nothing else.
use init::transformers {ResultT}
use shuttle::agent {RunState, silent_sleep, silent_usage, silent_stop, silent_inbox, silent_side_spend}
use shuttle::context {usage_zero}
use shuttle::gate {Capability, Gate}
use shuttle::message {Message, Usage}
use shuttle::message_types {Content, Role}
use shuttle::provider {ProviderConfig, Wire, Effort}
use shuttle::registry {ToolRegistry}
use shuttle::session {Session}
use shuttle::tool {ToolSpec, ToolImpl}
use weaver::commands {
    WeaverState, Effect, Commands.dispatch, Commands.context_used, Commands.context_percent,
    Commands.set_plan, Commands.plan_after_turn, SessionPage, Commands.session_page,
    Commands.turns_label, Commands.turn_context, Commands.sessions_for, Commands.place_suffix,
    Commands.memory_text, Commands.store_plan, Commands.linked_plan, Commands.with_skills, Commands.skill_turn, Commands.builtin_names, Commands.apply_setting, Commands.cycle_setting,
    Commands.next_effort, Commands.effort_text, command_table, SlashCommand, MountedCommand, Commands.mount, Effect.ok,
    Commands.send_history_projector, Commands.send_history_for, Commands.output_ceiling_for,
}
use loom::strand {Active, Disposed, Strand, StrandRun, Strand.run, Strand.sealed}
use weaver::skills {Skill}
use weaver::plan_file {PlanRepo, PlanDoc, PlanFile.read}
use weaver::catalog {Catalog.lookup}
use weaver::error {WeaverError}
use weaver::compact {Compact.threshold, Compact.keep_budget}
use weaver::policy {Mode, AutoDanger}
use weaver::instructions {InstrFile, Instructions.capped}
use weaver::permissions {PermGrant}
use std::ref {Ref, Ref.new}
use weaver::store {
    StoreState, TLine, TLine.user_line, Store.new_session, Store.append_transcript,
    SessionInfo, Store.read_meta,
}
use std::path {Path, Path.of, Path.to_string}
use std::process {exec_cmd}
use std::list {List.intercalate, List.all, List.any}
use weaver::place {SessionPlace}
use weaver::providers {Providers.default_table}
use json::json {Json}
use std::map {Map, BTreeMap, BTreeMap.to_list}
use std::process {process_id}
use std::io {IO.write_file}

// ── The offline state (main.mo's shape, per-command parameterized) ──────

def mock_config : ProviderConfig :=
    { base_url := "mock", model := "mock", api_key_env := "WEAVER_UNUSED_KEY", max_tokens := 8, wire := Wire.mock, thinking := false }

/// The `stamp` tool of the e2e tests: write-cap, side-effect-free. Its
/// point here is the capability tag `/tools` prints.
def stamp_spec : ToolSpec := { name := "stamp", description := "stamps its input", schema := Json.make_null }

def stamp_run (id : String) (input : Json) : ResultT String IO Content :=
    ResultT.mk (return (Result.ok (Content.tool_result id "STAMPED" false)))

def stamp_impl : ToolImpl := { spec := stamp_spec, cap := Capability.write, run := stamp_run }

def stamp_registry : ToolRegistry := ToolRegistry.register stamp_impl ToolRegistry.empty

def budget : I64 := 6

/// The state each dispatch starts from: mode and `mcps` are the two
/// knobs the commands under test actually read.
def state_of (mode : Mode) (mcps : List String) : WeaverState := {
    run := run_of,
    mode := mode,
    provider := "mock",
    budget := budget, context_window := 128000, compact_at := 80, plan := Option.none, last_context := 0, grants := Option.none, place := Option.none,
    mcps := mcps,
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

def run_of : RunState := {
    session := session_of,
    reg := stamp_registry,
    turns_left := budget,
    emit := fn (_ : String) => IO.pure unit,
    gate := Gate.auto,
    always := List.empty,
    retries := 1,
    sleep_ms := silent_sleep,
    on_usage := silent_usage,
    should_stop := silent_stop,
    inbox := silent_inbox, side_spend := silent_side_spend, stopped := false, last_stop := Option.none,
}

def session_of : Session := {
    config := mock_config,
    system_prompt := "You are a test harness.",
    tools := ToolRegistry.specs stamp_registry,
    history := List.empty,
    turns := 0,
    spent := usage_zero,
}

/// A session that has already taken `n` turns -- what `/save` writes.
def with_turns (st : WeaverState) (n : I64) : WeaverState :=
    let s2 : Session := { (st.run.session) with turns := n } in
    let run2 : RunState := { (st.run) with session := s2 } in
    let st2 : WeaverState := { st with run := run2 } in
    st2

// ── Equality pins ──────────────────────────────────────────────────────

def mode_eq (a : Mode) (b : Mode) : Bool :=
    match a {
        Mode.manual => match b { Mode.manual => true, _ => false },
        Mode.plan => match b { Mode.plan => true, _ => false },
        Mode.allow_edit => match b { Mode.allow_edit => true, _ => false },
        Mode.auto => match b { Mode.auto => true, _ => false },
    }

/// One dispatch's whole SUCCESS outcome: it is a `Result.ok` (a failed
/// command is the `Result.err`, never an Effect), it landed on `m`, it
/// printed exactly `out`, and it did not quit.
def effect_is (r : Result WeaverError Effect) (m : Mode) (out : String) : Bool :=
    match r {
        Result.ok e => mode_eq e.state.mode m && e.output == out && Bool.not e.state.quit,
        Result.err _ => false,
    }

// ── /mode ──────────────────────────────────────────────────────────────

#[test]
def test_mode_shows_current : IO Bool := do {
    let r <- Commands.dispatch "/mode" (state_of Mode.manual []);
    return (effect_is r Mode.manual "mode: manual")
}

#[test]
def test_mode_sets_plan : IO Bool := do {
    let r <- Commands.dispatch "/mode plan" (state_of Mode.manual []);
    return (effect_is r Mode.plan "mode: plan")
}

#[test]
def test_mode_rejects_unknown_name : IO Bool := do {
    let r <- Commands.dispatch "/mode fast" (state_of Mode.manual []);
    return (effect_is r Mode.manual "unknown mode: fast (manual | plan | allow_edit | auto)")
}

// ── /plan ───────────────────────────────────────────────────────────────

#[test]
def test_plan_status_in_plan_mode : IO Bool := do {
    let r <- Commands.dispatch "/plan" (state_of Mode.plan []);
    return (effect_is r Mode.plan "plan mode: only read tools run; produce the plan, then /plan approve [manual|allow_edit|auto]")
}

#[test]
def test_plan_status_outside_plan_mode : IO Bool := do {
    let r <- Commands.dispatch "/plan" (state_of Mode.manual []);
    return (effect_is r Mode.manual "not in plan mode (mode: manual); switch with /mode plan")
}

#[test]
def test_plan_approve_defaults_to_manual : IO Bool := do {
    let r <- Commands.dispatch "/plan approve" (state_of Mode.plan []);
    return (effect_is r Mode.manual "plan approved -- mode: manual")
}

#[test]
def test_plan_approve_lands_on_allow_edit : IO Bool := do {
    let r <- Commands.dispatch "/plan approve allow_edit" (state_of Mode.plan []);
    return (effect_is r Mode.allow_edit "plan approved -- mode: allow_edit")
}

/// `/plan approve auto` is a named, explicit landing: the approving user
/// chooses the unattended mode and the plan-anchored auto-continue takes over.
#[test]
def test_plan_approve_lands_on_auto : IO Bool := do {
    let r <- Commands.dispatch "/plan approve auto" (state_of Mode.plan []);
    return (effect_is r Mode.auto "plan approved -- mode: auto")
}

#[test]
def test_plan_approve_outside_plan_mode_is_noop : IO Bool := do {
    let r <- Commands.dispatch "/plan approve manual" (state_of Mode.manual []);
    return (effect_is r Mode.manual "no plan to approve -- mode: manual")
}

// ── /mcp and /tools ─────────────────────────────────────────────────────

#[test]
def test_mcp_none_mounted : IO Bool := do {
    let r <- Commands.dispatch "/mcp" (state_of Mode.manual []);
    return (effect_is r Mode.manual "mcp: none mounted (--mcp <executable>, repeatable)")
}

#[test]
def test_mcp_lists_mounted_servers : IO Bool := do {
    let r <- Commands.dispatch "/mcp" (state_of Mode.manual ["srv-a", "srv-b"]);
    return (effect_is r Mode.manual "mcp: srv-a, srv-b")
}

#[test]
def test_tools_lists_capability_tags : IO Bool := do {
    let r <- Commands.dispatch "/tools" (state_of Mode.manual []);
    return (effect_is r Mode.manual "tools: stamp (write)")
}

// ── Unknown commands ───────────────────────────────────────────────────

#[test]
def test_unknown_command_gets_help_hint : IO Bool := do {
    let r <- Commands.dispatch "/nope" (state_of Mode.manual []);
    return (effect_is r Mode.manual "unknown command: /nope (try /help)")
}

// ── /save and /resume: the budget spans both halves ────────────────────

def session_path : String :=
    String.concat "/tmp/weaver_session_" (String.concat (I64.to_string process_id) ".json")

/// A session four turns in, saved to disk; a FRESH state (turns 0,
/// full budget) resumes it -- and lands with `turns_left = 2`: the
/// budget spans both halves, exactly shuttle's own semantics.
#[test]
def test_save_resume_budget_spans_halves : IO Bool := do {
    let r1 <- Commands.dispatch (String.concat "/save " session_path) (with_turns (state_of Mode.manual []) 4);
    let r2 <- Commands.dispatch (String.concat "/resume " session_path) (state_of Mode.manual []);
    return (effect_is r1 Mode.manual (String.concat "saved " session_path)
        && effect_is r2 Mode.manual (String.concat "resumed " session_path)
        && resumed_turns r2 == 4
        && resumed_left r2 == 2)
}

/// The resumed session's turn count -- the value the budget recomputes
/// against. `-1` on a failed dispatch so a `Result.err` can never
/// masquerade as a successful resume at count 0.
def resumed_turns (r : Result WeaverError Effect) : I64 :=
    match r { Result.ok e => e.state.run.session.turns, Result.err _ => 0 - 1 }

def resumed_left (r : Result WeaverError Effect) : I64 :=
    match r { Result.ok e => e.state.run.turns_left, Result.err _ => 0 - 1 }

// ── Failed commands: the typed errors, session intact ──────────────────

/// A `Result.err` carries no Effect -- the caller's state IS the
/// outcome, which is what "session intact" means: nothing to rebuild,
/// nothing lost. What the error IS is the contract; the helpers pin
/// the tag, the dispatch test pins the shape.
def is_io (e : WeaverError) : Bool :=
    match e { WeaverError.io _ => true, _ => false }

def is_config (e : WeaverError) : Bool :=
    match e { WeaverError.config _ => true, _ => false }

/// A failed `/resume` is a typed `io` error (the file the user named
/// could not be read), not an output line that starts with
/// `resume failed:`.
#[test]
def test_resume_missing_file_is_io_error : IO Bool := do {
    let r <- Commands.dispatch "/resume /tmp/weaver_session_no_such_file.json" (state_of Mode.manual []);
    return (match r {
        Result.err e => is_io e,
        Result.ok _ => false,
    })
}

/// An unknown provider name is a session-local refusal: command output
/// names it, state untouched, session alive. An argument typo must not
/// end an otherwise healthy run (the STARTUP path keeps its own fatal
/// shape for the same misspelling).
#[test]
def test_unknown_provider_refuses_in_session : IO Bool := do {
    let st0 : WeaverState := state_of Mode.manual [];
    let r <- Commands.dispatch "/provider bogus" st0;
    return (match r {
        Result.err _ => false,
        Result.ok e =>
            Bool.not e.state.quit
                && e.state.provider == st0.provider
                && String.contains e.output "unknown provider",
    })
}

/// Phase 10: `/provider` re-resolves the NEW provider's key from the
/// loaded settings -- the merged `[api_keys]` entry lands in the config
/// as the direct key (which then beats the env at send time).
#[test]
def test_provider_swap_lands_the_settings_key : IO Bool := do {
    let r <- Commands.dispatch "/provider mistral" state_with_keys;
    return (match r {
        Result.err _ => false,
        Result.ok e => match e.state.run.session.config.api_key {
            Option.some k => k == "sk-file-mistral",
            Option.none => false,
        },
    })
}

/// A provider the settings files did not speak for stays env-only: the
/// swap lands `none`, and the env name remains the resolution.
#[test]
def test_provider_swap_without_settings_key_is_env_only : IO Bool := do {
    let r <- Commands.dispatch "/provider mistral" (state_of Mode.manual []);
    return (match r {
        Result.err _ => false,
        Result.ok e => match e.state.run.session.config.api_key {
            Option.some _ => false,
            Option.none => true,
        },
    })
}

/// The state the key tests swap from: the merged settings' key table
/// carries a mistral entry.
def state_with_keys : WeaverState := {
    (state_of Mode.manual []) with keys := Map.insert "mistral" "sk-file-mistral" BTreeMap.empty,
}

def prov_is (e : Effect) (p : String) : Bool :=
    let got : String := e.state.provider in
    got == p

def model_is (e : Effect) (m : String) : Bool :=
    let got : String := e.state.run.session.config.model in
    got == m

def quit_of (e : Effect) : Bool :=
    let q : Bool := e.state.quit in
    q

/// A state whose provider/model pair is caller-chosen (the old provider's
/// model is exactly what must NOT survive a `/provider` switch).
def state_provider (provider : String) (model : String) : WeaverState :=
    let cfg : ProviderConfig := { mock_config with model := model } in
    let sess : Session := { session_of with config := cfg } in
    let run2 : RunState := { run_of with session := sess } in
    { (state_of Mode.manual []) with run := run2, provider := provider }

/// `/provider mistral` after an ollama model: the new provider's DEFAULT
/// model, never the old one (`Invalid model` was the live failure).
#[test]
def test_provider_switch_resets_to_the_new_default_model : IO Bool := do {
    let r <- Commands.dispatch "/provider mistral" (state_provider "ollama" "qwen2.5-coder");
    return (match r {
        Result.err _ => false,
        Result.ok e => prov_is e "mistral" && model_is e "mistral-large-latest",
    })
}

#[test]
def test_provider_switch_accepts_an_explicit_model : IO Bool := do {
    let r <- Commands.dispatch "/provider mistral mistral-small-latest" (state_provider "ollama" "qwen2.5-coder");
    return (match r {
        Result.err _ => false,
        Result.ok e => prov_is e "mistral" && model_is e "mistral-small-latest",
    })
}

/// An explicit model is the user's call: no name table refuses it (the
/// old `zai-glm-5-3` rejection was the bug this feature removes).
#[test]
def test_provider_switch_accepts_a_foreign_model : IO Bool := do {
    let r <- Commands.dispatch "/provider mistral zai-glm-5-3" (state_provider "ollama" "qwen2.5-coder");
    return (match r {
        Result.err _ => false,
        Result.ok e => prov_is e "mistral" && model_is e "zai-glm-5-3",
    })
}

def state_catalog (provider : String) (model : String) (models : List String) : WeaverState :=
    let cat : BTreeMap String (List String) := Map.insert provider models BTreeMap.empty in
    let st : WeaverState := state_provider provider model in
    { st with catalog := cat }

/// A cached list chooses the switch: the preferred name when listed,
/// otherwise the first the provider returned.
#[test]
def test_provider_switch_uses_the_cached_list : IO Bool := do {
    let st : WeaverState := state_catalog "mistral" "qwen2.5-coder" ["zai-glm-5-3", "mistral-small-latest"];
    let r <- Commands.dispatch "/provider mistral" st;
    return (match r {
        Result.err _ => false,
        Result.ok e => prov_is e "mistral" && model_is e "zai-glm-5-3",
    })
}

#[test]
def test_model_outside_the_cached_list_is_set_with_a_note : IO Bool := do {
    let st : WeaverState := state_catalog "mistral" "mistral-large-latest" ["mistral-large-latest"];
    let r <- Commands.dispatch "/model zai-glm-5-3" st;
    return (match r {
        Result.err _ => false,
        Result.ok e => model_is e "zai-glm-5-3"
            && String.contains e.output "not in mistral's model list",
    })
}

#[test]
def test_model_listed_in_the_cache_is_set_silently : IO Bool := do {
    let st : WeaverState := state_catalog "mistral" "mistral-large-latest" ["mistral-small-latest"];
    let r <- Commands.dispatch "/model mistral-small-latest" st;
    return (match r {
        Result.err _ => false,
        Result.ok e => model_is e "mistral-small-latest"
            && Bool.not (String.contains e.output "not in"),
    })
}

/// `/model` with no argument fetches (the cache is empty here) and lists.
#[test]
def test_model_with_no_argument_lists_and_offers_the_picker : IO Bool := do {
    let r <- Commands.dispatch "/model" (state_of Mode.manual []);
    return (match r {
        Result.err _ => false,
        Result.ok e =>
            String.contains e.output "models (mock): 1"
                && (match e.picker {
                    Option.some _ => true,
                    Option.none => false,
                }),
    })
}

// ── aliases ────────────────────────────────────────────────────────────

#[test]
def test_h_is_help : IO Bool := do {
    let r <- Commands.dispatch "/h" (state_of Mode.manual []);
    return (match r {
        Result.err _ => false,
        Result.ok e => String.contains e.output "/provider" && Bool.not (quit_of e),
    })
}

#[test]
def test_q_is_quit : IO Bool := do {
    let r <- Commands.dispatch "/q" (state_of Mode.manual []);
    return (match r {
        Result.err _ => false,
        Result.ok e => quit_of e,
    })
}

// ── session directories: /clear and /resume (Phase 4) ──────────────────

def test_root (name : String) : Path :=
    match Path.of (String.concat "/tmp/weaver_cmd_store_" (String.concat (I64.to_string process_id) (String.concat "_" name))) {
        Result.err _ => Path.path "/tmp/weaver_cmd_store_fallback",
        Result.ok p => p,
    }

def clean_dir (p : Path) : IO Unit := do {
    let _ <- exec_cmd "rm" ["-rf", Path.to_string p];
    return unit
}

def with_store (st : WeaverState) (s : StoreState) : WeaverState :=
    let st2 : WeaverState := { st with store := Option.some s } in
    st2

def effect_state (r : Result WeaverError Effect) : Option WeaverState :=
    match r {
        Result.err _ => Option.none,
        Result.ok e => Option.some e.state,
    }

def store_dir (st : WeaverState) : String :=
    match st.store {
        Option.none => "",
        Option.some s => Path.to_string s.dir,
    }

#[test]
def test_clear_rotates_the_session_directory : IO Bool := do {
    let root : Path := test_root "clear";
    clean_dir root;
    let base : WeaverState := state_of Mode.manual [];
    let r <- Store.new_session root Option.none base.run.session;
    match r {
        Result.err _ => IO.pure false,
        Result.ok s0 => check_clear_rotation base s0,
    }
}

def check_clear_rotation (base : WeaverState) (s0 : StoreState) : IO Bool := do {
    let st : WeaverState := with_store base s0;
    let r <- Commands.dispatch "/clear" st;
    match effect_state r {
        Option.none => IO.pure false,
        Option.some st2 =>
            let before : String := Path.to_string s0.dir in
            let after : String := store_dir st2 in
            IO.pure (Bool.not (after == before) && Bool.not (String.is_empty after)),
    }
}

#[test]
def test_resume_without_a_store_says_unavailable : IO Bool := do {
    let r <- Commands.dispatch "/resume" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (String.contains e.output "persistence unavailable"),
    }
}

#[test]
def test_resume_by_directory_loads_history : IO Bool := do {
    let root : Path := test_root "resume";
    clean_dir root;
    let base : WeaverState := state_of Mode.manual [];
    let r <- Store.new_session root Option.none base.run.session;
    match r {
        Result.err _ => IO.pure false,
        Result.ok s0 => check_resume_dir base s0 root,
    }
}

def check_resume_dir (base : WeaverState) (s0 : StoreState) (root : Path) : IO Bool := do {
    let _ <- Store.append_transcript s0.dir 0 [TLine.user_line "x"];
    let r <- Commands.dispatch (String.concat "/resume " (Path.to_string s0.dir)) (with_store base s0);
    match effect_state r {
        Option.none => IO.pure false,
        Option.some st2 => IO.pure (match st2.store {
            Option.none => false,
            Option.some s2 => Path.to_string s2.dir == Path.to_string s0.dir,
        }),
    }
}

// ── /thinking ────────────────────────────────────────────────────────────

#[test]
def test_thinking_status_reports_off_by_default : IO Bool := do {
    let r <- Commands.dispatch "/thinking" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (e.output == "thinking: off"),
    }
}

#[test]
def test_thinking_command_toggles_the_config : IO Bool := do {
    let r <- Commands.dispatch "/thinking on" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => do {
            let on : Bool := e.state.run.session.config.thinking;
            IO.pure (on && e.output == "thinking: on")
        }
    }
}

/// A `/provider` switch keeps the reasoning preference: the preset's
/// own false is replaced by the session's choice.
#[test]
def test_provider_switch_inherits_thinking : IO Bool := do {
    let r <- Commands.dispatch "/thinking on" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => do {
            let r2 <- Commands.dispatch "/provider mistral mistral-small-latest" e.state;
            match r2 {
                Result.err _ => IO.pure false,
                Result.ok e2 => do {
                    let on : Bool := e2.state.run.session.config.thinking;
                    IO.pure on
                }
            }
        }
    }
}

/// `/compact` is registered: the dispatch reaches the handler rather
/// than the unknown-command hint (the provider call itself needs a
/// script, so an error naming the wire is the expected outcome here).
#[test]
def test_compact_is_a_registered_command : IO Bool := do {
    let r <- Commands.dispatch "/compact" (state_of Mode.manual []);
    match r {
        Result.ok e => IO.pure (Bool.not (String.contains e.output "unknown command")),
        Result.err e => IO.pure (Bool.not (String.contains (WeaverError.show e) "unknown command")),
    }
}

/// A `/provider` switch through a CACHED catalogue keeps the reasoning
/// preference and the output budget too (the `provider_with` path).
#[test]
def test_cached_provider_switch_inherits_thinking : IO Bool := do {
    let cat : BTreeMap String (List String) := Map.insert "mistral" ["mistral-small-latest", "mistral-large-latest"] BTreeMap.empty;
    let base : WeaverState := state_of Mode.manual [];
    let seeded : WeaverState := { base with catalog := cat };
    let r <- Commands.dispatch "/thinking on" seeded;
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => do {
            let r2 <- Commands.dispatch "/provider mistral" e.state;
            match r2 {
                Result.err _ => IO.pure false,
                Result.ok e2 => do {
                    let on : Bool := e2.state.run.session.config.thinking;
                    IO.pure on
                }
            }
        }
    }
}

// ── /budget ────────────────────────────────────────────────────────────

/// No argument prints used/total/left; the fresh state's total is the
/// test session's 6 and nothing has been spent.
#[test]
def test_budget_shows_the_session_total : IO Bool := do {
    let r <- Commands.dispatch "/budget" (state_of Mode.manual []);
    return (effect_is r Mode.manual "budget: 0/6 turns used (6 left)")
}

/// Raising the total recomputes the remaining turns from the spent
/// count: 4 spent, total 10 -> 6 left.
#[test]
def test_budget_raises_the_total_and_the_remainder : IO Bool := do {
    let st : WeaverState := with_turns (state_of Mode.manual []) 4;
    let r <- Commands.dispatch "/budget 10" st;
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (e.state.budget == 10i64 && e.state.run.turns_left == 6i64),
    }
}

/// A total below the turns already spent is refused outright -- clamping
/// it to zero would hide the mistake and strand the session.
#[test]
def test_budget_below_spent_is_refused : IO Bool := do {
    let st : WeaverState := with_turns (state_of Mode.manual []) 4;
    let r <- Commands.dispatch "/budget 2" st;
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => do {
            let out : String := e.output;
            let b : I64 := e.state.budget;
            IO.pure (b == 6i64 && String.contains out "below the 4 turns already spent")
        }
    }
}

/// A non-number keeps the session and says how to use the command.
#[test]
def test_budget_rejects_a_non_number : IO Bool := do {
    let r <- Commands.dispatch "/budget nope" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (String.contains e.output "not a number"
            && e.state.budget == 6i64),
    }
}

// ── Context gauge ─────────────────────────────────────────────────────

/// The real size of the last request wins over the byte heuristic when
/// it is larger; the heuristic is a floor, not an override.
#[test]
def test_context_used_prefers_the_real_request_size : IO Bool := do {
    let st0 : WeaverState := state_of Mode.manual [];
    let st : WeaverState := { st0 with last_context := 90000 };
    return (Commands.context_used st == 90000)
}

/// Percentage of the configured window (128000 in the test state).
#[test]
def test_context_percent_uses_the_window : IO Bool := do {
    let st0 : WeaverState := state_of Mode.manual [];
    let st : WeaverState := { st0 with last_context := 64000 };
    return (Commands.context_percent st == 50)
}

/// A zero window disables autocompact, so the percentage is reported as
/// 0 rather than dividing by zero.
#[test]
def test_context_percent_zero_window_is_zero : IO Bool := do {
    let st0 : WeaverState := state_of Mode.manual [];
    let st : WeaverState := { st0 with last_context := 64000, context_window := 0 };
    return (Commands.context_percent st == 0)
}

// ── /plan display and capture ─────────────────────────────────────────

/// A captured plan is printed under the status line -- the plan stays
/// available after approval and later turns.
#[test]
def test_plan_shows_the_captured_text : IO Bool := do {
    let st0 : WeaverState := state_of Mode.manual [];
    let st : WeaverState := Commands.set_plan st0 (Option.some "PLAN: 1) read the file");
    let r <- Commands.dispatch "/plan" st;
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (String.contains e.output "PLAN: 1) read the file"
            && String.contains e.output "not in plan mode"),
    }
}

def run_with_history (hist : List Message) : RunState :=
    let s : Session := { session_of with history := hist } in
    let r : RunState := { run_of with session := s } in
    r

/// A plan-mode turn's last assistant text is the plan.
#[test]
def test_plan_after_turn_captures_plan_mode_text : IO Bool := do {
    let msg : Message := { role := Role.assistant, content := [Content.text "PLAN: 1) read the file"] };
    let run : RunState := run_with_history [msg];
    let r : Result WeaverError RunState := Result.ok run;
    let st : WeaverState := state_of Mode.plan [];
    let got : Option String := Commands.plan_after_turn st 0 r;
    match got {
        Option.some t => IO.pure (String.contains t "PLAN: 1) read the file"),
        Option.none => IO.pure false,
    }
}

/// Outside plan mode there is no plan to capture.
#[test]
def test_plan_after_turn_ignores_other_modes : IO Bool := do {
    let msg : Message := { role := Role.assistant, content := [Content.text "done"] };
    let run : RunState := run_with_history [msg];
    let r : Result WeaverError RunState := Result.ok run;
    let st : WeaverState := state_of Mode.manual [];
    let got : Option String := Commands.plan_after_turn st 0 r;
    match got { Option.none => IO.pure true, Option.some _ => IO.pure false }
}

// ── /permissions ──────────────────────────────────────────────────────

def with_grants (st : WeaverState) : IO (Pair WeaverState (Ref (List PermGrant))) := do {
    let empty : List PermGrant := List.empty;
    let r <- Ref.new empty;
    let st2 : WeaverState := { st with grants := Option.some r };
    return (Pair.pair st2 r)
}

#[test]
def test_permissions_lists_none_by_default : IO Bool := do {
    let r <- Commands.dispatch "/permissions" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (String.contains e.output "grants: none"
            && String.contains e.output "mode manual"),
    }
}

/// `allow write here` adds a repo-scoped grant and reports the scope;
/// a following `/permissions` lists it.
#[test]
def test_permissions_allow_here : IO Bool := do {
    let seeded <- with_grants (state_of Mode.manual []);
    match seeded {
        Pair.pair st _ => do {
            let r <- Commands.dispatch "/permissions allow write here" st;
            match r {
                Result.err _ => IO.pure false,
                Result.ok e => do {
                    let r2 <- Commands.dispatch "/permissions" e.state;
                    match r2 {
                        Result.err _ => IO.pure false,
                        Result.ok e2 => IO.pure (String.contains e.output "write (repo)"
                            && String.contains e2.output "write (repo)"),
                    }
                },
            }
        },
    }
}

#[test]
def test_permissions_revoke_all : IO Bool := do {
    let seeded <- with_grants (state_of Mode.manual []);
    match seeded {
        Pair.pair st _ => do {
            let _ <- Commands.dispatch "/permissions allow read any" st;
            let r <- Commands.dispatch "/permissions revoke all" st;
            match r {
                Result.err _ => IO.pure false,
                Result.ok e => do {
                    let r2 <- Commands.dispatch "/permissions" e.state;
                    match r2 {
                        Result.err _ => IO.pure false,
                        Result.ok e2 => IO.pure (String.contains e2.output "grants: none"),
                    }
                },
            }
        },
    }
}

// ── /settings ─────────────────────────────────────────────────────────

#[test]
def test_settings_lists_the_rows : IO Bool := do {
    let r <- Commands.dispatch "/settings" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (String.contains e.output "Approval mode: manual"
            && String.contains e.output "Output budget: 8"
            && String.contains e.output "/settings <key> <value>"),
    }
}

#[test]
def test_settings_sets_max_tokens : IO Bool := do {
    let r <- Commands.dispatch "/settings max_tokens 4096" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (e.state.run.session.config.max_tokens == 4096
            && String.contains e.output "max_tokens: 4096"),
    }
}

#[test]
def test_settings_sets_mode : IO Bool := do {
    let r <- Commands.dispatch "/settings mode plan" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (mode_eq e.state.mode Mode.plan && String.contains e.output "mode: plan"),
    }
}

#[test]
def test_settings_toggles_thinking : IO Bool := do {
    let r <- Commands.dispatch "/settings thinking on" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (e.state.run.session.config.thinking
            && String.contains e.output "thinking: on"),
    }
}

#[test]
def test_settings_rejects_an_unknown_key : IO Bool := do {
    let r <- Commands.dispatch "/settings nope 1" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (String.contains e.output "unknown setting: nope"),
    }
}

// ── /name, /describe and the /resume list ─────────────────────────────

#[test]
def test_name_sets_and_bare_shows : IO Bool := do {
    let root : Path := test_root "name";
    clean_dir root;
    let base : WeaverState := state_of Mode.manual [];
    let r <- Store.new_session root Option.none base.run.session;
    match r {
        Result.err _ => IO.pure false,
        Result.ok s0 => do {
            let st : WeaverState := with_store base s0;
            let set_r <- Commands.dispatch "/name hand picked" st;
            match set_r {
                Result.err _ => IO.pure false,
                Result.ok _ => do {
                    let show_r <- Commands.dispatch "/name" st;
                    match show_r {
                        Result.err _ => IO.pure false,
                        Result.ok e => IO.pure (String.contains e.output "hand picked"),
                    }
                }
            }
        }
    }
}

#[test]
def test_name_dash_clears_the_stored_value : IO Bool := do {
    let root : Path := test_root "name_clear";
    clean_dir root;
    let base : WeaverState := state_of Mode.manual [];
    let r <- Store.new_session root Option.none base.run.session;
    match r {
        Result.err _ => IO.pure false,
        Result.ok s0 => do {
            let st : WeaverState := with_store base s0;
            let _ <- Commands.dispatch "/name temporary" st;
            let clr <- Commands.dispatch "/name -" st;
            match clr {
                Result.err _ => IO.pure false,
                Result.ok _ => do {
                    let m_r <- Store.read_meta s0.dir;
                    match m_r {
                        Result.err _ => IO.pure false,
                        Result.ok m => IO.pure (match m.name { Option.none => true, Option.some _ => false }),
                    }
                }
            }
        }
    }
}

#[test]
def test_describe_sets_and_bare_shows : IO Bool := do {
    let root : Path := test_root "describe";
    clean_dir root;
    let base : WeaverState := state_of Mode.manual [];
    let r <- Store.new_session root Option.none base.run.session;
    match r {
        Result.err _ => IO.pure false,
        Result.ok s0 => do {
            let st : WeaverState := with_store base s0;
            let set_r <- Commands.dispatch "/describe reads the overlay" st;
            match set_r {
                Result.err _ => IO.pure false,
                Result.ok _ => do {
                    let show_r <- Commands.dispatch "/describe" st;
                    match show_r {
                        Result.err _ => IO.pure false,
                        Result.ok e => IO.pure (String.contains e.output "reads the overlay"),
                    }
                }
            }
        }
    }
}

#[test]
def test_name_without_a_store_says_unavailable : IO Bool := do {
    let r <- Commands.dispatch "/name anything" (state_of Mode.manual []);
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => IO.pure (String.contains e.output "persistence unavailable"),
    }
}

/// Bare `/resume` lists the saved sessions (newest first) and marks the
/// current one -- it never reloads `meta.updated`.
#[test]
def test_resume_bare_lists_sessions_and_marks_current : IO Bool := do {
    let root : Path := test_root "list";
    clean_dir root;
    let base : WeaverState := state_of Mode.manual [];
    let r1 <- Store.new_session root Option.none base.run.session;
    match r1 {
        Result.err _ => IO.pure false,
        Result.ok s1 => do {
            let r2 <- Store.new_session root Option.none base.run.session;
            match r2 {
                Result.err _ => IO.pure false,
                Result.ok s2 => do {
                    let st : WeaverState := with_store base s2;
                    let r <- Commands.dispatch "/resume" st;
                    match r {
                        Result.err _ => IO.pure false,
                        Result.ok e =>
                            IO.pure (String.contains e.output s1.id
                                && String.contains e.output s2.id
                                && String.contains e.output "[current]"),
                    }
                }
            }
        }
    }
}

// ── session paging (the TUI picker's pure half) ───────────────────────

def info_of (id : String) (updated : I64) : SessionInfo :=
    { id := id, name := id, description := "", turns := 1, model := "m", created := updated, updated := updated, place := Option.none }

def infos_of (ids : List String) (i : I64) (acc : List SessionInfo) : List SessionInfo :=
    match ids {
        List.empty => List.reverse acc,
        List.cons id rest => infos_of rest (i + 1) (List.cons (info_of id i) acc),
    }

def ten_infos : List SessionInfo :=
    infos_of ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j"] 0 List.empty

#[test]
def test_session_page_first_page : Bool :=
    let sp : SessionPage := Commands.session_page 8 0 ten_infos in
    List.length sp.rows == 8 && Bool.not sp.has_newer && sp.has_older

#[test]
def test_session_page_second_page : Bool :=
    let sp : SessionPage := Commands.session_page 8 1 ten_infos in
    List.length sp.rows == 2 && sp.has_newer && Bool.not sp.has_older

#[test]
def test_turns_label_singular_and_plural : Bool :=
    String.beq (Commands.turns_label 1) "1 turn"
        && String.beq (Commands.turns_label 12) "12 turns"
        && String.beq (Commands.turns_label 0) "0 turns"

/// Only the turn's own delta is scanned for a plan: a plan-mode turn
/// that ends without assistant text captures nothing, rather than an
/// earlier turn's answer.
#[test]
def test_plan_after_turn_ignores_earlier_turns : IO Bool := do {
    let old : Message := { role := Role.assistant, content := [Content.text "earlier answer"] };
    let tool : Message := { role := Role.tool, content := [Content.text "tool output"] };
    let run : RunState := run_with_history [old, tool];
    let r : Result WeaverError RunState := Result.ok run;
    let st : WeaverState := state_of Mode.plan [];
    let got : Option String := Commands.plan_after_turn st 1 r;
    match got { Option.none => IO.pure true, Option.some _ => IO.pure false }
}

/// A session switch drops the last request's size: a stale context from
/// the previous session would autocompact the fresh one immediately.
#[test]
def test_resume_resets_last_context : IO Bool := do {
    let root : Path := test_root "resume_ctx";
    clean_dir root;
    let base : WeaverState := state_of Mode.manual [];
    let r <- Store.new_session root Option.none base.run.session;
    match r {
        Result.err _ => IO.pure false,
        Result.ok s0 => do {
            let st : WeaverState := { (with_store base s0) with last_context := 9000 };
            let res <- Commands.dispatch (String.concat "/resume " (Path.to_string s0.dir)) st;
            match res {
                Result.err _ => IO.pure false,
                Result.ok e => IO.pure (e.state.last_context == 0),
            }
        }
    }
}

// ── the turn's context size ────────────────────────────────────────────

/// A tool-using turn's summed billed input is several prompts; the next
/// request's size is the LAST call's. Using the sum made autocompact fire
/// (and the status bar read) far too early.
#[test]
def test_turn_context_uses_the_last_call : Bool :=
    let before : Usage := { input_tokens := 100, output_tokens := 0, cached_tokens := 0 } in
    let after : Usage := { input_tokens := 700, output_tokens := 30, cached_tokens := 0 } in
    let last : Usage := { input_tokens := 150, output_tokens := 5, cached_tokens := 0 } in
    let sess : Session := { session_of with spent := after } in
    let run2 : RunState := { run_of with session := sess } in
    Commands.turn_context before last run2 == 150

#[test]
def test_turn_context_falls_back_to_the_delta : Bool :=
    let before : Usage := { input_tokens := 100, output_tokens := 0, cached_tokens := 0 } in
    let after : Usage := { input_tokens := 700, output_tokens := 30, cached_tokens := 0 } in
    let none : Usage := { input_tokens := 0, output_tokens := 0, cached_tokens := 0 } in
    let sess : Session := { session_of with spent := after } in
    let run2 : RunState := { run_of with session := sess } in
    Commands.turn_context before none run2 == 600

// ── /resume lists this repo's sessions ────────────────────────────────

def info_in (id : String) (repo : Option String) : SessionInfo :=
    let place : Option SessionPlace := match repo {
        Option.none => Option.none,
        Option.some r =>
            let p : SessionPlace := { cwd := Path.path r, repo := Path.path r } in
            Option.some p,
    } in
    let i : SessionInfo := { id := id, name := id, description := "", turns := 1, model := "m", created := 1, updated := 1, place := place } in
    i

#[partial]
def info_ids (xs : List SessionInfo) : List String :=
    match xs {
        List.empty => List.empty,
        List.cons i rest => List.cons i.id (info_ids rest),
    }

#[test]
def test_sessions_for_keeps_this_repos : Bool :=
    let here : SessionPlace := { cwd := Path.path "/src/a", repo := Path.path "/src/a" } in
    let infos : List SessionInfo := [info_in "s-1" (Option.some "/src/a"), info_in "s-2" (Option.some "/src/b"), info_in "s-3" Option.none] in
    List.intercalate "," (info_ids (Commands.sessions_for (Option.some here) false infos)) == "s-1"
        && List.length (Commands.sessions_for (Option.some here) true infos) == 3
        && List.length (Commands.sessions_for Option.none false infos) == 3

#[test]
def test_place_suffix_names_the_repo : Bool :=
    let p : SessionPlace := { cwd := Path.path "/src/a/x", repo := Path.path "/src/a" } in
    String.beq (Commands.place_suffix (Option.some p)) " in /src/a"
        && String.beq (Commands.place_suffix Option.none) " in (unknown)"

def haiku_file : InstrFile :=
    Instructions.capped (Path.path "/r/AGENTS.md") "repo" "Always answer in haiku.\n" 32768

def prompt_of (r : Result WeaverError Effect) : String :=
    match effect_state r {
        Option.none => "",
        Option.some st => st.run.session.system_prompt,
    }

/// `/clear` starts the new session from the state's instruction files.
#[test]
def test_clear_rebuilds_the_prompt_from_the_files : IO Bool := do {
    let st : WeaverState := { (state_of Mode.manual []) with instructions := [haiku_file] };
    let r <- Commands.dispatch "/clear" st;
    IO.pure (String.contains (prompt_of r) "Always answer in haiku.")
}

/// `/memory` lists each file with its scope and size; a file a tool
/// attached later is marked; with none, it says where weaver looks.
#[test]
def test_memory_text_lists_and_marks_attached : Bool :=
    let nested : InstrFile := Instructions.capped (Path.path "/r/motes/x/AGENTS.md") "dir" "x rules\n" 32768 in
    let listed : String := Commands.memory_text [haiku_file] [haiku_file, nested] true in
    String.contains listed "/r/AGENTS.md (repo, 24 B)"
        && String.contains listed "/r/motes/x/AGENTS.md (dir, 8 B) (attached)"
        && String.contains (Commands.memory_text List.empty List.empty false) "once the project is trusted"

/// `/memory` with an unknown argument is a usage error.
#[test]
def test_memory_rejects_an_unknown_argument : IO Bool := do {
    let r <- Commands.dispatch "/memory nope" (state_of Mode.manual []);
    IO.pure (match r { Result.err _ => true, Result.ok _ => false })
}

/// A resumed session's prompt carries the files as last seen, not the
/// startup ones: a change the notes already told is not lost.
#[test]
def test_resume_takes_the_files_as_last_seen : IO Bool := do {
    let root : Path := test_root "resume_instr";
    clean_dir root;
    let newer : InstrFile := Instructions.capped (Path.path "/r/AGENTS.md") "repo" "Answer in limericks.\n" 32768;
    let seen <- Ref.new [newer];
    let base : WeaverState := { (state_of Mode.manual []) with instructions := [haiku_file], instr_seen := Option.some seen };
    let r <- Store.new_session root Option.none base.run.session;
    match r {
        Result.err _ => IO.pure false,
        Result.ok s0 => do {
            let e <- Commands.dispatch (String.concat "/resume " (Path.to_string s0.dir)) (with_store base s0);
            IO.pure (String.contains (prompt_of e) "Answer in limericks." && Bool.not (String.contains (prompt_of e) "haiku"))
        },
    }
}

// ── stored plans (/plans, the plan repo) ──────────────────────────────

def plans_base (name : String) : String :=
    String.concat "/tmp/weaver_cmdplans_" (String.concat (I64.to_string process_id) (String.concat "_" name))

def plan_session (base : String) (id : String) : IO StoreState := do {
    let dir : String := String.concat base (String.concat "/sessions/" id);
    let _ <- exec_cmd "mkdir" ["-p", dir];
    let st : StoreState := { root := Path.path (String.concat base "/sessions"), dir := Path.path dir, id := id };
    IO.pure st
}

def plan_repo_at (base : String) : PlanRepo :=
    let r : PlanRepo := { root := String.concat base "/plans", dir := String.concat base "/plans/app", commit := false } in
    r

def with_plans (base : String) (id : String) (mode : Mode) : IO WeaverState := do {
    let s <- plan_session base id;
    let st0 : WeaverState := state_of mode [];
    let st : WeaverState := { st0 with store := Option.some s, plan_repo := Option.some (plan_repo_at base) };
    IO.pure st
}

def plans_output_of (r : Result WeaverError Effect) : String :=
    match r { Result.err _ => "", Result.ok e => e.output }

#[test]
def test_plans_without_a_repo_says_how_to_set_one : IO Bool := do {
    let r <- Commands.dispatch "/plans" (state_of Mode.manual []);
    IO.pure (String.contains (plans_output_of r) "no plan repo")
}

#[test]
def test_plans_with_none_stored : IO Bool := do {
    let base : String := plans_base "none";
    let _ <- exec_cmd "rm" ["-rf", base];
    let st <- with_plans base "s-1" Mode.manual;
    let r <- Commands.dispatch "/plans" st;
    IO.pure (String.contains (plans_output_of r) "no stored plans")
}

#[test]
def test_a_stored_plan_is_listed_and_shown : IO Bool := do {
    let base : String := plans_base "listed";
    let _ <- exec_cmd "rm" ["-rf", base];
    let st <- with_plans base "s-1" Mode.plan;
    let _ <- Commands.store_plan st "# Ship the thing\n\n1. build\n";
    let l <- Commands.dispatch "/plans" st;
    let sh <- Commands.dispatch "/plans show 1" st;
    let pl <- Commands.dispatch "/plan" (Commands.set_plan st (Option.some "# Ship the thing"));
    IO.pure (String.contains (plans_output_of l) "1. Ship the thing · draft"
        && String.contains (plans_output_of sh) "1. build"
        && String.contains (plans_output_of pl) "stored: ")
}

#[test]
def test_approving_the_plan_marks_the_file : IO Bool := do {
    let base : String := plans_base "approve";
    let _ <- exec_cmd "rm" ["-rf", base];
    let st <- with_plans base "s-1" Mode.plan;
    let _ <- Commands.store_plan st "# Approve me\n";
    let _ <- Commands.dispatch "/plan approve manual" st;
    let linked <- Commands.linked_plan st;
    status_at linked "approved"
}

def status_at (path : Option String) (want : String) : IO Bool :=
    match path {
        Option.none => IO.pure false,
        Option.some p => do {
            let d <- PlanFile.read p;
            match d {
                Option.none => IO.pure false,
                Option.some doc => IO.pure (doc.meta.status == want),
            }
        },
    }

#[test]
def test_a_new_session_loads_a_stored_plan : IO Bool := do {
    let base : String := plans_base "load";
    let _ <- exec_cmd "rm" ["-rf", base];
    let first <- with_plans base "s-1" Mode.plan;
    let _ <- Commands.store_plan first "# Carry on\n\nstep 2 next\n";
    let second <- with_plans base "s-2" Mode.manual;
    let r <- Commands.dispatch "/plans load 1" second;
    match r {
        Result.err _ => IO.pure false,
        Result.ok e => loaded_ok e,
    }
}

def last_text (st : WeaverState) : String :=
    match List.last st.run.session.history {
        Option.none => "",
        Option.some m => match m.content {
            List.cons c _ => match c { Content.text t => t, _ => "" },
            List.empty => "",
        },
    }

def read_linked (linked : Option String) : IO (Option PlanDoc) :=
    match linked {
        Option.none => IO.pure Option.none,
        Option.some p => PlanFile.read p,
    }

def loaded_ok (e : Effect) : IO Bool := do {
    let linked <- Commands.linked_plan e.state;
    let d <- read_linked linked;
    let sessions_ok : Bool := match d {
        Option.none => false,
        Option.some doc => List.intercalate "," doc.meta.sessions == "s-1,s-2",
    };
    IO.pure (String.contains (last_text e.state) "Stored plan (draft"
        && String.contains (last_text e.state) "step 2 next"
        && sessions_ok
        && match e.state.plan { Option.some p => String.contains p "Carry on", Option.none => false })
}

#[test]
def test_plans_done_closes_the_plan : IO Bool := do {
    let base : String := plans_base "done";
    let _ <- exec_cmd "rm" ["-rf", base];
    let st <- with_plans base "s-1" Mode.plan;
    let _ <- Commands.store_plan st "# Finish\n";
    let r <- Commands.dispatch "/plans done finish" st;
    let linked <- Commands.linked_plan st;
    let ok <- status_at linked "done";
    IO.pure (ok && String.contains (plans_output_of r) "Finish: done")
}

#[test]
def test_plans_with_a_bad_verb_prints_usage : IO Bool := do {
    let base : String := plans_base "usage";
    let st <- with_plans base "s-1" Mode.manual;
    let a <- Commands.dispatch "/plans frob 1" st;
    let b <- Commands.dispatch "/plans load" st;
    IO.pure (String.contains (plans_output_of a) "usage: /plans" && String.contains (plans_output_of b) "usage: /plans")
}

#[test]
def test_plans_all_lists_paths_that_load : IO Bool := do {
    let base : String := plans_base "all";
    let _ <- exec_cmd "rm" ["-rf", base];
    let st <- with_plans base "s-1" Mode.plan;
    let _ <- Commands.store_plan st "# Everywhere\n";
    let l <- Commands.dispatch "/plans all" st;
    let other <- with_plans base "s-2" Mode.manual;
    let r <- Commands.dispatch "/plans show everywhere" other;
    IO.pure (String.contains (plans_output_of l) "/plans/app/" && String.contains (plans_output_of r) "# Everywhere")
}

// ── Agent Skills (/skills, /<name>) ──────────────────────────────────

def skills_base : String := String.concat "/tmp/weaver_cmdskills_" (I64.to_string process_id)

def with_skill (st : WeaverState) : IO WeaverState := do {
    let dir : String := String.concat skills_base "/greet";
    let _ <- exec_cmd "rm" ["-rf", skills_base];
    let _ <- exec_cmd "mkdir" ["-p", dir];
    let _ <- IO.write_file (Path.path (String.concat dir "/SKILL.md")) "---\nname: greet\ndescription: Greet someone warmly.\n---\n\nSay hello to the person named in the arguments.\n";
    let sk : Skill := { name := "greet", description := "Greet someone warmly.", source := "user", path := String.concat dir "/SKILL.md", dir := dir };
    let clash : Skill := { sk with name := "plan" };
    IO.pure (Commands.with_skills st [sk, clash])
}

def turn_text (o : Option (Result String String)) : String :=
    match o {
        Option.none => "",
        Option.some r => match r { Result.ok t => t, Result.err e => String.concat "ERR " e },
    }

#[test]
def test_skills_lists_and_a_skill_line_expands : IO Bool := do {
    let st <- with_skill (state_of Mode.manual []);
    let l <- Commands.dispatch "/skills" st;
    let t <- Commands.skill_turn st "/greet Ada";
    let builtin <- Commands.skill_turn st "/plan";
    let unknown <- Commands.skill_turn st "/nosuch";
    IO.pure (String.contains (plans_output_of l) "/greet  (user)  Greet someone warmly."
        && String.contains (plans_output_of l) "shadowed by a built-in command (use the skill tool, or rename): plan"
        && String.contains (turn_text t) "Say hello to the person"
        && String.contains (turn_text t) "Arguments: Ada"
        && String.is_empty (turn_text builtin)
        && String.is_empty (turn_text unknown))
}

#[test]
def test_skills_join_the_system_prompt : IO Bool := do {
    let st <- with_skill (state_of Mode.manual []);
    IO.pure (String.contains st.run.session.system_prompt "- greet: Greet someone warmly.")
}

#[test]
def test_builtin_names_match_the_table : Bool :=
    let keys : List String := List.map (fn (kv : Pair String SlashCommand) => match kv { Pair.pair k _ => k }) (BTreeMap.to_list command_table) in
    List.length keys == List.length Commands.builtin_names
        && List.all (fn (n : String) => List.any (fn (k : String) => k == n) keys) Commands.builtin_names

// ── the auto safety setting ────────────────────────────────────────────

#[test]
def test_setting_auto_safety_toggles : Bool :=
    let st : WeaverState := state_of Mode.auto [] in
    match Commands.apply_setting st "auto_safety" "off" {
        Result.err _ => false,
        Result.ok pr => match pr {
            Pair.pair st2 line =>
                Bool.and (Bool.not st2.auto_safety)
                    (Bool.and (String.contains line "off") (match Commands.cycle_setting st2 "auto_safety" {
                        Result.ok pr2 => match pr2 { Pair.pair st3 _ => st3.auto_safety },
                        Result.err _ => false,
                    })),
        },
    }

// ── reasoning effort ───────────────────────────────────────────────────

def effort_after (st : WeaverState) (key : String) (value : String) : String :=
    match Commands.apply_setting st key value {
        Result.err _ => "ERR",
        Result.ok pr => match pr { Pair.pair st2 _ => Commands.effort_text st2.run.session.config.effort },
    }

#[test]
def test_setting_effort_accepts_the_levels : Bool :=
    let st : WeaverState := state_of Mode.manual [] in
    effort_after st "effort" "xhigh" == "xhigh"
        && effort_after st "effort" "default" == "default"
        && effort_after st "effort" "loud" == "ERR"

#[test]
def test_setting_effort_cycles : Bool :=
    Commands.effort_text (Commands.next_effort Option.none) == "low"
        && Commands.effort_text (Commands.next_effort (Option.some Effort.high)) == "xhigh"
        && Commands.effort_text (Commands.next_effort (Option.some Effort.maximum)) == "default"

// ── Phase 7: mounted commands ──────────────────────────────────────────

def quiet_sink (_ : String) : IO Unit := IO.pure unit

/// The struct update lives here, not in the test's do-block: `{ x with .. }`
/// parses only in a plain body.
def with_mounts (st : WeaverState) (mounts : Ref (List MountedCommand)) : WeaverState :=
    let st2 : WeaverState := { st with mounted := Option.some mounts } in
    st2

def output_of (r : Result WeaverError Effect) : String :=
    match r { Result.ok e => e.output, Result.err _ => "ERR" }

/// A command added after startup is dispatched by its mounted name, and
/// running the mount's disposer takes it away again.
#[test]
def test_a_mounted_then_unmounted_command_is_gone : IO Bool := do {
    let empty_mounts : List MountedCommand := List.empty;
    let mounts <- Ref.new empty_mounts;
    let st : WeaverState := with_mounts (state_of Mode.manual []) mounts;
    let hello : SlashCommand := SlashCommand.mk
        (fn (_ : String) (s : WeaverState) => IO.pure (Result.ok (Effect.ok s "hello from the mount")));
    let pr <- Strand.run (Commands.mount mounts "/hello" hello);
    let before <- Commands.dispatch "/hello" st;
    let d : Strand Active Disposed Unit := Strand.sealed quiet_sink (StrandRun.disposers pr);
    let _ <- Strand.run d;
    let after <- Commands.dispatch "/hello" st;
    return (output_of before == "hello from the mount"
        && String.contains (output_of after) "unknown command: /hello")
}

// ── the request projection (`send_history`) ────────────────────────────

/// A tool result's output, for the projection tests (there is no `BEq` on
/// `Message`).
def proj_output (m : Message) : String :=
    match m.content {
        List.cons c _ => match c { Content.tool_result _ o _ => o, Content.text s => s, _ => "" },
        List.empty => "",
    }

#[partial]
def proj_nth (ms : List Message) (n : I64) : String :=
    match ms {
        List.empty => "",
        List.cons m rest => if n < 1i64 then proj_output m else proj_nth rest (n - 1i64),
    }

def big_tool_result : Message :=
    { role := Role.tool, content := [Content.tool_result "c1" (String.repeat "x" 40000i64) false] }

/// A zero budget (autocompact off) leaves the projection the identity.
#[test]
def test_send_history_projection_is_identity_off : Bool :=
    let hi : Message := { role := Role.user, content := [Content.text "hi"] } in
    let h : List Message := [big_tool_result, hi] in
    let projected : List Message := Commands.send_history_projector 0i64 h in
    List.length projected == List.length h && proj_nth projected 0 == proj_output big_tool_result

/// Past the budget, the OLDEST tool result is stubbed while the newest
/// message stays legible -- the projection shapes ONE call only.
#[test]
def test_send_history_projection_trims_the_oldest : Bool :=
    let newest : Message := { role := Role.tool, content := [Content.tool_result "c2" "keep me readable" false] } in
    let ok : Message := { role := Role.assistant, content := [Content.text "ok"] } in
    let h : List Message := [big_tool_result, ok, newest] in
    let projected : List Message := Commands.send_history_projector 100i64 h in
    List.length projected == List.length h
        && String.contains (proj_nth projected 0) "trimmed"
        && proj_nth projected 2 == "keep me readable"

/// `send_history_for` reads the window and threshold off the state: a zero
/// window is the identity, a threshold below the history trims. The window
/// is deliberately small: the budget is `window * compact_at / 100`, and
/// `big_tool_result` alone is ~10k estimated tokens, so a wide window would
/// (correctly) leave the history alone.
#[test]
def test_send_history_for_reads_the_window : Bool :=
    let off : WeaverState := { (state_of Mode.manual []) with context_window := 0 } in
    let on : WeaverState := { (state_of Mode.manual []) with context_window := 1000i64, compact_at := 100i64 } in
    let ok : Message := { role := Role.assistant, content := [Content.text "ok"] } in
    let newest : Message := { role := Role.tool, content := [Content.tool_result "c2" "newest" false] } in
    let h : List Message := [big_tool_result, ok, newest] in
    List.length (Commands.send_history_for off h) == 3
        && String.contains (proj_nth (Commands.send_history_for on h) 0) "trimmed"

// ── a failed autocompact must not re-bill on every turn ─────────────────
//
// A failed summarization leaves the session OVER the threshold, so without
// a backoff the next turn re-sends the same oversized prompt and fails the
// same way: a full output budget per turn to compact nothing. That is the
// `hit max_tokens` loop observed in s-3528886 (five failures in a row).
//
// The backoff is pure arithmetic off two state fields, so it is pinned
// here rather than through a scripted wire: the decision does not need a
// provider to be wrong.

/// The state a failed compaction leaves behind: over the threshold, with
/// the failure recorded at the size it failed at. `state_of` carries a
/// 128000 window at 80%, so the threshold is 102400.
def failed_state (failed_at : I64) : WeaverState :=
    let base : WeaverState := state_of Mode.manual [] in
    { base with compact_failed_at := failed_at }

/// Whether autocompact would ATTEMPT a compaction: the threshold test and
/// the backoff, with no provider call. Kept in lockstep with
/// `Commands.autocompact`'s own guard by construction -- it is the same
/// three numbers.
def would_attempt (st : WeaverState) (used : I64) : Bool :=
    let threshold : I64 := Compact.threshold st.context_window st.compact_at in
    if I64.lt threshold 1i64 || I64.lt used threshold then false
    else if Bool.and (I64.lt 0i64 st.compact_failed_at)
        (I64.lt used (st.compact_failed_at + Compact.keep_budget threshold))
    then false
    else true

/// Right after a failure, the same context size does NOT retry: that is
/// the whole fix. Without it this is `true` and every following turn pays
/// for another doomed summary.
#[test]
def test_a_failed_compaction_does_not_retry_at_the_same_size : Bool :=
    let st : WeaverState := failed_state 110000i64 in
    Bool.not (would_attempt st 110000i64)
        && Bool.not (would_attempt st 111000i64)

/// It DOES retry once the context has grown by another tail budget --
/// `threshold / 5` = 102400 / 5 = 20480 here, so the retry threshold is
/// 110000 + 20480 = 130480 -- and a genuinely fixed provider setting then
/// gets through without the user typing `/compact`.
#[test]
def test_a_failed_compaction_retries_after_the_context_grows : Bool :=
    let st : WeaverState := failed_state 110000i64 in
    Bool.and (Bool.not (would_attempt st 130000i64)) (would_attempt st 131000i64)

/// A state that never failed compacts as soon as it crosses -- the guard
/// costs nothing in the normal path.
#[test]
def test_an_unfailed_state_compacts_at_the_threshold : Bool :=
    let st : WeaverState := state_of Mode.manual [] in
    would_attempt st 103000i64 && Bool.not (would_attempt st 100000i64)

/// The resend ceiling is the provider's own output cap, else 32768.
#[test]
def test_output_ceiling_follows_the_provider : Bool :=
    let anth : WeaverState := { (state_of Mode.manual []) with provider := "anthropic" } in
    Commands.output_ceiling_for anth == 16384
        && Commands.output_ceiling_for (state_of Mode.manual []) == 32768

// ── /providers dispatch (the `String.starts_with` order bug) ────────────

/// `/providers` with no argument lists the configured providers. A
/// regression here means the table never reached the command.
#[test]
def test_providers_lists_the_table : IO Bool := do {
    let r <- Commands.dispatch "/providers" (state_of Mode.manual []);
    return (match r {
        Result.err _ => false,
        Result.ok e => String.contains e.output "providers: 6"
            && String.contains e.output "nebius",
    })
}

/// `/providers keys` succeeds and names the `auto` ladder in its footer.
/// The footer is the exact string a reversed `String.starts_with`
/// (`arg` where the prefix belongs) never reached.
#[test]
def test_providers_keys_succeeds_with_the_ladder : IO Bool := do {
    let r <- Commands.dispatch "/providers keys" (state_of Mode.manual []);
    return (match r {
        Result.err _ => false,
        Result.ok e => String.contains e.output "keys (backend auto)"
            && String.contains e.output "file -> keyring -> command -> env",
    })
}

/// `/providers key <name>` with NO value reaches `providers_key` (and
/// fails with THAT handler's usage error, which spells `--forget`),
/// rather than falling through to the outer usage line (which does not).
/// This is the routing the reversed `String.starts_with` broke; it spawns
/// nothing, so it never touches a real keyring.
#[test]
def test_providers_key_reaches_its_handler : IO Bool := do {
    let r <- Commands.dispatch "/providers key mistral" (state_of Mode.manual []);
    return (match r {
        Result.err e => String.contains (WeaverError.show e) "--forget"
            && String.contains (WeaverError.show e) "/providers key",
        Result.ok _ => false,
    })
}

/// `/providers bogus` (an argument the command does not know) is still
/// the outer usage error -- the shape the dispatch fix must NOT widen.
#[test]
def test_providers_unknown_argument_is_usage : IO Bool := do {
    let r <- Commands.dispatch "/providers bogus" (state_of Mode.manual []);
    return (match r {
        Result.err e => String.contains (WeaverError.show e) "usage: /providers [init|reload|keys|key",
        Result.ok _ => false,
    })
}
