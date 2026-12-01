/// `TuiApp.update`'s pure transitions -- weaver.md Phase 4: typing,
/// Tab-cycling the mode, and what Enter does, all without a terminal.
/// `Cmd.perform`'s action (`run_submitted_line`, the real turn/command
/// IO) is asserted by SHAPE here (it IS a `perform`), never executed --
/// the turn/command machinery itself is shuttle's and `commands.mo`'s
/// own, already pinned by their own test files.
use shuttle::agent {RunState, silent_sleep, silent_usage, silent_stop, silent_inbox, silent_side_spend}
use shuttle::context {usage_zero}
use shuttle::message {Usage, Message}
use shuttle::message_types {Role, Content}
use shuttle::gate {Gate}
use shuttle::provider {ProviderConfig, Wire}
use shuttle::registry {ToolRegistry}
use shuttle::session {Session}
use weaver::commands {WeaverState, Effect, Effect.ok, TranscriptChange, set_fatal, Commands.setting_rows}
use weaver::error {WeaverError}
use weaver::policy {Mode, AutoDanger}
use weaver::ui::live {LiveModel, LiveMsg, LiveDelta, LiveView, Live.start, Live.status_text, Live.last_line, Live.height, Live.rows, Live.thinking_height}
use tui::component {Subs.pure_on}
use tui::widgets::picker {Picker.count, Picker.selected}
use weaver::ui::rows {DisplayRow, Rows.of_line, Rows.wrap, Rows.cap_bytes}
use weaver::ui::banner {Banner.shown, Banner.hidden}
use weaver::model {
    TuiModel, WeaverMsg, Booted, BootStage, init_tui_model, Model.append_block,
    Model.boot_rows, Model.scroll_step, Model.display_rows,
}
use weaver::overlay {OverlayState}
use weaver::ui::prompt {Prompt.set_text, Prompt.shell_mode}
use weaver::store {StoreState, TLine, TLine.plain, TranscriptPage, SessionInfo, Transcript.empty}
use weaver::trust {TrustOutcome, TrustStart, TrustAsk, TrustState, TrustItem}
use weaver::diff_tool {DiffTool.sep}
use weaver::place {SessionPlace}
use std::path {Path, Path.of}
use std::map {Map, BTreeMap}
use weaver::tui_app {
    TuiApp.update, TuiApp.subscriptions, turn_never_ran, TuiApp.resume_rows, TuiApp.resume_option,
    TuiApp.resume_action_at, TuiApp.settings_options, activity_name, markdown_body_rows, TuiApp.render_message,
    clipboard_cmd, persist_block_cmd, side_output_dialog,
    ResumeAction, ResumeChoice, TuiApp.plans_rows,
}
use weaver::plan_file {PlanEntry, PlanDoc, PlanMeta, PlanMeta.empty}
use weaver::commands {SessionPage, Commands.session_page}
use weaver::providers {Providers.default_table}
use tui::widgets::dialog {DialogOption, DialogModel}
use tui::text {Text.width}
use std::concurrent::fiber {never_started}
use tui::types {Event, Key}
use tui::tui {Cmd}
use std::list {List.filter, List.intercalate, List.any}
use std::ref {Ref, Ref.new, Ref.set}
use std::concurrent::cancel {Cancel, Cancel.new, Cancel.is_fired}

// ── The offline state (commands_tests.mo's shape) ───────────────────────

def mock_config : ProviderConfig :=
    { base_url := "mock", model := "mock", api_key_env := "WEAVER_UNUSED_KEY", max_tokens := 8, wire := Wire.mock, thinking := false }

def session_of : Session :=
    { config := mock_config, system_prompt := "test", tools := List.empty, history := List.empty, turns := 0, spent := usage_zero }

def run_of : RunState :=
    { session := session_of, reg := ToolRegistry.empty, turns_left := 10, emit := fn (_ : String) => IO.pure unit, gate := Gate.auto, always := List.empty, retries := 1, sleep_ms := silent_sleep, on_usage := silent_usage, should_stop := silent_stop, inbox := silent_inbox, side_spend := silent_side_spend, stopped := false, last_stop := Option.none }

def state_of (mode : Mode) : WeaverState :=
    { run := run_of, mode := mode, provider := "mock", budget := 10, context_window := 128000, compact_at := 80, plan := Option.none, last_context := 0, grants := Option.none, place := Option.none, mcps := List.empty, keys := BTreeMap.empty, providers := Providers.default_table, catalog := BTreeMap.empty, quit := false, colors := false, fatal := Option.none, name := Option.none, store := Option.none, auto_on_danger := AutoDanger.refuse_it, verdicts := Option.none, plan_repo := Option.none, skills := List.empty, auto_start := false, auto_failures := Option.none, auto_safety := true, trusted := false, instructions := List.empty, instr_seen := Option.none, mounted := Option.none, auto_progress := Option.none, fatal_out := Option.none, cancel_slot := Option.none }

def model_of (mode : Mode) : TuiModel :=
    let m : TuiModel := init_tui_model Option.none (state_of mode) 24 80 in
    { m with banner := Banner.hidden }

def mode_eq (a : Mode) (b : Mode) : Bool :=
    match a {
        Mode.manual => match b { Mode.manual => true, _ => false },
        Mode.plan => match b { Mode.plan => true, _ => false },
        Mode.allow_edit => match b { Mode.allow_edit => true, _ => false },
        Mode.auto => match b { Mode.auto => true, _ => false },
    }

def cmd_is_perform (c : Cmd WeaverMsg) : Bool :=
    match c { Cmd.perform_async _ _ => true, _ => false }

def cmd_is_none (c : Cmd WeaverMsg) : Bool :=
    match c { Cmd.none => true, _ => false }

def key_msg (k : Key) : WeaverMsg :=
    WeaverMsg.key_event (Event.key k)

def transcript_contains (needle : String) (lines : List TLine) : Bool :=
    match lines {
        List.empty => false,
        List.cons l rest => (l.text == needle) || transcript_contains needle rest,
    }

def transcript_user_contains (needle : String) (lines : List TLine) : Bool :=
    match lines {
        List.empty => false,
        List.cons l rest =>
            (Bool.and (l.text == needle) l.user) || transcript_user_contains needle rest,
    }

// ── typing ───────────────────────────────────────────────────────────────

#[test]
def test_char_inserts_into_input : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "h")) {
        Pair.pair m2 cmd => m2.prompt.input.value == "h" && cmd_is_none cmd
    }

#[test]
def test_backspace_removes_last_char : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "h")) {
        Pair.pair m2 _ =>
            match TuiApp.update m2 (key_msg Key.backspace) {
                Pair.pair m3 _ => String.is_empty m3.prompt.input.value
            }
    }

// ── Tab cycles the mode ──────────────────────────────────────────────────

#[test]
def test_tab_cycles_mode : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg Key.tab) {
        Pair.pair m2 cmd => mode_eq m2.state.mode Mode.plan && cmd_is_none cmd
    }

#[test]
def test_tab_does_not_touch_input : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "x")) {
        Pair.pair m2 _ =>
            match TuiApp.update m2 (key_msg Key.tab) {
                Pair.pair m3 _ => m3.prompt.input.value == "x"
            }
    }

// ── Enter ────────────────────────────────────────────────────────────────

#[test]
def test_enter_on_empty_input_is_noop : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg Key.enter) {
        Pair.pair m2 cmd =>
            cmd_is_none cmd && String.is_empty m2.prompt.input.value && List.length m2.pane.transcript.tail == 0
    }

#[test]
def test_enter_with_text_echoes_clears_and_performs : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "h")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg Key.enter) {
                Pair.pair m2 cmd =>
                    cmd_is_perform cmd
                        && String.is_empty m2.prompt.input.value
                        && transcript_user_contains "h" m2.pane.transcript.tail
            }
    }

// ── resize ───────────────────────────────────────────────────────────────

#[test]
def test_resize_updates_rows_and_cols : Bool :=
    match TuiApp.update (model_of Mode.manual) (WeaverMsg.key_event (Event.resize 40 120)) {
        Pair.pair m2 cmd => m2.rows == 40 && m2.cols == 120 && cmd_is_none cmd
    }

// ── double Ctrl+C exit ───────────────────────────────────────────────────

def cmd_is_quit (c : Cmd WeaverMsg) : Bool :=
    match c { Cmd.quit => true, _ => false }

#[test]
def test_single_ctrl_c_appends_hint_keeps_running : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "c")) {
        Pair.pair m2 cmd =>
            cmd_is_none cmd
                && m2.ctrl_c_streak == 1
                && transcript_contains "press Ctrl+C again to exit (or /quit)" m2.pane.transcript.tail
    }

#[test]
def test_double_ctrl_c_quits : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "c")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.ctrl "c")) {
                Pair.pair _ cmd => cmd_is_quit cmd
            }
    }

#[test]
def test_other_key_resets_ctrl_c_streak : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "c")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.char "x")) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg (Key.ctrl "c")) {
                        Pair.pair m3 cmd => cmd_is_none cmd && m3.ctrl_c_streak == 1
                    }
            }
    }

#[test]
def test_resize_resets_ctrl_c_streak : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "c")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (WeaverMsg.key_event (Event.resize 40 120)) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg (Key.ctrl "c")) {
                        Pair.pair _ cmd => cmd_is_none cmd
                    }
            }
    }

// Ctrl+D is the second exit gesture: same streak rules as Ctrl+C, and
// each gesture arms only itself.
#[test]
def test_single_ctrl_d_appends_hint_keeps_running : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "d")) {
        Pair.pair m2 cmd =>
            cmd_is_none cmd
                && m2.ctrl_d_streak == 1
                && m2.ctrl_c_streak == 0
                && transcript_contains "press Ctrl+D again to exit (or /quit)" m2.pane.transcript.tail
    }

#[test]
def test_double_ctrl_d_quits : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "d")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.ctrl "d")) {
                Pair.pair _ cmd => cmd_is_quit cmd
            }
    }

#[test]
def test_ctrl_c_then_ctrl_d_does_not_quit : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "c")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.ctrl "d")) {
                Pair.pair m2 cmd => cmd_is_none cmd && m2.ctrl_d_streak == 1 && m2.ctrl_c_streak == 0
            }
    }

#[test]
def test_ctrl_d_then_ctrl_c_does_not_quit : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "d")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.ctrl "c")) {
                Pair.pair m2 cmd => cmd_is_none cmd && m2.ctrl_c_streak == 1 && m2.ctrl_d_streak == 0
            }
    }

#[test]
def test_other_key_resets_ctrl_d_streak : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "d")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.char "x")) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg (Key.ctrl "d")) {
                        Pair.pair m3 cmd => cmd_is_none cmd && m3.ctrl_d_streak == 1
                    }
            }
    }

#[test]
def test_tick_does_not_reset_ctrl_d_streak : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.ctrl "d")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (WeaverMsg.key_event Event.tick) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg (Key.ctrl "d")) {
                        Pair.pair _ cmd => cmd_is_quit cmd
                    }
            }
    }

// ── the live stream ──────────────────────────────────────────────────────

#[test]
def test_polled_live_delta_appends_streamed_text : Bool :=
    let base0 : TuiModel := model_of Mode.manual in
    let l0 : LiveModel := Live.start Option.none in
    let base : TuiModel := { base0 with turn_pending := true, live := { l0 with text_seen := 4 } } in
    let d : LiveDelta := { text := "he", thinking := "hm", text_seen := 6, thinking_seen := 2, activity := Option.some "read", output := Option.none } in
    match TuiApp.update base (WeaverMsg.live (LiveMsg.delta (Option.some d))) {
        Pair.pair m2 _ =>
            let l : LiveModel := m2.live in
            l.text == "he" && l.thinking == "hm" && l.text_seen == 6
                && l.thinking_seen == 2
                && (match l.activity {
                    Option.some n => n == "read",
                    Option.none => false,
                })
    }

#[test]
def test_polled_live_delta_ignored_when_idle : Bool :=
    let d : LiveDelta := { text := "late", thinking := "", text_seen := 4, thinking_seen := 0, activity := Option.none, output := Option.none } in
    match TuiApp.update (model_of Mode.manual) (WeaverMsg.live (LiveMsg.delta (Option.some d))) {
        Pair.pair m2 _ => String.is_empty m2.live.text
    }

#[test]
def test_turn_end_clears_the_live_stream : Bool :=
    let st : WeaverState := state_of Mode.manual in
    let base0 : TuiModel := model_of Mode.manual in
    let l0 : LiveModel := Live.start Option.none in
    let base : TuiModel := { base0 with turn_pending := true, live := { l0 with text := "partial", thinking := "why" } } in
    match TuiApp.update base (WeaverMsg.turn_result st.run [] [] 0 Option.none) {
        Pair.pair m2 _ => String.is_empty m2.live.text && String.is_empty m2.live.thinking
    }

// ── failures carry their class: the dumb failed_step contract mirrored ──

// A provider-class error is recoverable: the error line lands, the
// session's fatal slot stays empty, no quit.
#[test]
def test_recoverable_turn_fails_keeps_running : Bool :=
    match TuiApp.update (model_of Mode.manual) (WeaverMsg.turn_failed run_of (WeaverError.provider "wire down")) {
        Pair.pair m2 cmd =>
            cmd_is_perform_repaint cmd
                && Bool.not (fatal_is_some2 m2)
                && transcript_contains "error: provider: wire down" m2.pane.transcript.tail
    }

// A config-class error is fatal: the fatal slot is set (main exits
// 1) and the run ends.
#[test]
def test_fatal_turn_ends_the_tui : Bool :=
    match TuiApp.update (model_of Mode.manual) (WeaverMsg.turn_failed run_of (WeaverError.config "startup misspelled")) {
        Pair.pair m2 cmd => cmd_is_quit cmd && fatal_is_some2 m2
    }

// A turn whose fiber never ran (no thread could be created) is a
// recoverable failure: the error line lands, the spinner stops, and the
// TUI keeps running so the user can submit again.
#[test]
def test_turn_that_never_ran_is_recoverable : Bool :=
    let base0 : TuiModel := model_of Mode.manual in
    let base : TuiModel := { base0 with turn_pending := true } in
    match TuiApp.update base (turn_never_ran run_of FiberError.never_started) {
        Pair.pair m2 cmd =>
            cmd_is_perform_repaint cmd
                && Bool.not m2.turn_pending
                && Bool.not (fatal_is_some2 m2)
                && transcript_contains "error: io: fiber never started (no thread could be created)" m2.pane.transcript.tail
    }

def fatal_is_some2 (m : TuiModel) : Bool :=
    match m.state.fatal { Option.some _ => true, Option.none => false }

// ── multiline input + prompt history ─────────────────────────────────────

#[test]
def test_alt_enter_inserts_a_newline : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "a")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.alt "\n")) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg (Key.char "b")) {
                        Pair.pair m3 _ => m3.prompt.input.value == "a\nb"
                    }
            }
    }

// Alt+Enter at the start: the newline is IN the value, Enter still
// submits the whole thing (the box clears, the echo is plain text).
def model_of_step (m : TuiModel) (msg : WeaverMsg) : TuiModel :=
    match TuiApp.update m msg { Pair.pair m2 _ => m2 }

#[test]
def test_multiline_value_routs_single_line_handler : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "a")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.alt "\n")) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg Key.enter) {
                        Pair.pair m3 cmd =>
                            cmd_is_perform cmd
                                && Bool.not (String.contains (String.trim m3.prompt.input.value) "a")
                                && transcript_user_contains "a" m3.pane.transcript.tail
                    }
            }
    }

#[test]
def test_up_on_empty_input_recalls_history : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "h")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.char "i")) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg Key.enter) {
                        Pair.pair m3 _ =>
                            match TuiApp.update m3 (key_msg Key.up) {
                                Pair.pair m4 cmd =>
                                    cmd_is_none cmd && m4.prompt.input.value == "hi" && m4.prompt.hist_idx == 0
                            }
                    }
            }
    }

// Recall then down: the live edit (empty box) is back.
#[test]
def test_down_from_history_returns_to_live : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "h")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg Key.enter) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg Key.up) {
                        Pair.pair m3 _ =>
                            match TuiApp.update m3 (key_msg Key.down) {
                                Pair.pair m4 cmd =>
                                    cmd_is_none cmd && String.is_empty m4.prompt.input.value && m4.prompt.hist_idx == 0 - 1
                            }
                    }
            }
    }

// Only an EMPTY input recalls; a typed value's up-arrow is the
// multiline cursor's (the reconciliation).
#[test]
def test_up_with_text_is_not_history : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "a")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg Key.up) {
                Pair.pair m2 cmd => cmd_is_none cmd && m2.prompt.input.value == "a" && m2.prompt.hist_idx == 0 - 1
            }
    }

// ── async turns (Phase 12) ───────────────────────────────────────────────

// Enter sets `turn_pending` and fires a `perform_async`; a second Enter
// is refused while pending (turns are serial).
def cmd_be (a : Cmd WeaverMsg) (b : Cmd WeaverMsg) : Bool :=
    match a {
        Cmd.none => match b { Cmd.none => true, _ => false },
        Cmd.perform_async _ _ => match b { Cmd.perform_async _ _ => true, _ => false },
        _ => false,
    }

#[test]
def test_enter_forks_the_turn : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "h")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg Key.enter) {
                Pair.pair m2 cmd =>
                    cmd_be cmd (Cmd.perform_async (fn (_ : Unit) => IO.pure unused_placeholder) (turn_never_ran run_of))
                        && m2.turn_pending
            }
    }

// The action's shape placeholder: never executed, only a type anchor for
// the cmd equality above.
def unused_placeholder : WeaverMsg := WeaverMsg.command_failed (WeaverError.config "unused")

#[test]
def test_enter_while_pending_queues_the_line : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg (Key.char "h")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg Key.enter) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg (Key.char "i")) {
                        Pair.pair m3 _ =>
                            match TuiApp.update m3 (key_msg Key.enter) {
                                // Queued, not refused: the box clears and
                                // the line waits behind the running turn.
                                Pair.pair m4 cmd =>
                                    cmd_be cmd Cmd.none
                                        && List.length m4.queued == 1
                                        && String.is_empty m4.prompt.input.value
                            }
                    }
            }
    }

// Ticks advance the spinner only while a turn is pending, and never
// touch the Ctrl-C streak (the 100 ms frame clock would otherwise make
// the double-press gesture impossible).
#[test]
def test_tick_spins_only_while_pending : Bool :=
    match TuiApp.update (model_of Mode.manual) (WeaverMsg.key_event Event.tick) {
        Pair.pair idle _ =>
            match TuiApp.update (enter_pending idle) (WeaverMsg.key_event Event.tick) {
                Pair.pair spun cmd => spun.live.frame == 1 && idle.live.frame == 0 && idle.ctrl_c_streak == spun.ctrl_c_streak && cmd_is_inspect cmd
            }
    }

// A pending-turn model: type + enter (the fork fires, pending rides).
def enter_pending (m : TuiModel) : TuiModel :=
    match TuiApp.update m (key_msg (Key.char "h")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg Key.enter) { Pair.pair m2 _ => m2 }
    }

// The completion clears `turn_pending` (the spinner stops) and repaints
// (the progress fragment's cleanup); a run rides back into the state.
#[test]
def test_turn_result_ends_the_turn : Bool :=
    match TuiApp.update (enter_pending (model_of Mode.manual)) (WeaverMsg.turn_result run_of [TLine.plain "done"] List.empty 0 Option.none) {
        Pair.pair m2 cmd =>
            cmd_is_perform_repaint cmd
                && Bool.not m2.turn_pending
                && (match m2.live.spent { Option.none => true, Option.some _ => false })
                && transcript_contains "done" m2.pane.transcript.tail
    }

// A submit starts the live clock at zero and snapshots the spend.
#[test]
def test_enter_resets_the_live_clock : Bool :=
    let m : TuiModel := enter_pending (model_of Mode.manual) in
    m.live.frame == 0 && m.pane.scroll == 0
        && (match m.live.base { Option.some _ => true, Option.none => false })

// The polls ride an inspect (no forced repaint); the spinner frame folds
// on the tick itself.
#[test]
def test_tick_polls_with_an_inspect : Bool :=
    let base : TuiModel := enter_pending (model_of Mode.manual) in
    let m9 : TuiModel := { base with frame := 9, live := { base.live with frame := 9 } } in
    match TuiApp.update m9 (WeaverMsg.key_event Event.tick) {
        Pair.pair m10 cmd => m10.live.frame == 10 && m10.frame == 10 && cmd_is_inspect cmd,
    }

// A pending turn subscribes to its live polls; an idle app only to the
// dialog handshake.
#[test]
def test_live_subscriptions_only_while_pending : Bool :=
    let idle : TuiModel := model_of Mode.manual in
    let pending : TuiModel := enter_pending idle in
    List.length (Subs.pure_on 1 (TuiApp.subscriptions pending)) == 1
        && List.is_empty (Subs.pure_on 1 (TuiApp.subscriptions idle))

// The usage half of a poll only lands while a turn is pending.
#[test]
def test_live_usage_updates_only_while_pending : Bool :=
    let u : Usage := { input_tokens := 3, output_tokens := 4, cached_tokens := 0 } in
    match TuiApp.update (enter_pending (model_of Mode.manual)) (WeaverMsg.live (LiveMsg.usage (Option.some u))) {
        Pair.pair m1 _ =>
            match TuiApp.update (model_of Mode.manual) (WeaverMsg.live (LiveMsg.usage (Option.some u))) {
                Pair.pair idle _ =>
                    (match m1.live.spent { Option.some x => x.input_tokens == 3 && x.output_tokens == 4, Option.none => false })
                    && (match idle.live.spent { Option.none => true, Option.some _ => false }),
            },
    }

def cmd_is_inspect (c : Cmd WeaverMsg) : Bool :=
    match c { Cmd.inspect _ => true, _ => false }

/// A command that writes no terminal cell must not be a `perform`: a
/// perform forces a repaint from a blank model WITHOUT erasing, so cells
/// that became plain spaces keep their old paint (the selection highlight
/// left over the whitespace after a copy).
#[test]
def test_copy_and_block_writes_do_not_force_a_blank_repaint : Bool :=
    cmd_is_inspect (clipboard_cmd "x") && cmd_is_inspect (persist_block_cmd store_st 0 List.empty)

// A poll that sees a dialog's `want` marks the overlay open and stops
// tick draws (modal).
#[test]
def test_polled_open_marks_the_overlay : Bool :=
    let st : OverlayState := { want := true, ack := false, seq := 0 } in
    match TuiApp.update (enter_pending (model_of Mode.manual)) (WeaverMsg.overlay_polled (Option.some st)) {
        Pair.pair m2 cmd => m2.overlay_open && m2.modal && cmd_is_none cmd,
    }

// A close poll clears it and forces the clear+repaint that erases the
// dialog.
#[test]
def test_polled_close_repaints : Bool :=
    let opened : OverlayState := { want := true, ack := true, seq := 0 } in
    let finished : OverlayState := { want := false, ack := false, seq := 1 } in
    match TuiApp.update (enter_pending (model_of Mode.manual)) (WeaverMsg.overlay_polled (Option.some opened)) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (WeaverMsg.batch [WeaverMsg.overlay_polled (Option.some finished)]) {
                Pair.pair m2 cmd =>
                    Bool.not m2.overlay_open && Bool.not m2.modal && m2.dialog_seq == 1 && cmd_is_perform_repaint cmd,
            },
    }

// A close pays its own repaint at once; a repaint a batch dropped (the
// flag still set) is paid by the next update, a tick included, and
// leaves no debt behind.
#[test]
def test_dropped_close_repaint_comes_back : Bool :=
    let opened : OverlayState := { want := true, ack := true, seq := 0 } in
    let finished : OverlayState := { want := false, ack := false, seq := 1 } in
    match TuiApp.update (enter_pending (model_of Mode.manual)) (WeaverMsg.overlay_polled (Option.some opened)) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (WeaverMsg.overlay_polled (Option.some finished)) {
                Pair.pair m2 c2 =>
                    let owed : TuiModel := { m2 with repaint_due := true } in
                    let later : Bool := match TuiApp.update owed (WeaverMsg.key_event Event.tick) {
                        Pair.pair m3 cmd => cmd_is_perform_repaint cmd && Bool.not m3.repaint_due,
                    } in
                    cmd_is_perform_repaint c2 && Bool.not m2.repaint_due && later,
            },
    }

// The plan dialog's revise path ends the turn (it used to strand
// modal/turn_pending) and repaints.
#[test]
def test_input_set_ends_the_turn : Bool :=
    match TuiApp.update (enter_pending (model_of Mode.manual)) (WeaverMsg.input_set "fix it") {
        Pair.pair m2 cmd =>
            Bool.not m2.turn_pending && Bool.not m2.modal && cmd_is_perform_repaint cmd
                && m2.prompt.input.value == "fix it",
    }

// Esc while a turn runs requests the stop (an inspect that writes the
// signal) and the live row switches to "stopping…".
#[test]
def test_escape_requests_stop_while_pending : Bool :=
    match TuiApp.update (enter_pending (model_of Mode.manual)) (key_msg Key.escape) {
        Pair.pair m2 cmd =>
            m2.live.stopping && cmd_is_inspect cmd
                && String.contains (Live.status_text m2.live) "stopping",
    }

/// Esc fires the running turn's token: the same one its `should_stop`
/// seam reads, so the model call, the tools and the subagents all see it.
#[test]
def test_escape_fires_the_turn_token : IO Bool := do {
    let no_cancel : Option Cancel := Option.none;
    let slot <- Ref.new no_cancel;
    let tok <- Cancel.new;
    let _ <- Ref.set slot (Option.some tok);
    let with_slot : WeaverState := { (state_of Mode.manual) with cancel_slot := Option.some slot };
    let base : TuiModel := enter_pending (model_of Mode.manual);
    let m : TuiModel := { base with state := with_slot };
    esc_fires m tok
}

def esc_fires (m : TuiModel) (tok : Cancel) : IO Bool :=
    match TuiApp.update m (key_msg Key.escape) {
        Pair.pair _ cmd => inspect_fires cmd tok,
    }

def inspect_fires (cmd : Cmd WeaverMsg) (tok : Cancel) : IO Bool :=
    match cmd {
        Cmd.inspect a => do {
            let _msg <- a unit;
            Cancel.is_fired tok
        },
        _ => IO.pure false,
    }

// Esc with nothing to cancel is a no-op.
#[test]
def test_escape_idle_is_a_no_op : Bool :=
    match TuiApp.update (model_of Mode.manual) (key_msg Key.escape) {
        Pair.pair m2 cmd => cmd_is_none cmd && Bool.not m2.live.stopping,
    }

// A stopped turn keeps its partial block and appends `[stopped]`; the
// completion clears the request.
#[test]
def test_stopped_turn_appends_the_line : Bool :=
    let base : RunState := run_of in
    let stopped_run : RunState := { base with stopped := true } in
    match TuiApp.update (enter_pending (model_of Mode.manual))
        (WeaverMsg.turn_result stopped_run [TLine.plain "partial answer"] List.empty 0 Option.none) {
        Pair.pair m2 _ =>
            transcript_contains "[stopped]" m2.pane.transcript.tail
                && Bool.not m2.turn_pending
                && Bool.not m2.live.stopping,
    }

// The repaint cmd IS a plain perform (the forced blank repaint).
def cmd_is_perform_repaint (c : Cmd WeaverMsg) : Bool :=
    match c { Cmd.perform _ => true, _ => false }

// ── paging commands (Phase 3) ───────────────────────────────────────────

def test_dir : Path :=
    match Path.of "/tmp/weaver_paging_unit" {
        Result.err _ => Path.path "/tmp",
        Result.ok p => p,
    }

def store_st : Option StoreState :=
    let s : StoreState := { root := Path.path "/tmp", dir := test_dir, id := "s-1" } in
    Option.some s

def state_with_store (mode : Mode) : WeaverState :=
    { (state_of mode) with store := store_st }

#[partial]
def lines_go (i : I64) (n : I64) : List TLine :=
    if n < i then List.empty
    else List.cons (TLine.plain (String.concat "l" (I64.to_string i))) (lines_go (i + 1) n)

def big_model (stored : Bool) : TuiModel :=
    let st : WeaverState := if stored then state_with_store Mode.manual else state_of Mode.manual in
    let m : TuiModel := init_tui_model Option.none st 24 80 in
    Model.append_block { m with banner := Banner.hidden } (lines_go 1 600)

#[test]
def test_home_with_a_store_requests_a_page : Bool :=
    match TuiApp.update (big_model true) (key_msg Key.home) {
        Pair.pair m2 cmd => m2.pane.page_pending && cmd_is_perform_repaint cmd
    }

#[test]
def test_home_without_a_store_is_pure : Bool :=
    match TuiApp.update (big_model false) (key_msg Key.home) {
        Pair.pair m2 cmd => Bool.not m2.pane.page_pending
    }

#[test]
def test_home_without_a_store_has_no_command : Bool :=
    match TuiApp.update (big_model false) (key_msg Key.home) {
        Pair.pair _ cmd => cmd_is_none cmd
    }

#[test]
def test_page_loaded_clears_pending : Bool :=
    match TuiApp.update (big_model true) (key_msg Key.home) {
        Pair.pair m1 _ =>
            let p : TranscriptPage := { start := 0, lines := lines_go 1 17 } in
            match TuiApp.update m1 (WeaverMsg.page_loaded p) {
                Pair.pair m2 _ => Bool.not m2.pane.page_pending,
            }
    }

#[partial]
def row_has (rs : List DisplayRow) (s : String) : Bool :=
    match rs {
        List.empty => false,
        List.cons r rest => Bool.or (r.text == s) (row_has rest s),
    }

/// A page load that EXTENDS the loaded range keeps the same start, so
/// the rows cache must be dropped rather than compared by start alone.
#[test]
def test_page_loaded_refreshes_the_rows : Bool :=
    match TuiApp.update (big_model true) (key_msg Key.home) {
        Pair.pair m1 _ =>
            let p : TranscriptPage := { start := 0, lines := lines_go 1 17 } in
            match TuiApp.update m1 (WeaverMsg.page_loaded p) {
                Pair.pair m2 _ => row_has (Model.display_rows m2) "l1",
            }
    }

/// The same short page twice cannot cover the window; the second load
/// stops (with a visible error) instead of re-requesting it forever.
#[test]
def test_page_load_that_makes_no_progress_stops : Bool :=
    match TuiApp.update (big_model true) (key_msg Key.home) {
        Pair.pair m1 _ =>
            let p : TranscriptPage := { start := 0, lines := lines_go 1 5 } in
            match TuiApp.update m1 (WeaverMsg.page_loaded p) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (WeaverMsg.page_loaded p) {
                        Pair.pair m3 cmd =>
                            cmd_is_none cmd
                            && match m3.pane.transcript.page_error { Option.some _ => true, Option.none => false },
                    }
            }
    }

#[test]
def test_state_of_has_no_store : Bool :=
    let st : WeaverState := state_of Mode.manual in
    match st.store { Option.none => true, Option.some _ => false }

#[test]
def test_scroll_keeps_the_store_field : Bool :=
    let m : TuiModel := big_model false in
    let m2 := Model.scroll_step m 5 in
    match m2.state.store { Option.none => true, Option.some _ => false }

#[test]
def test_big_model_state_store : Bool :=
    let m : TuiModel := big_model false in
    match m.state.store { Option.none => true, Option.some _ => false }

// ── bracketed paste ─────────────────────────────────────────────────────

#[test]
def test_paste_fills_the_box_without_submitting : Bool :=
    match TuiApp.update (model_of Mode.manual) (WeaverMsg.key_event (Event.paste "one\ntwo")) {
        Pair.pair m2 cmd => cmd_is_none cmd && m2.prompt.input.value == "one\ntwo" && Bool.not m2.turn_pending
    }

// ── the launch banner ───────────────────────────────────────────────────

#[test]
def test_enter_hides_the_banner : Bool :=
    let base : TuiModel := model_of Mode.manual in
    let shown : TuiModel := { base with banner := Banner.shown } in
    match TuiApp.update shown (key_msg (Key.char "h")) {
        Pair.pair m1 _ => match TuiApp.update m1 (key_msg Key.enter) {
            Pair.pair m2 _ => Bool.not m2.banner.shown,
        },
    }

#[test]
def test_tick_advances_the_banner_sweep : Bool :=
    let base : TuiModel := model_of Mode.manual in
    let shown : TuiModel := { base with banner := Banner.shown } in
    match TuiApp.update shown (WeaverMsg.key_event Event.tick) {
        Pair.pair m2 _ => m2.banner.shown && m2.banner.frame == 1,
    }

// ── the model picker ───────────────────────────────────────────────────

def picker_models : List String := ["alpha", "beta", "gamma"]

/// A command result carrying a model list: the shape `/model` builds
/// (`command_keep` is what opens the picker).
def picker_command (models : List String) : WeaverMsg :=
    let cat : BTreeMap String (List String) := Map.insert "mock" models BTreeMap.empty in
    let st : WeaverState := { (state_of Mode.manual) with catalog := cat } in
    let e : Effect := {
        state := st,
        output := "models (mock): 3",
        transcript := TranscriptChange.keep,
        picker := Option.some models,
    } in
    WeaverMsg.command_result e

#[test]
def test_command_result_opens_the_picker : Bool :=
    match TuiApp.update (model_of Mode.manual) (picker_command picker_models) {
        Pair.pair m2 _ =>
            match m2.picker {
                Option.some p => Picker.count p == 3 && Picker.selected p == "alpha",
                Option.none => false,
            },
    }

#[test]
def test_picker_enter_sets_the_selected_model : Bool :=
    match TuiApp.update (model_of Mode.manual) (picker_command picker_models) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg Key.down) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg Key.enter) {
                        Pair.pair m3 _ =>
                            m3.state.run.session.config.model == "beta"
                                && (match m3.picker {
                                    Option.none => true,
                                    Option.some _ => false,
                                }),
                    },
            },
    }

#[test]
def test_picker_escape_closes_without_changing_the_model : Bool :=
    match TuiApp.update (model_of Mode.manual) (picker_command picker_models) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg Key.escape) {
                Pair.pair m2 _ =>
                    m2.state.run.session.config.model == "mock"
                        && (match m2.picker {
                            Option.none => true,
                            Option.some _ => false,
                        }),
            },
    }

#[test]
def test_picker_swallows_typing : Bool :=
    match TuiApp.update (model_of Mode.manual) (picker_command picker_models) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.char "x")) {
                Pair.pair m2 _ => m2.prompt.input.value == "",
            },
    }

#[test]
def test_picker_swallows_ctrl_d : Bool :=
    match TuiApp.update (model_of Mode.manual) (picker_command picker_models) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (key_msg (Key.ctrl "d")) {
                Pair.pair m2 cmd1 =>
                    match TuiApp.update m2 (key_msg (Key.ctrl "d")) {
                        Pair.pair m3 cmd2 =>
                            cmd_is_none cmd1 && cmd_is_none cmd2 && m3.ctrl_d_streak == 0
                                && (match m3.picker {
                                    Option.some _ => true,
                                    Option.none => false,
                                }),
                    }
            }
    }

#[test]
def test_empty_model_list_opens_no_picker : Bool :=
    match TuiApp.update (model_of Mode.manual) (picker_command []) {
        Pair.pair m2 _ =>
            match m2.picker {
                Option.none => true,
                Option.some _ => false,
            },
    }

// ── the /resume picker's option rows (pure) ───────────────────────────

def info_row (id : String) (name : String) (desc : String) (turns : I64) (updated : I64) : SessionInfo :=
    { id := id, name := name, description := desc, turns := turns, model := "m", created := updated, updated := updated, place := Option.none }

def two_infos : List SessionInfo :=
    let a : SessionInfo := info_row "s-1" "fix the overlay" "I'll start by reading overlay.mo" 12 20 in
    let b : SessionInfo := info_row "s-2" "plan the settings" "Here is a plan in four steps" 4 10 in
    List.cons a (List.cons b List.empty)

def page_of (rows : List SessionInfo) (has_newer : Bool) (has_older : Bool) : SessionPage :=
    { page := 0, rows := rows, has_newer := has_newer, has_older := has_older }

def first_option (p : Pair (List DialogOption) (List ResumeAction)) : Option DialogOption :=
    match p {
        Pair.pair opts _ => match opts {
            List.empty => Option.none,
            List.cons o _ => Option.some o,
        },
    }

/// The current session is tagged, and the label carries name + description.
#[test]
def test_resume_option_marks_the_current_session : Bool :=
    let i : SessionInfo := info_row "s-1" "fix the overlay" "reading overlay.mo" 12 20 in
    let o : DialogOption := TuiApp.resume_option "s-1" i in
    String.contains o.label "(current)"
        && String.contains o.label "fix the overlay"
        && String.contains o.label "reading overlay.mo"
        && String.beq o.hint "12 turns"

#[test]
def test_resume_option_without_a_description : Bool :=
    let i : SessionInfo := info_row "s-9" "s-9" "" 0 1 in
    let o : DialogOption := TuiApp.resume_option "other" i in
    String.beq o.label "s-9" && Bool.not (String.contains o.label "(current)")

/// A long (multibyte) label must stay one dialog row: it is clipped with
/// an ellipsis, never left to wrap.
#[test]
def test_resume_option_clips_a_long_label : Bool :=
    let i : SessionInfo := info_row "s-1" "日本語のセッション名がとても長い場合のテスト" "説明文もとても長いのでクリップされるはずです" 3 1 in
    let o : DialogOption := TuiApp.resume_option "s-1" i in
    I64.lt (Text.width o.label) 64 && String.ends_with o.label "…"

def ten_rows (ids : List String) (i : I64) (acc : List SessionInfo) : List SessionInfo :=
    match ids {
        List.empty => List.reverse acc,
        List.cons id rest => ten_rows rest (i + 1) (List.cons (info_row id id "" 1 (0i64 - i)) acc),
    }

def ten_infos : List SessionInfo :=
    ten_rows ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j"] 0 List.empty

/// The row indices map to the right actions: sessions first, then the
/// page shift, then Cancel.
#[test]
def test_resume_rows_actions_align_with_indices : Bool :=
    let p : Pair (List DialogOption) (List ResumeAction) := TuiApp.resume_rows "s-1" false (page_of two_infos false false) in
    match p {
        Pair.pair opts acts =>
            List.length opts == 3
                && List.length acts == 3
                && (match TuiApp.resume_action_at 0 acts { ResumeAction.resume_session id => String.beq id "s-1", _ => false })
                && (match TuiApp.resume_action_at 1 acts { ResumeAction.resume_session id => String.beq id "s-2", _ => false })
                && (match TuiApp.resume_action_at 2 acts { ResumeAction.resume_cancel => true, _ => false }),
    }

/// Ten sessions: page 0 shows 8 + Older + Cancel; page 1 shows 2 + Newer
/// + Cancel, and the shift rows carry the right delta.
#[test]
def test_resume_rows_paginate : Bool :=
    let sp0 : SessionPage := Commands.session_page 8 0 ten_infos in
    let sp1 : SessionPage := Commands.session_page 8 1 ten_infos in
    let p0 : Pair (List DialogOption) (List ResumeAction) := TuiApp.resume_rows "a" false sp0 in
    let p1 : Pair (List DialogOption) (List ResumeAction) := TuiApp.resume_rows "a" false sp1 in
    match p0 {
        Pair.pair o0 a0 => match p1 {
            Pair.pair o1 a1 =>
                List.length o0 == 10
                    && List.length o1 == 4
                    && (match TuiApp.resume_action_at 8 a0 { ResumeAction.resume_shift d => d == 1i64, _ => false })
                    && (match TuiApp.resume_action_at 9 a0 { ResumeAction.resume_cancel => true, _ => false })
                    && (match TuiApp.resume_action_at 2 a1 { ResumeAction.resume_shift d => d == 0i64 - 1i64, _ => false }),
        },
    }

// ── queued instructions (Enter while a turn runs) ─────────────────────

def queue_entry (m : TuiModel) (ch : String) : TuiModel :=
    let m1 : TuiModel := match TuiApp.update m (key_msg (Key.char ch)) {
        Pair.pair x _ => x,
    } in
    match TuiApp.update m1 (key_msg Key.enter) {
        Pair.pair x _ => x,
    }

/// Enter mid-turn queues the line (and acknowledges it) instead of
/// dropping it; the box clears and the turn keeps running.
#[test]
def test_enter_queues_while_a_turn_runs : Bool :=
    let m0 : TuiModel := enter_pending (model_of Mode.manual) in
    let m1 : TuiModel := match TuiApp.update m0 (key_msg (Key.char "q")) {
        Pair.pair x _ => x,
    } in
    match TuiApp.update m1 (key_msg Key.enter) {
        Pair.pair m2 cmd =>
            m2.turn_pending
                && List.length m2.queued == 1
                && String.is_empty m2.prompt.input.value
                && cmd_is_none cmd
                && transcript_contains "queued: q" m2.pane.transcript.tail,
    }

/// The completion starts the head of the queue as the next turn: with no
/// store there is nothing to persist first, so it starts in the same
/// fold; the line is echoed as a user message.
#[test]
def test_turn_completion_starts_the_queued_line : Bool :=
    let m0 : TuiModel := queue_entry (enter_pending (model_of Mode.manual)) "q" in
    match TuiApp.update m0 (WeaverMsg.turn_result run_of [] List.empty 0 Option.none) {
        Pair.pair m2 cmd =>
            cmd_is_perform cmd
                && m2.turn_pending
                && List.length m2.queued == 0
                && transcript_user_contains "q" m2.pane.transcript.tail,
    }

/// Queued lines run in submit order: the first starts, the rest wait.
#[test]
def test_queued_lines_start_in_order : Bool :=
    let m0 : TuiModel := enter_pending (model_of Mode.manual) in
    let m1 : TuiModel := queue_entry m0 "a" in
    let m2 : TuiModel := queue_entry m1 "b" in
    match TuiApp.update m2 (WeaverMsg.turn_result run_of [] List.empty 0 Option.none) {
        Pair.pair m3 cmd =>
            cmd_is_perform cmd
                && List.length m3.queued == 1
                && transcript_user_contains "a" m3.pane.transcript.tail,
    }

// ── auto-continue ──────────────────────────────────────────────────────

def with_store (st : WeaverState) : WeaverState :=
    let s : StoreState := { root := Path.path "/tmp/weaver_tui_store", dir := Path.path "/tmp/weaver_tui_store", id := "s-1" } in
    let st2 : WeaverState := { st with store := Option.some s } in
    st2

def model_with_store (mode : Mode) : TuiModel :=
    let m : TuiModel := init_tui_model Option.none (with_store (state_of mode)) 24 80 in
    { m with banner := Banner.hidden }

def queued_head (m : TuiModel) : String :=
    match m.queued { List.cons h _ => h, List.empty => "" }

/// The auto-continue prompt is queued silently behind the store write.
#[test]
def test_auto_continue_queues_behind_the_store_write : Bool :=
    match TuiApp.update (model_with_store Mode.auto) (WeaverMsg.auto_continue "CONTINUE") {
        Pair.pair m _ => List.length m.queued == 1 && queued_head m == "CONTINUE" && m.queued_ready,
    }

#[test]
def test_auto_continue_is_off_outside_auto : Bool :=
    match TuiApp.update (model_with_store Mode.manual) (WeaverMsg.auto_continue "CONTINUE") {
        Pair.pair m _ => List.length m.queued == 0,
    }

/// A user line queued during the turn wins: the prompt is not added behind
/// it, so the human keeps control.
#[test]
def test_auto_continue_yields_to_a_queued_user_line : Bool :=
    let m0 : TuiModel := queue_entry (enter_pending (model_with_store Mode.auto)) "q" in
    match TuiApp.update m0 (WeaverMsg.auto_continue "CONTINUE") {
        Pair.pair m _ => List.length m.queued == 1 && queued_head m == "q",
    }

/// With a store the completion persists first and hands the queue to the
/// store write, which starts the head when it lands.
#[test]
def test_store_write_completion_starts_the_queued_line : Bool :=
    let m0 : TuiModel := queue_entry (enter_pending (model_of Mode.manual)) "q" in
    let m1 : TuiModel := { m0 with queued_ready := true } in
    match TuiApp.update m1 (WeaverMsg.store_result Option.none) {
        Pair.pair m2 cmd =>
            cmd_is_perform cmd
                && m2.turn_pending
                && List.length m2.queued == 0
                && transcript_user_contains "q" m2.pane.transcript.tail,
    }

/// The activity fragment's tool name, for the crash record's `tool_start`/
/// `tool_end` events: the loop's `start`/`end` payload behind the reserved
/// tag, and `none` for anything else (model text can carry the byte but the
/// head will not match).
#[test]
def test_activity_name_reads_start_and_end : Bool :=
    activity_name "\u{1}activity\u{2}start\u{2}read" "start" == Option.some "read"
        && activity_name "\u{1}activity\u{2}end\u{2}grep" "end" == Option.some "grep"
        && (match activity_name "\u{1}activity\u{2}end\u{2}grep" "start" { Option.none => true, Option.some _ => false })
        && (match activity_name "plain model text" "start" { Option.none => true, Option.some _ => false })

#[partial]
def row_contains (rs : List DisplayRow) (s : String) : Bool :=
    match rs {
        List.empty => false,
        List.cons r rest => Bool.or (String.contains r.text s) (row_contains rest s),
    }

/// A plan dialog's body is rendered as Markdown, not source: the heading
/// loses its `#`, a list item loses its `-`, and the prose survives. The
/// old `plain_body` path showed the raw source (fences, backticks, `#`).
#[test]
def test_markdown_body_rows_render_a_plan : Bool :=
    let rs : List DisplayRow := markdown_body_rows false 40
        ["# Add a cache", "", "- wire it in", "- test it"] in
    row_contains rs "Add a cache"
        && Bool.not (row_contains rs "# Add a cache")
        && Bool.not (row_contains rs "- wire it in")
        && row_contains rs "wire it in"

/// `n` steps of `## Step i` plus a paragraph, in reading order (built
/// back to front, so the result starts at Step 0).
#[partial]
def plan_lines (para : String) (n : I64) (acc : List String) : List String :=
    if n < 1 then acc
    else plan_lines para (n - 1) (List.append [String.concat "## Step " (I64.to_string (n - 1)), "", para, ""] acc)

/// A plan past the transcript's 16 KB Markdown cap still renders as
/// Markdown in the dialog: no heading marker or `**` survives.
#[test]
def test_markdown_body_rows_render_a_large_plan : Bool :=
    let para : String := "Some **bold** prose that repeats to make the plan long enough." in
    let lines : List String := plan_lines para 300 List.empty in
    let rs : List DisplayRow := markdown_body_rows false 80 lines in
    row_contains rs "Step 299" && Bool.not (row_contains rs "## ") && Bool.not (row_contains rs "**")

/// Two paragraphs keep the blank row between them.
#[test]
def test_markdown_body_rows_separate_paragraphs : Bool :=
    let rs : List DisplayRow := markdown_body_rows false 40 ["first para", "", "second para"] in
    match rs {
        List.cons a rest => match rest {
            List.cons b rest2 => match rest2 {
                List.cons c _ => a.text == "first para" && b.text == "" && c.text == "second para",
                List.empty => false,
            },
            List.empty => false,
        },
        List.empty => false,
    }

/// An empty body is no rows (an empty document must not paint one).
#[test]
def test_markdown_body_rows_empty : Bool :=
    List.length (markdown_body_rows false 40 List.empty) == 0

// ── /settings dialog options ────────────────────────────────────────────

def editable_count (opts : List DialogOption) : I64 :=
    List.length (List.filter (fn (o : DialogOption) => match o.value { Option.some _ => true, Option.none => false }) opts)

/// The four number rows are typed in place; mode and thinking cycle.
#[test]
def test_settings_options_make_the_number_rows_editable : Bool :=
    let opts : List DialogOption := TuiApp.settings_options (Commands.setting_rows (state_of Mode.manual)) in
    let budget_shown : Bool := match List.get 3 opts {
        Option.some o => o.label == "Turn budget" && (match o.value { Option.some v => v == "10", Option.none => false }),
        Option.none => false,
    } in
    let fold_shown : Bool := match List.get 6 opts {
        Option.some o => o.label == "Resume fold tail (tokens)",
        Option.none => false,
    } in
    let danger_cycles : Bool := match List.get 7 opts {
        Option.some o => String.starts_with "Auto mode on a dangerous verdict: " o.label,
        Option.none => false,
    } in
    let safety_toggle : Bool := match List.get 8 opts {
        Option.some o => String.starts_with "Auto mode safety net: " o.label,
        Option.none => false,
    } in
    let effort_cycles : Bool := match List.get 9 opts {
        Option.some o => String.starts_with "Reasoning effort: " o.label,
        Option.none => false,
    } in
    let shape : Bool := List.length opts == 10 && editable_count opts == 5 in
    shape && budget_shown && fold_shown && danger_cycles && safety_toggle && effort_cycles

/// A repo-scoped picker offers the switch to every repo's sessions, just
/// before Cancel.
#[test]
def test_resume_rows_offer_all_repos : Bool :=
    let p : Pair (List DialogOption) (List ResumeAction) := TuiApp.resume_rows "s-1" true (page_of two_infos false false) in
    match p {
        Pair.pair opts acts =>
            List.length opts == 4
                && (match TuiApp.resume_action_at 2 acts { ResumeAction.resume_all => true, _ => false })
                && (match TuiApp.resume_action_at 3 acts { ResumeAction.resume_cancel => true, _ => false }),
    }

/// A finished thinking block ends with a blank line, so the answer below
/// it stands apart whether the block is collapsed or expanded.
#[test]
def test_thinking_block_is_followed_by_a_blank_line : Bool :=
    let m : Message := { role := Role.assistant, content := [Content.thinking "weigh it\nthen answer" "", Content.text "the answer"] } in
    let ls : List TLine := TuiApp.render_message m in
    List.length ls == 5
        && (match line_at 3 ls { Option.some l => Bool.and (String.is_empty l.text) (Bool.not l.detail), Option.none => false })

#[partial]
def line_at (i : I64) (ls : List TLine) : Option TLine :=
    match ls {
        List.empty => Option.none,
        List.cons l rest => if i < 1 then Option.some l else line_at (i - 1) rest,
    }

// ── the session name ────────────────────────────────────────────────────

/// A generated title names the session; a failed title call changes nothing.
#[test]
def test_title_result_names_the_session : Bool :=
    let titled : TuiModel := model_of_step (model_of Mode.manual) (WeaverMsg.title_result (Option.some (Pair.pair "Fix the flake" "why"))) in
    let kept : TuiModel := model_of_step titled (WeaverMsg.title_result Option.none) in
    (match kept.state.name { Option.some n => String.beq n "Fix the flake", Option.none => false })

// ── the waited-on command's output line ─────────────────────────────────

#[test]
def test_last_line_is_the_last_non_blank_line : Bool :=
    Live.last_line "first\nsecond\n\n" == "second"
        && Live.last_line "" == ""
        && Live.last_line "\n  \n" == ""

/// A progress bar redraws after `\r`; the latest drawing is the line.
#[test]
def test_last_line_takes_the_last_redraw : Bool :=
    Live.last_line "10%\r50%\r90%" == "90%"

#[test]
def test_last_line_drops_escapes_and_controls : Bool :=
    Live.last_line "\u{1b}[32mok\u{1b}[0m done\u{7}\n" == "ok done"

def live_with (out : Option String) : LiveModel :=
    let l : LiveModel := Live.start Option.none in
    { l with activity := Option.some "shell", output := out }

#[test]
def test_status_names_ctrl_b_only_while_a_command_is_waited_on : Bool :=
    String.contains (Live.status_text (live_with (Option.some ""))) "Ctrl+B background"
        && Bool.not (String.contains (Live.status_text (live_with Option.none)) "Ctrl+B")

#[test]
def test_output_line_takes_one_row_under_the_spinner : Bool :=
    let v : LiveView := { colors := false, width := 40, panel := 10 } in
    Live.height v (live_with (Option.some "tick-2")) == Live.height v (live_with Option.none) + 1
        && Live.height v (live_with (Option.some "")) == Live.height v (live_with Option.none)

#[terminating]
def thinking_lines (n : I64) : String :=
    if n < 1 then "" else String.concat "thought\n" (thinking_lines (n - 1))

/// The output line's row is taken only while it shows: without one the
/// reasoning keeps its whole share, and with one the block still fits.
#[test]
def test_output_row_is_reserved_only_while_it_shows : Bool :=
    let v : LiveView := { colors := false, width := 40, panel := 7 } in
    let plain : LiveModel := { (live_with Option.none) with thinking := thinking_lines 20 } in
    let shown : LiveModel := { (live_with (Option.some "tick")) with thinking := thinking_lines 20 } in
    Live.thinking_height v plain == 3 && Live.height v shown < 8

// ── side commands and /btw ──────────────────────────────────────────────

/// Type `text` (one paste) and press Enter.
def submit_text (m : TuiModel) (text : String) : Pair TuiModel (Cmd WeaverMsg) :=
    match TuiApp.update m (WeaverMsg.key_event (Event.paste text)) {
        Pair.pair m1 _ => TuiApp.update m1 (key_msg Key.enter),
    }

def cmd_is_main_perform (c : Cmd WeaverMsg) : Bool :=
    match c { Cmd.perform _ => true, _ => false }

/// `/help` mid-turn runs now (a dialog on the main loop), not queued.
#[test]
def test_side_command_runs_while_a_turn_runs : Bool :=
    match submit_text (enter_pending (model_of Mode.manual)) "/help" {
        Pair.pair m2 cmd =>
            cmd_is_main_perform cmd && m2.turn_pending && List.is_empty m2.queued
                && String.is_empty m2.prompt.input.value,
    }

/// `/btw <q>` mid-turn forks beside the turn; nothing is queued.
#[test]
def test_btw_forks_beside_the_turn : Bool :=
    match submit_text (enter_pending (model_of Mode.manual)) "/btw what is left" {
        Pair.pair m2 cmd => cmd_is_perform cmd && m2.turn_pending && List.is_empty m2.queued,
    }

/// A command that changes state still waits behind the turn.
#[test]
def test_mutating_command_still_queues : Bool :=
    match submit_text (enter_pending (model_of Mode.manual)) "/mode auto" {
        Pair.pair m2 _ => List.length m2.queued == 1,
    }

/// An answer that lands while a turn's dialog owns the screen waits, and
/// the next dialog close shows it.
#[test]
def test_btw_answer_waits_for_a_turn_dialog : Bool :=
    let busy : TuiModel := { (model_of Mode.manual) with modal := true } in
    match TuiApp.update busy (WeaverMsg.btw_result "q" (Result.ok "a")) {
        Pair.pair m1 c1 =>
            let parked : Bool := List.length m1.btw_ready == 1 && cmd_is_none c1 in
            match TuiApp.update { m1 with modal := false } WeaverMsg.side_closed {
                Pair.pair m2 c2 => parked && List.is_empty m2.btw_ready && cmd_is_main_perform c2,
            },
    }

/// A side command's output is the dialog body; a long table fills the
/// screen.
#[test]
def test_side_output_dialog_shows_the_output : Bool :=
    let m0 : TuiModel := model_of Mode.manual in
    let st : WeaverState := m0.state in
    let d : DialogModel := side_output_dialog "/mode" (Result.ok (Effect.ok st "mode: manual")) in
    let wide : String := String.repeat "x" 100 in
    let big : DialogModel := side_output_dialog "/help" (Result.ok (Effect.ok st wide)) in
    d.title == "/mode" && List.length d.body == 1 && Bool.not d.fullscreen && big.fullscreen

/// A `/resume`'s prompts land behind the current history, so Up walks the
/// current run's lines first, then the resumed session's.
#[test]
def test_history_loaded_extends_up_history : Bool :=
    match submit_text (model_of Mode.manual) "/mode" {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (WeaverMsg.history_loaded ["older ask", "/mode"]) {
                Pair.pair m2 cmd =>
                    cmd_is_none cmd && List.intercalate "|" m2.prompt.hist == "/mode|older ask",
            },
    }

// ── the /plans picker ─────────────────────────────────────────────────

def plan_entry (title : String) (status : String) : PlanEntry :=
    let m : PlanMeta := { PlanMeta.empty with title := title, status := status, updated := "2026-11-09T10:00:00Z" } in
    let d : PlanDoc := { meta := m, body := "b" } in
    let e : PlanEntry := { path := String.concat "/p/" title, doc := Option.some d } in
    e

def unreadable_entry : PlanEntry :=
    let e : PlanEntry := { path := "/p/2026-11-09-broken.md", doc := Option.none } in
    e

#[test]
def test_the_plans_picker_lists_titles_then_cancel : Bool :=
    let rows : List DialogOption := TuiApp.plans_rows [plan_entry "Ship it" "approved", unreadable_entry] in
    match rows {
        List.cons a rest => match rest {
            List.cons b rest2 => match rest2 {
                List.cons c _ => a.label == "Ship it" && a.hint == "approved · 2026-11-09"
                    && String.contains b.label "(unreadable) 2026-11-09-broken.md"
                    && c.label == "Cancel",
                List.empty => false,
            },
            List.empty => false,
        },
        List.empty => false,
    }

// ── tool-result diff detection ─────────────────────────────────────────

def tool_result_msg (out : String) : Message :=
    { role := Role.tool, content := [Content.tool_result "c" out false] }

def tline_head (ls : List TLine) : TLine :=
    match ls { List.cons x _ => x, List.empty => TLine.plain "" }

def tline_text (l : TLine) : String := l.text

def tlines_text (ls : List TLine) : String :=
    String.concat_all (List.map (fn (l : TLine) => l.text) ls)

/// A multi-hunk appended diff renders BOTH hunks (the sentinel splits at
/// the head, not at the last `@@`).
#[test]
def test_a_multi_hunk_tool_result_keeps_every_hunk : Bool :=
    let out : String := String.concat "wrote x"
        (String.concat DiffTool.sep "@@ -1,2 +1,2 @@\n a\n@@ -10,2 +10,2 @@\n b") in
    let lines : List TLine := TuiApp.render_message (tool_result_msg out) in
    let text : String := tlines_text lines in
    String.contains (tline_text (tline_head lines)) "wrote x"
        && String.contains text "@@ -1,2 +1,2 @@"
        && String.contains text "@@ -10,2 +10,2 @@"

/// Tool output that merely contains `@@ ` (a read patch) is not a diff.
#[test]
def test_plain_output_with_headers_is_not_a_diff : Bool :=
    let out : String := "@@ -1 +1 @@\n-old\n+new\nmore text" in
    let lines : List TLine := TuiApp.render_message (tool_result_msg out) in
    let head : String := tline_text (tline_head lines) in
    String.contains head "lines · ctrl+o" && Bool.not (String.contains head "(+")

// ── ! cmd ────────────────────────────────────────────────────────────────

def with_input (m : TuiModel) (text : String) : TuiModel :=
    { m with prompt := Prompt.set_text m.prompt text }

/// `! cmd` runs NOW even while a turn runs: a perform (the echo's store
/// write, in order with the other blocks), not a queued line, and the echo
/// is in the transcript as the user's.
#[test]
def test_bang_runs_beside_a_turn : Bool :=
    let m0 : TuiModel := with_input (enter_pending (model_of Mode.manual)) "! echo hi" in
    match TuiApp.update m0 (key_msg Key.enter) {
        Pair.pair m1 cmd =>
            m1.turn_pending
                && List.is_empty m1.queued
                && cmd_is_perform_repaint cmd
                && String.is_empty m1.prompt.input.value
                && transcript_user_contains "! echo hi" m1.pane.transcript.tail,
    }

/// Once the echo is stored, the command itself runs on a fiber.
#[test]
def test_bang_echoed_starts_the_command : Bool :=
    match TuiApp.update (enter_pending (model_of Mode.manual)) (WeaverMsg.bang_echoed "echo hi") {
        Pair.pair m1 cmd => cmd_is_perform cmd && m1.turn_pending,
    }

/// The finished command's output lands in the transcript and waits as a
/// note for the next model line.
#[test]
def test_bang_done_keeps_a_note : Bool :=
    match TuiApp.update (model_of Mode.manual) (WeaverMsg.bang_done "echo hi" "hi\n") {
        Pair.pair m1 _ =>
            transcript_contains "hi" m1.pane.transcript.tail
                && List.length m1.state.shell_notes == 1,
    }

/// A model line takes the notes (they ride its message); a slash line
/// leaves them pending.
#[test]
def test_submit_takes_the_shell_notes : Bool :=
    let m0 : TuiModel := match TuiApp.update (model_of Mode.manual) (WeaverMsg.bang_done "echo hi" "hi\n") {
        Pair.pair x _ => x,
    } in
    let slash : TuiModel := match TuiApp.update (with_input m0 "/model") (key_msg Key.enter) { Pair.pair x _ => x } in
    let typed : TuiModel := match TuiApp.update (with_input m0 "explain") (key_msg Key.enter) { Pair.pair x _ => x } in
    List.length slash.state.shell_notes == 1 && List.is_empty typed.state.shell_notes

// -- startup behind the UI --

def booting_model : TuiModel :=
    let m : TuiModel := model_of Mode.manual in
    { m with booting := Option.some "starting" }

def no_dispose (_ : Unit) : IO Unit := IO.pure unit

def booted_of (st : WeaverState) : Booted :=
    let b : Booted := { state := st, transcript := Transcript.empty, older := ["an older prompt"], first := Option.none,
        dispose := no_dispose } in
    b

def failing_boot (_ : Unit) : IO (Result String Booted) := IO.pure (Result.err "no")

/// A place for the trust question the stage cell carries: the box never reads
/// it, but `TrustAsk` requires one.
def ask_place : SessionPlace :=
    let p : SessionPlace := { cwd := Path.path "/w", repo := Path.path "/w" } in
    p

/// A question, as the fiber would publish it.
def ask_of : TrustAsk :=
    let a : TrustAsk := { rp := Option.none, place := ask_place, items := List.empty,
        recorded := Option.none, state := TrustState.trust_new } in
    a

def trusted : TrustOutcome :=
    let o : TrustOutcome := { trusted := true, note := Option.none } in
    o

/// Enter while booting queues the line (no turn, no store yet).
#[test]
def test_enter_while_booting_queues : Bool :=
    match TuiApp.update (with_input booting_model "hello") (key_msg Key.enter) {
        Pair.pair m1 cmd =>
            cmd_is_none cmd && Bool.not m1.turn_pending
                && List.length m1.queued == 1 && String.is_empty m1.prompt.input.value,
    }

/// The boot fiber's stage reaches the loading box.
#[test]
def test_boot_stage_updates_the_box : Bool :=
    match TuiApp.update booting_model (WeaverMsg.boot_stage (BootStage.busy "folding the session")) {
        Pair.pair m1 cmd =>
            cmd_is_none cmd
                && List.any (fn (r : String) => String.contains r "folding the session")
                    (Model.boot_rows m1 "folding the session")
                && (match m1.booting { Option.some t => t == "folding the session", Option.none => false }),
    }

/// A plain stage opens no dialog: only a published QUESTION does. The box's
/// poll is the loop's other input, so a non-question must stay inert.
#[test]
def test_busy_stage_asks_nothing : Bool :=
    match TuiApp.update booting_model (WeaverMsg.boot_stage (BootStage.busy "reading the providers")) {
        Pair.pair m1 cmd => cmd_is_none cmd && Bool.not m1.boot_asked,
    }

/// The trust question published by the fiber opens the dialog ONCE (a second
/// poll of the same cell must not open a second), and its text is the box's
/// line while the user decides.
#[test]
def test_stage_question_asks_once : Bool :=
    let stage : BootStage := BootStage.ask ask_of in
    match TuiApp.update booting_model (WeaverMsg.boot_stage stage) {
        Pair.pair m1 cmd1 =>
            let asked : Bool := cmd_is_main_perform cmd1 && m1.boot_asked
                && BootStage.text stage == "waiting for the trust answer" in
            match TuiApp.update m1 (WeaverMsg.boot_stage stage) {
                Pair.pair _ cmd2 => asked && cmd_is_none cmd2,
            },
    }

/// A polled stage arrives INSIDE `WeaverMsg.batch` (the shape the frame
/// clock's `Cmd.inspect` produces); folding the batch must still reach the
/// lifted stage arm, or the trust dialog never opens and the box never moves.
#[test]
def test_stage_question_inside_a_batch_asks : Bool :=
    match TuiApp.update booting_model
        (WeaverMsg.batch [WeaverMsg.boot_stage (BootStage.ask ask_of)]) {
        Pair.pair m1 cmd =>
            cmd_is_main_perform cmd && m1.boot_asked
                && (match m1.booting { Option.some t => t == "waiting for the trust answer", Option.none => false }),
    }

/// The box's line likewise comes from a batched poll, not a direct message.
#[test]
def test_batched_busy_stage_updates_the_box : Bool :=
    match TuiApp.update booting_model
        (WeaverMsg.batch [WeaverMsg.boot_stage (BootStage.busy "folding the session")]) {
        Pair.pair m1 _ =>
            match m1.booting { Option.some t => t == "folding the session", Option.none => false },
    }

/// `booted` swaps the real session in and starts the queued line.
#[test]
def test_booted_swaps_and_sends_the_queue : Bool :=
    let m0 : TuiModel := { booting_model with queued := ["hello"] } in
    match TuiApp.update m0 (WeaverMsg.booted (booted_of (state_of Mode.plan))) {
        Pair.pair m1 _ =>
            Bool.not (match m1.booting { Option.some _ => true, Option.none => false })
                && mode_eq m1.state.mode Mode.plan && m1.turn_pending && List.is_empty m1.queued,
    }

#[test]
def test_booted_without_a_queue_just_repaints : Bool :=
    match TuiApp.update booting_model (WeaverMsg.booted (booted_of (state_of Mode.plan))) {
        Pair.pair m1 cmd => Bool.not m1.turn_pending && Bool.not (cmd_is_none cmd),
    }

/// A Ctrl+D during boot arms the gesture and the loading box says so: the
/// box draws no pane, so a hint appended to the placeholder transcript would
/// never show.
#[test]
def test_ctrl_d_while_booting_hints_in_the_box : Bool :=
    match TuiApp.update booting_model (key_msg (Key.ctrl "d")) {
        Pair.pair m1 cmd =>
            cmd_is_none cmd
                && m1.ctrl_d_streak == 1
                && List.is_empty m1.pane.transcript.tail
                && List.any (fn (r : String) => String.contains r "press Ctrl+D again")
                    (Model.boot_rows m1 "starting"),
    }

/// The gesture survives the swap to the real session: a Ctrl+D before
/// startup finished still makes the next press quit, and its hint moves
/// into the transcript.
#[test]
def test_booted_keeps_the_ctrl_d_gesture : Bool :=
    match TuiApp.update booting_model (key_msg (Key.ctrl "d")) {
        Pair.pair m1 _ =>
            match TuiApp.update m1 (WeaverMsg.booted (booted_of (state_of Mode.plan))) {
                Pair.pair m2 _ =>
                    match TuiApp.update m2 (key_msg (Key.ctrl "d")) {
                        Pair.pair _ cmd =>
                            cmd_is_quit cmd
                                && transcript_contains "press Ctrl+D again to exit (or /quit)"
                                    m2.pane.transcript.tail
                    }
            }
    }

/// With no answer cell there is nothing for `trust_decided` to write, and --
/// decisively -- it must not start a SECOND fiber: the fiber is started once,
/// on the first tick, and afterwards the answer only fills its cell.
#[test]
def test_trust_decided_without_a_cell_starts_no_fiber : Bool :=
    let empty : TuiModel := { booting_model with boot_answer_ref := Option.none } in
    match TuiApp.update empty (WeaverMsg.trust_decided trusted) {
        Pair.pair m1 _ =>
            (match m1.boot_run { Option.none => true, Option.some _ => false })
                && (match m1.booting { Option.some t => t == "starting", Option.none => false }),
    }

/// A boot failure opens the error dialog on the main loop (the fiber's own
/// failure path: `boot_go_cmd`'s error callback or a `Result.err`).
#[test]
def test_boot_failed_opens_the_error_dialog : Bool :=
    match TuiApp.update booting_model (WeaverMsg.boot_failed "no") {
        Pair.pair _ cmd => cmd_is_main_perform cmd,
    }

/// A line starting with `!` is drawn in the shell color (Claude Code's bash
/// mode); a message is not.
#[test]
def test_shell_mode_for_bang_lines : Bool :=
    let bang : TuiModel := with_input (model_of Mode.manual) "! ls -l" in
    let spaced : TuiModel := with_input (model_of Mode.manual) "  !echo hi" in
    let plain : TuiModel := with_input (model_of Mode.manual) "list the files" in
    Prompt.shell_mode bang.prompt && Prompt.shell_mode spaced.prompt && Bool.not (Prompt.shell_mode plain.prompt)
