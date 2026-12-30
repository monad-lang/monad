/// Weaver's TUI driver -- weaver.md Phase 4, now that `tui::run_app`
/// supports `Cmd.perform` (see `motes/tui/src/tui.mo`'s header). `update`
/// lives HERE rather than in `model.mo`: it closes over `run_submitted_line`
/// (a model turn or a slash command) and `Gate.weaver_tui` (the approval
/// overlay), and putting those in `model.mo` would need `model.mo` to
/// import this file for the gate/turn machinery while THIS file already
/// needs `model.mo` for `TuiModel`/`WeaverMsg` -- a cycle. `model.mo` stays
/// the pure half (`TuiModel`/`WeaverMsg`/`view`); everything that touches
/// `IO` sits here.
///
/// `Gate.weaver_tui` does not thread the main loop's `InputReader` through
/// shuttle's sealed `Pick -> IO Approval` seam -- there is no `IORef` to
/// carry that state across, and an approval prompt is modal (nothing else
/// reads stdin meanwhile) -- so it owns a private one-shot key read
/// instead, and a full-screen (not diffed) render of the pick. `tui.mo`'s
/// `Cmd.perform`-fires-a-forced-repaint rule is what cleans the real
/// screen up again on the next ordinary frame.
use weaver::place {Place.cwd_of, SessionPlace}
use shuttle::agent {RunState}
use shuttle::registry {ToolRegistry}
use loom::service {Service}
use shuttle::gate {Pick, Approval, Gate, Capability}
use shuttle::message {Message, Usage}
use shuttle::provider {ProviderConfig}
use weaver::side {Side.wanted, Side.btw_question, Side.fullscreen}
use weaver::btw {Btw.ask}
use weaver::classify {AutoCtx, Classify.intent, Classify.with_plan}
use weaver::ask {AskSpec, AskOption, AskReply, AskSeam, AskTool.impl, AskTool.cancelled_reply}
use weaver::auto_continue {AutoContinue.next, AutoContinue.record_failure, AutoContinue.clear_failures, AutoContinue.max_failures, AutoContinue.budget_note, AutoContinue.plan_context, AutoContinue.finish_note, AutoContinue.stall_note, AutoContinue.note_turn, AutoContinue.reset_progress}
use shuttle::message_types {Role, Content}
use weaver::usage {UsageTracker.start, UsageTracker.silent, UsageTracker.last}
use std::ref {Ref, Ref.new, Ref.get, Ref.set}
use shuttle::context {usage_zero}
use weaver::providers {Weaver.max_tokens_reclamp}
use weaver::commands {
    WeaverState, Effect, Effect.ok, set_fatal, Commands.dispatch, Commands.set_model, Commands.with_name,
    Commands.autocompact, Commands.last_assistant_text, Commands.current_plan,
    Commands.plan_after_turn, Commands.setting_rows, Commands.cycle_setting, Commands.apply_setting, SettingRow, SettingKind,
    SessionPage, Commands.session_page, Commands.sessions_for, Commands.turns_label, Commands.turn_context,
    Commands.store_turn_plan, Commands.join_notes, Commands.note_into_state, Commands.persist_note, Commands.skill_turn, set_max_tokens,
    Commands.send_history_for, Commands.output_ceiling_for, Commands.cutoff_continues,
}
use log::logger {Logger}
use weaver::policy {Mode, Mode.show, Mode.cycle, Mode.is_auto, Policy.decide, Policy.unguarded, Decision}
use weaver::gate {pick_header, pick_target, cap_name, capped_diff, PickAnswer, record_answer, answer_approval, Gate.assessment_lines, Gate.granted, Gate.auto_for, Gate.auto_precheck, Gate.auto_open, Gate.decision, ApproverConfig, Approver.linear, Approver.gate}
use weaver::permissions {PermGrant, Permissions.get, Permissions.render}
use weaver::assess {Assessment, Reach.is_inside, Assess.pick}
use weaver::diff {Diff.for_input, Diff.lines}
use weaver::diff_hunks {DiffHunks.hunks, DiffHunks.max_display_input}
use weaver::diff_tool {DiffTool.split}
use weaver::ui::diff_rows {DiffRows.of_hunks}
use weaver::dumb {append_user, drive_loop}
use weaver::model {
    TuiModel, WeaverMsg, Booted, BootStage, on_event, init_tui_model, init_tui_model_with,
    Model.view, Model.scroll_step, Model.append_block, Model.append_lines,
    Model.pane_view, Model.pane_step, Model.refresh_rows,
    Model.prompt_box, Model.picker_height,
    Model.ctrl_c_hint, Model.ctrl_d_hint, Model.exit_hint,
    panel_height,
}
use weaver::ui::pane {
    PaneModel, PaneMsg, Pane.reset, Pane.end_drag, Pane.selecting,
    Pane.page_wanted, Pane.page_requested, Pane.page_loaded, Pane.page_failed,
}
use weaver::ui::rows {DisplayRow, Rows.of_line, Rows.widget, Rows.markdown_full, Rows.of_spans}
use weaver::logs {
    Logs.info, Logs.debug, Logs.warn, Logs.error, Logs.log_rss, Logs.sanitize,
    Logs.latest_path, Logs.phase_at,
}
use std::process {Process.quiet_terminal}
use weaver::title {Title.generate, Title.needed}
use weaver::subagent {Subagent.task_tool, Subagent.drain}
use weaver::instructions {Instructions.take_notes, Instructions.attaching}
use weaver::todo {TodoItem, TodoTool.impl, Todo.read, Todo.same}
use weaver::plan_tool {PlanTool.impl, PlanOrigin}
use weaver::skills {SkillTool.impl}
use weaver::plan_file {PlanEntry, PlanDoc, PlanRepo.list, PlanFile.day_of}
use weaver::procs {Procs.tail, Procs.kill, Procs.log_kill, Procs.log_exit, Procs.root, Procs.enforce_cap, Procs.max_log_bytes}
use weaver::format {format_elapsed}
use std::io {IO.current_time_nano}
use weaver::tasks {TaskEntry, TaskKind, Tasks.list, Tasks.visible, Tasks.line, Tasks.running_count, Tasks.running_ids, Tasks.exit_notes, Tasks.exited}
use weaver::store {
    Transcript, TranscriptPage, StoreState,
    Transcript.empty, Transcript.with_page, Transcript.next_block, Transcript.append, Transcript.drop_page,
    Store.read_page, Store.append_transcript, Store.record_turn, Store.record_output,
    Store.startup_transcript, Store.append_chunk, Store.discard_live,
    Store.append_history_note, Store.append_named, Store.write_named, Store.write_plan,
    Store.discard_named,
    SessionInfo, Store.list_sessions, Store.read_meta, Store.write_title, Store.derive_name,
    Store.derive_description, Store.scratch_of, TitleField, StoreMeta,
}
use weaver::shell_tool {WeaverShell.impl, WeaverShell.fg_path, WeaverShell.request_background}
use weaver::process_tools {ReadProcessTool.impl_with}
use std::concurrent::cancel {Cancel, Cancel.new, Cancel.fire, Cancel.as_stop}
use weaver::trust {
    TrustOutcome, TrustStart, TrustAsk, Trust.dialog_lines, Trust.dialog_view, Trust.accept, Trust.declined,
}
use weaver::inbox {Inbox.post, Inbox.take, Inbox.seam, Inbox.with_notes}
use weaver::bang {Bang.command, Bang.run, Bang.note, Bang.usage}
use weaver::overlay {
    OverlayState, Overlay.read, Overlay.reset, Overlay.ack, Overlay.begin, Overlay.finish, Overlay.should_ack,
    Overlay.monitor_open, Overlay.monitor_close, Overlay.wait_monitor,
}
use weaver::commands {TranscriptChange}
use shuttle::session {Session}
use weaver::theme {theme_split_lines, theme_line_style_with, theme_border_style_with}
use weaver::store {TLine, TLine.plain, TLine.user_line, Store.append_prompt, Store.read_prompts, Store.prompts_of_history}
use weaver::error {WeaverError, WeaverError.show, WeaverError.recoverable}
use std::concurrent::fiber {FiberError, FiberError.message}
use tui::core {Screen}
use tui::types {Event, Key, MouseEvent, MouseButton, TextSegment}
use tui::widget {SizedWidget}
use tui::text {Text.take_width, Text.width, Text.wrap_spans}
use tui::core {style_default}
use tui::clipboard {Clipboard.copy}
use tui::widgets::dialog {
    DialogModel, DialogOption, DialogStep, Dialog.make, Dialog.with_default, Dialog.with_notes, Dialog.with_multi, Dialog.note_text,
    Dialog.paint, Dialog.modal, Dialog.modal_healing, Dialog.modal_refresh, Dialog.option_count,
    Dialog.frame_width_for, Dialog.content_width,
}
use tui::terminal {
    Terminal.clear_screen, Terminal.cursor_move, Terminal.enter_raw_mode, Terminal.size,
}
use tui::tui {App, Cmd, run_app}
use tui::widgets::picker {PickerModel, PickerStep, Picker.make, Picker.update}
use weaver::ui::prompt {PromptMsg, Prompt.update, Prompt.text, Prompt.set_text, Prompt.clear, Prompt.submitted, Prompt.with_history, Prompt.selecting, Prompt.clear_selection, Prompt.box_contains}
use weaver::ui::banner {BannerMsg, Banner.shown, Banner.hidden, Banner.update, Banner.animating, Banner.subscriptions}
use tui::component {Subs, Subs.map, Subs.on_tick}
use weaver::ui::live {LiveMsg, Live.idle, Live.start, Live.update, Live.request_stop, Live.subscriptions, Live.write_usage, Live.store_usage}
use init::transformers {ResultT}
use std::path {Path, Path.file_name}
use json::json {Json, Json.to_string}
use std::list {List.intercalate}

// ── Tui.run: the tty probe and the App wiring ───────────────────────────

/// Probes `Terminal.enter_raw_mode` -- `false` when stdin is not a tty
/// (the native degrades instead of failing, `terminal.mo`'s own
/// contract), which doubles as the auto-detect `main.mo` needs: no
/// other terminal write happens before this check, so the caller can
/// fall back to `Dumb.run` cleanly. `true` runs the whole TUI to
/// completion (quit or EOF) before returning.
pub def Tui.run (log : Option Logger) (st : WeaverState) : IO Bool :=
    Tui.run_resumed log st Transcript.empty

/// The startup tail is loaded before `run_app` builds the model, so the
/// first frame already shows the previous session.
pub def Tui.run_resumed (log : Option Logger) (st : WeaverState) (tr : Transcript) : IO Bool := do {
    let is_tty <- Terminal.enter_raw_mode;
    if Bool.not is_tty
    then return false
    else do {
        let size <- Terminal.size;
        run_tui_with_size log st tr size
    }
}

def run_tui_with_size (log : Option Logger) (st : WeaverState) (tr : Transcript) (size : Pair I64 I64) : IO Bool :=
    match size {
        Pair.pair rows cols => do {
            let _ <- Overlay.reset st.store;
            // 100 ms: the tick is the spinner's frame clock AND the
            // async-turn poll cadence (a completed turn's result joins
            // the next batch within one tick); idle ticks with an
            // unchanged model are zero-diff draws. The tui default (-1)
            // stays untouched.
            // A resumed session's prompts seed Up's history.
            let older <- load_prompts st;
            let first <- if st.auto_start then AutoContinue.next st st.run else IO.pure Option.none;
            let m0 : TuiModel := init_tui_model_with log st rows cols tr;
            let start : TuiModel := { m0 with prompt := Prompt.with_history m0.prompt older, auto_start := first };
            let app : App TuiModel WeaverMsg :=
                App.app_ticked start on_event TuiApp.update Model.view 100
                    tick_redraw reads_input owns_screen;
            // Nothing but the frame may write to the terminal: weaver's own
            // stderr (a GC warning, a runtime diagnostic) and every helper
            // command's output go to the debug log while the TUI runs, and
            // helpers read /dev/null instead of the keyboard.
            let _ <- quiet_children log;
            let _ <- run_app app;
            let _ <- Process.quiet_terminal "";
            return true
        }
    }

/// The UI first, startup behind it: the placeholder state `st` (global
/// settings, no store, no tools, and no `Place.probe` behind it -- the working
/// directory is not needed to draw a box) is painted by `run_app`'s own first
/// frame, and the first tick starts `boot`, which settles trust and then runs
/// the whole of startup, writing its stage to `stage`. Nothing forks `git`
/// before that frame. False when stdin is not a terminal after all.
///
/// `t0` is the phase clock's baseline (`Logs.now_ms` at the top of `main`), so
/// the first frame's cost is measured from process start and not from whenever
/// this happened to be called. `answer` is the cell the loop fills with the
/// trust dialog's outcome; the fiber blocks on it.
pub def Tui.run_booting (log : Option Logger) (st : WeaverState) (boot : Unit -> IO (Result String Booted))
    (stage : Ref BootStage) (answer : Ref (Option TrustOutcome)) (t0 : I64) : IO Bool := do {
    let is_tty <- Terminal.enter_raw_mode;
    if Bool.not is_tty
    then return false
    else do {
        let size <- Terminal.size;
        run_booting_with_size log st boot stage answer t0 size
    }
}

def run_booting_with_size (log : Option Logger) (st : WeaverState) (boot : Unit -> IO (Result String Booted))
    (stage : Ref BootStage) (answer : Ref (Option TrustOutcome)) (t0 : I64) (size : Pair I64 I64) : IO Bool :=
    match size {
        Pair.pair rows cols => do {
            let _ <- Overlay.reset st.store;
            // The first frame's cost, measured from process start: this is
            // the moment the loading box becomes visible.
            let _ <- Logs.phase_at log "first_frame" t0;
            let m0 : TuiModel := init_tui_model_with log st rows cols Transcript.empty;
            let first : TuiModel := { m0 with booting := Option.some (BootStage.text BootStage.starting),
                boot_run := Option.some boot, boot_stage_ref := Option.some stage,
                boot_answer_ref := Option.some answer };
            let app : App TuiModel WeaverMsg :=
                App.app_ticked first on_event TuiApp.update Model.view 100
                    tick_redraw reads_input owns_screen;
            let _ <- quiet_children log;
            let _ <- run_app app;
            let _ <- Process.quiet_terminal "";
            return true
        }
    }

/// The boot fiber's last step: the real session's prompt history and
/// auto-start line, with its signal files reset (the placeholder had no
/// store), bundled for the `booted` message.
pub def Tui.booted (st : WeaverState) (tr : Transcript) (dispose : Unit -> IO Unit) : IO Booted := do {
    let _ <- Overlay.reset st.store;
    let older <- load_prompts st;
    let first <- if st.auto_start then AutoContinue.next st st.run else IO.pure Option.none;
    let b : Booted := { state := st, transcript := tr, older := older, first := first, dispose := dispose };
    IO.pure b
}

/// Where stderr and helper output go while the TUI owns the terminal: this
/// run's debug log, or /dev/null with logging off.
def quiet_children (log : Option Logger) : IO I64 := do {
    let p <- match log {
        Option.none => IO.pure Option.none,
        Option.some _ => Logs.latest_path,
    };
    let path : String := match p { Option.some x => x, Option.none => "/dev/null" };
    Process.quiet_terminal path
}

/// Draw a tick-only batch only when the spinner/banner moved, and never
/// while a dialog owns the terminal (`modal`).
pub def tick_redraw (m : TuiModel) : Bool :=
    // Every booting tick DOES have something new to draw: `Live.spinner_glyph`
    // advances every frame, so the box's spinner moves on each one. There is no
    // idle booting tick to skip -- the modal check is the only gate needed.
    Bool.or (Bool.or (Bool.and m.turn_pending (Bool.not m.modal)) (Banner.animating m.banner))
        (Bool.and (is_booting m) (Bool.not m.modal))

pub def is_booting (m : TuiModel) : Bool :=
    match m.booting { Option.some _ => true, Option.none => false }

/// The loop's paint gate: while a turn's dialog is open it owns the
/// screen, and this loop writes nothing -- not a message's diff, not a
/// resize's repaint (a focus change under a tiling window manager is
/// often a resize) -- so nothing lands in cells the dialog's own diff
/// would never repair. `overlay_open` folds before the ack and clears
/// only after the dialog's last paint.
pub def owns_screen (m : TuiModel) : Bool := Bool.not m.overlay_open

/// The loop's read gate: while a dialog is open, ack its ownership (only
/// now -- the poll has already marked the overlay open and this model's
/// last frame has drawn) and decline the read. Otherwise read normally.
def reads_input (m : TuiModel) : IO Bool := do {
    // Read the handshake FILE, not just the polled `overlay_open`: the
    // poll is a tick message, and a dialog must own stdin even on a loop
    // whose tick state is stale (the frame clock is not the authority on
    // who reads). Acking here is what `Overlay.begin` waits for.
    let ov <- Overlay.read m.state.store;
    let want : Bool := match ov {
        Option.some s => s.want,
        Option.none => m.overlay_open,
    };
    if want
    then do {
        // Ack only once the poll has folded the open (`overlay_open`, so
        // `modal` already stops tick draws): an ack before that let one
        // more spinner frame land on the dialog, in cells its own diff
        // never repairs.
        if Overlay.should_ack want m.overlay_open then Overlay.ack m.state.store else IO.pure unit;
        IO.pure false
    }
    else IO.pure true
}

// ── update ───────────────────────────────────────────────────────────────

/// The boot stage's arm, shared by the loop and the batch fold: `some` only
/// for `WeaverMsg.boot_stage`. Returns `Option` because an arm that produces a
/// whole `Pair` leaves the caller's command element type open (`expected ...
/// found Pair TuiModel B`); binding it first keeps every arm flat.
def boot_stage_update (m : TuiModel) (msg : WeaverMsg) : Option (Pair TuiModel (Cmd WeaverMsg)) :=
    match msg {
        WeaverMsg.boot_stage stage => Option.some (TuiApp.boot_stage_step m stage),
        _ => Option.none,
    }

/// Named `TuiApp.update`, not bare `update` -- a one-word generic name
/// is exactly the shape that collides across a whole-program check
/// (`Model.view` already did), so this one is qualified pre-emptively.
pub def TuiApp.update (m : TuiModel) (msg : WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    let stepped : Option (Pair TuiModel (Cmd WeaverMsg)) := boot_stage_update m msg in
    match stepped {
        Option.some r =>
            match r { Pair.pair m2 cmd => Pair.pair (Model.refresh_rows m2) cmd },
        Option.none => update_decided m msg,
    }

/// `TuiApp.update`'s ordinary path, once the boot stage is out of the way.
def update_decided (m : TuiModel) (msg : WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    let step := update_msg m msg in
    match step {
        Pair.pair m2 cmd =>
            // The debt waits while a dialog owns the screen: its clear
            // would erase the dialog, and this loop may not repaint it.
            if Bool.and m2.repaint_due (owns_screen m2)
            then match with_due_repaint cmd {
                Pair.pair paid c2 => Pair.pair (Model.refresh_rows { m2 with repaint_due := Bool.not paid }) c2,
            }
            else Pair.pair (Model.refresh_rows m2) cmd,
    }

/// A dialog close's repaint that a batch dropped is paid by the next
/// update: no command becomes the repaint itself, and a `perform` or
/// `inspect` (a tick's poll) clears the terminal before its own action and
/// forces the repaint. `true` when the clear is now attached; a fork, a
/// dispatch or a quit leave the debt to a later update.
def with_due_repaint (cmd : Cmd WeaverMsg) : Pair Bool (Cmd WeaverMsg) :=
    match cmd {
        Cmd.none => Pair.pair true repaint_cmd,
        Cmd.perform a => Pair.pair true (Cmd.perform (fn (u : Unit) => do { clear_terminal; a u })),
        Cmd.inspect a => Pair.pair true (Cmd.perform (fn (u : Unit) => do { clear_terminal; a u })),
        _ => Pair.pair false cmd,
    }

#[partial]
def update_msg (m : TuiModel) (msg : WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    match msg {
        WeaverMsg.key_event e => update_event m e,
        WeaverMsg.turn_result run lines delta last_context plan => turn_result_step m run lines delta last_context plan,
        WeaverMsg.auto_continue text => auto_continue_step m text,
        WeaverMsg.turn_failed run e => failure_step m run e,
        WeaverMsg.command_result effect => command_result_step m effect,
        WeaverMsg.quit => Pair.pair m Cmd.quit,
        WeaverMsg.command_failed e => failure_step m m.state.run e,
        WeaverMsg.page_loaded page => page_loaded_step m page,
        WeaverMsg.page_failed e => page_failed_step m e,
        WeaverMsg.transcript_reset tr => transcript_reset_step m tr,
        WeaverMsg.store_result e => store_result_step m e,
        // The plan dialog's "revise with a note" is a terminal outcome
        // too: the dialog closed, so the turn ends and the overlay must
        // be repainted away (leaving modal/turn_pending set used to
        // strand the app).
        WeaverMsg.submit st text => submit_line (set_state { m with plan_ready := false } st) text,
        WeaverMsg.input_set text =>
            let m2 : TuiModel := with_turn_end (fn (mm : TuiModel) =>
                { mm with prompt := Prompt.set_text mm.prompt text, banner := Banner.hidden }) m in
            Pair.pair m2 repaint_cmd,
        // The Esc request reached the signal file.
        WeaverMsg.stop_sent => Pair.pair m Cmd.none,
        // The background title call wrote (or skipped) the session's
        // name/description: already persisted, nothing to fold.
        WeaverMsg.title_result t => Pair.pair (TuiApp.title_step m t) draw_next,
        WeaverMsg.live lm => live_step m lm,
        WeaverMsg.banner bm => Pair.pair { m with banner := Banner.update m.banner bm } Cmd.none,
        WeaverMsg.overlay_polled ov => overlay_step m ov,
        WeaverMsg.todos_polled ts => todos_step m ts,
        WeaverMsg.tasks_polled ts => tasks_step m ts,
        WeaverMsg.monitor_closed notes => monitor_closed_step m notes,
        WeaverMsg.batch msgs => batch_step m msgs,
        WeaverMsg.repainted => Pair.pair { m with repaint_due := false } Cmd.none,
        WeaverMsg.side_closed => drain_btw m Cmd.none,
        WeaverMsg.btw_result q r => btw_result_step m q r,
        WeaverMsg.history_loaded ps => Pair.pair { m with prompt := Prompt.with_history m.prompt ps } Cmd.none,
        WeaverMsg.bang_echoed command => Pair.pair m (bang_run_cmd m.state.store command),
        WeaverMsg.bang_done command output => bang_done_step m command output,
        // Handled before this match by `TuiApp.update` (a direct message) and
        // `batch_go` (a polled one folded inside `WeaverMsg.batch`); kept so
        // the match stays exhaustive.
        WeaverMsg.boot_stage _ => Pair.pair m Cmd.none,
        WeaverMsg.trust_decided outcome => Pair.pair { m with repaint_due := true } (boot_answer_cmd m outcome),
        WeaverMsg.booted b => TuiApp.booted_step m b,
        WeaverMsg.boot_failed e => Pair.pair m (boot_failed_cmd m.state.colors e),
    }

// ── persistence commands ─────────────────────────────────────────────────

#[partial]
def plain_lines (ss : List String) : List TLine :=
    List.map TLine.plain ss

def append_block_at (m : TuiModel) (lines : List TLine) : Pair TuiModel (Pair I64 (List TLine)) :=
    let block : List TLine := Transcript.next_block m.pane.transcript lines in
    let start : I64 := m.pane.transcript.total in
    let m2 : TuiModel := Model.append_block m lines in
    Pair.pair m2 (Pair.pair start block)

/// A display block that lands outside a turn's own result (an exit note,
/// a queued line, the monitor's notes): it is written to the store too,
/// at its in-memory position, or the next turn's append finds the store
/// behind and persistence turns off ("transcript log out of sync").
/// Without a store, `fallback` is the command (a frame, when no key drew one).
def note_block (fallback : Cmd WeaverMsg) (m : TuiModel) (lines : List TLine) : Pair TuiModel (Cmd WeaverMsg) :=
    match append_block_at m lines {
        Pair.pair m2 at => match at {
            Pair.pair start block => match m2.state.store {
                Option.none => Pair.pair m2 fallback,
                Option.some s => Pair.pair m2 (Cmd.perform (fn (_ : Unit) => after_clear (record_note s start block))),
            },
        },
    }

def record_note (s : StoreState) (start : I64) (block : List TLine) : IO WeaverMsg := do {
    let r <- Store.append_transcript s.dir start block;
    IO.pure (WeaverMsg.store_result (warning_of r))
}

def warning_of (r : Result String Unit) : Option String :=
    match r {
        Result.err e => Option.some e,
        Result.ok _ => Option.none,
    }

/// An `inspect`: the write touches no terminal cell, and a `perform`
/// would force a blank-model repaint with nothing erased (stale cells).
pub def persist_block_cmd (store : Option StoreState) (start : I64) (block : List TLine) : Cmd WeaverMsg :=
    match store {
        Option.none => Cmd.none,
        Option.some s => Cmd.inspect (fn (_ : Unit) => do {
            let r <- Store.append_transcript s.dir start block;
            IO.pure (WeaverMsg.store_result (warning_of r))
        }),
    }

/// `live.txt` is the only copy of the streamed text until the turn's
/// block is written, so it is discarded ONLY after a successful write.
def discard_live_msg (s : StoreState) : IO WeaverMsg := do {
    let _ <- Store.discard_live s;
    IO.pure (WeaverMsg.store_result Option.none)
}

/// Clear the real screen after an action that wrote outside the frame
/// pipeline (the live progress row). The following forced repaint then
/// starts from a blank terminal instead of inheriting the fragment.
def clear_terminal : IO Unit := do {
    Terminal.clear_screen;
    Terminal.cursor_move 0 0
}

def after_clear (action : IO WeaverMsg) : IO WeaverMsg := do {
    let msg <- action;
    clear_terminal;
    IO.pure msg
}

def persist_turn_action (log : Option Logger) (s : StoreState) (run : RunState) (delta : List Message) (start : I64) (block : List TLine) : IO WeaverMsg :=
    after_clear (record_turn_action log s run delta start block)

def record_turn_action (log : Option Logger) (s : StoreState) (run : RunState) (delta : List Message) (start : I64) (block : List TLine) : IO WeaverMsg := do {
    let r <- Store.record_turn s run.session delta start block;
    match r {
        Result.err e => do {
            Logs.warn log (String.concat "ev=persist_error kind=transcript msg=" e);
            IO.pure (WeaverMsg.store_result (Option.some e))
        },
        Result.ok _ => discard_live_msg s,
    }
}

/// The dialog paints outside the frame pipeline, so the terminal is
/// erased after it: the forced repaint that follows a perform assumes a
/// blank screen.
def plan_prompt_cmd (st : WeaverState) : Cmd WeaverMsg :=
    Cmd.perform (fn (_ : Unit) => after_clear (plan_approval_step st))

def persist_turn_cmd (log : Option Logger) (store : Option StoreState) (run : RunState) (delta : List Message) (start : I64) (block : List TLine) (ready : Bool) (st : WeaverState) : Cmd WeaverMsg :=
    match store {
        Option.none => if ready then plan_prompt_cmd st else repaint_cmd,
        Option.some s => Cmd.perform (fn (_ : Unit) => persist_turn_action log s run delta start block),
    }

def persist_output_action (s : StoreState) (sess : Session) (start : I64) (block : List TLine) : IO WeaverMsg :=
    after_clear (record_output_action s sess start block)

def record_output_action (s : StoreState) (sess : Session) (start : I64) (block : List TLine) : IO WeaverMsg := do {
    let r <- Store.record_output s sess block start;
    match r {
        Result.err e => IO.pure (WeaverMsg.store_result (Option.some e)),
        Result.ok _ => discard_live_msg s,
    }
}

def persist_output_cmd (fallback : Cmd WeaverMsg) (store : Option StoreState) (start : I64) (block : List TLine) (sess : Session) : Cmd WeaverMsg :=
    match store {
        Option.none => fallback,
        Option.some s => Cmd.perform (fn (_ : Unit) => persist_output_action s sess start block),
    }

def turn_result_step (m : TuiModel) (run : RunState) (lines : List TLine) (delta : List Message) (last_context : I64) (plan : Option String) : Pair TuiModel (Cmd WeaverMsg) :=
    let plan_mode : Bool := mode_is_plan m.state.mode in
    let ready : Bool := Bool.and plan_mode (match plan { Option.some _ => true, Option.none => false }) in
    // A stopped turn keeps its partial block and carries one marker line.
    // It is display output, not history: the session's messages are the
    // ones the loop kept.
    let shown : List TLine :=
        if run.stopped then List.append lines [TLine.plain "[stopped]"] else lines in
    let notice : List TLine :=
        if Bool.and plan_mode (Bool.not ready)
        then [TLine.plain "[plan not ready -- ask for the plan, or /plan]"]
        else if ready then [TLine.plain "plan ready -- review it"] else List.empty in
    let st1 : WeaverState := { (m.state) with run := run, last_context := last_context, name := named m.state.name run } in
    let st2 : WeaverState := match plan {
        Option.none => st1,
        Option.some p => { st1 with plan := Option.some p },
    } in
    let with_run : TuiModel := set_state m st2 in
    let pair := append_block_at with_run (List.append shown notice) in
    match pair {
        Pair.pair m2 at => match at {
            Pair.pair start block =>
                let m3 : TuiModel := with_turn_end (fn (mm : TuiModel) => mm) m2 in
                let m4 : TuiModel := { m3 with plan_ready := ready, title_due := title_wanted st2 plan } in
                let store : Option StoreState := m4.state.store in
                if Bool.not (queued_waiting m4)
                then Pair.pair m4 (persist_turn_cmd m4.log store run delta start block ready m4.state)
                else match store {
                    Option.none => start_queued m4,
                    Option.some _ => Pair.pair { m4 with queued_ready := true } (persist_turn_cmd m4.log store run delta start block ready m4.state),
                },
        },
    }

/// A fresh session is named by its first message until a title or `/name`.
def named (name : Option String) (run : RunState) : Option String :=
    match name {
        Option.some _ => name,
        Option.none => Store.derive_name run.session,
    }

/// A fatal error: record it where `main` can read it after the app closes
/// (the model's state is gone by then) and quit. `Cmd.quit` cannot ride
/// with `Cmd.perform`, so the write posts `WeaverMsg.quit` when it lands.
def fatal_quit (m : TuiModel) (e : WeaverError) : Cmd WeaverMsg :=
    match m.state.fatal_out {
        Option.none => Cmd.quit,
        Option.some r => Cmd.perform (fn (_ : Unit) => do {
            let _ <- Ref.set r (Option.some e);
            IO.pure WeaverMsg.quit
        }),
    }

/// A failed turn or command: the error line lands, then the failure's one
/// classification decides. A fatal error records itself and quits.
def failure_step (m : TuiModel) (run : RunState) (e : WeaverError) : Pair TuiModel (Cmd WeaverMsg) :=
    let with_run : TuiModel := set_run m run in
    let pair := append_block_at with_run [error_line e] in
    match pair {
        Pair.pair m2 at => match at {
            Pair.pair start block =>
                if WeaverError.recoverable e
                then
                    let m3 : TuiModel := with_turn_end (fn (mm : TuiModel) => mm) m2 in
                    let store : Option StoreState := m3.state.store in
                    if Bool.not (queued_waiting m3)
                    then Pair.pair m3 (persist_output_cmd repaint_cmd store start block m3.state.run.session)
                    else match store {
                        Option.none => start_queued m3,
                        Option.some _ => Pair.pair { m3 with queued_ready := true } (persist_output_cmd repaint_cmd store start block m3.state.run.session),
                    }
                else
                    let m3 : TuiModel := with_turn_end (fn (mm : TuiModel) => mm) m2 in
                    let st2 : WeaverState := set_fatal m3.state e in
                    let m4 : TuiModel := set_state m3 st2 in
                    Pair.pair m4 (fatal_quit m4 e),
        },
    }

// ── transcript paging ────────────────────────────────────────────────────

/// The window after a scroll delta, plus a page load when the loaded top
/// is (nearly) on screen and older lines exist.
def scroll_with_pages (m : TuiModel) (delta : I64) : Pair TuiModel (Cmd WeaverMsg) :=
    maybe_page_cmd (with_streak_reset (fn (mm : TuiModel) => Model.scroll_step mm delta) m)

/// A pane message that may move the window, then any page it now wants.
def pane_paged_step (m : TuiModel) (msg : PaneMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    match Model.pane_step m msg {
        Pair.pair m2 _ => maybe_page_cmd (with_streak_reset (fn (mm : TuiModel) => mm) m2),
    }

def maybe_page_cmd (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    match m.state.store {
        Option.none => Pair.pair m Cmd.none,
        Option.some st => page_cmd_for m st,
    }

def page_cmd_for (m : TuiModel) (st : StoreState) : Pair TuiModel (Cmd WeaverMsg) :=
    match Pane.page_wanted (Model.pane_view m) m.pane {
        Option.none => Pair.pair m Cmd.none,
        Option.some req => match req {
            Pair.pair start count =>
                let m2 : TuiModel := { m with pane := Pane.page_requested m.pane } in
                // `perform` forces a full repaint, which is written as a
                // diff against a BLANK screen: without clearing the real
                // terminal first, every cell that becomes blank keeps its
                // old content (a paged scroll left stale fragments and
                // blank rows). Every other transcript-changing perform
                // goes through `after_clear` for the same reason.
                Pair.pair m2 (Cmd.perform (fn (_ : Unit) => after_clear (load_page st start count))),
        },
    }

def load_page (st : StoreState) (start : I64) (count : I64) : IO WeaverMsg := do {
    let r <- Store.read_page st.dir start count;
    match r {
        Result.err e => IO.pure (WeaverMsg.page_failed e),
        Result.ok p => IO.pure (WeaverMsg.page_loaded p),
    }
}

/// An older page landed; the next one is asked for unless the same page
/// came back (the store cannot cover the window: stop rather than
/// re-requesting it forever).
def page_loaded_step (m : TuiModel) (p : TranscriptPage) : Pair TuiModel (Cmd WeaverMsg) :=
    match Pane.page_loaded (Model.pane_view m) m.pane p {
        Pair.pair p2 progressed =>
            let m2 : TuiModel := { m with pane := p2 } in
            if progressed then maybe_page_cmd m2 else Pair.pair m2 Cmd.none,
    }

def page_failed_step (m : TuiModel) (e : String) : Pair TuiModel (Cmd WeaverMsg) :=
    Pair.pair (with_streak_reset (fn (mm : TuiModel) => { mm with pane := Pane.page_failed mm.pane e }) m) Cmd.none

def transcript_reset_step (m : TuiModel) (tr : Transcript) : Pair TuiModel (Cmd WeaverMsg) :=
    let m2 : TuiModel := { m with pane := Pane.reset m.pane tr, banner := Banner.shown,
        queued := List.empty, queued_ready := false, title_due := false } in
    maybe_page_cmd m2

/// A store write failure disables persistence for the rest of the run;
/// the session keeps working in memory.
def store_result_step (m : TuiModel) (e : Option String) : Pair TuiModel (Cmd WeaverMsg) :=
    match e {
        Option.none =>
            if m.plan_ready
            then Pair.pair { m with plan_ready := false } (plan_prompt_cmd m.state)
            else if m.queued_ready then start_queued m else Pair.pair m Cmd.none,
        Option.some msg =>
            let st0 : WeaverState := m.state in
            let st : WeaverState := { st0 with store := Option.none } in
            let line : String := String.concat "warning: transcript persistence disabled: " msg in
            let m2 : TuiModel := Model.append_lines { m with state := st } [TLine.plain line] in
            if m2.plan_ready
            then Pair.pair { m2 with plan_ready := false } (plan_prompt_cmd m2.state)
            else if m2.queued_ready then start_queued m2 else Pair.pair m2 (Cmd.none),
    }

/// A turn's or command's completion: the fold `f` runs, the streak
/// resets, and `turn_pending` clears -- the spinner stops.
def with_turn_end (f : TuiModel -> TuiModel) (m : TuiModel) : TuiModel :=
    let m2 : TuiModel := with_streak_reset f m in
    { m2 with turn_pending := false, live := Live.idle,
        pane := Pane.end_drag m2.pane, modal := false, overlay_open := false }

// ── subscriptions ────────────────────────────────────────────────────────

/// The dialog handshake is polled on EVERY tick, not only while a turn is
/// pending: a dialog opened by a fiber must be seen and acked even if the
/// model's own pending flag is stale. A running turn adds its live
/// display's spinner and polls.
pub def TuiApp.subscriptions (m : TuiModel) : Subs WeaverMsg :=
    let store : Option StoreState := m.state.store in
    let overlay : Subs WeaverMsg := Subs.poll 1 (fn (_ : Unit) => do {
        let ov <- Overlay.read store;
        IO.pure (WeaverMsg.overlay_polled ov)
    }) in
    let banner : Subs WeaverMsg := Subs.map WeaverMsg.banner (Banner.subscriptions m.banner) in
    // The todo list changes only through a turn's todo_write, a /clear or a
    // /resume: twice a second is plenty, and a small file.
    let todos : Subs WeaverMsg := Subs.poll 5 (fn (_ : Unit) => do {
        let ts <- Todo.read store;
        IO.pure (WeaverMsg.todos_polled ts)
    }) in
    // Background tasks: the footer count and exit notes, once a second.
    // The notes go to the turn's inbox here (the update is pure).
    let seen : List String := m.tasks_seen in
    let log : Option Logger := m.log in
    let tasks : Subs WeaverMsg := Subs.poll 10 (fn (_ : Unit) => do {
        // A task killed for flooding its log shows as exited below.
        let root <- Procs.root;
        let _ <- Procs.enforce_cap log root Procs.max_log_bytes;
        let ts <- Tasks.list store;
        let _ <- Inbox.post store (Tasks.exit_notes seen ts);
        let _ <- log_exits log (Tasks.exited seen ts);
        IO.pure (WeaverMsg.tasks_polled ts)
    }) in
    if m.turn_pending
    then Subs.batch [overlay, banner, todos, tasks, Subs.map WeaverMsg.live (Live.subscriptions store (WeaverShell.fg_path store) m.live)]
    else match boot_poll m {
        Option.some stage => Subs.batch [overlay, banner, stage],
        Option.none => Subs.batch [overlay, banner, todos, tasks],
    }

/// While booting, the stage line is polled from the boot fiber's ref
/// (todos and tasks have no store to read yet).
def boot_poll (m : TuiModel) : Option (Subs WeaverMsg) :=
    match m.booting {
        Option.none => Option.none,
        Option.some _ => match m.boot_stage_ref {
            Option.none => Option.none,
            Option.some r => Option.some (Subs.poll 2 (fn (_ : Unit) => do {
                let b <- Ref.get r;
                IO.pure (WeaverMsg.boot_stage b)
            })),
        },
    }

/// A polled todo list. Only a change refreshes the rows (the panel's
/// height moves the transcript's) and asks for a frame: a poll's message
/// alone draws none on an idle loop.
def todos_step (m : TuiModel) (ts : List TodoItem) : Pair TuiModel (Cmd WeaverMsg) :=
    if Todo.same m.todos ts then Pair.pair m Cmd.none
    else Pair.pair (Model.refresh_rows { m with todos := ts }) draw_next

/// Ctrl+T: fold the todo panel to its summary line, or open it again.
def toggle_todos (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    Pair.pair (with_streak_reset (fn (mm : TuiModel) => Model.refresh_rows { mm with todos_open := Bool.not mm.todos_open }) m) Cmd.none

/// Live messages count only while a turn runs: a poll that lands after
/// the turn folded must not resurrect its text.
def live_step (m : TuiModel) (msg : LiveMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    if m.turn_pending
    then Pair.pair { m with live := Live.update m.live msg } Cmd.none
    else Pair.pair m Cmd.none

/// The dialog handshake. Opening suppresses tick draws (modal); a new
/// close sequence clears it and returns the clear+repaint that erases the
/// dialog. A missing/garbled state file is a no-op (the startup reset
/// guarantees a valid one; a torn read must not drop ownership).
def overlay_step (m : TuiModel) (ov : Option OverlayState) : Pair TuiModel (Cmd WeaverMsg) :=
    match ov {
        Option.none => Pair.pair m Cmd.none,
        Option.some s =>
            if s.want
            then
                if m.overlay_open
                then Pair.pair m Cmd.none
                else Pair.pair { m with overlay_open := true, modal := true } Cmd.none
            else if Bool.or m.overlay_open (Bool.not (s.seq == m.dialog_seq))
            then
                let closed : TuiModel := { m with overlay_open := false, modal := false, dialog_seq := s.seq, repaint_due := true } in
                drain_btw closed repaint_cmd
            else Pair.pair m Cmd.none,
    }

/// Fold a batch in order. A fold returns one command, so the first
/// non-trivial one wins; subscription messages only ever produce one (the
/// overlay close's repaint).
#[partial]
def batch_step (m : TuiModel) (msgs : List WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    batch_go m msgs Cmd.none

#[partial]
def batch_go (m : TuiModel) (msgs : List WeaverMsg) (cmd : Cmd WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    match msgs {
        List.empty => Pair.pair m cmd,
        // A polled boot stage arrives inside the batch, so it must reach the
        // same lifted arm a direct `boot_stage` message does. `update_msg`
        // alone drops it (its own arm is inert).
        List.cons x rest =>
            let stepped : Option (Pair TuiModel (Cmd WeaverMsg)) := boot_stage_update m x in
            match stepped {
                Option.some r =>
                    match r { Pair.pair m2 c => batch_next (Pair.pair (Model.refresh_rows m2) c) rest cmd },
                Option.none => batch_next (update_msg m x) rest cmd,
            },
    }

#[partial]
def batch_next (step : Pair TuiModel (Cmd WeaverMsg)) (rest : List WeaverMsg) (cmd : Cmd WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    match step {
        Pair.pair m2 c => batch_go m2 rest (first_cmd cmd c),
    }

def first_cmd (a : Cmd WeaverMsg) (b : Cmd WeaverMsg) : Cmd WeaverMsg :=
    match a {
        Cmd.none => b,
        _ => a,
    }

/// The completion frame's repaint: a trivial `perform` forces the next
/// draw to repaint from blank (`step_cmd`'s force_repaint rule), which
/// cleans whatever the raw `TuiApp.progress` fragment wrote on the
/// transcript's last row mid-turn -- the sync loop's own
/// perform-enforced repaint, re-created at completion. The tick it
/// folds is a harmless no-op (`update_event` leaves an idle tick's
/// model untouched).
def repaint_cmd : Cmd WeaverMsg :=
    Cmd.perform (fn (_ : Unit) => do {
        clear_terminal;
        IO.pure WeaverMsg.repainted
    })

def command_result_step (m : TuiModel) (effect : Effect) : Pair TuiModel (Cmd WeaverMsg) :=
    match effect.transcript {
        TranscriptChange.keep => command_keep m effect,
        TranscriptChange.reset => command_reset m effect,
    }

/// A command that fetched a model list opens the picker. The picker
/// replaces the transcript for the command's output: the listing is not
/// appended, so dismissing the dialog leaves no wall of model names.
def open_picker_from (m : TuiModel) (models_opt : Option (List String)) : TuiModel :=
    match models_opt {
        Option.none => m,
        Option.some models => match models {
            List.empty => m,
            List.cons _ _ =>
                let current : String := m.state.run.session.config.model in
                let title : String := String.concat "Select a model — " m.state.provider in
                { m with picker := Option.some (Picker.make title models current) },
        },
    }

def command_keep (m : TuiModel) (effect : Effect) : Pair TuiModel (Cmd WeaverMsg) :=
    let with_state : TuiModel := set_state m effect.state in
    let opened : TuiModel := open_picker_from with_state effect.picker in
    match effect.picker {
        Option.some _ =>
            // The picker IS the output: appending the whole listing would
            // leave a wall of model names behind after the dialog is
            // dismissed. Esc then returns to the untouched transcript.
            let m2 : TuiModel := with_turn_end (fn (mm : TuiModel) => mm) opened in
            if effect.state.quit then Pair.pair m2 Cmd.quit else Pair.pair m2 repaint_cmd,
        Option.none => command_keep_append opened effect,
    }

def command_keep_append (m : TuiModel) (effect : Effect) : Pair TuiModel (Cmd WeaverMsg) :=
    let pair := append_block_at m (plain_lines (Diff.lines effect.output)) in
    match pair {
        Pair.pair m2 at => match at {
            Pair.pair start block =>
                let m3 : TuiModel := with_turn_end (fn (mm : TuiModel) => mm) m2 in
                if effect.state.quit then Pair.pair m3 Cmd.quit
                else
                    let store : Option StoreState := m3.state.store in
                    Pair.pair m3 (persist_output_cmd repaint_cmd store start block m3.state.run.session),
        },
    }

/// `/clear` and `/resume`: replace the window with the new session's
/// tail (plus the command's own line).
def command_reset (m : TuiModel) (effect : Effect) : Pair TuiModel (Cmd WeaverMsg) :=
    let with_state : TuiModel := set_state m effect.state in
    // A session switch drops instructions queued for the old session.
    let m1 : TuiModel := { with_state with queued := List.empty, queued_ready := false } in
    let m2 : TuiModel := with_turn_end (fn (mm : TuiModel) => mm) m1 in
    match m2.state.store {
        Option.none => reset_in_memory m2 effect.output,
        // `/resume`'s picker painted outside the frame pipeline, and the
        // overlay close's clearing repaint can lose `first_cmd` to this
        // perform when both fold in one batch: clear here too.
        Option.some st => Pair.pair m2 (Cmd.perform (fn (_ : Unit) => after_clear (reset_with_history m2.state st effect.output))),
    }

def reset_in_memory (m : TuiModel) (output : String) : Pair TuiModel (Cmd WeaverMsg) :=
    let tr : Transcript := Transcript.append Transcript.empty (plain_lines (theme_split_lines output)) in
    let m2 : TuiModel := { m with pane := Pane.reset m.pane tr } in
    Pair.pair m2 Cmd.none

/// The reset, plus the new session's prompts for Up (a `/resume` brings
/// its history back; a `/clear`'s new session has none, so the current
/// history stays).
def reset_with_history (state : WeaverState) (st : StoreState) (output : String) : IO WeaverMsg := do {
    let msg <- reset_action st output;
    let older <- load_prompts state;
    IO.pure (WeaverMsg.batch [msg, WeaverMsg.history_loaded older])
}

/// The session's recorded prompts, or, for a session that predates the
/// record, the user's texts from its history.
def load_prompts (st : WeaverState) : IO (List String) :=
    match st.store {
        Option.none => IO.pure (Store.prompts_of_history st.run.session.history),
        Option.some s => do {
            let ps <- Store.read_prompts s;
            if List.is_empty ps then IO.pure (Store.prompts_of_history st.run.session.history) else IO.pure ps
        },
    }

/// Record a submitted line for a later resume (no store: nothing to do).
def persist_prompt (store : Option StoreState) (text : String) : IO Unit :=
    match store {
        Option.none => IO.pure unit,
        Option.some s => Store.append_prompt s text,
    }

def reset_action (st : StoreState) (output : String) : IO WeaverMsg := do {
    let tr0 <- Store.startup_transcript st.dir;
    let total : I64 := tr0.total;
    let block : List TLine := Transcript.next_block tr0 (plain_lines (theme_split_lines output));
    let _ <- Store.append_transcript st.dir total block;
    IO.pure (WeaverMsg.transcript_reset (Transcript.append tr0 block))
}

#[partial]
def update_event (m : TuiModel) (e : Event) : Pair TuiModel (Cmd WeaverMsg) :=
    match e {
        Event.key k => update_key m k,
        Event.resize rows cols =>
            Pair.pair (with_streak_reset (fn (mm : TuiModel) => set_size mm rows cols) m) Cmd.none,
        Event.paste text =>
            if picker_open m
            then Pair.pair m Cmd.none
            else Pair.pair (with_streak_reset (fn (mm : TuiModel) => prompt_step mm (PromptMsg.paste text)) m) Cmd.none,
        Event.mouse me => update_mouse m me,
        // A regained focus repaints everything: whatever wrote to the
        // screen while the window was away is overwritten. Not a key, so
        // no streak reset.
        Event.focus_in => Pair.pair { m with repaint_due := true } Cmd.none,
        Event.focus_out => Pair.pair m Cmd.none,
        // The frame clock: each tick delivers what the subscriptions want
        // (the dialog handshake always; the banner sweep and a running
        // turn's live display while they animate). An idle tick folds to
        // an unchanged model (a zero-diff draw). Deliberately NO streak
        // reset -- ticks arrive every 100 ms and would make the
        // double-Ctrl-C/Ctrl-D gestures impossible.
        Event.tick =>
            let m2 : TuiModel := { m with frame := m.frame + 1 } in
            tick_step m2 (Subs.on_tick m2.frame (TuiApp.subscriptions m2) WeaverMsg.batch),
        _ => Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m) Cmd.none,
    }

/// While booting, the first tick starts the boot fiber and keeps the poll that
/// will deliver its stages (and its trust question); otherwise the auto-start
/// line or a due title fires here, once.
def boot_tick (m : TuiModel) (poll : Cmd WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    if is_booting m then boot_start_step m poll else start_auto m poll

/// Start the fiber once. `boot_run` is cleared so a second tick cannot start a
/// second one; the fiber's result arrives as `booted`/`boot_failed`.
def boot_start_step (m : TuiModel) (poll : Cmd WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    match m.boot_run {
        Option.none => Pair.pair m poll,
        Option.some run => Pair.pair { m with boot_run := Option.none } (boot_go_cmd run),
    }

def boot_go_cmd (run : Unit -> IO (Result String Booted)) : Cmd WeaverMsg :=
    Cmd.perform_async (fn (_ : Unit) => boot_go_action run)
        (fn (e : FiberError) => WeaverMsg.boot_failed (String.concat "startup failed: " (FiberError.message e)))

def boot_go_action (run : Unit -> IO (Result String Booted)) : IO WeaverMsg := do {
    let r <- run unit;
    IO.pure (match r {
        Result.ok b => WeaverMsg.booted b,
        Result.err e => WeaverMsg.boot_failed e,
    })
}

def start_auto (m : TuiModel) (poll : Cmd WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    match m.auto_start {
        Option.some text =>
            if Bool.or m.turn_pending (Bool.or m.overlay_open (Bool.or m.modal (queued_waiting m)))
            then Pair.pair { m with auto_start := Option.none } poll
            else submit_line { m with auto_start := Option.none } text,
        Option.none =>
            if m.title_due
            then Pair.pair { m with title_due := false } (title_cmd m)
            else Pair.pair m poll,
    }

/// A tick: fold the subscriptions' pure messages (the spinner frame) now,
/// then run their polls -- unless a session title is due, which forks
/// here instead (once), AFTER persistence and the plan dialog.
def tick_step (m : TuiModel) (due : Pair (List WeaverMsg) (Cmd WeaverMsg)) : Pair TuiModel (Cmd WeaverMsg) :=
    match due {
        Pair.pair msgs poll => match batch_step m msgs {
            Pair.pair m2 _ => boot_tick m2 poll,
        },
    }

/// The mouse's gestures: the wheel scrolls (three rows a notch), and a
/// left drag selects transcript text (the selection is highlighted while
/// dragging and copied through OSC 52 on release). Other buttons are
/// ignored.
def is_left (b : MouseButton) : Bool :=
    match b {
        MouseButton.left => true,
        _ => false,
    }

def update_mouse (m : TuiModel) (me : MouseEvent) : Pair TuiModel (Cmd WeaverMsg) :=
    if picker_open m
    then Pair.pair m Cmd.none
    else match me {
        MouseEvent.scroll_up _ _ => scroll_with_pages m wheel_step,
        MouseEvent.scroll_down _ _ => scroll_with_pages m (0 - wheel_step),
        MouseEvent.press btn r c =>
            if is_left btn
            then
                // An input-box press places the caret and starts an input
                // selection; anything else goes to the pane (the bar, or a
                // transcript selection) and drops the input highlight.
                if Prompt.box_contains (Model.prompt_box m) r c
                then
                    let m2 : TuiModel := prompt_step m (PromptMsg.press r c) in
                    Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) (pane_only m2 PaneMsg.clear_selection)) Cmd.none
                else pane_paged_step { m with prompt := Prompt.clear_selection m.prompt } (PaneMsg.press r c)
            else Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m) Cmd.none,
        MouseEvent.drag btn r c =>
            if Bool.and (is_left btn) (Prompt.selecting m.prompt)
            then Pair.pair (with_streak_reset (fn (mm : TuiModel) => prompt_step mm (PromptMsg.drag r c)) m) Cmd.none
            else if is_left btn
            then pane_paged_step m (PaneMsg.drag r c)
            else Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m) Cmd.none,
        MouseEvent.release btn r c =>
            if Bool.and (is_left btn) (Prompt.selecting m.prompt)
            then finish_input_selection_step m r c
            else if is_left btn
            then finish_selection_step m r c
            else Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m) Cmd.none,
    }

/// A pane message whose copied text (none for these) is not wanted.
def pane_only (m : TuiModel) (msg : PaneMsg) : TuiModel :=
    match Model.pane_step m msg {
        Pair.pair m2 _ => m2,
    }

/// The OSC 52 copy command. An `inspect`, not a `perform`: a perform
/// forces a repaint from a BLANK model without erasing the terminal, so
/// the de-highlighted cells that become plain spaces were never rewritten
/// and the selection stayed painted over the whitespace. The release
/// already dirtied the frame; the ordinary diff clears the highlight.
pub def clipboard_cmd (t : String) : Cmd WeaverMsg :=
    Cmd.inspect (fn (_ : Unit) => do {
        Clipboard.copy t;
        IO.pure (WeaverMsg.key_event Event.tick)
    })

/// End a drag: the release point is folded in one last time, the pane
/// drops the highlight, and a non-empty selection is copied (a perform,
/// so the forced repaint also repaints the de-highlighted row). A bar
/// drag just ends.
def finish_selection_step (m : TuiModel) (r : I64) (c : I64) : Pair TuiModel (Cmd WeaverMsg) :=
    match Model.pane_step m (PaneMsg.release r c) {
        Pair.pair m2 text => match text {
            Option.none => Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m2) Cmd.none,
            Option.some t => Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m2) (clipboard_cmd t),
        },
    }

/// The input-box twin: the release folds into the input selection, then a
/// non-empty drag copies through OSC 52.
def finish_input_selection_step (m : TuiModel) (r : I64) (c : I64) : Pair TuiModel (Cmd WeaverMsg) :=
    match Prompt.update (Model.prompt_box m) m.prompt (PromptMsg.release r c) {
        Pair.pair p2 text => let m2 : TuiModel := { m with prompt := p2 } in match text {
            Option.none => Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m2) Cmd.none,
            Option.some t => Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m2) (clipboard_cmd t),
        },
    }

def wheel_step : I64 := 3

def picker_open (m : TuiModel) : Bool :=
    match m.picker {
        Option.none => false,
        Option.some _ => true,
    }

/// While the model picker is open it owns the keys: the app loop still
/// reads stdin, so every key is routed here instead of the editor.
def update_key (m : TuiModel) (k : Key) : Pair TuiModel (Cmd WeaverMsg) :=
    match m.picker {
        Option.some p => picker_key m p k,
        Option.none => editor_key m k,
    }

def picker_close (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    let m2 : TuiModel := { m with picker := Option.none } in
    Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m2) repaint_cmd

/// Enter: set the chosen model and echo it through the command path,
/// which appends and persists the line and repaints (keeping the store
/// index in sync).
def picker_choose (m : TuiModel) (chosen : String) : Pair TuiModel (Cmd WeaverMsg) :=
    let st2 : WeaverState := Commands.set_model m.state chosen in
    let effect : Effect := Effect.ok st2 (String.concat "model: " chosen) in
    let m2 : TuiModel := { m with picker := Option.none } in
    command_result_step (with_streak_reset (fn (mm : TuiModel) => mm) m2) effect

def picker_key (m : TuiModel) (p : PickerModel) (k : Key) : Pair TuiModel (Cmd WeaverMsg) :=
    match Picker.update (Model.picker_height m) p k {
        PickerStep.stay p2 => Pair.pair (with_streak_reset (fn (mm : TuiModel) => { mm with picker := Option.some p2 }) m) Cmd.none,
        PickerStep.choose chosen => picker_choose m chosen,
        PickerStep.cancel => picker_close m,
    }

/// The editor's key map (the picker is closed).
def editor_key (m : TuiModel) (k : Key) : Pair TuiModel (Cmd WeaverMsg) :=
    match k {
        Key.tab => Pair.pair (with_streak_reset cycle_mode m) Cmd.none,
        Key.enter => enter_key m,
        // Shift+Enter inserts a newline instead of submitting. It reaches
        // the input as `Key.shift Key.enter` from the decoder (the
        // multiline handler in tui's input widget turns it into a `\n`),
        // and it survives here without a case of its own -- but the case
        // is written out because this is the binding users are told to
        // use, and a silent catch-all is how a binding gets lost.
        Key.shift k => Pair.pair (streak_reset_input m (Key.shift k)) Cmd.none,
        Key.up => Pair.pair (streak_reset_input m Key.up) Cmd.none,
        Key.down => Pair.pair (streak_reset_input m Key.down) Cmd.none,
        Key.page_up => scroll_with_pages m (page_step m),
        Key.page_down => scroll_with_pages m (0 - page_step m),
        Key.ctrl c =>
            if c == "c" then ctrl_c_step m
            else if c == "d" then ctrl_d_step m
            else if c == "o" then toggle_details m
            else if c == "t" then toggle_todos m
            else if c == "b" then background_key m
            else if c == "u" then scroll_with_pages m (half_page m)
            else Pair.pair (streak_reset_input m k) Cmd.none,
        Key.end => Pair.pair (with_streak_reset (fn (mm : TuiModel) => pane_only mm PaneMsg.repin) m) Cmd.none,
        // Home pins to the loaded top and keeps loading pages until the
        // transcript's first line is in memory (the pages land above a
        // bottom-anchored view, so each one is pinned in turn).
        Key.home => pane_paged_step m PaneMsg.top,
        Key.escape => escape_key m,
        _ => Pair.pair (streak_reset_input m k) Cmd.none,
    }

/// Ctrl+B: while a turn waits on a `shell` command, stop waiting and leave
/// the command running as a background task. A no-op otherwise.
def background_key (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    if m.turn_pending
    then Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m)
        (Cmd.inspect (background_cmd (WeaverShell.fg_path m.state.store)))
    else Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m) Cmd.none

def background_cmd (fg : Path) : Unit -> IO WeaverMsg :=
    fn (_ : Unit) => do {
        let _ <- WeaverShell.request_background fg;
        IO.pure WeaverMsg.stop_sent
    }

/// Note the running turn's token where Esc and the monitor fire it. The
/// turn's own `should_stop` seam reads the same token, so one `fire`
/// reaches the model call, the tools and (through the seam) subagents.
def set_cancel (slot : Option (Ref (Option Cancel))) (tok : Cancel) : IO Unit :=
    match slot {
        Option.none => IO.pure unit,
        Option.some r => Ref.set r (Option.some tok),
    }

/// Fire whatever token the running turn left; nothing when none is set.
/// (Split into helpers: a nested `match` inside a `do` does not parse.)
def fire_cancel (slot : Option (Ref (Option Cancel))) : IO Unit :=
    match slot {
        Option.none => IO.pure unit,
        Option.some r => fire_in r,
    }

def fire_in (r : Ref (Option Cancel)) : IO Unit := do {
    let cur <- Ref.get r;
    fire_token cur
}

def fire_token (cur : Option Cancel) : IO Unit :=
    match cur {
        Option.none => IO.pure unit,
        Option.some tok => Cancel.fire tok,
    }

/// The Esc stop request's IO: fire the running turn's token.
def stop_cmd (slot : Option (Ref (Option Cancel))) : Unit -> IO WeaverMsg :=
    fn (_ : Unit) => do {
        fire_cancel slot;
        IO.pure WeaverMsg.stop_sent
    }

/// Esc: clear an active selection first; otherwise, while a turn runs,
/// ask it to stop -- the fiber ends at its next model/tool boundary and
/// the live row says `stopping…` meanwhile.
def escape_key (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    if Prompt.selecting m.prompt
    then Pair.pair (with_streak_reset (fn (mm : TuiModel) => { mm with prompt := Prompt.clear_selection mm.prompt }) m) Cmd.none
    else if Pane.selecting m.pane
    then Pair.pair (with_streak_reset (fn (mm : TuiModel) => pane_only mm PaneMsg.clear_selection) m) Cmd.none
    else if Bool.and m.turn_pending (Bool.not m.live.stopping)
    then
        let m2 : TuiModel := { m with live := Live.request_stop m.live } in
        Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m2)
            (Cmd.inspect (stop_cmd m.state.cancel_slot))
    else Pair.pair (with_streak_reset (fn (mm : TuiModel) => mm) m) Cmd.none

/// A screenful of CONTENT rows: the panel minus the indicator row it
/// spends while scrolled.
def page_step (m : TuiModel) : I64 :=
    let h : I64 := panel_height m in
    if h < 2 then 1 else h - 1

/// The half-page scroll: half a screen, at least one row (Ctrl+U;
/// Ctrl+D is the exit gesture, PageDown still scrolls a screen).
def half_page (m : TuiModel) : I64 :=
    let h : I64 := page_step m in
    if h < 2 then 1 else h / 2

/// A key for the prompt (editing, or the up/down history walk).
def streak_reset_input (m : TuiModel) (k : Key) : TuiModel :=
    { (prompt_step m (PromptMsg.key k)) with ctrl_c_streak := 0, ctrl_d_streak := 0 }

/// Route one message to the prompt; a selection's copied text is dropped
/// here (only a mouse release produces one, and that path copies it).
def prompt_step (m : TuiModel) (msg : PromptMsg) : TuiModel :=
    match Prompt.update (Model.prompt_box m) m.prompt msg {
        Pair.pair p2 _ => { m with prompt := p2 },
    }

/// `with_streak_reset f m` = apply `f`, then zero both exit streaks.
def with_streak_reset (f : TuiModel -> TuiModel) (m : TuiModel) : TuiModel :=
    { (f m) with ctrl_c_streak := 0, ctrl_d_streak := 0 }

/// One Ctrl+C press: the first since the last other event appends a
/// hint line; the second CONSECUTIVE one quits through `run_app`'s own
/// exit -- `restore_terminal`, alt screen and raw mode both unwound.
/// Consecutive-event streak, not a timed window: a pure update has no
/// clock. Any other key or message zeroes the streak.
def ctrl_c_step (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    if m.ctrl_c_streak > 0
    then Pair.pair m Cmd.quit
    else
        let m1 : TuiModel := { m with ctrl_c_streak := 1, ctrl_d_streak := 0 } in
        exit_hint_step m1 Model.ctrl_c_hint

/// The Ctrl+D twin of `ctrl_c_step`: same streak rules, same hint, same
/// `Cmd.quit`. Ctrl+D replaces the old half-page scroll binding.
def ctrl_d_step (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    if m.ctrl_d_streak > 0
    then Pair.pair m Cmd.quit
    else
        let m1 : TuiModel := { m with ctrl_d_streak := 1, ctrl_c_streak := 0 } in
        exit_hint_step m1 Model.ctrl_d_hint

/// Append one exit hint and persist it unless a turn owns the store.
/// `m` already carries the armed streak. While startup runs the pane is not
/// drawn: the loading box shows the hint from the streak itself, so nothing
/// is appended (the booted transcript would drop the line anyway) -- but the
/// streak must survive `booted`, or a Ctrl+D during boot would be forgotten.
def exit_hint_step (m : TuiModel) (hint : String) : Pair TuiModel (Cmd WeaverMsg) :=
    if is_booting m then Pair.pair m Cmd.none else exit_hint_append m hint

def exit_hint_append (m : TuiModel) (hint : String) : Pair TuiModel (Cmd WeaverMsg) :=
    let start : I64 := m.pane.transcript.total in
    let m2 : TuiModel := Model.append_lines m [TLine.plain hint] in
    // While a turn runs its fiber owns the store: an inline append
    // would race the echoed prompt (and the shared index temp file),
    // so the hint stays in memory -- it is a UI line, not content.
    let cmd : Cmd WeaverMsg :=
        if m.turn_pending then Cmd.none else persist_block_cmd m2.state.store start [TLine.plain hint] in
    Pair.pair m2 cmd

/// Ctrl+O: show or hide the detail lines (tool output, completed
/// thinking). The rows key carries the flag, so `TuiApp.update`'s
/// `refresh_rows` rebuilds the window.
def toggle_details (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    Pair.pair (with_streak_reset (fn (mm : TuiModel) => pane_only mm PaneMsg.toggle_details) m) Cmd.none

def cycle_mode (m : TuiModel) : TuiModel :=
    let st2 : WeaverState := { (m.state) with mode := Mode.cycle m.state.mode } in
    set_state m st2

/// Enter with a non-empty line: echo it into the transcript right away
/// and clear the box, then `perform_async` the real work -- a model
/// turn or a slash command -- off the state as it was BEFORE this key,
/// which `run_submitted_line` closes over. The submit FORKS: the UI
/// keeps folding ticks (the spinner) while the turn runs on its fiber,
/// and `turn_pending` rides along so a second submit is refused until
/// the result folds back (turns are serial: one pending handle, one
/// consumer). A turn whose fiber never ran folds back as `turn_failed`,
/// so `turn_pending` clears the same way a failed turn's does.
def enter_key (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    let text : String := String.trim (Prompt.text m.prompt) in
    if String.is_empty text then Pair.pair m Cmd.none
    else if is_booting m then Pair.pair (TuiApp.boot_queue m text) Cmd.none
    else match Bang.command text {
        Option.some command => start_bang m text command,
        Option.none => enter_line m text,
    }

def enter_line (m : TuiModel) (text : String) : Pair TuiModel (Cmd WeaverMsg) :=
    if monitor_wanted text then open_monitor m
    else if Side.wanted (mode_is_plan m.state.mode) text then open_side m text
    else match Side.btw_question text {
        Option.some q => start_btw m text q,
        Option.none => if m.turn_pending then queue_line m text else submit_line m text,
    }

// -- startup behind the UI --
// The placeholder model boots: the first tick asks the trust question (a
// dialog) or takes the settled outcome, the rest of startup runs on a
// fiber, and `booted` swaps the real session in. Lines typed meanwhile
// queue and are sent once it is up.

/// A line typed while booting waits in the queue (the box counts it).
pub def TuiApp.boot_queue (m : TuiModel) (text : String) : TuiModel :=
    let queued : List String := List.append m.queued [text] in
    { (with_streak_reset (fn (mm : TuiModel) => { mm with prompt := Prompt.clear mm.prompt }) m) with queued := queued }

/// A polled boot stage: the box's line, and -- the one time it appears -- the
/// trust question. Only the loop may ask it (the dialog owns the terminal, the
/// loop owns stdin). `boot_asked` makes the ask happen once, even if the poll
/// lands twice on the same cell contents.
pub def TuiApp.boot_stage_step (m : TuiModel) (stage : BootStage) : Pair TuiModel (Cmd WeaverMsg) :=
    let line : String := BootStage.text stage in
    let shown : TuiModel := match m.booting {
        Option.none => m,
        Option.some old => if old == line then m else { m with booting := Option.some line },
    } in
    match BootStage.question stage {
        Option.none => Pair.pair shown Cmd.none,
        Option.some ask =>
            if m.boot_asked then Pair.pair shown Cmd.none
            else Pair.pair { shown with boot_asked := true } (trust_ask_cmd shown ask),
    }

/// The dialog's answer, handed to the blocked boot fiber through the answer
/// cell. The fiber is already running (it started on the first tick): it
/// published `BootStage.ask` and is polling that cell.
def boot_answer_cmd (m : TuiModel) (o : TrustOutcome) : Cmd WeaverMsg :=
    match m.boot_answer_ref {
        Option.none => Cmd.none,
        Option.some cell => Cmd.perform (fn (_ : Unit) => do {
            let _ <- Ref.set cell (Option.some o);
            IO.pure WeaverMsg.repainted
        }),
    }

/// The trust question as a dialog, opened when the fiber publishes it.
def trust_ask_cmd (m : TuiModel) (a : TrustAsk) : Cmd WeaverMsg :=
    Cmd.perform (fn (_ : Unit) => trust_dialog m.state.colors m.state.store a 3)

/// The trust question as a dialog: Trust (y), Don't trust (n, Esc), or
/// View the files (v), which shows them and asks again (up to `views`
/// times, as the line prompt does).
#[terminating]
def trust_dialog (colors : Bool) (store : Option StoreState) (a : TrustAsk) (views : I64) : IO WeaverMsg := do {
    let o0 : DialogOption := { label := "Trust this project", hint := "y", key := "y" };
    let o1 : DialogOption := { label := "Don't trust it (AGENTS.md and .weaver/config.toml ignored)",
        hint := "n", key := "n" };
    let o2 : DialogOption := { label := "View the files", hint := "v", key := "v" };
    let opts : List DialogOption := if I64.lt views 1 then [o0, o1] else [o0, o1, o2];
    let d : DialogModel := Dialog.make "Trust this project?" "" (Trust.dialog_lines a) opts;
    Overlay.monitor_open store;
    let pr <- main_loop_modal colors d;
    Overlay.monitor_close store;
    clear_terminal;
    match pr { Pair.pair _ step => trust_answered colors store a views step }
}

#[terminating]
def trust_answered (colors : Bool) (store : Option StoreState) (a : TrustAsk) (views : I64)
    (step : DialogStep) : IO WeaverMsg :=
    match step {
        DialogStep.choose i =>
            if i == 0 then trust_accepted a
            else if i == 2 then trust_view colors store a views
            else IO.pure (WeaverMsg.trust_decided Trust.declined),
        _ => IO.pure (WeaverMsg.trust_decided Trust.declined),
    }

def trust_accepted (a : TrustAsk) : IO WeaverMsg := do {
    let o <- Trust.accept a;
    IO.pure (WeaverMsg.trust_decided o)
}

#[terminating]
def trust_view (colors : Bool) (store : Option StoreState) (a : TrustAsk) (views : I64) : IO WeaverMsg := do {
    let close : DialogOption := { label := "Back to the question", hint := "Esc", key := "" };
    let d0 : DialogModel := Dialog.make "The project's files" "" (Trust.dialog_view a) [close];
    let d : DialogModel := { d0 with fullscreen := true, footer := "Enter/Esc back" };
    let _ <- main_loop_modal colors d;
    clear_terminal;
    trust_dialog colors store a (views - 1)
}

/// The real session replaces the placeholder: its state and transcript,
/// the prompt's history (the line being typed stays), the auto-start line,
/// and the queue, whose head starts now. An exit gesture armed during boot
/// carries over -- the boot box was showing its hint and the next press must
/// still quit -- and the hint moves into the transcript with it.
pub def TuiApp.booted_step (m : TuiModel) (b : Booted) : Pair TuiModel (Cmd WeaverMsg) :=
    let m0 : TuiModel := init_tui_model_with m.log b.state m.rows m.cols b.transcript in
    let m1 : TuiModel := { m0 with prompt := Prompt.with_history m.prompt b.older, auto_start := b.first,
        queued := m.queued, frame := m.frame, banner := m.banner, repaint_due := true,
        ctrl_c_streak := m.ctrl_c_streak, ctrl_d_streak := m.ctrl_d_streak } in
    let m2 : TuiModel := match Model.exit_hint m1 {
        Option.none => m1,
        Option.some hint => Model.append_lines m1 [TLine.plain hint],
    } in
    match m2.queued {
        List.empty => Pair.pair m2 repaint_cmd,
        List.cons text rest => enter_routed { m2 with queued := rest } text,
    }

/// A line typed during boot, replayed the way Enter routes it: `! cmd`,
/// side commands and `/btw` keep their own paths (a `! ls` must not reach
/// the model as text). Later queued lines wait for the turn as usual.
def enter_routed (m : TuiModel) (text : String) : Pair TuiModel (Cmd WeaverMsg) :=
    match Bang.command text {
        Option.some command => start_bang m text command,
        Option.none => enter_line m text,
    }

/// Startup failed: say why in a dialog, then quit (`main` repeats the
/// message on stderr and exits 1).
def boot_failed_cmd (colors : Bool) (e : String) : Cmd WeaverMsg :=
    Cmd.perform (fn (_ : Unit) => do {
        let o0 : DialogOption := { label := "Quit", hint := "Enter", key := "" };
        let d : DialogModel := Dialog.make "weaver could not start" "" (theme_split_lines e) [o0];
        let _ <- main_loop_modal colors d;
        clear_terminal;
        IO.pure WeaverMsg.quit
    })

// ── ! cmd ──────────────────────────────────────────────────────────────
// The user's own shell line runs now, beside a turn if one is running (no
// gate: the user typed it). Its echo is stored before it runs, by a plain
// perform like `note_block`'s, so it lands in order with the other blocks;
// the command then runs on a fiber, its output lands as a block when it
// exits, and its note waits in `shell_notes` for the next model line.

def start_bang (m : TuiModel) (text : String) (command : String) : Pair TuiModel (Cmd WeaverMsg) :=
    let cleared : TuiModel := with_streak_reset (fn (mm : TuiModel) => { mm with prompt := Prompt.submitted mm.prompt text }) m in
    if String.is_empty command then note_block Cmd.none cleared [TLine.plain Bang.usage]
    else
        let echo : List TLine := echo_lines text in
        let block : List TLine := Transcript.next_block cleared.pane.transcript echo in
        let start : I64 := cleared.pane.transcript.total in
        let store : Option StoreState := m.state.store in
        let m2 : TuiModel := Model.append_block cleared echo in
        Pair.pair m2 (Cmd.perform (fn (_ : Unit) => bang_echo store text start block command))

def bang_echo (store : Option StoreState) (text : String) (start : I64) (block : List TLine) (command : String)
    : IO WeaverMsg := do {
    persist_prompt store text;
    let _ <- append_echo store start block;
    IO.pure (WeaverMsg.bang_echoed command)
}

def bang_run_cmd (store : Option StoreState) (command : String) : Cmd WeaverMsg :=
    Cmd.perform_async
        (fn (_ : Unit) => do {
            let out <- Bang.run store command;
            IO.pure (WeaverMsg.bang_done command out)
        })
        (fn (e : FiberError) =>
            WeaverMsg.bang_done command (String.concat "! failed to start: " (FiberError.message e)))

/// Like `write_echo` but leaves the live block alone: a turn may be
/// streaming into it.
def append_echo (store : Option StoreState) (start : I64) (block : List TLine) : IO (Result String Unit) :=
    match store {
        Option.none => IO.pure (Result.ok unit),
        Option.some s => Store.append_transcript s.dir start block,
    }

def bang_done_step (m : TuiModel) (command : String) (output : String) : Pair TuiModel (Cmd WeaverMsg) :=
    let st : WeaverState := m.state in
    let st2 : WeaverState := { st with shell_notes := List.append st.shell_notes [Bang.note command output] } in
    let lines : List TLine := List.map TLine.plain (theme_split_lines (String.trim output)) in
    let shown : List TLine := if List.is_empty lines then [TLine.plain "(no output)"] else lines in
    note_block Cmd.none { m with state := st2 } shown

// ── side commands and /btw ─────────────────────────────────────────────
// Both run beside a turn: a side command on the main loop (a perform that
// owns the screen, like the /tasks monitor), a /btw question on its own
// fiber whose answer opens a dialog. Both hold the monitor lock while a
// dialog is up, so a turn's approval dialog waits for them.

/// Run a read-only command now and show its output in a dialog.
def open_side (m : TuiModel) (text : String) : Pair TuiModel (Cmd WeaverMsg) :=
    let cleared : TuiModel := with_streak_reset (fn (mm : TuiModel) => { mm with prompt := Prompt.submitted mm.prompt text }) m in
    Pair.pair cleared (Cmd.perform (fn (_ : Unit) => side_run m.state text))

def side_run (st : WeaverState) (text : String) : IO WeaverMsg := do {
    persist_prompt st.store text;
    Overlay.monitor_open st.store;
    let d <- side_dialog st text;
    let _ <- main_loop_modal st.colors d;
    Overlay.monitor_close st.store;
    clear_terminal;
    IO.pure WeaverMsg.side_closed
}

/// A dialog run from a perform on the main loop: the loop is blocked, so
/// there is no read-gate handshake (`dialog_run` would wait for an ack
/// that cannot come).
def main_loop_modal (colors : Bool) (d : DialogModel) : IO (Pair DialogModel DialogStep) := do {
    let memo <- Ref.new (Option.none : Option BodyMemo);
    let paint : Option Screen -> DialogModel -> IO (Pair Screen DialogModel) :=
        if d.markdown then paint_dialog_memo colors memo else paint_dialog colors;
    Dialog.modal paint d
}

def side_dialog (st : WeaverState) (text : String) : IO DialogModel :=
    if text == "/plan" then IO.pure (plan_view_dialog st)
    else do {
        let r <- Commands.dispatch text st;
        IO.pure (side_output_dialog text r)
    }

/// A command's output as a dialog body; a failure shows its message.
pub def side_output_dialog (text : String) (r : Result WeaverError Effect) : DialogModel :=
    let lines : List String := match r {
        Result.ok e => theme_split_lines e.output,
        Result.err e => List.cons (WeaverError.show e) List.empty,
    } in
    let o0 : DialogOption := { label := "Close", hint := "Esc", key := "" } in
    let d0 : DialogModel := Dialog.make text "" lines [o0] in
    let d : DialogModel := { d0 with fullscreen := Side.fullscreen lines, footer := "Enter/Esc close" } in
    d

/// Ask on a fiber; the turn, if one runs, keeps going.
def start_btw (m : TuiModel) (text : String) (q : String) : Pair TuiModel (Cmd WeaverMsg) :=
    let cleared : TuiModel := with_streak_reset (fn (mm : TuiModel) => { mm with prompt := Prompt.submitted mm.prompt text }) m in
    let cfg : ProviderConfig := m.state.run.session.config in
    let hist : List Message := m.state.run.session.history in
    Pair.pair cleared (Cmd.perform_async
        (fn (_ : Unit) => btw_action m.log m.state.store text cfg hist q)
        (fn (e : FiberError) => WeaverMsg.btw_result q (Result.err (FiberError.message e))))

def btw_action (log : Option Logger) (store : Option StoreState) (text : String) (cfg : ProviderConfig) (hist : List Message) (q : String) : IO WeaverMsg := do {
    persist_prompt store text;
    let r <- Btw.ask cfg hist q;
    let ok : String := match r { Result.ok _ => "1", Result.err _ => "0" };
    Logs.debug log (String.concat "ev=btw ok=" ok);
    IO.pure (WeaverMsg.btw_result q r)
}

/// An answer opens its dialog now, or waits while a turn's dialog owns
/// the screen (both would read stdin).
def btw_result_step (m : TuiModel) (q : String) (r : Result String String) : Pair TuiModel (Cmd WeaverMsg) :=
    let answer : String := match r {
        Result.ok a => a,
        Result.err e => String.concat "btw: no answer: " e,
    } in
    if Bool.or m.modal m.overlay_open
    then Pair.pair { m with btw_ready := List.append m.btw_ready [Pair.pair q answer] } Cmd.none
    else open_btw m q answer

/// Show the oldest parked answer, if any; otherwise `fallback`.
def drain_btw (m : TuiModel) (fallback : Cmd WeaverMsg) : Pair TuiModel (Cmd WeaverMsg) :=
    match m.btw_ready {
        List.empty => Pair.pair m fallback,
        List.cons p rest => match p {
            Pair.pair q a => open_btw { m with btw_ready := rest } q a,
        },
    }

/// The answer joins the transcript (the question visible, the answer a
/// detail block for Ctrl+O and a resume) and opens in a dialog.
def open_btw (m : TuiModel) (q : String) (answer : String) : Pair TuiModel (Cmd WeaverMsg) :=
    let lines : List TLine := List.cons (TLine.user_line (String.concat "btw: " q))
        (List.map TLine.detail_line (theme_split_lines answer)) in
    match append_block_at m lines {
        Pair.pair m2 at => match at {
            Pair.pair start block =>
                Pair.pair m2 (Cmd.perform (fn (_ : Unit) => btw_show m2.state q answer start block)),
        },
    }

def btw_show (st : WeaverState) (q : String) (answer : String) (start : I64) (block : List TLine) : IO WeaverMsg := do {
    Overlay.monitor_open st.store;
    let o0 : DialogOption := { label := "Close", hint := "Esc", key := "" };
    let d0 : DialogModel := Dialog.make "btw" q (theme_split_lines answer) [o0];
    let d : DialogModel := { d0 with markdown := true, fullscreen := true, footer := "PageUp/PageDown scroll -- Enter/Esc close" };
    let _ <- main_loop_modal st.colors d;
    Overlay.monitor_close st.store;
    clear_terminal;
    match st.store {
        Option.none => IO.pure WeaverMsg.side_closed,
        Option.some s => record_note s start block,
    }
}

/// Enter while a turn runs QUEUES the line instead of dropping it: the
/// head starts when the running turn's result folds in. The queue is
/// per-run UI state; its acknowledgement line is transcript like any
/// other, so it is persisted where it lands.
def queue_line (m : TuiModel) (text : String) : Pair TuiModel (Cmd WeaverMsg) :=
    let queued : List String := List.append m.queued (List.cons text List.empty) in
    let line : TLine := TLine.plain (String.concat "queued: " text) in
    let m1 : TuiModel := { (with_streak_reset (fn (mm : TuiModel) => { mm with prompt := Prompt.clear mm.prompt }) m) with queued := queued, auto_start := Option.none } in
    note_block Cmd.none m1 [line]

/// Are instructions waiting behind the running turn?
def queued_waiting (m : TuiModel) : Bool :=
    match m.queued {
        List.empty => false,
        List.cons _ _ => true,
    }

/// Start the queue's head as the next turn, if one is waiting.
#[partial]
def start_queued (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    match m.queued {
        List.empty => Pair.pair { m with queued_ready := false } Cmd.none,
        List.cons text rest => submit_line { m with queued := rest, queued_ready := false } text,
    }

/// Submit `text` as this turn's line: echo, history, and the async turn.
def submit_line (m : TuiModel) (text : String) : Pair TuiModel (Cmd WeaverMsg) :=
    // A model line takes the pending `! cmd` notes (they ride its message);
    // a slash line leaves them pending.
    let slash : Bool := String.starts_with "/" text in
    let st : WeaverState := if slash then { (m.state) with shell_notes := List.empty } else m.state in
    let echo : List TLine := echo_lines text in
    let block : List TLine := Transcript.next_block m.pane.transcript echo in
    let start : I64 := m.pane.transcript.total in
    let store : Option StoreState := m.state.store in
    let m1 : TuiModel := with_streak_reset
        (fn (mm : TuiModel) => Model.append_block { mm with prompt := Prompt.submitted mm.prompt text, auto_start := Option.none } echo) m in
    let p1 : PaneModel := m1.pane in
    let m2 : TuiModel :=
        { m1 with turn_pending := true, banner := Banner.hidden,
            state := if slash then m1.state else { (m1.state) with shell_notes := List.empty },
            live := Live.start (Option.some m.state.run.session.spent), pane := { p1 with scroll := 0 },
            modal := modal_command st text } in
    Pair.pair m2 (Cmd.perform_async
        (fn (_ : Unit) => do {
            persist_prompt store text;
            let _ <- write_echo store start block;
            run_submitted_line m.log st text
        })
        (turn_never_ran st.run))

/// `enter_key`'s fiber-error message: the turn never ran, so it fails
/// against the run state it started from. Classed `io`, which is
/// recoverable: a thread that could not be created is resource
/// exhaustion, and the next submit may well succeed.
def turn_never_ran (run : RunState) (e : FiberError) : WeaverMsg :=
    WeaverMsg.turn_failed run (WeaverError.io (FiberError.message e))

/// The submitted line's echo block is durable before the turn starts (it
/// rides the async action -- a pure update cannot write).
def write_echo (store : Option StoreState) (start : I64) (block : List TLine) : IO (Result String Unit) :=
    match store {
        Option.none => IO.pure (Result.ok unit),
        Option.some s => do {
            let _ <- Store.discard_live s;
            Store.append_transcript s.dir start block
        },
    }

/// A submitted line is echoed as its OWN lines, all tagged as the user's
/// role -- a multiline submit is one undivided block, styled cyan with no
/// prefix. The blank separator before the block (and the next one) is the
/// spacing that distinguishes turns.
#[partial]
def echo_lines (text : String) : List TLine :=
    List.map TLine.user_line (theme_split_lines text)

/// A state handed back by a fiber or a command replaces the model's, except
/// the pending `! cmd` notes: those live on the UI side (a `!` can finish
/// while the fiber runs), and only `submit_line` takes them.
def set_state (m : TuiModel) (st : WeaverState) : TuiModel :=
    { m with state := { st with shell_notes := m.state.shell_notes } }

def set_run (m : TuiModel) (run : RunState) : TuiModel :=
    set_state m { (m.state) with run := run }

def set_size (m : TuiModel) (rows : I64) (cols : I64) : TuiModel :=
    { m with rows := rows, cols := cols, pane := Pane.end_drag m.pane }

// ── run_submitted_line: the dumb-mode twin over WeaverMsg ───────────────

/// A submitted line, run to completion: a slash command through
/// `Commands.dispatch`, or one model turn through shuttle's indexed
/// loop -- mirroring `dumb.mo`'s `route`/`command_turn`/`model_turn`,
/// but folding a `WeaverMsg` back instead of writing through line
/// seams.
pub def run_submitted_line (log : Option Logger) (st : WeaverState) (text : String) : IO WeaverMsg := do {
    let t0 <- IO.current_time;
    let kind : String := if String.starts_with "/" text then "command" else "turn";
    Logs.info log (String.concat "ev=submit kind=" (String.concat kind
        (String.concat " bytes=" (I64.to_string (String.length text)))));
    Logs.log_rss log "submit";
    let msg <- dispatch_submitted log st text;
    let msg2 <- with_auto_continue st msg;
    let t1 <- IO.current_time;
    Logs.info log (String.concat "ev=submit_end elapsed_ms=" (I64.to_string (t1 - t0)));
    Logs.log_rss log "submit_end";
    Logs.info log (outcome_of msg);
    IO.pure msg2
}

def outcome_of (msg : WeaverMsg) : String :=
    match msg {
        WeaverMsg.turn_result run _ _ _ _ =>
            let reason : String := if run.stopped then "stopped" else "ok" in
            String.concat "ev=turn_end reason=" (String.concat reason (String.concat " turns=" (String.concat (I64.to_string run.session.turns)
                (String.concat " in=" (String.concat (I64.to_string run.session.spent.input_tokens)
                    (String.concat " out=" (I64.to_string run.session.spent.output_tokens))))))),
        WeaverMsg.turn_failed _ e => String.concat "ev=turn_error " (WeaverError.show e),
        WeaverMsg.command_result _ => "ev=command_end",
        WeaverMsg.command_failed e => String.concat "ev=command_error " (WeaverError.show e),
        _ => "ev=submit_other",
    }

/// `/permissions` in the TUI: the current grants and one row per revoke
/// action. Revoking is a normal command dispatch, so dumb mode and the
/// dialog share every semantic.
def permissions_dialog_step (st : WeaverState) : IO WeaverMsg := do {
    let gs <- Permissions.get st.grants;
    let o0 : DialogOption := { label := "Revoke all grants", hint := "", key := "" };
    let o1 : DialogOption := { label := "Revoke read grants", hint := "", key := "" };
    let o2 : DialogOption := { label := "Revoke write grants", hint := "", key := "" };
    let o3 : DialogOption := { label := "Revoke exec grants", hint := "", key := "" };
    let o4 : DialogOption := { label := "Revoke net grants", hint := "", key := "" };
    let o5 : DialogOption := { label := "Close", hint := "Esc", key := "" };
    let text : String := Permissions.render (Place.cwd_of st.place) (Mode.show st.mode) gs;
    let body : List String := theme_split_lines text;
    let opts : List DialogOption := List.cons o0 (List.cons o1 (List.cons o2 (List.cons o3 (List.cons o4 (List.cons o5 List.empty)))));
    let d : DialogModel := Dialog.make "Permissions" "session grants (cleared on /clear and /resume)" body opts;
    let pr <- dialog_run st.colors st.store d;
    let step : DialogStep := match pr { Pair.pair _ s => s };
    permissions_step_msg st step
}

def permissions_step_msg (st : WeaverState) (step : DialogStep) : IO WeaverMsg :=
    match step {
        DialogStep.choose i => permissions_choose i st,
        _ => IO.pure (WeaverMsg.command_result (Effect.ok st "permissions closed")),
    }

def permissions_choose (i : I64) (st : WeaverState) : IO WeaverMsg := do {
    let line : String :=
        if i == 0 then "/permissions revoke all"
        else if i == 1 then "/permissions revoke read"
        else if i == 2 then "/permissions revoke write"
        else if i == 3 then "/permissions revoke exec"
        else if i == 4 then "/permissions revoke net"
        else "";
    if String.is_empty line
    then return (WeaverMsg.command_result (Effect.ok st "permissions closed"))
    else do {
        let r0 <- Commands.dispatch line st;
        let r <- Commands.with_name r0;
        return (command_msg st r)
    }
}

/// `/settings` in the TUI: one row per setting -- Enter types a number
/// row's value in place, or cycles the mode and thinking rows -- then
/// Model/Provider and the two save targets. The dialog stays open across
/// edits, with the last result (or a rejected value's error) as its
/// subtitle, until Esc or an action closes it.
def settings_dialog_step (st : WeaverState) : IO WeaverMsg := do {
    let _ <- Overlay.begin st.store;
    let pr <- settings_loop st 0 "Enter edits or cycles -- Esc closes";
    Overlay.finish st.store;
    match pr { Pair.pair st2 action => settings_choose_action action st2 }
}

/// The setting rows as dialog options: a number row carries its value,
/// so Enter edits it; the other rows show theirs and Enter cycles them.
pub def TuiApp.settings_options (rows : List SettingRow) : List DialogOption :=
    List.map (fn (r : SettingRow) =>
        match r.kind {
            SettingKind.setting_number =>
                let o : DialogOption := { label := r.label, hint := "", key := "", value := Option.some r.value } in
                o,
            _ =>
                let o : DialogOption := { label := String.concat r.label (String.concat ": " r.value), hint := "Enter", key := "" } in
                o,
        }) rows

/// No provider action row: the body already shows `provider/model`, and a
/// row that only reprints the preset name kept the list one row too long
/// for the tail actions to fit an 80x24 screen.
def settings_actions : List DialogOption :=
    let a_model : DialogOption := { label := "Model... (opens the picker)", hint := "", key := "" } in
    let a_save_p : DialogOption := { label := "Save to project (.weaver/config.toml)", hint := "", key := "" } in
    let a_save_g : DialogOption := { label := "Save to global (~/.weaver/config.toml)", hint := "", key := "" } in
    let a_close : DialogOption := { label := "Close", hint := "Esc", key := "" } in
    [a_model, a_save_p, a_save_g, a_close]

/// One open of the dialog with `selected` highlighted and `status` as the
/// subtitle. Answers the edited state and the chosen action's index
/// (-1 = closed).
#[partial]
def settings_loop (st : WeaverState) (selected : I64) (status : String) : IO (Pair WeaverState I64) := do {
    let rows : List SettingRow := Commands.setting_rows st;
    let opts : List DialogOption := List.append (TuiApp.settings_options rows) settings_actions;
    let body : List String := [String.concat st.provider (String.concat "/" st.run.session.config.model)];
    let d : DialogModel := Dialog.with_default (Dialog.make "Settings" status body opts) selected;
    let pr <- Dialog.modal (paint_dialog st.colors) d;
    match pr { Pair.pair _ step => settings_step st (List.length rows) step }
}

#[partial]
def settings_step (st : WeaverState) (nrows : I64) (step : DialogStep) : IO (Pair WeaverState I64) :=
    match step {
        DialogStep.choose i =>
            if I64.lt i nrows
            then settings_applied st i (Commands.cycle_setting st (row_key_at i (Commands.setting_rows st)))
            else IO.pure (Pair.pair st (i - nrows)),
        DialogStep.submit i text =>
            settings_applied st i (Commands.apply_setting st (row_key_at i (Commands.setting_rows st)) (String.trim text)),
        _ => IO.pure (Pair.pair st (0 - 1)),
    }

/// Reopen on row `i` after an edit: the new state and its output line, or
/// the unchanged state and the error.
#[partial]
def settings_applied (st : WeaverState) (i : I64) (r : Result String (Pair WeaverState String)) : IO (Pair WeaverState I64) :=
    match r {
        Result.err e => settings_loop st i e,
        Result.ok pr => match pr { Pair.pair st2 out => settings_loop st2 i out },
    }

#[partial]
def row_key_at (i : I64) (rows : List SettingRow) : String :=
    match rows {
        List.empty => "",
        List.cons r rest => if I64.lt i 1 then r.key else row_key_at (i - 1) rest,
    }

def settings_choose_action (i : I64) (st : WeaverState) : IO WeaverMsg := do {
    let line : String :=
        if i == 0 then "/model"
        else if i == 1 then "/settings save project"
        else if i == 2 then "/settings save global"
        else "";
    if String.is_empty line
    then return (WeaverMsg.command_result (Effect.ok st "settings closed"))
    else do {
        let r0 <- Commands.dispatch line st;
        let r <- Commands.with_name r0;
        return (command_msg st r)
    }
}

def dispatch_submitted (log : Option Logger) (st : WeaverState) (text : String) : IO WeaverMsg :=
    if text == "/resume"
    then resume_dialog_step st
    else if text == "/plans"
    then plans_dialog_step st
    else if text == "/settings"
    then settings_dialog_step st
    else if text == "/permissions"
    then permissions_dialog_step st
    else if plan_dialog_wanted st text
    then plan_dialog_step st text
    else if String.starts_with "/" text
    then slash_step_tui log st text
    else model_step_tui log st text

/// A `/` line: a skill's `/<name>` runs a turn with its instructions;
/// anything else is a command.
def slash_step_tui (log : Option Logger) (st : WeaverState) (text : String) : IO WeaverMsg := do {
    let sk <- Commands.skill_turn st text;
    match sk {
        Option.none => command_step_tui st text,
        Option.some r => match r {
            Result.ok prompt => model_step_tui log st prompt,
            Result.err e => IO.pure (WeaverMsg.command_result (Effect.ok st (String.concat "skill: " e))),
        },
    }
}

def mode_is_plan (m : Mode) : Bool :=
    match m { Mode.plan => true, _ => false }

/// The auto-continue prompt: queue it silently behind the turn's store write.
/// `turn_result_step` already issued the persist command, and
/// `batch_step`'s "first non-none command wins" rule keeps it, so this
/// returns `Cmd.none`. The mode and queue are re-checked here: the user may
/// have switched mode or queued a line during the turn, and then the human
/// has taken control.
def auto_continue_step (m : TuiModel) (text : String) : Pair TuiModel (Cmd WeaverMsg) :=
    if Bool.not (Mode.is_auto m.state.mode) || queued_waiting m
    then Pair.pair m Cmd.none
    else Pair.pair { m with queued := List.append m.queued (List.cons text List.empty), queued_ready := true } Cmd.none

/// A turn result plus the auto-continue decision: the batch folds the result
/// first (persisting the turn) and then the continuation into the queue.
def line_opt (o : Option String) : List TLine :=
    match o { Option.none => List.empty, Option.some s => List.cons (TLine.plain s) List.empty }

def with_auto_continue (st : WeaverState) (msg : WeaverMsg) : IO WeaverMsg :=
    match msg {
        WeaverMsg.turn_result run lines delta last_context plan => do {
            let _ <- AutoContinue.clear_failures st;
            // A truncated/refused reply says so on its own block.
            let base : List TLine := List.append lines (line_opt (AutoContinue.finish_note run));
            let guarded <- AutoContinue.note_turn st run delta;
            match guarded {
                Option.some note =>
                    IO.pure (WeaverMsg.turn_result run (List.append base (line_opt (Option.some note))) delta last_context plan),
                Option.none => do {
                    let cont <- AutoContinue.next st run;
                    match cont {
                        Option.some text =>
                            IO.pure (WeaverMsg.batch [
                                WeaverMsg.turn_result run (List.append base (line_opt (Option.some "[auto] continuing the plan"))) delta last_context plan,
                                WeaverMsg.auto_continue text]),
                        Option.none => with_budget_note st (WeaverMsg.turn_result run base delta last_context plan) run base delta last_context plan,
                    }
                },
            }
        },
        WeaverMsg.turn_failed run e => with_failure_retry st msg run e,
        _ => IO.pure msg,
    }

/// The turn chain ended: append the budget note to the turn's own block
/// (one persistence command; a second would be dropped by batch_step).
def with_budget_note (st : WeaverState) (msg : WeaverMsg) (run : RunState) (lines : List TLine) (delta : List Message) (last_context : I64) (plan : Option String) : IO WeaverMsg := do {
    let note <- AutoContinue.budget_note st run;
    let stall <- AutoContinue.stall_note st;
    let extra : List TLine := List.append (line_opt note) (line_opt stall);
    if List.is_empty extra
    then IO.pure msg
    else IO.pure (WeaverMsg.turn_result run (List.append lines extra) delta last_context plan)
}

/// A recoverable failed turn in auto-with-plan retries the plan's next
/// step a bounded number of times; fatal classes pass unchanged.
def with_failure_retry (st : WeaverState) (msg : WeaverMsg) (run : RunState) (e : WeaverError) : IO WeaverMsg :=
    if Bool.not (WeaverError.recoverable e)
    then IO.pure msg
    else do {
        let cont <- AutoContinue.next st run;
        match cont {
            Option.none => IO.pure msg,
            Option.some text => retry_queued st msg text,
        }
    }

def retry_queued (st : WeaverState) (msg : WeaverMsg) (text : String) : IO WeaverMsg := do {
    let n <- AutoContinue.record_failure st;
    match n {
        Option.some k =>
            if I64.gt k AutoContinue.max_failures
            then IO.pure msg
            else IO.pure (WeaverMsg.batch [msg, WeaverMsg.auto_continue text]),
        Option.none => IO.pure msg,
    }
}

/// `/plan` opens the review dialog in plan mode and a read-only view
/// outside it. `/plan approve …` stays a plain command (a deliberate
/// direct path); only the exact command is intercepted.
def plan_dialog_wanted (st : WeaverState) (text : String) : Bool :=
    text == "/plan"

/// Commands that open a modal dialog on this turn's fiber: the main
/// loop must not read stdin while one runs (`enter_key` suppresses tick
/// redraws through the same flag). Exact matches only; subcommands such
/// as `/resume <id>` and `/settings save` stay plain commands.
def modal_command (st : WeaverState) (text : String) : Bool :=
    Bool.or (plan_dialog_wanted st text)
        (Bool.or (text == "/settings")
            (Bool.or (text == "/permissions") (Bool.or (text == "/resume") (text == "/plans"))))

def command_step_tui (st : WeaverState) (line : String) : IO WeaverMsg := do {
    let r0 <- Commands.dispatch line st;
    let r <- Commands.with_name r0;
    return (command_msg st r)
}

/// A failed command folds the same styled-later error entry a failed
/// turn does (one render point, `WeaverError.show`); the state stands
/// untouched -- the session is intact. A successful command is the
/// effect the update folds as before.
def command_msg (st : WeaverState) (r : Result WeaverError Effect) : WeaverMsg :=
    match r {
        Result.err e => WeaverMsg.command_failed e,
        Result.ok e => WeaverMsg.command_result e,
    }

def model_step_tui (log : Option Logger) (st : WeaverState) (text : String) : IO WeaverMsg :=
    if st.run.turns_left < 1
    then IO.pure (WeaverMsg.turn_result st.run [TLine.plain "turn budget spent -- raise it with /budget <n>, or /clear"] List.empty st.last_context Option.none)
    else drive_turn_tui log st text

def drive_turn_tui (log : Option Logger) (st : WeaverState) (text : String) : IO WeaverMsg := do {
    // Autocompact before the user message lands: the post-turn deltas
    // assume append-only history, so compaction cannot happen mid-turn.
    let ac <- Commands.autocompact st;
    match ac {
        Pair.pair st2 note => do {
            let before : I64 := list_msg_length st2.run.session.history;
            // The live row's baseline: the file carries cumulative spend,
            // and the live display's `base` is the submit-time total.
            Live.store_usage st2.store st2.run.session.spent;
            // The live row reads the cumulative file; the tracker answers
            // the one number autocompact needs -- the LAST call's prompt
            // (the turn's summed delta overstates it per tool call).
            let tracker <- UsageTracker.start st2.run.session.spent;
            let live_seam : Usage -> IO Unit := Live.write_usage log st2.store;
            let on_u : Usage -> IO Unit := fn (u : Usage) => do {
                let _ <- live_seam u;
                UsageTracker.silent tracker u
            };
            // Exit notes no tool boundary took, and changes to the loaded
            // AGENTS.md files, ride the typed line.
            let notes <- Inbox.take st2.store;
            let instr <- Instructions.take_notes st2.instr_seen;
            let spend <- Ref.new usage_zero;
            let line_text : String := Inbox.with_notes (List.append (List.append instr notes) st2.shell_notes) text;
            let first <- ResultT.run (drive_tui log st2 line_text on_u spend);
            // A provider 400 that names a lower output limit re-clamps and
            // retries ONCE, exactly as dumb mode does; the note rides the
            // transcript with the turn.
            let retried <- retry_clamped_tui log st2 line_text on_u spend first;
            let r : Result WeaverError RunState := match retried { Pair.pair res _ => res };
            let clamp_note : Option String := match retried { Pair.pair _ n => n };
            let last <- UsageTracker.last tracker;
            let last_context : I64 := match r {
                Result.err _ => st2.last_context,
                Result.ok run2 => Commands.turn_context st2.run.session.spent last run2,
            };
            // A plan-mode turn's text is captured and persisted here, as
            // dumb mode does: `turn_result_of` must get it at the call,
            // or it returns a partial application (the checker does not
            // reject an under-applied constructor/def in value position).
            let plan : Option String := Commands.plan_after_turn st2 before r;
            let stored <- Commands.store_turn_plan st2 plan;
            return (turn_result_of st2 before (Commands.join_notes (Commands.join_notes note stored) clamp_note) r last_context plan)
        }
    }
}

/// dumb mode's one-shot re-clamp, for the TUI's driver: a provider 400
/// that names a max_tokens limit lowers the session's budget and retries
/// the turn once, from the PRE-turn state (the failed attempt's state is
/// gone, and the user message was never persisted). The note travels back
/// with the result so the transcript says what happened.
def retry_clamped_tui (log : Option Logger) (st : WeaverState) (text : String) (on_u : Usage -> IO Unit) (spend : Ref Usage) (r : Result WeaverError RunState) : IO (Pair (Result WeaverError RunState) (Option String)) :=
    match r {
        Result.ok _ => IO.pure (Pair.pair r Option.none),
        Result.err e =>
            match Weaver.max_tokens_reclamp st.run.session.config (WeaverError.show e) {
                Option.none => IO.pure (Pair.pair r Option.none),
                Option.some pr => match pr {
                    Pair.pair n note => do {
                        let st2 : WeaverState := set_max_tokens st n;
                        let r2 <- ResultT.run (drive_tui log st2 text on_u spend);
                        IO.pure (Pair.pair r2 (Option.some note))
                    },
                },
            },
    }

def turn_result_of (st : WeaverState) (before : I64) (note : Option String) (r : Result WeaverError RunState) (last_context : I64) (plan : Option String) : WeaverMsg :=
    match r {
        Result.err e => WeaverMsg.turn_failed st.run e,
        Result.ok run2 =>
            let delta : List Message := drop_n_messages before run2.session.history in
            let render : List Message := drop_n_messages 1 delta in
            let lines : List TLine := transcript_lines_of_messages render in
            let with_note : List TLine := match note {
                Option.none => lines,
                Option.some text => List.append (plain_lines (theme_split_lines text)) lines,
            } in
            WeaverMsg.turn_result run2 with_note delta last_context plan,
    }

/// The transcript's error entry: the one render point does the prose,
/// the entry is a transcript line Phase 11's palette will color.
def error_line (e : WeaverError) : TLine :=
    TLine.plain (String.concat "error: " (WeaverError.show e))

// ── the `ask` tool's dialog seam ────────────────────────────────────────

#[partial]
def ask_option_rows_go (os : List AskOption) (acc : List DialogOption) : List DialogOption :=
    match os {
        List.empty => List.reverse acc,
        List.cons o rest =>
            let d : DialogOption := { label := o.label, hint := o.description, key := "", value := Option.none } in
            ask_option_rows_go rest (List.cons d acc),
    }

def ask_other_option : DialogOption :=
    let d : DialogOption := { label := "Other (type an answer)", hint := "", key := "", value := Option.some "" } in
    d

def ask_dialog_options (spec : AskSpec) : List DialogOption :=
    let base : List DialogOption := ask_option_rows_go spec.options List.empty in
    if Bool.and spec.allow_other (Bool.not spec.multi)
    then List.append base (List.cons ask_other_option List.empty)
    else base

def ask_reply_picked (picked : List I64) (note : String) : AskReply :=
    let r : AskReply := { picked := picked, other := note, cancelled := false, auto := false } in
    r

def ask_reply_other (text : String) : AskReply :=
    let r : AskReply := { picked := List.empty, other := text, cancelled := false, auto := false } in
    r

def ask_reply_of (final : DialogModel) (step : DialogStep) : AskReply :=
    let note : String := Dialog.note_text final in
    match step {
        DialogStep.choose i => ask_reply_picked (List.cons i List.empty) note,
        DialogStep.choose_many is => ask_reply_picked is note,
        DialogStep.submit _ text => ask_reply_other text,
        _ => AskTool.cancelled_reply,
    }

/// The dialog: the question as the body, the options as rows (plus an
/// editable "Other" in single mode; in multi mode the note field is the
/// free-text answer).
def ask_dialog (colors : Bool) (store : Option StoreState) (spec : AskSpec) : IO AskReply := do {
    let body : List String := List.cons spec.question (List.cons "" List.empty);
    let subtitle : String := if spec.multi then "choose one or more -- Space toggles" else "choose one";
    let d0 : DialogModel := Dialog.make "Question" subtitle body (ask_dialog_options spec);
    let d1 : DialogModel := Dialog.with_notes d0;
    let d : DialogModel := if spec.multi then Dialog.with_multi d1 else d1;
    let pr <- dialog_run colors store d;
    match pr {
        Pair.pair final step => IO.pure (ask_reply_of final step),
    }
}

def ask_seam (colors : Bool) (store : Option StoreState) : AskSeam :=
    let s : AskSeam := { ask := fn (spec : AskSpec) => ask_dialog colors store spec } in
    s

/// Rebuild the turn's `Gate` from `Gate.weaver_tui` (instead of
/// `Gate.weaver`) and swap the emit seam to `TuiApp.progress` (NOT
/// dumb's `stdout_write`: a perform-time raw write lands on the alt
/// screen mid-frame -- the recorded UI-repair finding). Drive the loop
/// -- `append_user`/`drive_loop` are `dumb.mo`'s own halves, reused
/// as-is (Phase 9: `drive_loop` is already `ResultT WeaverError IO`).
def drive_tui (log : Option Logger) (st : WeaverState) (text : String) (on_usage : Usage -> IO Unit) (spend : Ref Usage) : ResultT WeaverError IO RunState :=
    ResultT.mk (do {
        // One token per attempt: Esc fires it, the loop's seam reads it, and
        // a retry after a re-clamp gets a token of its own.
        let tok <- Cancel.new;
        let _ <- set_cancel st.cancel_slot tok;
        let stop : Unit -> IO Bool := Cancel.as_stop tok;
        let with_task : RunState := { (st.run) with reg := Instructions.attaching st.instr_seen st.place st.trusted
            (ToolRegistry.register (SkillTool.impl st.skills) (ToolRegistry.register (AskTool.impl st.mode (Option.some (ask_seam st.colors st.store))) (ToolRegistry.register (PlanTool.impl st.store st.plan_repo (Place.cwd_of st.place) (Option.some (tui_plan_origin st))) (ToolRegistry.register (TodoTool.impl st.store)
                (ToolRegistry.register (WeaverShell.impl log stop st.store)
                    (ToolRegistry.register (ReadProcessTool.impl_with stop)
                        (ToolRegistry.register (Subagent.task_tool st.run.session.config st.instructions log st.store stop spend) st.run.reg))))))) };
        let ctx <- auto_ctx log st text;
        // Phase 7: the Gate is built by the UI seam and read back out of the
        // mounted `approver` service -- the mount site a plugin will shadow.
        let policy_gate : Gate := Gate.weaver_tui log st.mode st.colors st.store st.grants (Place.cwd_of st.place) ctx;
        let approver : Service ApproverConfig := Approver.linear policy_gate;
        let gated : RunState := { with_task with gate := Approver.gate approver,
            emit := progress_live log st.store, on_usage := on_usage,
            should_stop := stop, inbox := Inbox.seam st.store, side_spend := Subagent.drain spend, stopped := false,
            send_history := Commands.send_history_for st, output_ceiling := Commands.output_ceiling_for st,
            continue_cutoffs := Commands.cutoff_continues };
        let ready : RunState := append_user gated text;
        ResultT.run (drive_loop ready)
    })

/// The `plan` tool's writer/project, taken from the live state: the model
/// the session is actually talking to and the project it is attached to.
/// The project a plan draft belongs to (the repo the session is attached to).
def plan_project_of (st : WeaverState) : String :=
    project_at st.place

def project_at (place : Option SessionPlace) : String :=
    match place {
        Option.none => "",
        Option.some p => Path.to_string p.repo,
    }

def tui_plan_origin (st : WeaverState) : PlanOrigin :=
    origin_for st

def origin_for (st : WeaverState) : PlanOrigin :=
    make_origin st.run.session.config.model (plan_project_of st)

def make_origin (model : String) (project : String) : PlanOrigin :=
    let o : PlanOrigin := { model := model, project := project } in
    o

/// Persist every streamed fragment (live.txt). The terminal no longer
/// gets a raw preview: the live thinking row under the prompt is the
/// mid-turn display, and the turn's real block lands at completion.
def progress_live (log : Option Logger) (store : Option StoreState) (frag : String) : IO Unit :=
    if String.starts_with "retrying" frag
    then Logs.warn log (String.concat "ev=provider_retry " frag)
    else if String.starts_with "\u{1}toolerror\u{2}" frag
    then log_tool_error log frag
    else if String.starts_with "\u{1}activity\u{2}" frag
    then activity_step log store frag
    else if String.starts_with "\u{1}thinking\u{2}" frag
    then append_thinking store frag
    else persist_chunk store frag

/// Split at the first 0x02: the tool-error fragment's name/message pair.
#[partial]
def split_sep (bs : List U8) (acc : List U8) : Pair String String :=
    match bs {
        List.empty => Pair.pair (String.from_list (List.reverse acc)) "",
        List.cons b rest =>
            if U8.beq b 2u8
            then Pair.pair (String.from_list (List.reverse acc)) (String.from_list rest)
            else split_sep rest (List.cons b acc),
    }

pub def tool_error_payload (frag : String) : Option (Pair String String) :=
    let head : String := "\u{1}toolerror\u{2}" in
    if String.starts_with head frag
    then Option.some (split_sep (String.to_list (String.drop (String.length head) frag)) List.empty)
    else Option.none

/// A failed tool's name and error text at warn/error level (2 KB cap; no
/// file contents beyond what the tool itself returned as an error).
def log_tool_error (log : Option Logger) (frag : String) : IO Unit :=
    match tool_error_payload frag {
        Option.none => IO.pure unit,
        Option.some pr => match pr {
            Pair.pair name msg =>
                Logs.error log (String.concat "ev=tool_error name=" (String.concat name (String.concat " msg=" msg))),
        },
    }

/// The tool name in an activity fragment of `phase` (`start`/`end`), or
/// none for any other payload.
pub def activity_name (frag : String) (phase : String) : Option String :=
    let head : String := "\u{1}activity\u{2}" ++ phase ++ "\u{2}" in
    if String.starts_with head frag
    then Option.some (String.drop (String.length head) frag)
    else Option.none

/// Record a tool's phase at info. The crash detector can only report the
/// log's LAST line, so this is what makes it name the tool instead of just
/// the submit when a turn dies mid-dispatch.
def log_activity (log : Option Logger) (frag : String) : IO Unit :=
    match activity_name frag "start" {
        Option.some name => Logs.info log ("ev=tool_start name=" ++ name),
        Option.none => match activity_name frag "end" {
            Option.some name => Logs.info log ("ev=tool_end name=" ++ name),
            Option.none => IO.pure unit,
        },
    }

/// An activity fragment's two jobs: the crash record's event, and the live
/// row's latest phase.
def activity_step (log : Option Logger) (store : Option StoreState) (frag : String) : IO Unit := do {
    log_activity log frag;
    write_activity store frag
}

/// The activity feed: only the latest event matters, so it is
/// overwritten rather than appended.
def write_activity (store : Option StoreState) (frag : String) : IO Unit :=
    match store {
        Option.none => IO.pure unit,
        Option.some s => Store.write_named s "activity.txt" frag,
    }

/// A reasoning fragment, with the reserved tag stripped: the tagged
/// byte itself never belongs in a rendered file.
def append_thinking (store : Option StoreState) (frag : String) : IO Unit :=
    let tag : String := "\u{1}thinking\u{2}" in
    let n : I64 := String.length tag in
    let payload : String := String.slice frag n (String.length frag - n) in
    match store {
        Option.none => IO.pure unit,
        Option.some s => Store.append_named s "thinking.txt" payload,
    }

def persist_chunk (store : Option StoreState) (frag : String) : IO Unit :=
    match store {
        Option.none => IO.pure unit,
        Option.some s => Store.append_chunk s frag,
    }

// ── transcript rendering ─────────────────────────────────────────────────

def transcript_lines_of_messages (ms : List Message) : List TLine :=
    List.flatten (List.map TuiApp.render_message ms)

#[partial]
def take_strings (n : I64) (xs : List String) : List String :=
    if n < 1i64 then List.empty
    else match xs {
        List.empty => List.empty,
        List.cons x rest => List.cons x (take_strings (n - 1i64) rest),
    }

/// A one-line summary of a tool call's input JSON, clipped for display.
def tool_input_summary (input : Json) : String :=
    Text.take_width (Json.to_string input) 80

/// A tool result: the first three output lines plus a collapsed marker;
/// the full output rides as detail lines (Ctrl+O), never lost.
///
/// A write/edit result carries a hunk diff after a leading `\n@@ `; the
/// summary line gets the `(+N -M)` statistic and up to 24 diff rows show,
/// the rest folded behind Ctrl+O.
def tool_result_lines (output : String) (is_error : Bool) : List TLine :=
    match diff_split output {
        Option.some pr => match pr {
            Pair.pair summary diff => diff_result_lines summary diff is_error,
        },
        Option.none => plain_result_lines output is_error,
    }

/// The first `\n@@ ` starts the appended hunk diff.
def diff_split (output : String) : Option (Pair String String) :=
    DiffTool.split output

#[partial]
def drop_strings (n : I64) (xs : List String) : List String :=
    if I64.lt n 1 then xs
    else match xs {
        List.empty => xs,
        List.cons _ rest => drop_strings (n - 1) rest,
    }

#[partial]
def count_prefix (p : String) (ls : List String) : I64 :=
    match ls {
        List.empty => 0,
        List.cons l rest => (if String.starts_with p l then 1 else 0) + count_prefix p rest,
    }

def diff_stat_text (diff : String) : String :=
    let ls : List String := Diff.lines diff in
    let a : I64 := count_prefix "+ " ls in
    let r : I64 := count_prefix "- " ls in
    if a == 0 && r == 0
    then ""
    else String.concat_list [" (+", I64.to_string a, " -", I64.to_string r, ")"]

def diff_result_lines (summary : String) (diff : String) (is_error : Bool) : List TLine :=
    let mark : String := if is_error then "✘ " else "✔ " in
    let head : TLine := TLine.plain (String.concat mark (String.concat summary (diff_stat_text diff))) in
    let ls : List String := Diff.lines diff in
    let shown : List TLine := List.map TLine.plain (take_strings 24 ls) in
    let folded : List TLine := List.map TLine.detail_line (drop_strings 24 ls) in
    List.cons head (List.append shown folded)

def plain_result_lines (output : String) (is_error : Bool) : List TLine :=
    let lines : List String := theme_split_lines output in
    let n : I64 := List.length lines in
    let mark : String := if is_error then "✘ " else "✔ " in
    if I64.gt n 3i64
    then
        // Collapsed: the summary line; expanded (Ctrl+O): the full text
        // as detail lines. The preview lines are NOT stored separately,
        // or Ctrl+O would show them twice.
        let summary : String := String.concat mark
            (String.concat (I64.to_string n) " lines · ctrl+o") in
        List.cons (TLine.plain summary) (List.map TLine.detail_line lines)
    else if Bool.and is_error (Bool.not (I64.gt n 0i64))
    then List.cons (TLine.plain (String.concat mark "error (no output)")) List.empty
    else List.map TLine.plain lines

/// Assistant text is raw (no `assistant:` label); a user message is the
/// echoed prompt's role; tool/system output keeps its one-word label so
/// the theme can still classify it. Only an assistant `text` block is
/// Markdown; a tool result that happens to carry text stays literal.
pub def TuiApp.render_message (m : Message) : List TLine :=
    let markdown : Bool := match m.role {
        Role.assistant => true,
        _ => false,
    } in
    let lines : List TLine :=
        List.flatten (List.map (fn (c : Content) => render_content_lines markdown c) m.content) in
    match m.role {
        Role.user => List.map (fn (l : TLine) => TLine.user_line l.text) lines,
        Role.assistant => lines,
        Role.system_ => List.map (fn (l : TLine) => prefixed "system: " l) lines,
        Role.tool => lines,
    }

def prefixed (p : String) (l : TLine) : TLine :=
    if l.detail
    then TLine.detail_line (String.concat p l.text)
    else TLine.plain (String.concat p l.text)

def render_content_lines (markdown : Bool) (c : Content) : List TLine :=
    match c {
        Content.text s => [if markdown then TLine.markdown_line s else TLine.plain s],
        Content.tool_use id name input =>
            let summary : String := String.concat "⏺ " (String.concat name
                (String.concat "(" (String.concat (tool_input_summary input) ")"))) in
            [TLine.plain summary],
        Content.tool_result call_id output is_error => tool_result_lines output is_error,
        Content.thinking s signature =>
            let n : I64 := String.length s in
            let marker : String := String.concat "[thinking · "
                (String.concat (I64.to_string n) " chars · ctrl+o]") in
            // A blank line after the block keeps the reasoning (collapsed or
            // not) apart from the answer and the tool log below it.
            List.cons (TLine.thinking_marker marker)
                (List.append (List.map TLine.thinking_detail (theme_split_lines s)) [TLine.plain ""]),
    }

#[partial]
def drop_n_messages (n : I64) (xs : List Message) : List Message :=
    if n < 1 then xs
    else match xs {
        List.empty => xs,
        List.cons _ rest => drop_n_messages (n - 1) rest,
    }

#[partial]
def list_msg_length (xs : List Message) : I64 :=
    match xs {
        List.empty => 0,
        List.cons _ rest => 1 + list_msg_length rest,
    }

// ── Gate.weaver_tui: the approval overlay ───────────────────────────────

/// A full-screen (not diffed) render of one pick, then a one-shot key
/// read for `y`/`n`/`a`. `mode` is the only parameter -- same shape as
/// `Gate.weaver`, minus the read/write seams dumb mode needs and this
/// does not (it owns its own screen and its own stdin read).
pub def Gate.weaver_tui (log : Option Logger) (mode : Mode) (colors : Bool) (store : Option StoreState) (grants : Option (Ref (List PermGrant))) (root : Option Path) (auto : Option AutoCtx) : Gate :=
    {
        ask := weaver_tui_ask log mode colors store grants root (Store.scratch_of store) auto,
        precheck := weaver_tui_precheck mode grants root (Store.scratch_of store) auto,
    }

def weaver_tui_precheck (mode : Mode) (grants : Option (Ref (List PermGrant))) (root : Option Path) (scratch : Option Path) (auto : Option AutoCtx) (p : Pick) : IO (Option Approval) :=
    let a : Assessment := Assess.pick root scratch p in
    if Policy.unguarded p.name then IO.pure (Option.some Approval.once)
    else if Gate.auto_open mode auto then IO.pure (Option.some Approval.once)
    else match Gate.auto_for mode auto p.cap a {
        Option.some ctx => Gate.auto_precheck ctx root a p,
        Option.none => tui_static_precheck mode grants a p,
    }

def tui_static_precheck (mode : Mode) (grants : Option (Ref (List PermGrant))) (a : Assessment) (p : Pick) : IO (Option Approval) :=
    match Policy.decide p.cap mode a {
        Decision.refuse reason => IO.pure (Option.some (Approval.deny reason)),
        Decision.ask => do {
            let gs <- Permissions.get grants;
            if Gate.granted gs p.cap a
            then IO.pure (Option.some Approval.once)
            else IO.pure Option.none
        },
        Decision.allow => IO.pure Option.none,
    }

def weaver_tui_ask (log : Option Logger) (mode : Mode) (colors : Bool) (store : Option StoreState) (grants : Option (Ref (List PermGrant))) (root : Option Path) (scratch : Option Path) (auto : Option AutoCtx) (p : Pick) : IO Approval :=
    if Gate.auto_open mode auto then IO.pure Approval.once else weaver_tui_ask_supervised log mode colors store grants root scratch auto p

def weaver_tui_ask_supervised (log : Option Logger) (mode : Mode) (colors : Bool) (store : Option StoreState) (grants : Option (Ref (List PermGrant))) (root : Option Path) (scratch : Option Path) (auto : Option AutoCtx) (p : Pick) : IO Approval := do {
    let a : Assessment := Assess.pick root scratch p;
    let d <- Gate.decision mode auto root a p;
    match d {
        Decision.allow => IO.pure Approval.once,
        Decision.ask => do {
            let _ <- log_danger log p a;
            prompt_overlay colors store grants root a p
        },
        Decision.refuse reason => IO.pure (Approval.deny reason),
    }
}

/// The classifier's context for a turn: the session's provider, the
/// user's words with this turn's line, and the session's verdict cache.
pub def auto_ctx (log : Option Logger) (st : WeaverState) (line : String) : IO (Option AutoCtx) := do {
    let plan <- AutoContinue.plan_context st.store;
    let ctx : AutoCtx := {
        cfg := st.run.session.config,
        intent := Classify.with_plan (Classify.intent st.run.session.history line) plan,
        cache := st.verdicts,
        log := log,
        on_danger := st.auto_on_danger,
        safety := st.auto_safety,
    };
    IO.pure (Option.some ctx)
}

def log_danger (log : Option Logger) (p : Pick) (a : Assessment) : IO Unit :=
    let reason : Option String := match a.danger {
        Option.some r => Option.some r,
        Option.none => a.force_lease,
    } in
    match reason {
        Option.none => IO.pure unit,
        Option.some r => Logs.info log (String.concat "ev=danger name=" (String.concat p.name
            (String.concat " reason=" (Logs.sanitize r)))),
    }

def diff_span_of (colors : Bool) (old : String) (new : String) : Option (List (List TextSegment)) :=
    if I64.gt (String.length old + String.length new) DiffHunks.max_display_input
    then Option.none
    else match DiffHunks.hunks old new {
        Option.some hs => Option.some (DiffRows.of_hunks colors hs),
        Option.none => Option.none,
    }

/// The approval dialog's styled diff rows, when the pick is a file mutation.
def diff_span_rows (colors : Bool) (diff_pair : Option (Pair String String)) : Option (List (List TextSegment)) :=
    match diff_pair {
        Option.none => Option.none,
        Option.some pr => match pr {
            Pair.pair old new => diff_span_of colors old new,
        },
    }

/// The text diff when the styled rows are unavailable (over the input or
/// edit-distance bound): the human must still see what changes.
def diff_fallback_lines (diff_pair : Option (Pair String String)) : List String :=
    match diff_pair {
        Option.none => List.empty,
        Option.some pr => match pr {
            Pair.pair old new => Diff.lines (capped_diff old new),
        },
    }

def prompt_overlay (colors : Bool) (store : Option StoreState) (grants : Option (Ref (List PermGrant))) (root : Option Path) (a : Assessment) (p : Pick) : IO Approval := do {
    let diff_pair <- Diff.for_input p.name p.input;
    // The header names the target path; repeat it as its own line so a
    // long path stays visible above the diff.
    let target : List String := match pick_target p {
        Option.none => List.empty,
        Option.some path => List.cons (String.concat "file: " path) List.empty,
    };
    let place : List String := theme_split_lines (Gate.assessment_lines root a);
    let spans : Option (List (List TextSegment)) := diff_span_rows colors diff_pair;
    let fallback : List String := match spans {
        Option.some _ => List.empty,
        Option.none => diff_fallback_lines diff_pair,
    };
    let body : List String := List.append (List.append (List.append (theme_split_lines (pick_header p)) place) target) fallback;
    let repo_ok : Bool := Reach.is_inside a.scope;
    let opts : List DialogOption := perm_options p.cap repo_ok;
    let subtitle : String := String.concat (cap_name p.cap) (String.concat " " p.name);
    let d0 : DialogModel := Dialog.with_notes (Dialog.make "Permission required" subtitle body opts);
    let d : DialogModel := { d0 with body_spans := spans };
    // A flagged pick defaults to Deny, reads included.
    let default_idx : I64 := match a.danger {
        Option.some _ => if repo_ok then 3 else 2,
        Option.none => match a.force_lease {
            Option.some _ => if repo_ok then 3 else 2,
            Option.none => perm_default_index p.cap repo_ok,
        },
    };
    let pr <- dialog_run colors store (Dialog.with_default d default_idx);
    match pr {
        Pair.pair final step => match step {
            DialogStep.choose i => do {
                let ans : PickAnswer := perm_answer_at repo_ok i;
                let note : String := Dialog.note_text final;
                let _ <- record_answer grants p ans;
                IO.pure (answer_approval ans note)
            },
            _ => IO.pure (Approval.deny "declined by user"),
        },
    }
}

/// The approval rows. `r` (repo scope) is offered only when the pick stays
/// inside the workspace root -- a file there, or a command whose every
/// path is; an outside or unreadable pick has nothing to confine it to.
def perm_options (cap : Capability) (repo_ok : Bool) : List DialogOption :=
    let once : DialogOption := { label := "Approve once", hint := "y", key := "y" } in
    let here : DialogOption := { label := String.concat "Always allow all " (String.concat (cap_name cap) "s in this repo"), hint := "r", key := "r" } in
    let any : DialogOption := { label := String.concat "Always allow all " (String.concat (cap_name cap) "s this session (anywhere)"), hint := "a", key := "a" } in
    let deny : DialogOption := { label := "Deny", hint := "n", key := "n" } in
    if repo_ok then [once, here, any, deny] else [once, any, deny]

def perm_default_index (cap : Capability) (repo_ok : Bool) : I64 :=
    if cap_is_read cap then 0
    else if repo_ok then 3
    else 2

/// An option index to its answer; the list shape follows `repo_ok`.
def perm_answer_at (repo_ok : Bool) (i : I64) : PickAnswer :=
    if repo_ok
    then
        if i == 0 then PickAnswer.pick_once
        else if i == 1 then PickAnswer.pick_here
        else if i == 2 then PickAnswer.pick_any
        else PickAnswer.pick_deny "declined by user"
    else
        if i == 0 then PickAnswer.pick_once
        else if i == 1 then PickAnswer.pick_any
        else PickAnswer.pick_deny "declined by user"

def cap_is_read (c : Capability) : Bool :=
    match c { Capability.read => true, _ => false }

// ── the /resume picker ─────────────────────────────────────────────────

/// Sessions per dialog page. The dialog lays out `nopts + 7` fixed rows
/// inside `height - 4`, and only ~11 one-row options fit a 24-row
/// terminal; 8 sessions + Older + Cancel leaves room for the subtitle.
def resume_page_size (rows : I64) : I64 :=
    if rows < 22 then 4 else 8

/// `s` clipped to `max_cells` cells with an ellipsis when it was cut.
/// `Text.take_width` is cell-aware; a dialog label must stay one row
/// (a wrapped label breaks the dialog's row budget).
def ellipsize (max_cells : I64) (s : String) : String :=
    let w : I64 := Text.width s in
    if Bool.not (I64.lt max_cells w) then s
    else String.concat (Text.take_width s max_cells) "…"

/// What a picker row does: load a session, change page, or close.
pub type ResumeAction {
    resume_session (id : String),
    resume_shift (delta : I64),
    /// Widen the picker from this repo's sessions to every repo's.
    resume_all,
    resume_cancel,
}

/// One session's row: `name (current) — description`, hint `N turns`.
/// The caps keep label + hint inside one 80-column dialog row.
pub def TuiApp.resume_option (current : String) (i : SessionInfo) : DialogOption :=
    let id : String := i.id in
    let name : String := i.name in
    let desc : String := i.description in
    let turns : I64 := i.turns in
    let is_current : Bool := String.beq current id in
    let tagged : String := if is_current then String.concat name " (current)" else name in
    let name_text : String := ellipsize 26 tagged in
    let label : String :=
        if String.is_empty desc
        then name_text
        else String.concat name_text (String.concat " — " (ellipsize 22 desc)) in
    let hint : String := Commands.turns_label turns in
    let opt : DialogOption := { label := label, hint := hint, key := "" } in
    opt

#[partial]
def resume_option_rows (current : String) (infos : List SessionInfo) (opts : List DialogOption) (acts : List ResumeAction) : Pair (List DialogOption) (List ResumeAction) :=
    match infos {
        List.empty => Pair.pair (List.reverse opts) (List.reverse acts),
        List.cons i rest =>
            let id : String := i.id in
            let opt : DialogOption := TuiApp.resume_option current i in
            let act : ResumeAction := ResumeAction.resume_session id in
            resume_option_rows current rest (List.cons opt opts) (List.cons act acts),
    }

/// Append one option/action pair to the running lists.
def push_row (opt : DialogOption) (act : ResumeAction) (p : Pair (List DialogOption) (List ResumeAction)) : Pair (List DialogOption) (List ResumeAction) :=
    match p {
        Pair.pair opts acts =>
            Pair.pair (List.append opts (List.cons opt List.empty)) (List.append acts (List.cons act List.empty)),
    }

/// The page's rows: its sessions, then Newer/Older page shifts when
/// they exist, then (`offer_all`) the switch to every repo's sessions,
/// then Cancel. Pure, so the labels and the index-to-action mapping are
/// unit-testable without a terminal.
pub def TuiApp.resume_rows (current : String) (offer_all : Bool) (sp : SessionPage) : Pair (List DialogOption) (List ResumeAction) :=
    let close_opt : DialogOption := { label := "Cancel", hint := "Esc", key := "" } in
    let all_opt : DialogOption := { label := "All repos' sessions…", hint := "", key := "" } in
    let older_opt : DialogOption := { label := "Older sessions…", hint := "", key := "" } in
    let newer_opt : DialogOption := { label := "Newer sessions…", hint := "", key := "" } in
    let p0 : Pair (List DialogOption) (List ResumeAction) := resume_option_rows current sp.rows List.empty List.empty in
    let p1 : Pair (List DialogOption) (List ResumeAction) :=
        if sp.has_older then push_row older_opt (ResumeAction.resume_shift 1i64) p0 else p0 in
    let p2 : Pair (List DialogOption) (List ResumeAction) :=
        if sp.has_newer then push_row newer_opt (ResumeAction.resume_shift (0i64 - 1i64)) p1 else p1 in
    let p3 : Pair (List DialogOption) (List ResumeAction) :=
        if offer_all then push_row all_opt ResumeAction.resume_all p2 else p2 in
    push_row close_opt ResumeAction.resume_cancel p3

#[partial]
pub def TuiApp.resume_action_at (i : I64) (acts : List ResumeAction) : ResumeAction :=
    match acts {
        List.empty => ResumeAction.resume_cancel,
        List.cons a rest => if i < 1 then a else TuiApp.resume_action_at (i - 1) rest,
    }

/// The picker outcome: a session id to load, or the dialog was closed.
pub type ResumeChoice {
    resume_id (id : String),
    resume_closed,
}

/// Run the modal for one page and recurse when a page shift is chosen.
/// The caller holds the overlay open across the whole loop: releasing
/// it per page would leave a window where the main loop reads stdin and
/// steals the keystroke meant for the next page.
/// `every` is the whole store; `all` picks whether the page shows it or
/// only this repo's sessions.
#[partial]
def resume_pick (st : WeaverState) (s : StoreState) (page_size : I64) (every : List SessionInfo) (all : Bool) (page : I64) : IO ResumeChoice := do {
    let infos : List SessionInfo := Commands.sessions_for st.place all every;
    let sp : SessionPage := Commands.session_page page_size page infos;
    let rows : Pair (List DialogOption) (List ResumeAction) := TuiApp.resume_rows s.id (Bool.not all) sp;
    let subtitle : String := if all then "every repo's sessions · Enter loads · Esc cancels" else "this repo's sessions · Enter loads · Esc cancels";
    match rows {
        Pair.pair opts acts => do {
            let d0 : DialogModel := Dialog.make "Resume a session" subtitle List.empty opts;
            let d : DialogModel := { d0 with footer := "↑/↓ select · Enter load · Esc cancel" };
            let pr <- Dialog.modal (paint_dialog st.colors) d;
            match pr {
                Pair.pair _ step => match step {
                    DialogStep.choose i => match TuiApp.resume_action_at i acts {
                        ResumeAction.resume_session id => IO.pure (ResumeChoice.resume_id id),
                        ResumeAction.resume_shift delta => resume_pick st s page_size every all (page + delta),
                        ResumeAction.resume_all => resume_pick st s page_size every true 0,
                        ResumeAction.resume_cancel => IO.pure ResumeChoice.resume_closed,
                    },
                    _ => IO.pure ResumeChoice.resume_closed,
                },
            }
        },
    }
}

/// Bare `/resume` in the TUI: list the sessions in a dialog, then run
/// the chosen one through the ordinary command path (whose reset
/// restores its transcript). `/resume <id>` is untouched.
def resume_dialog_step (st : WeaverState) : IO WeaverMsg :=
    match st.store {
        Option.none => command_step_tui st "/resume",
        Option.some s => do {
            let every <- Store.list_sessions s.root;
            match every {
                List.empty => IO.pure (WeaverMsg.command_result (Effect.ok st "no saved sessions")),
                List.cons _ _ => do {
                    let size <- Terminal.size;
                    let rows : I64 := match size { Pair.pair r _ => r };
                    let page_size : I64 := resume_page_size rows;
                    // No session of this repo yet: open on every repo's.
                    let all : Bool := List.is_empty (Commands.sessions_for st.place false every);
                    let _ <- Overlay.begin (Option.some s);
                    let choice <- resume_pick st s page_size every all 0;
                    let _ <- Overlay.finish (Option.some s);
                    match choice {
                        ResumeChoice.resume_id id => command_step_tui st (String.concat "/resume " id),
                        ResumeChoice.resume_closed => IO.pure (WeaverMsg.command_result (Effect.ok st "resume closed")),
                    }
                },
            }
        },
    }

// ── the stored-plans picker (`/plans`) ─────────────────────────────────

/// What the `/plans` dialogs ended with.
pub type PlansChoice {
    plans_pick_load (path : String),
    plans_pick_done (path : String),
    plans_pick_closed,
}

/// The most plans one picker page lists (a 24-row terminal fits ~11
/// one-row options); `/plans` in a line lists them all.
def plans_page : I64 := 10

/// One stored plan's row: its title, hint `status · day`.
pub def TuiApp.plans_option (e : PlanEntry) : DialogOption :=
    match e.doc {
        Option.none =>
            let o : DialogOption := { label := ellipsize 48 (String.concat "(unreadable) " (Path.file_name (Path.path e.path))), hint := "", key := "" } in
            o,
        Option.some d =>
            let hint : String := String.concat d.meta.status (String.concat " · " (PlanFile.day_of d.meta.updated)) in
            let o : DialogOption := { label := ellipsize 48 d.meta.title, hint := hint, key := "" } in
            o,
    }

#[partial]
def plans_first_n (n : I64) (es : List PlanEntry) : List PlanEntry :=
    if n < 1 then List.empty
    else match es {
        List.empty => List.empty,
        List.cons e rest => List.cons e (plans_first_n (n - 1) rest),
    }

/// The picker's rows: up to `plans_page` plans, then Cancel.
pub def TuiApp.plans_rows (es : List PlanEntry) : List DialogOption :=
    let close_opt : DialogOption := { label := "Cancel", hint := "Esc", key := "" } in
    List.append (List.map TuiApp.plans_option (plans_first_n plans_page es)) [close_opt]

#[partial]
def plan_entry_at (i : I64) (es : List PlanEntry) : Option PlanEntry :=
    match es {
        List.empty => Option.none,
        List.cons e rest => if i < 1 then Option.some e else plan_entry_at (i - 1) rest,
    }

def plans_pick (st : WeaverState) (es : List PlanEntry) : IO PlansChoice := do {
    let d0 : DialogModel := Dialog.make "Stored plans" "this project's plans · Enter opens · Esc cancels" List.empty (TuiApp.plans_rows es);
    let d : DialogModel := { d0 with footer := "↑/↓ select · Enter open · Esc cancel" };
    let pr <- Dialog.modal (paint_dialog st.colors) d;
    match pr {
        Pair.pair _ step => match step {
            DialogStep.choose i => plans_open st (plan_entry_at i (plans_first_n plans_page es)),
            _ => IO.pure PlansChoice.plans_pick_closed,
        },
    }
}

def plans_open (st : WeaverState) (e : Option PlanEntry) : IO PlansChoice :=
    match e {
        Option.none => IO.pure PlansChoice.plans_pick_closed,
        Option.some entry => match entry.doc {
            Option.none => IO.pure PlansChoice.plans_pick_closed,
            Option.some d => plans_view st entry.path d,
        },
    }

/// One stored plan, full screen: load it, close it as done, or go back.
def plans_view (st : WeaverState) (path : String) (d : PlanDoc) : IO PlansChoice := do {
    let o0 : DialogOption := { label := "Load into this session", hint := "l", key := "l" };
    let o1 : DialogOption := { label := "Mark done", hint := "d", key := "d" };
    let o2 : DialogOption := { label := "Close", hint := "Esc", key := "" };
    let sub : String := String.concat d.meta.status (String.concat " · " path);
    let d0 : DialogModel := Dialog.make d.meta.title sub (plan_body_of d.body) [o0, o1, o2];
    let dm : DialogModel := { d0 with markdown := true, fullscreen := true, footer := "PageUp/PageDown scroll -- l load, d done, Esc close" };
    let pr <- Dialog.modal (paint_dialog st.colors) dm;
    match pr {
        Pair.pair _ step => match step {
            DialogStep.choose i =>
                if i == 0 then IO.pure (PlansChoice.plans_pick_load path)
                else if i == 1 then IO.pure (PlansChoice.plans_pick_done path)
                else IO.pure PlansChoice.plans_pick_closed,
            _ => IO.pure PlansChoice.plans_pick_closed,
        },
    }
}

/// Bare `/plans` in the TUI: pick a stored plan, view it, then load or
/// close it through the ordinary command path. `/plans <args>` and the
/// no-repo / no-plans answers stay plain commands.
def plans_dialog_step (st : WeaverState) : IO WeaverMsg :=
    match st.plan_repo {
        Option.none => command_step_tui st "/plans",
        Option.some r => do {
            let es <- PlanRepo.list r;
            if List.is_empty es then command_step_tui st "/plans"
            else plans_dialog_run st es
        },
    }

def plans_dialog_run (st : WeaverState) (es : List PlanEntry) : IO WeaverMsg := do {
    let _ <- Overlay.begin st.store;
    let choice <- plans_pick st es;
    let _ <- Overlay.finish st.store;
    match choice {
        PlansChoice.plans_pick_load path => command_step_tui st (String.concat "/plans load " path),
        PlansChoice.plans_pick_done path => command_step_tui st (String.concat "/plans done " path),
        PlansChoice.plans_pick_closed => IO.pure (WeaverMsg.command_result (Effect.ok st "plans closed")),
    }
}

// ── the plan dialog ────────────────────────────────────────────────────

/// Display bounds for a plan preview. The full text stays in the session
/// transcript/history; the dialog scrolls, so the cap only bounds the
/// wrap cost for an absurdly large plan.
def plan_preview_bytes : I64 := 262144
def plan_preview_lines : I64 := 2000

#[partial]
def take_lines (n : I64) (ls : List String) : List String :=
    if n < 1 then List.empty
    else match ls {
        List.empty => List.empty,
        List.cons l rest => List.cons l (take_lines (n - 1) rest),
    }

def plan_body_of (content : String) : List String :=
    let n : I64 := String.length content in
    let capped : String := if plan_preview_bytes < n then String.slice content 0 plan_preview_bytes else content in
    let all : List String := theme_split_lines capped in
    let lines : List String := take_lines plan_preview_lines all in
    if Bool.or (plan_preview_bytes < n) (plan_preview_lines < List.length all)
    then List.append lines ["[plan preview truncated -- full plan is in the transcript/history]"]
    else lines

def plan_body (st : WeaverState) : List String :=
    match Commands.current_plan st {
        Option.none => ["(no plan yet -- switch to plan mode with /mode plan, then ask for a plan)"],
        Option.some content => plan_body_of content,
    }

def plan_effect (st : WeaverState) (output : String) : Effect := Effect.ok st output

// ── agent-generated session titles ─────────────────────────────────────
// After the first turn (or a plan) one small model call names the
// session for `/resume`. It runs on its own fiber from the frame clock,
// after persistence (and after the plan dialog, which blocks frames),
// and it writes a field only while that field still holds the DERIVED
// value -- a `/name` typed meanwhile wins.

def store_present (o : Option StoreState) : Bool :=
    match o {
        Option.none => false,
        Option.some _ => true,
    }

def opt_text (o : Option String) : String :=
    match o {
        Option.none => "",
        Option.some s => s,
    }

/// Whether this completed turn warrants the title call.
def title_wanted (st : WeaverState) (plan : Option String) : Bool :=
    let has_plan : Bool := match plan {
        Option.none => false,
        Option.some _ => true,
    } in
    Title.needed (store_present st.store) (st.run.session.config.base_url == "mock")
        st.run.session.turns has_plan

def title_derived_name (m : StoreMeta) (s : Session) : Bool :=
    match m.name {
        Option.none => true,
        Option.some v => match Store.derive_name s {
            Option.none => false,
            Option.some d => v == d,
        },
    }

def title_derived_desc (m : StoreMeta) (s : Session) : Bool :=
    match m.description {
        Option.none => true,
        Option.some v => match Store.derive_description s {
            Option.none => false,
            Option.some d => v == d,
        },
    }

def title_write (yes : Bool) (dir : Path) (field : TitleField) (v : String) : IO Unit :=
    if Bool.not yes
    then IO.pure unit
    else do {
        let _ <- Store.write_title dir field (Option.some v);
        IO.pure unit
    }

/// The fiber's action. Every failure is cosmetic: the derived title
/// stays, and the turn has already landed.
def run_title_action (log : Option Logger) (st : WeaverState) (s : StoreState) : IO WeaverMsg := do {
    let sess : Session := st.run.session;
    let meta_r <- Store.read_meta s.dir;
    match meta_r {
        Result.err e => do {
            Logs.debug log (String.concat "ev=title_error " e);
            IO.pure (WeaverMsg.title_result Option.none)
        },
        Result.ok m => do {
            let keep_name : Bool := title_derived_name m sess;
            let keep_desc : Bool := title_derived_desc m sess;
            if Bool.and (Bool.not keep_name) (Bool.not keep_desc)
            then IO.pure (WeaverMsg.title_result Option.none)
            else do {
                let request : String := opt_text (Store.derive_name sess);
                let answer : String := match st.plan {
                    Option.some p => p,
                    Option.none => opt_text (Store.derive_description sess),
                };
                let got <- Title.generate sess.config request answer;
                match got {
                    Option.none => do {
                        Logs.debug log "ev=title_skip";
                        IO.pure (WeaverMsg.title_result Option.none)
                    },
                    Option.some p => match p {
                        Pair.pair n d => do {
                            let _ <- title_write (Bool.and keep_name (Bool.not (String.is_empty n)))
                                s.dir TitleField.title_name n;
                            let _ <- title_write (Bool.and keep_desc (Bool.not (String.is_empty d)))
                                s.dir TitleField.title_description d;
                            let _ <- Logs.info log (String.concat "ev=title name="
                                (String.concat n (String.concat " desc=" d)));
                            IO.pure (WeaverMsg.title_result (Option.some (Pair.pair n d)))
                        },
                    },
                }
            }
        },
    }
}

def title_cmd (m : TuiModel) : Cmd WeaverMsg :=
    match m.state.store {
        Option.none => Cmd.none,
        Option.some s => Cmd.perform_async
            (fn (_ : Unit) => run_title_action m.log m.state s)
            (fn (_ : FiberError) => WeaverMsg.title_result Option.none),
    }

def plan_dialog_step (st : WeaverState) (text : String) : IO WeaverMsg :=
    if mode_is_plan st.mode
    then plan_approval_step st
    else plan_view_step st

/// Outside plan mode `/plan` is a read-only view: the plan the mode
/// produced, still available after approval and later turns.
def plan_view_dialog (st : WeaverState) : DialogModel :=
    let o0 : DialogOption := { label := "Close", hint := "Esc", key := "" } in
    let d0 : DialogModel := Dialog.make "Current plan" "read-only -- switch to plan mode to revise or approve" (plan_body st) [o0] in
    let d : DialogModel := { d0 with markdown := true, fullscreen := true, footer := "PageUp/PageDown or wheel scroll -- Enter/Esc close" } in
    d

def plan_view_step (st : WeaverState) : IO WeaverMsg := do {
    let d : DialogModel := plan_view_dialog st;
    let pr <- dialog_run st.colors st.store d;
    match pr {
        Pair.pair _ _ => IO.pure (WeaverMsg.command_result (plan_effect st "plan closed")),
    }
}

def plan_approval_step (st : WeaverState) : IO WeaverMsg := do {
    let o0 : DialogOption := { label := "Approve and execute (allow_edit)", hint := "a", key := "a" };
    let o1 : DialogOption := { label := "Approve and run in auto (unattended)", hint := "A", key := "A" };
    let o2 : DialogOption := { label := "Approve to manual", hint := "m", key := "m" };
    let o3 : DialogOption := { label := "Revise with a note", hint := "r", key := "r" };
    let o4 : DialogOption := { label := "Cancel", hint := "Esc", key := "" };
    let d0 : DialogModel := Dialog.make "Plan ready" "approve it to leave plan mode" (plan_body st) [o0, o1, o2, o3, o4];
    let d : DialogModel := { (Dialog.with_notes d0) with markdown := true, fullscreen := true, footer := "PageUp/PageDown scroll -- e note, a approve/edit, A approve/auto, m manual, r revise, Esc cancel" };
    let pr <- dialog_run st.colors st.store d;
    match pr {
        Pair.pair final step => match step {
            DialogStep.choose i =>
                if i == 3
                then do {
                    let note : String := Dialog.note_text final;
                    if String.is_empty note
                    then IO.pure (WeaverMsg.command_result (plan_effect st "plan not approved -- type your revision in the input box"))
                    else IO.pure (WeaverMsg.input_set note)
                } else if i == 4
                then IO.pure (WeaverMsg.command_result (plan_effect st "plan not approved"))
                else do {
                    let target : String :=
                        if i == 1 then "auto" else if i == 2 then "manual" else "allow_edit";
                    let line : String := String.concat "/plan approve " target;
                    let r <- Commands.dispatch line st;
                    match r {
                        Result.err e => IO.pure (WeaverMsg.command_failed e),
                        Result.ok e => do {
                            let note : String := Dialog.note_text final;
                            if Bool.or (i == 0) (i == 1)
                            then do {
                                // "Approve and execute": the mode change is
                                // in `e.state`; start a real turn with the
                                // instruction. The auto landing lets the
                                // plan-anchored auto-continue take over.
                                let text : String :=
                                    if String.is_empty note
                                    then "Implement the approved plan."
                                    else String.concat "Implement the approved plan.\n\nNote: " note;
                                IO.pure (WeaverMsg.submit e.state text)
                            } else do {
                                if String.is_empty note
                                then IO.pure (WeaverMsg.command_result e)
                                else do {
                                    Commands.persist_note e.state note;
                                    let st2 : WeaverState := Commands.note_into_state e.state note;
                                    let out : String := String.concat e.output (String.concat "\nnote: " note);
                                    let e2 : Effect := { e with state := st2, output := out };
                                    IO.pure (WeaverMsg.command_result e2)
                                }
                            }
                        },
                    }
                },
            _ => IO.pure (WeaverMsg.command_result (plan_effect st "plan not approved")),
        },
    }
}

// ── dialog rendering ───────────────────────────────────────────────────

/// A Markdown body: the lines join into ONE document, so headings,
/// lists and fences are parsed rather than shown as source.
pub def markdown_body_rows (colors : Bool) (width : I64) (lines : List String) : List DisplayRow :=
    if List.length lines < 1
    then List.empty
    else Rows.markdown_full colors width (List.intercalate "\n" lines)

/// The body as transcript rows: a Markdown dialog renders its body as one
/// document, any other keeps the transcript's line styling.
def span_widgets (width : I64) (row : List TextSegment) : List SizedWidget :=
    List.map Rows.widget (List.map (Rows.of_spans style_default) (Text.wrap_spans width row))

def span_rows (width : I64) (rows : List (List TextSegment)) : List SizedWidget :=
    List.flatten (List.map (span_widgets width) rows)

def dialog_body_rows (colors : Bool) (width : I64) (d : DialogModel) : List SizedWidget :=
    let rows : List DisplayRow :=
        if d.markdown
        then markdown_body_rows colors width d.body
        else List.flatten (List.map (fn (l : String) => Rows.of_line colors width (TLine.plain l)) d.body) in
    let text : List SizedWidget := List.map Rows.widget rows in
    match d.body_spans {
        Option.none => text,
        Option.some spans => List.append text (span_rows width spans),
    }

def paint_dialog (colors : Bool) (prev : Option Screen) (d : DialogModel) : IO (Pair Screen DialogModel) :=
    Dialog.paint (theme_border_style_with colors) (dialog_body_rows colors) prev d

/// A body rendered at one content width, kept across paints.
struct BodyMemo {
    width : I64,
    rows : List SizedWidget,
}

/// `paint_dialog` for a dialog whose body never changes while it is
/// open (a plan): the body renders once per content width, so a scroll
/// or a keypress does not re-parse the document.
def paint_dialog_memo (colors : Bool) (memo : Ref (Option BodyMemo)) (prev : Option Screen) (d : DialogModel) : IO (Pair Screen DialogModel) := do {
    let size <- Terminal.size;
    let width : I64 := match size { Pair.pair _ cols => Dialog.content_width (Dialog.frame_width_for d cols) };
    let held <- Ref.get memo;
    let rows <- memo_rows colors memo width held d;
    Dialog.paint (theme_border_style_with colors) (fn (_ : I64) (_ : DialogModel) => rows) prev d
}

def memo_rows (colors : Bool) (memo : Ref (Option BodyMemo)) (width : I64) (held : Option BodyMemo) (d : DialogModel) : IO (List SizedWidget) :=
    match held {
        Option.some m => if m.width == width then IO.pure m.rows else memo_fill colors memo width d,
        Option.none => memo_fill colors memo width d,
    }

def memo_fill (colors : Bool) (memo : Ref (Option BodyMemo)) (width : I64) (d : DialogModel) : IO (List SizedWidget) := do {
    let rows : List SizedWidget := dialog_body_rows colors width d;
    let m : BodyMemo := { width := width, rows := rows };
    Ref.set memo (Option.some m);
    IO.pure rows
}

/// Run a dialog. The overlay handshake brackets the whole modal --
/// confirm, cancel or EOF: `begin` takes stdin from the main loop;
/// `finish` releases it and bumps the close sequence the loop's poll
/// repaints on.
def dialog_run (colors : Bool) (store : Option StoreState) (d : DialogModel) : IO (Pair DialogModel DialogStep) := do {
    // The /tasks monitor owns stdin while it is open: wait it out.
    Overlay.wait_monitor store;
    let acked <- Overlay.begin store;
    let memo <- Ref.new (Option.none : Option BodyMemo);
    let paint : Option Screen -> DialogModel -> IO (Pair Screen DialogModel) :=
        if d.markdown then paint_dialog_memo colors memo else paint_dialog colors;
    // A late ack: the main loop stops drawing within a tick of the open
    // fold; one full repaint 500 ms in covers anything it drew first.
    let r <- Dialog.modal_healing (if acked then 0 else 5) paint d;
    Overlay.finish store;
    IO.pure r
}

// ── the /tasks monitor ─────────────────────────────────────────────────
// The monitor runs on the MAIN loop, not a turn fiber, so it opens while a
// turn runs: the loop blocks in this `perform` and the dialog reads stdin
// itself. Its lock (`Overlay.monitor_open`) holds back a turn's own
// approval dialog until it closes. The perform clears the terminal before
// it returns (the forced repaint draws from a blank screen model).

/// `/tasks`, `/processes` and `/procs` (exact) open the monitor; anything
/// longer (`/processes kill <id>`) stays a command.
def monitor_wanted (text : String) : Bool :=
    Bool.or (text == "/tasks") (Bool.or (text == "/processes") (text == "/procs"))

def open_monitor (m : TuiModel) : Pair TuiModel (Cmd WeaverMsg) :=
    let st : WeaverState := m.state in
    let pending : Bool := m.turn_pending in
    let cleared : TuiModel := with_streak_reset (fn (mm : TuiModel) => { mm with prompt := Prompt.submitted mm.prompt "/tasks" }) m in
    Pair.pair cleared (Cmd.perform (fn (_ : Unit) => monitor_run m.log st pending))

def monitor_run (log : Option Logger) (st : WeaverState) (pending : Bool) : IO WeaverMsg := do {
    persist_prompt st.store "/tasks";
    Overlay.monitor_open st.store;
    let notes <- monitor_loop log st pending (MonitorView.mon_list 0) false List.empty;
    Overlay.monitor_close st.store;
    clear_terminal;
    IO.pure (WeaverMsg.monitor_closed notes)
}

/// Where the monitor is: the list (with the row to select), one task's
/// detail, or closed.
pub type MonitorView {
    mon_list (selected : I64),
    mon_detail (id : String),
    mon_closed,
}

/// One view per call, one self-call: a monitor left open polls nothing
/// and nests nothing. `hide` is the list's "hide finished" toggle.
#[partial]
def monitor_loop (log : Option Logger) (st : WeaverState) (pending : Bool) (view : MonitorView) (hide : Bool) (notes : List String) : IO (List String) :=
    match view {
        MonitorView.mon_closed => IO.pure notes,
        _ => do {
            let step <- monitor_step log st pending view hide;
            match step {
                Pair.pair next rest => match rest {
                    Pair.pair hide2 more => monitor_loop log st pending next hide2 (List.append notes more),
                },
            }
        },
    }

def monitor_step (log : Option Logger) (st : WeaverState) (pending : Bool) (view : MonitorView) (hide : Bool) : IO (Pair MonitorView (Pair Bool (List String))) :=
    match view {
        MonitorView.mon_list selected => monitor_list st selected hide,
        MonitorView.mon_detail id => do {
            let r <- monitor_detail log st pending id;
            match r {
                Pair.pair v more => IO.pure (Pair.pair v (Pair.pair hide more)),
            }
        },
        MonitorView.mon_closed => IO.pure (Pair.pair MonitorView.mon_closed (Pair.pair hide List.empty)),
    }

/// The list: one row per visible task, newest first, then the finished
/// toggle, Refresh and Close.
def monitor_list (st : WeaverState) (selected : I64) (hide : Bool) : IO (Pair MonitorView (Pair Bool (List String))) := do {
    let ts <- Tasks.list st.store;
    let shown : List TaskEntry := Tasks.visible hide ts;
    let now <- IO.current_time_nano;
    let size <- Terminal.size;
    let width : I64 := match size { Pair.pair _ cols => cols - 12 };
    let d : DialogModel := TuiApp.monitor_dialog now width hide ts;
    // The rows on screen are the latest refresh's: a choice maps to them.
    let latest <- Ref.new shown;
    let pr <- Dialog.modal_refresh 10 (list_refresh st.store width hide latest) (paint_dialog st.colors) (Dialog.with_default d selected);
    let step : DialogStep := match pr { Pair.pair _ s => s };
    let shown2 <- Ref.get latest;
    match TuiApp.monitor_list_next shown2 step hide {
        Pair.pair view hide2 => IO.pure (Pair.pair view (Pair.pair hide2 List.empty)),
    }
}

/// Once a second: re-read the tasks (statuses and elapsed times move). The
/// selection follows the same TASK when it survives the refresh (and the
/// filter), so a finished row above it cannot shift the highlight.
def list_refresh (store : Option StoreState) (width : I64) (hide : Bool) (latest : Ref (List TaskEntry)) (d : DialogModel) : IO (Option DialogModel) := do {
    let ts <- Tasks.list store;
    let shown : List TaskEntry := Tasks.visible hide ts;
    let now <- IO.current_time_nano;
    let old <- Ref.get latest;
    let _ <- Ref.set latest shown;
    IO.pure (Option.some (TuiApp.monitor_refreshed d (TuiApp.monitor_dialog now width hide ts) old shown))
}

/// The refreshed list keeps the selected row: by task id while it exists,
/// else by its old position (a task that vanished keeps the clamp).
pub def TuiApp.monitor_refreshed (old : DialogModel) (fresh : DialogModel) (old_ts : List TaskEntry) (new_ts : List TaskEntry) : DialogModel :=
    let sel : I64 := preserved_selected old old_ts new_ts in
    { fresh with selected := sel, scroll := old.scroll }

#[partial]
def index_of_id (id : String) (ts : List TaskEntry) (i : I64) : Option I64 :=
    match ts {
        List.empty => Option.none,
        List.cons t rest => if String.beq t.id id then Option.some i else index_of_id id rest (i + 1),
    }

def preserved_selected (old : DialogModel) (old_ts : List TaskEntry) (new_ts : List TaskEntry) : I64 :=
    let old_n : I64 := List.length old_ts in
    let new_n : I64 := List.length new_ts in
    if I64.lt old.selected old_n
    then match task_at old.selected old_ts {
        Option.none => clamp_selected old.selected (new_n - 1),
        Option.some t => match index_of_id t.id new_ts 0 {
            Option.some i => i,
            Option.none => clamp_selected old.selected (new_n - 1),
        },
    }
    else clamp_selected (old.selected - old_n + new_n) (new_n + 2)

/// A selection clamped to `[0, n]`.
def clamp_selected (i : I64) (n : I64) : I64 :=
    if i < 0 then 0
    else if n < 1 then 0
    else if i > n then n
    else i

pub def TuiApp.monitor_dialog (now : I64) (width : I64) (hide : Bool) (ts : List TaskEntry) : DialogModel :=
    let shown : List TaskEntry := Tasks.visible hide ts in
    let rows : List DialogOption := List.map (fn (t : TaskEntry) =>
        let o : DialogOption := { label := Text.take_width (Tasks.line now t) (if width < 20 then 20 else width), hint := "", key := "" } in o) shown in
    let toggle : DialogOption := {
        label := if hide then "Show finished tasks" else "Hide finished tasks",
        hint := "f",
        key := "f",
    } in
    let refresh : DialogOption := { label := "Refresh", hint := "r", key := "r" } in
    let close : DialogOption := { label := "Close", hint := "Esc", key := "" } in
    let running : I64 := Tasks.running_count ts in
    let total : I64 := List.length ts in
    let subtitle : String := if I64.lt total 1 then "no background tasks or subagent runs yet"
        else String.concat (I64.to_string running) (String.concat " running · "
            (String.concat (I64.to_string (List.length shown))
                (String.concat " shown of " (String.concat (I64.to_string total) " · Enter opens a task")))) in
    Dialog.make "Tasks" subtitle List.empty (List.append rows [toggle, refresh, close])

/// A list choice: a task row opens it, the toggle flips the filter, Refresh
/// re-reads, Close and Esc end. `hide` is the CURRENT filter state.
pub def TuiApp.monitor_list_next (ts : List TaskEntry) (step : DialogStep) (hide : Bool) : Pair MonitorView Bool :=
    let n : I64 := List.length ts in
    match step {
        DialogStep.choose i =>
            if i < n then match task_at i ts {
                Option.some t => Pair.pair (MonitorView.mon_detail t.id) hide,
                Option.none => Pair.pair (MonitorView.mon_list 0) hide,
            }
            else if i == n then Pair.pair (MonitorView.mon_list 0) (Bool.not hide)
            else if i == n + 1 then Pair.pair (MonitorView.mon_list n) hide
            else Pair.pair MonitorView.mon_closed hide,
        _ => Pair.pair MonitorView.mon_closed hide,
    }

#[partial]
def task_at (i : I64) (ts : List TaskEntry) : Option TaskEntry :=
    match ts {
        List.empty => Option.none,
        List.cons t rest => if i < 1 then Option.some t else task_at (i - 1) rest,
    }

#[partial]
def task_by_id (id : String) (ts : List TaskEntry) : Option TaskEntry :=
    match ts {
        List.empty => Option.none,
        List.cons t rest => if String.beq t.id id then Option.some t else task_by_id id rest,
    }

/// One task: its facts and output (a process's log tail, a subagent's
/// answer), with Kill/Stop while it runs, Refresh, and Back.
def monitor_detail (log : Option Logger) (st : WeaverState) (pending : Bool) (id : String) : IO (Pair MonitorView (List String)) := do {
    let ts <- Tasks.list st.store;
    match task_by_id id ts {
        Option.none => IO.pure (Pair.pair (MonitorView.mon_list 0) List.empty),
        Option.some t => monitor_detail_of log st pending t,
    }
}

def monitor_detail_of (log : Option Logger) (st : WeaverState) (pending : Bool) (t : TaskEntry) : IO (Pair MonitorView (List String)) := do {
    let now <- IO.current_time_nano;
    let output <- task_output t;
    let body : List String := List.append (TuiApp.task_facts now t) (List.cons "" output);
    let d : DialogModel := Dialog.make (String.concat "Task " t.id) t.status body (TuiApp.detail_options t);
    let pr <- Dialog.modal_refresh 10 (detail_refresh st.store t.id) (paint_dialog st.colors) d;
    let step : DialogStep := match pr { Pair.pair _ s => s };
    match TuiApp.detail_action t step {
        DetailAction.detail_kill => task_kill log st pending t,
        DetailAction.detail_refresh => IO.pure (Pair.pair (MonitorView.mon_detail t.id) List.empty),
        DetailAction.detail_back => IO.pure (Pair.pair (MonitorView.mon_list 0) List.empty),
    }
}

/// Once a second: the task's status, elapsed time and output. The options
/// stay as opened, so a choice keeps its meaning (Kill on an ended task
/// only reports).
def detail_refresh (store : Option StoreState) (id : String) (d : DialogModel) : IO (Option DialogModel) := do {
    let ts <- Tasks.list store;
    match task_by_id id ts {
        Option.none => IO.pure Option.none,
        Option.some t => do {
            let now <- IO.current_time_nano;
            let output <- task_output t;
            let d2 : DialogModel := { d with subtitle := t.status, body := List.append (TuiApp.task_facts now t) (List.cons "" output) };
            IO.pure (Option.some d2)
        },
    }
}

pub def TuiApp.task_facts (now : I64) (t : TaskEntry) : List String :=
    let kind : String := match t.kind { TaskKind.task_proc => "command: ", TaskKind.task_agent => "subagent: " } in
    [String.concat kind t.label, String.concat "status: " (String.concat t.status
        (String.concat " · " (format_elapsed ((now - t.started_ns) / 100000000))))]

/// The last 200 log lines, or the subagent's answer.
def task_output (t : TaskEntry) : IO (List String) :=
    match t.proc {
        Option.some e => do {
            let lines <- Procs.tail e 200;
            IO.pure (if List.is_empty lines then ["(no output yet)"] else lines)
        },
        Option.none => IO.pure (if String.is_empty t.summary
            then [if t.running then "(running -- its answer arrives with the tool result)" else "(no answer recorded)"]
            else theme_split_lines t.summary),
    }

pub type DetailAction {
    detail_kill,
    detail_refresh,
    detail_back,
}

/// A running process can be killed; a running subagent stops with its turn.
/// `x`, not `k`: the dialog keeps j/k for moving the selection.
pub def TuiApp.detail_options (t : TaskEntry) : List DialogOption :=
    let kill : DialogOption := match t.kind {
        TaskKind.task_proc => { label := "Kill the process", hint := "x", key := "x" },
        TaskKind.task_agent => { label := "Stop the turn running it", hint := "x", key := "x" },
    } in
    let refresh : DialogOption := { label := "Refresh", hint := "r", key := "r" } in
    let back : DialogOption := { label := "Back", hint := "Esc", key := "" } in
    if t.running then [kill, refresh, back] else [refresh, back]

pub def TuiApp.detail_action (t : TaskEntry) (step : DialogStep) : DetailAction :=
    let offset : I64 := if t.running then 1 else 0 in
    match step {
        DialogStep.choose i =>
            if Bool.and t.running (i == 0) then DetailAction.detail_kill
            else if i == offset then DetailAction.detail_refresh
            else DetailAction.detail_back,
        _ => DetailAction.detail_back,
    }

/// Kill a process (its whole group), or ask the running turn to stop.
def task_kill (log : Option Logger) (st : WeaverState) (pending : Bool) (t : TaskEntry) : IO (Pair MonitorView (List String)) :=
    match t.proc {
        Option.some e => do {
            let r <- Procs.kill e;
            let _ <- Procs.log_kill log "user" e r;
            let note : String := match r {
                Result.ok msg => msg,
                Result.err msg => String.concat "kill " (String.concat t.id (String.concat ": " msg)),
            };
            IO.pure (Pair.pair (MonitorView.mon_detail t.id) [note])
        },
        Option.none =>
            if pending
            then do {
                let _ <- fire_cancel st.cancel_slot;
                IO.pure (Pair.pair (MonitorView.mon_detail t.id) ["asked the turn running the subagent to stop"])
            }
            else IO.pure (Pair.pair (MonitorView.mon_detail t.id) List.empty),
    }

/// The monitor's notes land in the transcript (display only).
def monitor_closed_step (m : TuiModel) (notes : List String) : Pair TuiModel (Cmd WeaverMsg) :=
    if List.is_empty notes then Pair.pair m Cmd.none
    else note_block draw_next m (List.map TLine.plain notes)

// ── the task poll ──────────────────────────────────────────────────────

/// A polled task list: the footer's count, and a note for each background
/// process that ended since the last poll -- shown now; the poll already
/// posted it to the model's inbox. A change asks for a frame.
def tasks_step (m : TuiModel) (ts : List TaskEntry) : Pair TuiModel (Cmd WeaverMsg) :=
    let notes : List String := Tasks.exit_notes m.tasks_seen ts in
    let running : I64 := Tasks.running_count ts in
    let m1 : TuiModel := { m with tasks_running := running, tasks_seen := Tasks.running_ids ts } in
    if Bool.not (List.is_empty notes) then note_block draw_next m1 (List.map TLine.plain notes)
    else if running == m.tasks_running then Pair.pair m1 Cmd.none
    else Pair.pair m1 draw_next

#[partial]
def log_exits (log : Option Logger) (ts : List TaskEntry) : IO Unit :=
    match ts {
        List.empty => IO.pure unit,
        List.cons t rest => do {
            let _ <- Procs.log_exit log t.id t.status;
            log_exits log rest
        },
    }

/// A generated title names the session at the top of the screen.
pub def TuiApp.title_step (m : TuiModel) (t : Option (Pair String String)) : TuiModel :=
    match t {
        Option.none => m,
        Option.some p => match p { Pair.pair n _ => { m with state := { (m.state) with name := Option.some n } } },
    }

/// Draw the next frame (a dispatched message makes the batch non-empty;
/// `stop_sent` folds to nothing). A plain diff, unlike `repaint_cmd`.
def draw_next : Cmd WeaverMsg := Cmd.dispatch WeaverMsg.stop_sent
