/// The dumb-mode interactive loop -- weaver.md Phase 3: line I/O over
/// `IO.read_line`-shaped seams (the TUI is Phase 4, gated on
/// terminal-ui; dumb mode stays in the product as the piped/non-tty
/// fallback, the niche `git --no-pager` serves). One prompt line before
/// every read, `/`-input routed to the command table
/// (`commands.mo`), everything else one model turn through shuttle's
/// indexed loop, the session persisting across inputs and the turn
/// budget spanning them.
///
/// Elm state threading throughout (no `IORef`, there is none): the
/// whole session lives in `commands.mo`'s `WeaverState` and every step
/// returns the advanced one. The read/write seams are PARAMETERS --
/// production passes stdin and a flushed stdout, the e2e passes a
/// scripted pair, and the gate answers through the same seams.
use weaver::place {Place.cwd_of}
use shuttle::agent {Agent, Agent.exec, RunState, silent_stop}
use shuttle::loop {Loop.iterate}
use shuttle::message {Message, Usage}
use shuttle::message_types {Role, Content}
use shuttle::session {Session}
use weaver::commands {
    WeaverState, Effect, set_fatal, Commands.dispatch, Commands.autocompact,
    Commands.plan_after_turn, Commands.set_plan, Commands.turn_context, Commands.store_turn_plan, Commands.skill_turn,
    Commands.context_used, Commands.context_percent, set_max_tokens, Commands.send_history_for,
    Commands.output_ceiling_for, Commands.cutoff_continues,
}
use weaver::providers {Weaver.max_tokens_reclamp}
use weaver::gate {Gate.weaver, ApproverConfig, Approver.linear, Approver.gate}
use weaver::classify {AutoCtx, Classify.intent, Classify.with_plan}
use weaver::ask {AskSpec, AskReply, AskSeam, AskTool.impl, AskTool.cancelled_reply, AskTool.line_prompt, AskTool.parse_line}
use weaver::auto_continue {AutoContinue.next, AutoContinue.record_failure, AutoContinue.clear_failures, AutoContinue.max_failures, AutoContinue.budget_note, AutoContinue.plan_context, AutoContinue.finish_note, AutoContinue.stall_note, AutoContinue.note_turn, AutoContinue.reset_progress}
use weaver::policy {Mode, Mode.show}
use weaver::error {WeaverError, WeaverError.show, WeaverError.recoverable, WeaverError.of_shuttle}
use weaver::store {StoreState, Store.record_history, Store.write_plan, Store.scratch_of}
use weaver::shell_tool {WeaverShell.impl, WeaverShell.never_stop}
use loom::service {Service}
use weaver::theme {Theme.tint, theme_status_code, class_code, LineClass}
use log::logger {Logger}
use shuttle::gate {Gate}
use shuttle::registry {ToolRegistry}
use weaver::subagent {Subagent.task_tool, Subagent.drain}
use weaver::instructions {Instructions.take_notes, Instructions.attaching}
use weaver::inbox {Inbox.with_notes}
use weaver::bang {Bang.command, Bang.run, Bang.note, Bang.usage}
use weaver::procs {Procs.root, Procs.enforce_cap, Procs.max_log_bytes}
use weaver::todo {TodoTool.impl}
use weaver::plan_tool {PlanTool.impl, PlanOrigin}
use weaver::diff_tool {DiffTool.split}
use weaver::skills {SkillTool.impl}
use weaver::usage {UsageTracker.start, UsageTracker.silent, UsageTracker.last}
use weaver::format {format_tokens}
use init::transformers {ResultT}
use std::ref {Ref, Ref.new}
use shuttle::context {usage_zero}
use tui::terminal {Terminal.poll}
use std::path {Path, Path.to_string}

/// The `plan` tool's writer/project for the line UI (see `tui_plan_origin`).
def line_plan_origin (st : WeaverState) : PlanOrigin :=
    let o : PlanOrigin := { model := st.run.session.config.model, project := line_project_of st } in
    o

def line_project_of (st : WeaverState) : String :=
    match st.place {
        Option.none => "",
        Option.some p => Path.to_string p.repo,
    }

/// The interactive sleep: `Terminal.poll`'s timeout IS a timed wait --
/// there is no sleep native (no new natives -- the recorded owner
/// decision) -- and it wakes early on a keypress, which a queued
/// Ctrl+C or a typed line only makes livelier (the gate's stale-key
/// drain swallows what it buffered).
pub def Dumb.poll_sleep (ms : I64) : IO Unit := do {
    let _ <- Terminal.poll ms;
    IO.pure unit
}

/// One loop step's outcome: the advanced state, and whether the loop
/// continues. EOF and `/quit` are the only things that end a session.
struct Step {
    state : WeaverState,
    again : Bool,
    /// The auto-continue prompt to feed as the next line (none normally).
    next : Option String,
}

/// Drive the session: prompt, read, route, repeat. EOF returns the
/// final state (the caller disposes what needs disposing); `/quit` does
/// the same through `state.quit`.
///
/// The read seam is `Unit -> IO (Option String)`, NOT a naked
/// `IO (Option String)`: in the compiled backend an `IO A` value is its
/// already-performed result (`RawIO.io` is a strict box, `io_bind` only
/// unwraps), so a naked action passed as a parameter would run ONCE at
/// the call site and serve the same line on every later bind. The
/// function form re-evaluates per call -- the same reason shuttle's
/// `emit` and `Gate.ask` seams are function-typed.
///
/// `#[terminating]`: the recursion is on the (external) input stream,
/// which no structural measure sees.
#[terminating]
pub def Dumb.run (log : Option Logger) (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) : IO WeaverState := do {
    let _ <- write (dumb_banner st);
    let first <- if st.auto_start then AutoContinue.next st st.run else IO.pure Option.none;
    dumb_loop log read write st first
}

/// The session loop. `pending` is an auto-continue line: it skips the read
/// (and the prompt) and runs as the next turn. The recursion is on the
/// external input stream, which no structural measure sees.
#[terminating]
def dumb_loop (log : Option Logger) (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (pending : Option String) : IO WeaverState := do {
    let w : String -> IO Unit := theme_write write st.colors;
    let line <- match pending {
        Option.some text => do {
            let _ <- write "[auto] continuing the plan\n";
            IO.pure (Option.some text)
        },
        Option.none => do {
            // A typed line is a human taking over: the no-progress streak
            // is about AUTO turns.
            let _ <- AutoContinue.reset_progress st;
            let _ <- write (prompt_line st);
            read unit
        },
    };
    let step <- step_of read w st line;
    if step.again then dumb_loop log read write step.state step.next else IO.pure step.state
}

/// The line-based UI's one-line launch banner (the TUI renders the full
/// colorful mark): `weaver · coding agent · provider/model`, dim.
def dumb_banner (st : WeaverState) : String :=
    let provider : String := st.provider in
    let model : String := st.run.session.config.model in
    let text : String := String.concat "weaver · coding agent · "
        (String.concat provider (String.concat "/" model)) in
    if st.colors
    then String.concat (class_code LineClass.hint) (String.concat text "\u{1b}[0m")
    else text

/// The dumb write, tinted through the theme by line class -- plain
/// when the session's colors are off (`NO_COLOR`).
def theme_write (write : String -> IO Unit) (colors : Bool) : String -> IO Unit :=
    fn (s : String) => write (Theme.tint colors s)

def step_of (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (line : Option String) : IO Step :=
    match line {
        Option.none => IO.pure (mk_step st false),
        Option.some s => route read write st (String.trim s),
    }

/// Empty input re-prompts; `!` runs a shell line; `/` goes to the command
/// table; anything else is one model turn.
def route (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (s : String) : IO Step :=
    if String.is_empty s then IO.pure (mk_step st true)
    else match Bang.command s {
        Option.some command => bang_turn write st command,
        Option.none =>
            if String.starts_with "/" s then slash_turn read write st s
            else model_turn read write st s,
    }

/// `! cmd`: run it, print its output, and keep the note for the next turn.
def bang_turn (write : String -> IO Unit) (st : WeaverState) (command : String) : IO Step :=
    if String.is_empty command then do {
        let _ <- write (String.concat Bang.usage "\n");
        IO.pure (mk_step st true)
    }
    else do {
        let out <- Bang.run st.store command;
        let _ <- write out;
        let st2 : WeaverState := { st with shell_notes := List.append st.shell_notes [Bang.note command out] };
        IO.pure (mk_step st2 true)
    }

def clear_shell_notes (st : WeaverState) : WeaverState :=
    let st2 : WeaverState := { st with shell_notes := List.empty } in
    st2

/// A skill's `/<name>` runs a turn with its instructions; any other `/`
/// line is a command.
def slash_turn (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (s : String) : IO Step := do {
    let sk <- Commands.skill_turn st s;
    match sk {
        Option.none => command_turn write st s,
        Option.some r => match r {
            Result.ok prompt => model_turn read write st prompt,
            Result.err e => do {
                let _ <- write (String.concat_list ["skill: ", e, "\n"]);
                IO.pure (mk_step st true)
            },
        },
    }
}

// ── The command half ───────────────────────────────────────────────────

def command_turn (write : String -> IO Unit) (st : WeaverState) (line : String) : IO Step := do {
    let r <- Commands.dispatch line st;
    command_result write st r
}

/// A failed command is the typed error (the dispatch's `Result.err`,
/// no state attached -- the caller's stands, session intact); a
/// successful one prints its output and continues (or quits).
def command_result (write : String -> IO Unit) (st : WeaverState) (r : Result WeaverError Effect) : IO Step :=
    match r {
        Result.err e => failed_step write st e,
        Result.ok e => command_ok write e,
    }

def command_ok (write : String -> IO Unit) (e : Effect) : IO Step := do {
    let _ <- write (String.concat e.output "\n");
    command_step e
}

/// `/quit`'s flag ends the loop; every other command continues it.
def command_step (e : Effect) : IO Step :=
    let st2 : WeaverState := e.state in
    IO.pure (mk_step st2 (Bool.not st2.quit))

// ── The model half ─────────────────────────────────────────────────────

/// One user input, one turn of shuttle's indexed loop -- possibly
/// several model calls when tools dispatch (the mock wire's script
/// indexes by assistant message, so a scripted turn 1 tool call plus a
/// scripted turn 2 answer is ONE input's worth of loop).
def model_turn (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (text : String) : IO Step :=
    if st.run.turns_left < 1 then budget_step write st else drive_turn read write st text

def budget_step (write : String -> IO Unit) (st : WeaverState) : IO Step := do {
    let _ <- write "turn budget spent -- raise it with /budget <n>, or /clear\n";
    IO.pure (mk_step st true)
}

def drive_turn (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (text : String) : IO Step := do {
    // No poll runs between lines here: cap the background logs per turn.
    let root <- Procs.root;
    let _ <- Procs.enforce_cap Option.none root Procs.max_log_bytes;
    // Autocompact BEFORE the user message lands (the post-turn delta and
    // the store's append-only blocks assume a stable base), and carry the
    // compacted state through the failure path too: `record_compacted`
    // already advanced the store's history_base, so reverting in memory
    // would diverge from disk.
    let ac <- Commands.autocompact st;
    match ac {
        Pair.pair st2 note => do {
            let _ <- write_note write note;
            let before : I64 := msg_len st2.run.session.history;
            // The next request's size is the LAST call's prompt, not the
            // turn's summed billed input (a tool-using turn re-sends the
            // prompt per call); the tracker owns that distinction.
            let tracker <- UsageTracker.start st2.run.session.spent;
            let st_t : WeaverState := set_on_usage st2 (UsageTracker.silent tracker);
            // Changes to the loaded AGENTS.md files ride the typed line.
            let instr <- Instructions.take_notes st2.instr_seen;
            // So do the `! cmd` results the model has not seen; they clear.
            let r <- ResultT.run (drive read write st_t (Inbox.with_notes (List.append instr st2.shell_notes) text));
            let last <- UsageTracker.last tracker;
            let st3 : WeaverState := clear_shell_notes (set_last_context_from st2 last r);
            // A plan-mode turn's text is captured and persisted; other
            // turns leave the stored plan untouched.
            let plan : Option String := Commands.plan_after_turn st2 before r;
            let stored <- Commands.store_turn_plan st2 plan;
            let _ <- write_note write stored;
            let st4 : WeaverState := match plan {
                Option.none => st3,
                Option.some p => Commands.set_plan st3 (Option.some p),
            };
            turn_result write st4 before r
        }
    }
}

/// The turn's last model call's prompt size (the status line takes
/// max(this, Compact.estimate) and autocompact compares against it).
def set_last_context_from (st : WeaverState) (last : Usage) (r : Result WeaverError RunState) : WeaverState :=
    match r {
        Result.err _ => st,
        Result.ok run2 =>
            let lc : I64 := Commands.turn_context st.run.session.spent last run2 in
            let st2 : WeaverState := { st with last_context := lc } in
            st2,
    }

/// The turn's `on_usage` seam, without losing the one already installed.
def set_on_usage (st : WeaverState) (f : Usage -> IO Unit) : WeaverState :=
    let base : RunState := st.run in
    let run2 : RunState := { base with on_usage := f } in
    let st2 : WeaverState := { st with run := run2 } in
    st2

def write_note (write : String -> IO Unit) (note : Option String) : IO Unit :=
    match note {
        Option.none => IO.pure unit,
        Option.some line => write (String.concat line "\n"),
    }

def turn_result (write : String -> IO Unit) (st : WeaverState) (before : I64) (r : Result WeaverError RunState) : IO Step :=
    match r {
        Result.err e => failed_turn write st e,
        Result.ok run2 => turn_ok write st before run2,
    }

/// A failed TURN (not a failed command): recoverable failures keep the
/// session and, in auto-with-plan, retry the plan's next step a bounded
/// number of times; a fatal class ends the run.
def failed_turn (write : String -> IO Unit) (st : WeaverState) (e : WeaverError) : IO Step := do {
    let _ <- write (String.concat "error: " (String.concat (WeaverError.show e) "\n"));
    if Bool.not (WeaverError.recoverable e)
    then IO.pure (mk_step (set_fatal st e) false)
    else retry_failed_turn write st
}

def retry_failed_turn (write : String -> IO Unit) (st : WeaverState) : IO Step := do {
    let cont <- AutoContinue.next st st.run;
    match cont {
        Option.none => stop_with_note write st st.run,
        Option.some text => do {
            let n <- AutoContinue.record_failure st;
            match n {
                Option.some k =>
                    if I64.gt k AutoContinue.max_failures
                    then stop_with_note write st st.run
                    else do {
                        let _ <- write (String.concat "[auto] retrying after a transient failure ("
                            (String.concat (I64.to_string k) (String.concat "/"
                                (String.concat (I64.to_string AutoContinue.max_failures) ")\n"))));
                        IO.pure (mk_continue st text)
                    },
                Option.none => stop_with_note write st st.run,
            }
        },
    }
}

/// One failure, classified through the one classification point: a
/// recoverable error prints `error: <show>` and the loop continues
/// with the session exactly as it was (the Phase 3 behavior, now
/// typed); a fatal one ALSO prints, then ends the run -- the state
/// carries the error out so `main` can exit 1.
def failed_step (write : String -> IO Unit) (st : WeaverState) (e : WeaverError) : IO Step := do {
    let _ <- write (String.concat "error: " (String.concat (WeaverError.show e) "\n"));
    if WeaverError.recoverable e
    then IO.pure (mk_step st true)
    else IO.pure (mk_step (set_fatal st e) false)
}

/// The turn's text reached stdout live through `emit`; all that is
/// left here is ending its line, adding the blank separator line
/// before the next prompt (Phase 11's spacing), and returning the
/// advanced state.
/// (The struct update lives in `advance_run`, not here: `{ x with
/// .. }` parses only in a plain body, not inside a do-block.)
def turn_ok (write : String -> IO Unit) (st : WeaverState) (before : I64) (run2 : RunState) : IO Step := do {
    let _ <- AutoContinue.clear_failures st;
    let _ <- write "\n\n";
    let _ <- print_diffs write before run2;
    let warn <- persist_turn st before run2;
    finish_turn write st before run2 warn
}

/// The hunk diff a write/edit tool result carries, when it has one.
def diff_part (out : String) : Option String :=
    match DiffTool.split out {
        Option.none => Option.none,
        Option.some pr => match pr { Pair.pair _ d => Option.some d },
    }

def print_one_diff (write : String -> IO Unit) (c : Content) : IO Unit :=
    match c {
        Content.tool_result _ out is_error =>
            if is_error then IO.pure unit
            else match diff_part out {
                Option.none => IO.pure unit,
                Option.some d => write (String.concat d "\n"),
            },
        _ => IO.pure unit,
    }

#[partial]
def print_content_diffs (write : String -> IO Unit) (cs : List Content) : IO Unit :=
    match cs {
        List.empty => IO.pure unit,
        List.cons c rest => do {
            let _ <- print_one_diff write c;
            print_content_diffs write rest
        },
    }

#[partial]
def print_msg_diffs (write : String -> IO Unit) (ms : List Message) : IO Unit :=
    match ms {
        List.empty => IO.pure unit,
        List.cons m rest => do {
            let _ <- print_content_diffs write m.content;
            print_msg_diffs write rest
        },
    }

/// Dumb mode has no transcript pane: print the turn's hunk diffs after its
/// text, so a write/edit is visible in every mode.
def print_diffs (write : String -> IO Unit) (before : I64) (run2 : RunState) : IO Unit := do {
    let delta : List Message := drop_msgs before run2.session.history;
    print_msg_diffs write delta
}

/// Same contract as the TUI: a store error disables persistence and
/// says so ONCE, instead of silently rewriting the same history block
/// on every later turn. A clean turn asks `AutoContinue` whether the next
/// turn should start on its own.
def finish_turn (write : String -> IO Unit) (st : WeaverState) (before : I64) (run2 : RunState) (warn : Option String) : IO Step :=
    match warn {
        Option.none => finish_clean write st before run2,
        Option.some e => warn_turn write st run2 e,
    }

def finish_clean (write : String -> IO Unit) (st : WeaverState) (before : I64) (run2 : RunState) : IO Step := do {
    let st4 : WeaverState := advance_run st run2;
    let delta : List Message := drop_msgs before run2.session.history;
    // A truncated (or refused) reply is a normal finish, but never a
    // silent one.
    let _ <- write_note write (AutoContinue.finish_note run2);
    let stalled <- AutoContinue.note_turn st4 run2 delta;
    match stalled {
        Option.some line => do {
            let _ <- write (String.concat line "\n");
            IO.pure (mk_step st4 true)
        },
        Option.none => do {
            let cont <- AutoContinue.next st4 run2;
            match cont {
                Option.none => stop_with_note write st4 run2,
                Option.some text => IO.pure (mk_continue st4 text),
            }
        },
    }
}

/// The turn chain ended: say why -- the turn budget (every mode) and a
/// linked plan with no next action, the two silent stops this closes.
def stop_with_note (write : String -> IO Unit) (st : WeaverState) (run2 : RunState) : IO Step := do {
    let budget <- AutoContinue.budget_note st run2;
    let _ <- write_note write budget;
    let stall <- AutoContinue.stall_note st;
    let _ <- write_note write stall;
    IO.pure (mk_step st true)
}

def mk_continue (st : WeaverState) (text : String) : Step :=
    let s : Step := { state := st, again := true, next := Option.some text } in
    s

def warn_turn (write : String -> IO Unit) (st : WeaverState) (run2 : RunState) (e : String) : IO Step := do {
    let line : String := String.concat "warning: session persistence disabled: " (String.concat e "\n");
    let _ <- write line;
    IO.pure (mk_step (disable_store (advance_run st run2)) true)
}

def disable_store (st : WeaverState) : WeaverState :=
    let st2 : WeaverState := { st with store := Option.none } in
    st2

/// The history delta of a successful dumb-mode turn (dumb mode has no
/// transcript block log -- the session file is the record). An error
/// rides back to `turn_ok`, which disables persistence.
def persist_turn (st : WeaverState) (before : I64) (run2 : RunState) : IO (Option String) :=
    match st.store {
        Option.none => IO.pure Option.none,
        Option.some s => do {
            let delta : List Message := drop_msgs before run2.session.history;
            let r <- Store.record_history s run2.session delta;
            IO.pure (match r { Result.err e => Option.some e, Result.ok _ => Option.none })
        },
    }

#[partial]
def msg_len (ms : List Message) : I64 :=
    match ms {
        List.empty => 0,
        List.cons _ rest => 1 + msg_len rest,
    }

#[partial]
def drop_msgs (n : I64) (ms : List Message) : List Message :=
    if n < 1 then ms
    else match ms {
        List.empty => ms,
        List.cons _ rest => drop_msgs (n - 1) rest,
    }

def advance_run (st : WeaverState) (run2 : RunState) : WeaverState :=
    let st2 : WeaverState := { st with run := run2 } in
    st2

/// Append the user message, rebuild the gate for the CURRENT mode (the
/// gate closes over the mode it was built with), and drive the loop to
/// the end of the turn -- the returned `RunState` carries the advanced
/// session, the spent budget and the grown always-cache. Phase 9: the
/// drive seam is `ResultT WeaverError IO` -- shuttle's `String` errors
/// cross the boundary through `WeaverError.of_shuttle` (the one wrap,
/// provider-tagged: everything this seam produces is a wire failure).
def drive (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (text : String) : ResultT WeaverError IO RunState :=
    drive_ready read write st text

def drive_ready (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (text : String) : ResultT WeaverError IO RunState :=
    ResultT.mk (do {
        let spend <- Ref.new usage_zero;
        let first <- ResultT.run (drive_spending read write st text spend);
        match first {
            Result.ok run2 => IO.pure (Result.ok run2),
            Result.err e => retry_clamped read write st text spend e,
        }
    })

/// A provider 400 that names the model's max_tokens limit lowers the
/// session's budget and retries the turn ONCE. The failed attempt's state
/// is gone (`Agent.exec` returns the error alone), so the retry starts
/// from the pre-turn state; the user message was never persisted.
def retry_clamped (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (text : String) (spend : Ref Usage) (e : WeaverError) : IO (Result WeaverError RunState) := do {
    let msg : String := WeaverError.show e;
    match Weaver.max_tokens_reclamp st.run.session.config msg {
        Option.none => IO.pure (Result.err e),
        Option.some pr => match pr {
            Pair.pair n note => do {
                let _ <- write (String.concat note "\n");
                let st2 : WeaverState := set_max_tokens st n;
                ResultT.run (drive_spending read write st2 text spend)
            },
        },
    }
}

// ── the `ask` tool's line seam ──────────────────────────────────────────

def ask_line (read : Unit -> IO (Option String)) (write : String -> IO Unit) (spec : AskSpec) : IO AskReply := do {
    let _ <- write (String.concat (AskTool.line_prompt spec) "");
    let line <- read unit;
    match line {
        Option.none => IO.pure AskTool.cancelled_reply,
        Option.some text => IO.pure (AskTool.parse_line spec text),
    }
}

def ask_seam_line (read : Unit -> IO (Option String)) (write : String -> IO Unit) : AskSeam :=
    let s : AskSeam := { ask := fn (spec : AskSpec) => ask_line read write spec } in
    s

// The IO work (`gate_for`) and the `ResultT` work (`drive_loop`) never
// share a do-block: `ResultT.mk (do { ... ResultT.run ... })` is the one
// shape both checkers and the compiled backend accept (see `drive_ready`).
def drive_spending (read : Unit -> IO (Option String)) (write : String -> IO Unit) (st : WeaverState) (text : String) (spend : Ref Usage) : ResultT WeaverError IO RunState :=
    ResultT.mk (do {
        let base : RunState := st.run;
        // The shell is re-registered per turn so its task dir and scratch env
        // follow the current session (`/clear`, `/resume`).
        let with_task : RunState := { base with reg := Instructions.attaching st.instr_seen st.place st.trusted
            (ToolRegistry.register (SkillTool.impl st.skills) (ToolRegistry.register (AskTool.impl st.mode (Option.some (ask_seam_line read write))) (ToolRegistry.register (PlanTool.impl st.store st.plan_repo (Place.cwd_of st.place) (Option.some (line_plan_origin st))) (ToolRegistry.register (TodoTool.impl st.store)
                (ToolRegistry.register (WeaverShell.impl Option.none WeaverShell.never_stop st.store)
                    (ToolRegistry.register (Subagent.task_tool base.session.config st.instructions Option.none Option.none silent_stop spend) base.reg)))))),
            side_spend := Subagent.drain spend };
        let gated <- gate_for st text read (theme_write write st.colors) with_task;
        let ready : RunState := append_user gated text;
        ResultT.run (drive_loop ready)
    })

/// `Loop.run_state`'s shape minus the projection: `Agent.exec` gives
/// back the WHOLE `RunState`, and Weaver needs it -- the always-cache
/// lives there and must survive across inputs. `Agent.exec`'s own seam
/// stays `ResultT String IO` (shuttle keeps `String`, Design 7); the
/// conversion runs it to a `Result` and re-wraps. (NOT `ResultT.lift`:
/// the lift-in-a-do-block shape crashes the compiled backend -- a
/// scratch repro confirmed it in isolation, while this
/// `ResultT.mk (do { let r <- ResultT.run ... })` shape is the one
/// `main.mo`'s `mcp_proxy_run` already uses.)
def drive_loop (run : RunState) : ResultT WeaverError IO RunState :=
    ResultT.mk (do {
        let r <- ResultT.run (Agent.exec Loop.iterate run);
        return (shuttle_result r)
    })

def shuttle_result (r : Result String (Pair RunState Unit)) : Result WeaverError RunState :=
    match r {
        Result.err e => Result.err (WeaverError.of_shuttle e),
        Result.ok p => Result.ok (run_of_pair p),
    }

def run_of_pair (p : Pair RunState Unit) : RunState :=
    match p { Pair.pair r _ => r }

def gate_for (st : WeaverState) (line : String) (read : Unit -> IO (Option String)) (write : String -> IO Unit) (base : RunState) : IO RunState := do {
    let plan <- AutoContinue.plan_context st.store;
    let ctx : AutoCtx := {
        cfg := st.run.session.config,
        intent := Classify.with_plan (Classify.intent st.run.session.history line) plan,
        cache := st.verdicts,
        log := Option.none,
        on_danger := st.auto_on_danger,
    };
    // Phase 7: the Gate is built by the policy and read back out of the
    // mounted `approver` service -- the mount site a plugin will shadow.
    let policy_gate : Gate := Gate.weaver st.mode st.grants (Place.cwd_of st.place) (Store.scratch_of st.store) (Option.some ctx) read write;
    let approver : Service ApproverConfig := Approver.linear policy_gate;
    let r2 : RunState := { base with gate := Approver.gate approver, send_history := Commands.send_history_for st,
        output_ceiling := Commands.output_ceiling_for st, continue_cutoffs := Commands.cutoff_continues };
    IO.pure r2
}

def append_user (run : RunState) (text : String) : RunState :=
    let m : Message := { role := Role.user, content := [Content.text text] } in
    let history2 : List Message := List.append run.session.history [m] in
    let s2 : Session := { (run.session) with history := history2 } in
    let r2 : RunState := { run with session := s2 } in
    r2

// ── The status/prompt line ─────────────────────────────────────────────

/// The one line before every read: the mode (the `[auto]` chip is the
/// trust cue; there is no warning prefix), the provider/model,
/// the turn budget, and the token spend from the session's own
/// accounting, followed by dumb mode's own `"> "` prompt. `tui_app.mo`'s
/// status bar reuses `Dumb.status_fields` for everything up to that
/// prompt -- the input box IS the prompt there -- so the two UIs never
/// drift on what the status line shows. Mode-colored through the
/// theme's status code when colors are on.
def prompt_line (st : WeaverState) : String :=
    let plain : String := Dumb.status_fields st ++ "> " in
    if Bool.not st.colors
    then plain
    else
        let code : String := theme_status_code st.mode in
        String.concat code (String.concat plain "\u{1b}[0m")

/// Everything `prompt_line` shows except the trailing `"> "` prompt.
pub def Dumb.status_fields (st : WeaverState) : String :=
    let spent : Usage := st.run.session.spent in
    let turns : String := I64.to_string st.run.session.turns in
    let budget_text : String := I64.to_string st.budget in
    let in_text : String := format_tokens spent.input_tokens in
    let out_text : String := format_tokens spent.output_tokens in
    let cached_text : String := format_tokens spent.cached_tokens in
    let head : String := "["
        ++ Mode.show st.mode
        ++ "] "
        ++ st.provider
        ++ "/"
        ++ st.run.session.config.model
        ++ " | turns "
        ++ turns
        ++ "/"
        ++ budget_text
        ++ " | ctx "
        ++ ctx_text st in
    head ++ " | spent in " ++ in_text ++ ", out " ++ out_text ++ ", cached " ++ cached_text ++ Dumb.cache_share spent

/// ` (87%)`: the share of all prompt tokens so far served from the
/// provider's cache (the wires count cached tokens inside `input_tokens`),
/// so a caching regression shows on the status line. Empty before any
/// cache hit.
pub def Dumb.cache_share (spent : Usage) : String :=
    if Bool.or (I64.lt spent.cached_tokens 1i64) (I64.lt spent.input_tokens 1i64) then ""
    else String.concat " (" (String.concat (I64.to_string (spent.cached_tokens * 100i64 / spent.input_tokens)) "%)")

/// `12.3k/128k (10%)`, or just the count when autocompact is disabled
/// by a zero window (a percentage of zero is meaningless).
def ctx_text (st : WeaverState) : String :=
    let used : I64 := Commands.context_used st in
    let window : I64 := st.context_window in
    if I64.lt window 1
    then format_tokens used
    else
        let pct : I64 := Commands.context_percent st in
        String.concat (format_tokens used) (String.concat "/"
            (String.concat (format_tokens window)
                (String.concat " (" (String.concat (I64.to_string pct) "%)"))))

// ── helpers ─────────────────────────────────────────────────────────────

def mk_step (st : WeaverState) (again : Bool) : Step :=
    let s : Step := { state := st, again := again, next := Option.none } in
    s
