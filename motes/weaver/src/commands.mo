/// Weaver's slash-command table -- weaver.md Phase 3 (completed in
/// Phase 6): input starting with `/` routes here before it ever
/// reaches the model. The builtin commands are a `BTreeMap` keyed by
/// their name, and Phase 7 mounts extra ones as Loom `Strand`s: a mount
/// appends a `MountedCommand` to the session's `mounted` ref and its
/// disposer removes it, so a plugin/MCP line can add `/name` and take it
/// away again without touching the table. The handler signature is
/// unchanged by mounting (`SlashCommand.run`).
///
/// The interactive state lives here (not in `dumb.mo`) because the
/// commands are its only other writer: the dumb loop threads it,
/// commands change it. The session, registry, budget and always-cache
/// ride inside shuttle's `RunState` -- Elm state, there is no `IORef`
/// -- and Weaver's own knobs (mode, preset name, the total turn
/// budget) sit beside it.
///
/// Phase 9: a dispatch is `IO (Result WeaverError Effect)` -- a FAILED
/// command is the `Result.err`, not an output line that happens to
/// start with `save failed:`. The error carries no state, so the
/// caller's stands untouched (session intact); the caller classifies
/// it through `WeaverError.recoverable`.
use weaver::tasks {TaskEntry, Tasks.list, Tasks.line}
use weaver::todo {Todo.read, Todo.write, Todo.summary, Todo.lines}
use weaver::btw {Btw.ask}
use weaver::place {SessionPlace, Place.cwd_of}
use shuttle::provider {ProviderConfig, Effort, Effort.text, Effort.parse, Effort.all}
use shuttle::registry {ToolRegistry}
use shuttle::session {Session, Session.save, Session.load}
use shuttle::message {Message, Usage}
use weaver::usage {Usage.delta}
use shuttle::message_types {Role, Content}
use shuttle::agent {RunState}
use shuttle::context {usage_zero, trim}
use shuttle::tool {ToolSpec}
use shuttle::gate {Capability}
use weaver::policy {Mode, Mode.show, Mode.parse, Mode.approve_plan, AutoDanger, AutoDanger.parse, AutoDanger.show, Verdict}
use weaver::gate {cap_name}
use weaver::provider_file {
    ProviderFile.render_table, ProviderFile.render_defaults,
    ProviderFile.global_path, ProviderFile.load_trusted,
}
use weaver::key_source {
    KeyBackend, KeySource.resolve, KeySource.describe, KeySource.backend_text,
    Keyring.get, Keyring.put, Keyring.forget, KeyCommand.try_get, ResolvedKey,
}
use weaver::providers {
    ProviderSpec, Providers.find, Providers.names, Providers.unknown,
    Providers.config_of, Providers.config_keyed, Providers.keys_of_table,
    Providers.names_of_keys, Weaver.preset, Weaver.config_for,
    Weaver.preferred_model, Weaver.model_for, Weaver.provider_of,
    Weaver.clamp_cfg, Weaver.migrate_max_tokens, Weaver.max_tokens_reclamp,
    Weaver.output_cap_opt,
}
use weaver::catalog {Catalog.fetch, Catalog.lookup, Catalog.remember, Catalog.render, Catalog.note}
use weaver::compact {Compact.threshold, Compact.should_compact, Compact.estimate, Compact.compact, Compact.keep_budget, Compact.Outcome}
use weaver::fold {Fold.resume_budget, Fold.fold_session, Fold.digest_note}
use weaver::error {WeaverError, WeaverError.of_shuttle}
use weaver::store {
    StoreState, Store.new_session, Store.load_session, Store.load_session_base, Store.sessions_in,
    Store.import_session, Store.session_dir, Store.base_name, Store.record_compacted,
    Store.read_plan, Store.write_plan, Store.append_history_note,
    SessionInfo, TitleField, StoreMeta, Store.list_sessions, Store.read_meta, Store.write_title,
    Store.derive_name, Store.derive_description, Store.scratch_of, Store.ensure_scratch,
}
use std::path {Path, Path.of, Path.parent, Path.to_string, Path.beq, Path.file_name}
use std::io {IO.is_dir, IO.current_time_nano}
use std::map {Map, BTreeMap}
use std::list {List.intercalate, List.any, List.filter}
use std::ref {Ref, Ref.get, Ref.modify, Ref.set}
use std::concurrent::cancel {Cancel}
use std::concurrent::combine {sleepIO}
use loom::strand {Active, Strand, Strand.bracket}
use parsec::number {parse_i64}
use weaver::permissions {
    PermGrant, PermScope, Permissions.get, Permissions.add, Permissions.revoke,
    Permissions.revoke_cap, Permissions.clear, PermGrant.describe, Permissions.render,
}
use weaver::settings {SettingsUpdate, Settings.save}
use weaver::procs {ProcEntry, Procs.list, Procs.kill}
use weaver::logs {Logs.latest_path, Logs.tail, Logs.detect_crash}
use weaver::trust {Trust.items, Trust.record_path, Trust.remember}
use weaver::skills {Skill, SkillScan, Skills.discover, Skills.user_root, Skills.find, Skills.expand, Skills.listing, Skills.with_index}
use weaver::plugins {PluginFile, PluginScan, Plugins.user_root, Plugins.discover, Plugins.describe, Plugins.reload_note}
use weaver::plan_file {
    PlanRepo, PlanDoc, PlanEntry, PlanEntry.line, PlanFile.read, PlanFile.linked, PlanFile.link,
    PlanRepo.capture, PlanRepo.list, PlanRepo.list_all, PlanRepo.set_status, PlanRepo.add_session, Stored,
}
use weaver::instructions {InstrFile, Instructions.user_path, Instructions.discover, Instructions.note, Instructions.current, Instructions.reset, Instructions.label, Prompt.system_at}

/// Everything the interactive session carries between inputs.
/// `run` is shuttle's own state (session, registry, turn budget, gate,
/// always-cache) so the whole turn loop advances it; `budget` is the
/// TOTAL for the session (what `/resume` recomputes `turns_left`
/// against); `mcps` is the mounted `--mcp` servers' commands (what
/// `/mcp` lists); `keys` is the merged `[api_keys]` table (what
/// `/provider` re-resolves a swap's direct key from -- weaver.md Phase
/// 10); `quit` is the `/quit` flag the loop ends on; `fatal` is the
/// non-recoverable error that ended the run early, if one did
/// (`main` exits 1 when it is set).
pub struct WeaverState {
    run : RunState,
    mode : Mode,
    provider : String,
    budget : I64,
    /// Autocompact's estimate: `context_window * compact_at / 100`
    /// estimated tokens; a zero window disables it.
    context_window : I64,
    compact_at : I64,
    /// The resume-time fold's tail budget (`fold.mo`): the most of a
    /// resumed history that stays verbatim; the older prefix becomes one
    /// digest. None means the window-derived default
    /// (`Fold.resume_budget`); a value of 0 disables folding. Resolved
    /// from the `resume_fold` setting at startup and by `/settings`.
    resume_fold : Option I64 := Option.none,
    /// The last plan-mode assistant text (`/plan`'s display, persisted
    /// in the session store's meta).
    plan : Option String := Option.none,
    /// The real prompt size of the last model call -- `Usage.input_tokens`
    /// of that request, cached tokens included. The status line and
    /// autocompact prefer it over the byte estimate.
    last_context : I64 := 0,
    /// Session approval grants: weaver owns them (shuttle's per-capability
    /// `always` cache stays empty), so `/permissions` can inspect and
    /// clear them. None in tests/headless states.
    grants : Option (Ref (List PermGrant)) := Option.none,
    /// Where weaver runs (`PWD` at startup, and its git repo). A `repo`
    /// grant is scoped to `cwd` -- lexical scope, not a sandbox -- and new
    /// sessions record it so `--continue` stays in the repo.
    place : Option SessionPlace := Option.none,
    mcps : List String,
    /// The merged `[api_keys]` table, from `providers.toml`: the chosen
    /// provider's entry (when present) lands in the config as the DIRECT
    /// key, which then beats the env var at send time.
    keys : BTreeMap String String,
    /// Every provider this run may use, from `providers.toml` (or the
    /// built-in table when no file exists). A name resolves against this,
    /// never against a chain of hard-coded branches, so adding a provider
    /// is a config edit rather than a weaver build.
    providers : BTreeMap String ProviderSpec,
    /// Where keys come from: file, keyring, a secrets-manager command, or
    /// the environment (`key_source.mo`).
    backend : KeyBackend := KeyBackend.default,
    /// The last model list fetched per provider (`/model` with
    /// no argument, a `/provider` choice). The API is the authority; this
    /// is only the session's cache of its answer.
    catalog : BTreeMap String (List String),
    quit : Bool,
    fatal : Option WeaverError := Option.none,
    /// The dumb UI's palette switch: `NO_COLOR` (or a future --no-color)
    /// turns it off; the TUI always colors its own screen. Spell it at
    /// every WeaverState literal -- an omitted non-defaulted field has
    /// been seen to check clean and fill garbage at runtime.
    colors : Bool := true,
    /// The session's name as the top of the screen shows it: `/name`, the
    /// generated title, or the first message's; none for a fresh session.
    name : Option String := Option.none,
    /// The user trusts this project's AGENTS.md and `.weaver/config.toml`
    /// (`trust.mo`): asked at startup, or `/trust`.
    trusted : Bool := false,
    /// The AGENTS.md files in the system prompt (`instructions.mo`).
    instructions : List InstrFile := List.empty,
    /// The instruction files as the model last saw them: a turn's change
    /// notes diff against this and advance it (`Instructions.take_notes`).
    instr_seen : Option (Ref (List InstrFile)) := Option.none,
    /// The active session directory, when persistence is available; none
    /// degrades to the pre-store in-memory behaviour.
    store : Option StoreState,
    /// Auto mode's answer to a dangerous verdict (`auto_on_danger`).
    auto_on_danger : AutoDanger := AutoDanger.refuse_it,
    /// Auto mode's verdicts, keyed per pick and intent (`classify.mo`).
    verdicts : Option (Ref (BTreeMap String Verdict)) := Option.none,
    /// Where captured plans are stored (`plan_file.mo`); none when nothing
    /// names a place (no HOME, no setting).
    plan_repo : Option PlanRepo := Option.none,
    /// `--mode auto --plan <key>`: fire the linked plan's first turn at
    /// startup instead of waiting for a user line.
    auto_start : Bool := false,
    /// Consecutive failed turns in auto-with-plan mode (bounded retry,
    /// `auto_continue.mo`); none disables the retry.
    auto_failures : Option (Ref I64) := Option.none,
    /// Auto mode's safety net (the danger scan and the classifier). Off
    /// (the `auto_safety = false` setting) runs every tool unasked.
    auto_safety : Bool := true,
    /// The discovered Agent Skills (`skills.mo`): indexed in the system
    /// prompt, loaded by the `skill` tool or `/<name>`.
    skills : List Skill := List.empty,
    /// Commands mounted as Loom `Strand`s (Phase 7): plugin/MCP lines
    /// prepend here and their disposer removes them; `command_table` is
    /// the builtin floor. None in tests that never mount one. Spell it at
    /// every full `WeaverState` literal (an omitted field has filled
    /// garbage at run time).
    mounted : Option (Ref (List MountedCommand)) := Option.none,
    /// Auto mode's no-progress streak: (consecutive turns with no tool
    /// call and no plan change, the plan fingerprint at the last turn).
    /// `auto_continue.mo` stops the chain at `max_no_progress`.
    auto_progress : Option (Ref (Pair I64 String)) := Option.none,
    /// Where the TUI writes a fatal error so `main` can exit 1 after the
    /// app closes (the app's own state is gone by then).
    fatal_out : Option (Ref (Option WeaverError)) := Option.none,
    /// The running turn's cancellation token. The turn fiber stores its
    /// token here before the loop runs; Esc and the monitor fire whatever
    /// is there, and the turn's `should_stop` seam reads the same token.
    cancel_slot : Option (Ref (Option Cancel)) := Option.none,
    /// The context size at which the last autocompact FAILED. A failed
    /// summarization leaves the session over the threshold, so without
    /// this the next turn would try again, and the one after, spending a
    /// full output budget each time and compacting nothing (the
    /// `hit max_tokens` loop seen in s-3528886). A retry is allowed once
    /// the context has grown by a further `Compact.keep_budget` share, so
    /// a genuinely fixed provider setting gets through on the next turn
    /// while a persistent failure is reported once, not every turn.
    compact_failed_at : I64 := 0,
    /// `! cmd` results the model has not seen yet (`bang.mo`): they ride
    /// the next submitted line, then clear.
    shell_notes : List String := List.empty,
}

/// What a command did to the transcript: ordinary output appends,
/// `/clear` and `/resume` replace the window with another session's.
pub type TranscriptChange {
    keep,
    reset,
}

/// One command's outcome: the advanced state, the line(s) to print, and
/// whether the transcript window is replaced. The caller owns the
/// printing -- a command talks only through this. This is the SUCCESS
/// shape only: a failure is the dispatch's `Result.err`.
pub struct Effect {
    state : WeaverState,
    output : String,
    transcript : TranscriptChange,
    /// A model list the TUI should show as a picker (none in dumb mode,
    /// which prints `output` instead).
    picker : Option (List String) := Option.none,
}

/// One table entry -- a uniform signature. Mounting (Phase 7) changes
/// WHERE a command is looked up, never how it runs.
pub struct SlashCommand {
    run : String -> WeaverState -> IO (Result WeaverError Effect),
}

/// A command added after startup by a Phase 7 mount. A one-constructor
/// `type` rather than a struct: it is built inside `Commands.mount`'s
/// thunk, where an annotated struct literal would need its own def.
pub type MountedCommand {
    mounted_command (name : String) (command : SlashCommand)
}

pub def MountedCommand.name (m : MountedCommand) : String :=
    match m { mounted_command n _ => n }

pub def MountedCommand.command (m : MountedCommand) : SlashCommand :=
    match m { mounted_command _ c => c }

#[partial]
def mounted_lookup (cmd : String) (ms : List MountedCommand) : Option SlashCommand :=
    match ms {
        List.empty => Option.none,
        List.cons m rest =>
            if String.beq (MountedCommand.name m) cmd
            then Option.some (MountedCommand.command m)
            else mounted_lookup cmd rest,
    }

#[partial]
def mounted_remove (cmd : String) (ms : List MountedCommand) : List MountedCommand :=
    match ms {
        List.empty => List.empty,
        List.cons m rest =>
            if String.beq (MountedCommand.name m) cmd
            then mounted_remove cmd rest
            else List.cons m (mounted_remove cmd rest),
    }

/// Mount one command as a `Strand`. Running the returned strand registers
/// it; running its disposer -- directly, or through `Strand.sealed` over
/// the stack a mount site kept -- unmounts it. The builtin table is
/// never touched, so unmounting a plugin line cannot shadow a builtin.
pub def Commands.mount (mounts : Ref (List MountedCommand)) (name : String) (c : SlashCommand) : Strand Active Active Unit :=
    Strand.bracket
        (fn (_ : Unit) => do {
            let _ <- Ref.modify mounts (fn (ms : List MountedCommand) =>
                List.cons (MountedCommand.mounted_command name c) ms);
            IO.pure unit
        })
        (fn (_ : Unit) => do {
            let _ <- Ref.modify mounts (fn (ms : List MountedCommand) => mounted_remove name ms);
            IO.pure (Result.ok unit)
        })

/// Mounted first, builtin second: a plugin cannot replace `/quit`, but it
/// may add `/deploy`.
def find_command (cmd : String) (st : WeaverState) : IO (Option SlashCommand) :=
    match st.mounted {
        Option.none => IO.pure (Map.lookup cmd command_table),
        Option.some r => do {
            let ms <- Ref.get r;
            match mounted_lookup cmd ms {
                Option.some c => IO.pure (Option.some c),
                Option.none => IO.pure (Map.lookup cmd command_table),
            }
        },
    }

pub def Effect.ok (st : WeaverState) (output : String) : Effect :=
    let e : Effect := { state := st, output := output, transcript := TranscriptChange.keep, picker := Option.none } in
    e

/// A command that switched sessions: the caller loads the new window.
pub def Effect.reset (st : WeaverState) (output : String) : Effect :=
    let e : Effect := { state := st, output := output, transcript := TranscriptChange.reset, picker := Option.none } in
    e

/// Every handler's success shape: the effect, wrapped in the typed
/// `Result` the dispatch contract speaks. (NOT `ok` -- the bare name
/// collides with the `Result.ok` constructor at evaluation time: the
/// checker resolves the local def, the evaluator does not, and every
/// call misapplies the constructor instead.)
def respond (st : WeaverState) (output : String) : IO (Result WeaverError Effect) :=
    IO.pure (Result.ok (Effect.ok st output))

/// The command table -- the whole `/`-surface, weaver.md Phase 6's
/// final shape.
pub def command_table : BTreeMap String SlashCommand :=
    command_map
        [Pair.pair "/btw" (SlashCommand.mk cmd_btw),
            Pair.pair "/budget" (SlashCommand.mk cmd_budget),
            Pair.pair "/clear" (SlashCommand.mk cmd_clear),
            Pair.pair "/compact" (SlashCommand.mk cmd_compact),
            Pair.pair "/h" (SlashCommand.mk cmd_help),
            Pair.pair "/help" (SlashCommand.mk cmd_help),
            Pair.pair "/mcp" (SlashCommand.mk cmd_mcp),
            Pair.pair "/mode" (SlashCommand.mk cmd_mode),
            Pair.pair "/model" (SlashCommand.mk cmd_model),
            Pair.pair "/name" (SlashCommand.mk cmd_name),
            Pair.pair "/describe" (SlashCommand.mk cmd_describe),
            Pair.pair "/permissions" (SlashCommand.mk cmd_permissions),
            Pair.pair "/settings" (SlashCommand.mk cmd_settings),
            Pair.pair "/skills" (SlashCommand.mk cmd_skills),
            Pair.pair "/plugins" (SlashCommand.mk cmd_plugins),
            Pair.pair "/plan" (SlashCommand.mk cmd_plan),
            Pair.pair "/plans" (SlashCommand.mk cmd_plans),
            Pair.pair "/provider" (SlashCommand.mk cmd_provider),
            Pair.pair "/providers" (SlashCommand.mk cmd_providers),
            Pair.pair "/q" (SlashCommand.mk cmd_quit),
            Pair.pair "/quit" (SlashCommand.mk cmd_quit),
            Pair.pair "/resume" (SlashCommand.mk cmd_resume),
            Pair.pair "/save" (SlashCommand.mk cmd_save),
            Pair.pair "/log" (SlashCommand.mk cmd_log),
            Pair.pair "/processes" (SlashCommand.mk cmd_processes),
            Pair.pair "/tasks" (SlashCommand.mk cmd_processes),
            Pair.pair "/procs" (SlashCommand.mk cmd_processes),
            Pair.pair "/thinking" (SlashCommand.mk cmd_thinking),
            Pair.pair "/todos" (SlashCommand.mk cmd_todos),
            Pair.pair "/tools" (SlashCommand.mk cmd_tools),
            Pair.pair "/trust" (SlashCommand.mk cmd_trust),
            Pair.pair "/memory" (SlashCommand.mk cmd_memory)]

def command_map (cs : List (Pair String SlashCommand)) : BTreeMap String SlashCommand :=
    match cs {
        List.empty => BTreeMap.empty,
        List.cons p rest => match p { Pair.pair name c => Map.insert name c (command_map rest) },
    }

/// Route one `/`-line: split at the first space, look the command up
/// (mounted first, then builtin), run it. Unknown names get `/help`'s
/// hint, not silence.
pub def Commands.dispatch (line : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match split_command line {
        Pair.pair cmd arg => do {
            let found <- find_command cmd st;
            match found {
                Option.some c => dispatch_command c arg st,
                Option.none => unknown_effect cmd st,
            }
        },
    }

/// Apply a table entry. The handler is bound out of the struct first:
/// `c.run arg st` at the call site would desugar the field access as a
/// receiver call (`SlashCommand.run c`) and misapply -- the same reason
/// `loop.mo` binds `run` out of `ToolImpl` before calling it.
def dispatch_command (c : SlashCommand) (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match c {
        { run, .. } => run arg st
    }

/// `"/mode plan"` -> `("/mode", "plan")`: the command word keeps its
/// leading `/`, the argument is trimmed, and either half may be empty.
def split_command (line : String) : Pair String String :=
    match first_space line 0 {
        Result.err _ => Pair.pair line "",
        Result.ok sp => Pair.pair (String.slice line 0 sp) (String.trim (String.drop (sp + 1) line)),
    }

/// The index of the first space in `s` at or after `i`, or `err` when
/// there is none. `#[terminating]`: `i` counts up to the length.
#[terminating]
def first_space (s : String) (i : I64) : Result String I64 :=
    if String.length s < i + 1
    then Result.err "no space"
    else if String.slice s i 1 == " "
    then Result.ok i
    else first_space s (i + 1)

// ── The commands ───────────────────────────────────────────────────────

/// `/mode` with no argument shows; with one of the four names, sets.
/// The gate is rebuilt by the dumb loop from the mode before every
/// turn, so a mode change takes effect on the very next model call.
def cmd_mode (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg
    then respond st (String.concat "mode: " (Mode.show st.mode))
    else mode_of arg st

def mode_of (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match Mode.parse arg {
        Option.none =>
            respond st (String.concat "unknown mode: " (String.concat arg " (manual | plan | allow_edit | auto)")),
        Option.some m =>
            let st2 : WeaverState := set_mode st m in
            respond st2 (String.concat "mode: " (Mode.show m)),
    }

/// `/budget [n]` -- the session's total MODEL-CALL budget. A turn is
/// one model call, so a tool-using turn spends several; the total spans
/// a save/resume. Raising it mid-session is the way out of a spent
/// budget without `/clear` losing the conversation.
def cmd_budget (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg
    then respond st (budget_line st)
    else match parse_i64 arg {
        Option.none => respond st (String.concat "budget: "
            (String.concat arg " is not a number (usage: /budget <n>)")),
        Option.some n =>
            let used : I64 := st.run.session.turns in
            if n < used
            then
                let used_text : String := I64.to_string used in
                let msg : String := String.concat "budget: "
                    (String.concat arg (String.concat " is below the "
                        (String.concat used_text " turns already spent"))) in
                respond st msg
            else
                let st2 : WeaverState := set_budget st n in
                respond st2 (budget_line st2),
    }

// ── Plan capture ───────────────────────────────────────────────────────
// `/plan` shows the plan-mode turn's text even after the mode dropped, so
// the text is captured when the turn lands instead of re-derived later.

#[partial]
def content_text (cs : List Content) (acc : String) : String :=
    match cs {
        List.empty => acc,
        List.cons c rest =>
            match c {
                Content.text s => content_text rest (String.concat acc s),
                _ => content_text rest acc,
            },
    }

def assistant_text (m : Message) : Option String :=
    match m.role {
        Role.assistant =>
            let t : String := String.trim (content_text m.content "") in
            if String.is_empty t then Option.none else Option.some t,
        _ => Option.none,
    }

#[partial]
def last_assistant_go (ms : List Message) : Option String :=
    match ms {
        List.empty => Option.none,
        List.cons m rest =>
            match last_assistant_go rest {
                Option.some t => Option.some t,
                Option.none => assistant_text m,
            },
    }

/// The last non-empty assistant text in a history (the plan a plan-mode
/// turn produced).
pub def Commands.last_assistant_text (history : List Message) : Option String :=
    last_assistant_go history

#[partial]
def has_tool_use (cs : List Content) : Bool :=
    match cs {
        List.empty => false,
        List.cons c rest => match c {
            Content.tool_use _ _ _ => true,
            _ => has_tool_use rest,
        },
    }

#[terminating]
def last_message_go (ms : List Message) (last : Option Message) : Option Message :=
    match ms {
        List.empty => last,
        List.cons m rest => last_message_go rest (Option.some m),
    }

/// The FINAL message's text, only when it is an assistant message with no
/// tool call. An interim "let me check..." sentence that accompanies a
/// tool call must never be captured as a plan (the ply-editor session's
/// turn ended that way and /plan showed the sentence).
pub def Commands.final_assistant_text (history : List Message) : Option String :=
    match last_message_go history Option.none {
        Option.none => Option.none,
        Option.some m => match m.role {
            Role.assistant => if has_tool_use m.content then Option.none else assistant_text m,
            _ => Option.none,
        },
    }

pub def Commands.set_plan (st : WeaverState) (p : Option String) : WeaverState :=
    let st2 : WeaverState := { st with plan := p } in
    st2

/// The messages appended after the first `before` entries (the turn's
/// own delta).
#[partial]
def turn_delta (before : I64) (ms : List Message) : List Message :=
    if before < 1 then ms
    else match ms {
        List.empty => List.empty,
        List.cons _ rest => turn_delta (before - 1) rest,
    }

/// The assistant text a plan-mode turn produced, if any. Only the turn's
/// own delta is scanned: a turn that ends without assistant text (a
/// tool-only turn at the cap, or a stopped one) must not capture an
/// earlier turn's message as "the plan". The mode is read from the
/// PRE-turn state (a turn cannot change it).
pub def Commands.plan_after_turn (st : WeaverState) (before : I64) (r : Result WeaverError RunState) : Option String :=
    match st.mode {
        Mode.plan => match r {
            Result.err _ => Option.none,
            Result.ok run2 => Commands.final_assistant_text (turn_delta before run2.session.history),
        },
        _ => Option.none,
    }

/// The turn's LAST model call's prompt size -- the number the next
/// request's size is judged by. The turn's summed delta is only a
/// fallback: a tool-using turn re-sends the whole prompt per call, so the
/// sum overstates the context several-fold and made autocompact fire (and
/// the status bar read) far too early.
pub def Commands.turn_context (spent_before : Usage) (last : Usage) (run2 : RunState) : I64 :=
    let d : Usage := Usage.delta run2.session.spent spent_before in
    if last.input_tokens < 1 then d.input_tokens else last.input_tokens

/// The next request's likely prompt size: the larger of the byte
/// heuristic and the real size of the last model call. The heuristic
/// sees tool schemas the per-message estimate misses; the real number
/// catches a provider whose tokenizer differs from bytes/4.
pub def Commands.context_used (st : WeaverState) : I64 :=
    let est : I64 := Compact.estimate st.run.session in
    if I64.gt st.last_context est then st.last_context else est

pub def Commands.context_percent (st : WeaverState) : I64 :=
    let window : I64 := st.context_window in
    if I64.lt window 1 then 0 else (Commands.context_used st) * 100 / window

/// `budget: 7/100 turns used (93 left)` -- used/total/left in one line,
/// so the status bar and `/budget` agree.
def budget_line (st : WeaverState) : String :=
    String.concat "budget: "
        (String.concat (I64.to_string st.run.session.turns)
            (String.concat "/"
                (String.concat (I64.to_string st.budget)
                    (String.concat " turns used ("
                        (String.concat (I64.to_string st.run.turns_left) " left)")))))

/// `/model` with no argument lists what the provider serves (and opens
/// the TUI picker); with a name, it swaps the session config's model
/// (the wire, key and host stay) and notes when the cached list lacks
/// it.
def cmd_model (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg
    then show_models st
    else match Catalog.lookup st.provider st.catalog {
        Option.none => respond (Commands.set_model st arg) (String.concat "model: " arg),
        Option.some models => match Catalog.note st.provider models arg {
            Option.none => respond (Commands.set_model st arg) (String.concat "model: " arg),
            Option.some note => respond (Commands.set_model st arg)
                (String.concat "model: " (String.concat arg (String.concat "\n" note))),
        },
    }

/// The cached list when there is one, else one fetch; a provider that
/// cannot be reached still leaves `/model` usable (the current name is
/// shown with the reason the list is missing).
def show_models (st : WeaverState) : IO (Result WeaverError Effect) :=
    match Catalog.lookup st.provider st.catalog {
        Option.some models => IO.pure (Result.ok (models_effect st st.provider models)),
        Option.none => do {
            let fresh <- Catalog.fetch st.run.session.config;
            match fresh {
                Result.err e => respond st (String.concat "model: "
                    (String.concat st.run.session.config.model
                        (String.concat "\nmodel list unavailable: " e))),
                Result.ok models => IO.pure (Result.ok (models_effect st st.provider models)),
            }
        },
    }

/// Cache the fetched list and shape the output/picker.
def models_effect (st : WeaverState) (provider : String) (models : List String) : Effect :=
    let cat : BTreeMap String (List String) := Catalog.remember provider models st.catalog in
    let st2 : WeaverState := { st with catalog := cat } in
    let out : String := Catalog.render provider models st2.run.session.config.model in
    let pick : Option (List String) := if catalog_empty models then Option.none else Option.some models in
    let e : Effect := { state := st2, output := out, transcript := TranscriptChange.keep, picker := pick } in
    e

def catalog_empty (models : List String) : Bool :=
    match models {
        List.empty => true,
        List.cons _ _ => false,
    }

/// `/provider [name] [model]`: with no argument shows the preset name;
/// with a name it swaps the whole config (wire, key and host with it).
/// An explicit model is used as given; without one the provider's
/// fetched list chooses (or, offline, its preferred name does). Phase
/// 10: the NEW provider's direct key re-resolves from the merged
/// `[api_keys]` table.
def cmd_provider (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg
    then respond st (String.concat "provider: " st.provider)
    else provider_of arg st

/// `/providers` (no argument) lists the configured table; `init` writes
/// weaver's built-ins to a path; `reload` re-reads both files. The
/// listing never shows a key VALUE -- the table holds env var names.
///
/// `reload` re-resolves the CURRENT provider's direct key too: a key
/// added to `[api_keys]` mid-session takes effect on the next call
/// without a restart, which is the same contract `/provider` has.
def cmd_providers (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg
    then respond st (ProviderFile.render_table st.providers)
    else if arg == "reload" then providers_reload st
    else if arg == "init" then providers_init st
    else if arg == "keys" then providers_keys st
    else if arg == "keys migrate" then providers_keys_migrate st
    else if String.starts_with "key " arg then providers_key (String.slice arg 4 (String.length arg - 4)) st
    else IO.pure (Result.err (WeaverError.usage "/providers [init|reload|keys|key <name> <value>]"))

/// `/providers keys`: every provider, and WHERE its key comes from --
/// never the value. This is how a user checks that the migration took.
def providers_keys (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let lines <- providers_key_lines st (Providers.keys_of_table st.providers) List.empty;
    respond st (String.concat "keys (backend " (String.concat (KeyBackend.text st.backend)
        (String.concat ")\n" (String.concat (List.intercalate "\n" lines)
            (String.concat "\n  sources: " (KeySource.backend_text st.backend))))))
}

def providers_key_lines (st : WeaverState) (names : List String) (acc : List String) : IO (List String) :=
    match names {
        List.empty => IO.pure (List.reverse acc),
        List.cons n rest => do {
            let rk <- resolve_for st n;
            providers_key_lines st rest (List.cons (String.concat "  " (String.concat n
                (String.concat "  " (KeySource.describe rk)))) acc)
        }
    }

/// Resolve one provider's key through the configured backend.
def resolve_for (st : WeaverState) (name : String) : IO ResolvedKey :=
    match Providers.find name st.providers {
        Option.none => IO.pure (ResolvedKey.none),
        Option.some spec => KeySource.resolve st.backend name (Map.lookup name st.keys) spec.api_key_env,
    }

/// `/providers key <name> <value>` writes the key to the OS KEYRING
/// (`--forget` removes it). The keyring is the only backend weaver can
/// WRITE: the file's `[api_keys]` is hand-edited, and a `key_command`
/// is a reader. A machine with no keyring tool answers a clear error
/// instead of silently doing nothing. The value is never echoed back.
def providers_key (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match split_command arg {
        Pair.pair name value =>
            if String.is_empty name
            then IO.pure (Result.err (WeaverError.usage "/providers key <name> <value|--forget>"))
            else if value == "--forget" then providers_key_forget name st
            else if String.is_empty value
            then IO.pure (Result.err (WeaverError.usage "/providers key <name> <value|--forget>"))
            else providers_key_put name value st
    }

def providers_key_put (name : String) (value : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let r <- Keyring.put name value;
    match r {
        Result.err e => respond st (String.concat "could not store the key for "
            (String.concat name (String.concat ": " e))),
        Result.ok _ => respond st (String.concat "stored " (String.concat name
            " in the keyring (never printed back; /providers keys shows the source)")),
    }
}

def providers_key_forget (name : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let r <- Keyring.forget name;
    match r {
        Result.err e => respond st (String.concat "could not remove the key for "
            (String.concat name (String.concat ": " e))),
        Result.ok _ => respond st (String.concat "removed the keyring entry for " name),
    }
}

/// `/providers keys migrate`: move every `[api_keys]` entry out of the
/// plaintext file and into the keyring, then report what moved. The file
/// itself is left alone -- weaver never rewrites a user's config -- so
/// the report names the lines to delete.
def providers_keys_migrate (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let names : List String := Providers.names_of_keys st.keys;
    if List.is_empty names
    then respond st "no [api_keys] entries to move (the backend already owns every key)"
    else do {
        let report <- migrate_each st names List.empty;
        respond st (String.concat "migrated " (String.concat (I64.to_string (List.length report))
            (String.concat " key(s) to the keyring:\n" (String.concat (List.intercalate "\n" report)
                "\n  now delete the [api_keys] table from providers.toml; the keyring is preferred from here on"))))
    }
}

def migrate_each (st : WeaverState) (names : List String) (acc : List String) : IO (List String) :=
    match names {
        List.empty => IO.pure (List.reverse acc),
        List.cons n rest => do {
            match Map.lookup n st.keys {
                Option.none => migrate_each st rest acc,
                Option.some k => do {
                    let r <- Keyring.put n k;
                    let line : String := match r {
                        Result.ok _ => String.concat "  moved " (String.concat n " (delete it from [api_keys])"),
                        Result.err e => String.concat "  FAILED " (String.concat n (String.concat ": " e)),
                    };
                    migrate_each st rest (List.cons line acc)
                },
            }
        }
    }

def providers_reload (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let pt <- ProviderFile.load_trusted st.trusted;
    let st2 : WeaverState := { st with providers := pt.table, keys := pt.keys };
    let st3 : WeaverState := rekey_current st2;
    respond st3 (String.concat (ProviderFile.render_table pt.table) (providers_warnings pt.warnings))
}

/// Re-resolve the session config's direct key from the CURRENT table's
/// provider, leaving everything else alone.
def rekey_current (st : WeaverState) : WeaverState :=
    let cfg : ProviderConfig := st.run.session.config in
    let prov : String := Weaver.provider_of st.providers st.provider cfg in
    let keyed : ProviderConfig := { cfg with api_key := Map.lookup prov st.keys } in
    let s2 : Session := { (st.run.session) with config := keyed } in
    let run2 : RunState := { (st.run) with session := s2 } in
    let st2 : WeaverState := { st with run := run2 } in
    st2

def providers_warnings (ws : List WeaverError) : String :=
    match ws {
        List.empty => "",
        List.cons _ _ => String.concat "\n" (List.intercalate "\n"
            (List.map (fn (w : WeaverError) => String.concat "warning: " (WeaverError.show w)) ws)),
    }

/// `/providers init`: write the built-in table to the global path,
/// refusing to overwrite an existing file (that file is the authority,
/// and silently replacing it would discard the user's edits).
def providers_init (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let path_opt <- ProviderFile.global_path;
    match path_opt {
        Option.none => respond st "no HOME and no WEAVER_PROVIDERS: nothing to write to",
        Option.some path => do {
            let exists <- IO.file_exists path;
            let shown : String := Path.to_string path;
            if exists
            then respond st (String.concat shown " already exists; edit it, or delete it to re-seed")
            else do {
                let r <- IO.write_file path ProviderFile.render_defaults;
                match r {
                    Result.err e => respond st (String.concat "could not write "
                        (String.concat shown (String.concat ": " e.message))),
                    Result.ok _ => respond st (String.concat "wrote "
                        (String.concat shown " with weaver's built-in providers")),
                }
            }
        },
    }
}

/// An unknown provider name stays a session-local refusal (command
/// output, state untouched): an argument typo must not kill an
/// otherwise healthy interactive session -- that is what a config
/// error's fatal classification would do.
def provider_of (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match split_command arg {
        Pair.pair name model =>
            if Bool.not (String.is_empty model)
            then explicit_model name model st
            else provider_no_model name st
    }

/// An explicit model is used exactly as given: no fetch, no name check.
def explicit_model (name : String) (model : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match Weaver.config_for st.providers st.keys name model {
        Result.err e => respond st e,
        Result.ok cfg => respond (set_config st (inherit_thinking st cfg) name) (provider_output name cfg),
    }

/// No model argument: a cached list chooses; without one the preferred
/// name keeps the switch offline, and only a provider with no preference
/// at all (openrouter) asks the API.
def provider_no_model (name : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match Providers.find name st.providers {
        Option.none => respond st (Providers.unknown name st.providers),
        Option.some spec => match Catalog.lookup name st.catalog {
            Option.some models => match Weaver.model_for spec models {
                Result.err e => respond st e,
                Result.ok chosen => provider_with name chosen models st,
            },
            Option.none => match Weaver.preferred_model spec {
                Result.ok p => match Weaver.config_for st.providers st.keys name p {
                    Result.err e => respond st e,
                    Result.ok cfg => respond (set_config st (inherit_thinking st cfg) name) (provider_output name cfg),
                },
                Result.err _ => provider_fetch name st,
            },
        },
    }

/// Fetch the target provider's list, choose from it, and cache it. A
/// failure refuses the switch rather than guessing a vendor-qualified
/// name.
def provider_fetch (name : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match Providers.find name st.providers {
        Option.none => respond st (Providers.unknown name st.providers),
        Option.some spec => do {
            let fresh <- Catalog.fetch (Providers.config_keyed spec "" (Map.lookup name st.keys));
            match fresh {
                Result.err e => respond st (String.concat "provider unchanged: " e),
                Result.ok models => match Weaver.model_for spec models {
                    Result.err e => respond st e,
                    Result.ok chosen => provider_with name chosen models st,
                },
            }
        },
    }

def provider_with (name : String) (chosen : String) (models : List String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match Weaver.config_for st.providers st.keys name chosen {
        Result.err e => respond st e,
        Result.ok cfg =>
            let cat : BTreeMap String (List String) := Catalog.remember name models st.catalog in
            let with_cat : WeaverState := { st with catalog := cat } in
            let st2 : WeaverState := set_config with_cat (inherit_thinking st cfg) name in
            respond st2 (provider_output name cfg),
    }

def provider_output (name : String) (cfg : ProviderConfig) : String :=
    String.concat "provider: "
        (String.concat name
            (String.concat " (model " (String.concat cfg.model ")")))

/// `/tools`: every registered tool with its capability tag -- what the
/// gate will consult before each of them runs.
def cmd_tools (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    let lines : List String := List.map (tool_line st.run.reg) (ToolRegistry.specs st.run.reg) in
    respond st (String.concat "tools: " (List.intercalate ", " lines))

def tool_line (reg : ToolRegistry) (spec : ToolSpec) : String :=
    match ToolRegistry.lookup spec.name reg {
        Option.some impl => String.concat spec.name (String.concat " (" (String.concat (cap_name impl.cap) ")")),
        Option.none => spec.name,
    }

// ── /processes (dumb mode's snapshot; the TUI opens the monitor) ───────

#[partial]
def find_proc (id : String) (xs : List ProcEntry) : Option ProcEntry :=
    match xs {
        List.empty => Option.none,
        List.cons e rest => if e.id == id then Option.some e else find_proc id rest,
    }

def kill_proc_one (e : ProcEntry) : IO String := do {
    let r <- Procs.kill e;
    match r {
        Result.ok msg => IO.pure msg,
        Result.err msg => IO.pure (String.concat "kill: " msg),
    }
}

def kill_proc (id : String) (xs : List ProcEntry) : IO String :=
    match find_proc id xs {
        Option.none => IO.pure (String.concat "unknown process: " id),
        Option.some e => kill_proc_one e,
    }

/// `/todos`: the session's todo list (`todo_write` keeps it).
/// `/btw <question>`: a side question answered from the conversation with
/// no tools, leaving the session untouched. The TUI runs it beside a turn
/// and shows the answer in a dialog; here (dumb mode, a bare `/btw`) it
/// answers in sequence.
def cmd_btw (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg
    then respond st "usage: /btw <question> -- ask about the session without interrupting the task"
    else do {
        let r <- Btw.ask st.run.session.config st.run.session.history arg;
        match r {
            Result.ok answer => respond st answer,
            Result.err e => respond st (String.concat "btw: no answer: " e),
        }
    }

def cmd_todos (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let ts <- Todo.read st.store;
    if List.is_empty ts
    then respond st "no todos yet (the model keeps them with todo_write)"
    else respond st (String.concat (Todo.summary ts) (String.concat "\n  " (List.intercalate "\n  " (Todo.lines ts))))
}

/// `/tasks` (`/processes`, `/procs`): background processes and subagent
/// runs, one line each with its id; `kill <id>` stops a process. The TUI
/// opens the monitor dialog for the bare command instead.
def cmd_processes (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let entries <- Procs.list;
    let now <- IO.current_time_nano;
    let trimmed : String := String.trim arg;
    if String.is_empty trimmed
    then do {
        let ts <- Tasks.list st.store;
        let text : String := if List.is_empty ts
            then "tasks: none"
            else List.intercalate "\n" (List.map (fn (t : TaskEntry) => String.concat t.id (String.concat "  " (Tasks.line now t))) ts);
        respond st text
    }
    else if String.starts_with "kill " trimmed
    then do {
        let id : String := String.trim (String.drop 5 trimmed);
        let msg <- kill_proc id entries;
        respond st msg
    }
    else respond st "usage: /tasks [kill <id>]"
}

// ── /log (the debug log path + tail + crash note) ──────────────────────

def crash_in_dir (parent : Option Path) (path : String) : IO (Option String) :=
    match parent {
        Option.some d => Logs.detect_crash d path,
        Option.none => IO.pure Option.none,
    }

def crash_note (crash : Option String) : String :=
    match crash {
        Option.some m => String.concat m "\n",
        Option.none => "",
    }

def log_summary (path : String) : IO String := do {
    let tail <- Logs.tail path 20;
    let parent : Option Path := Path.parent (Path.path path);
    let crash <- crash_in_dir parent path;
    let note : String := crash_note crash;
    let body : String := if String.is_empty (String.trim tail) then "(empty log)" else tail;
    IO.pure (String.concat "log: " (String.concat path (String.concat "\n" (String.concat note body))))
}

def cmd_log (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let p <- Logs.latest_path;
    match p {
        Option.none => respond st "log: no log file (WEAVER_LOG=off?)",
        Option.some path => do {
            let text <- log_summary path;
            respond st text
        },
    }
}

/// `/mcp`: the mounted `--mcp` servers, or the hint for mounting one.
def cmd_mcp (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    respond st (mcp_line st.mcps)

def mcp_line (mcps : List String) : String :=
    if strings_empty mcps
    then "mcp: none mounted (--mcp <executable>, repeatable)"
    else String.concat "mcp: " (List.intercalate ", " mcps)

def strings_empty (xs : List String) : Bool :=
    match xs { List.empty => true, _ => false }

/// `/plan` with no argument is the plan-mode status line; `/plan
/// approve [manual|allow_edit]` is the one CONSTRAINED mode transition
/// (policy.mo's `Mode.approve_plan`): plan mode ends at the mode the
/// approving user names, and any other mode has no plan to approve.
def cmd_plan (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg
    then plan_show_stored st
    else plan_arg arg st

def plan_show_stored (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let linked <- Commands.linked_plan st;
    respond st (String.concat (plan_show st) (stored_line linked))
}

def stored_line (linked : Option String) : String :=
    match linked {
        Option.none => "",
        Option.some p => String.concat "\n\nstored: " p,
    }

/// The plan to display: the captured text, else the last assistant
/// message (a plan-mode turn that has not landed, or a session written
/// before the plan was persisted).
pub def Commands.current_plan (st : WeaverState) : Option String :=
    match st.plan {
        Option.some p => Option.some p,
        Option.none => Commands.last_assistant_text st.run.session.history,
    }

/// Plan-mode status, then the plan itself when there is one. The status
/// line stays first so the existing contract (and its tests) hold when
/// no plan exists.
def plan_show (st : WeaverState) : String :=
    let status : String := plan_status st.mode in
    match Commands.current_plan st {
        Option.none => status,
        Option.some p => String.concat status (String.concat "\n\nplan:\n" p),
    }

def plan_status (m : Mode) : String :=
    match m {
        Mode.plan => "plan mode: only read tools run; produce the plan, then /plan approve [manual|allow_edit|auto]",
        _ => String.concat "not in plan mode (mode: " (String.concat (Mode.show m) "); switch with /mode plan"),
    }

def plan_arg (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match split_command arg {
        Pair.pair word rest =>
            if word == "approve"
            then plan_approve (String.trim rest) st
            else respond st "usage: /plan | /plan approve [manual|allow_edit|auto]",
    }

/// The approval itself: `manual`, `allow_edit` or `auto` are acceptable
/// landings. `auto` is an explicit, named escalation -- the approving user
/// chooses it in the dialog (key `A`) or types it; it is never the default.
def plan_approve (target : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if Bool.not (is_landing target)
    then respond st "plan approval drops to manual, allow_edit or auto"
    else approve_to (landing target) st

def is_landing (target : String) : Bool :=
    String.is_empty target || target == "manual" || target == "allow_edit" || target == "auto"

def landing (target : String) : Mode :=
    match Mode.parse target {
        Option.some m => m,
        Option.none => Mode.manual,
    }

def approve_to (target : Mode) (st : WeaverState) : IO (Result WeaverError Effect) :=
    let st2 : WeaverState := set_mode st (Mode.approve_plan target st.mode) in
    if mode_eq st.mode Mode.plan
    then approved_to target st2
    else respond st2 (String.concat "no plan to approve -- mode: " (Mode.show st2.mode))

/// The stored plan follows the approval: its status becomes `approved`.
def approved_to (target : Mode) (st2 : WeaverState) : IO (Result WeaverError Effect) := do {
    let note <- Commands.mark_linked st2 "approved" (String.concat "approved, mode " (Mode.show target));
    respond st2 (String.concat (String.concat "plan approved -- mode: " (Mode.show target)) (notice_line note))
}

def notice_line (n : Option String) : String :=
    match n {
        Option.none => "",
        Option.some t => String.concat "\n" t,
    }

def mode_eq (a : Mode) (b : Mode) : Bool :=
    match a {
        Mode.manual => match b { Mode.manual => true, _ => false },
        Mode.plan => match b { Mode.plan => true, _ => false },
        Mode.allow_edit => match b { Mode.allow_edit => true, _ => false },
        Mode.auto => match b { Mode.auto => true, _ => false },
    }

/// `/save <file>`: checkpoint the session (shuttle's `Session.save`).
/// A write failure is an `io` error -- the file the user named could
/// not be written; the session stands.
def cmd_save (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg
    then respond st "usage: /save <file>"
    else do {
        let r <- Session.save st.run.session arg;
        save_result arg st r
    }

def save_result (file : String) (st : WeaverState) (r : Result String Unit) : IO (Result WeaverError Effect) :=
    match r {
        Result.err e => IO.pure (Result.err (WeaverError.io e)),
        Result.ok _ => respond st (String.concat "saved " file),
    }

/// `/resume [<id|file>]`: continue a saved session. No argument LISTS
/// the saved sessions -- a bare resume of `meta.updated` would reload
/// the session already open, since a turn bumps its `updated`. (The TUI
/// intercepts the bare command and opens the picker dialog instead.)
/// A directory or a session id under the root opens that directory in
/// place; anything else is a shuttle checkpoint file, imported into a
/// fresh directory. The turn budget SPANS both halves (the remaining
/// budget is the total minus the turns the loaded session already took).
def cmd_resume (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg then list_sessions_effect st false
    else if String.beq arg "--all" then list_sessions_effect st true
    else match Path.of arg {
        Result.err e => IO.pure (Result.err (WeaverError.io (PathError.to_string e))),
        Result.ok p => resume_path st p arg,
    }

// ── the session list ───────────────────────────────────────────────────

/// `1 turn` / `N turns` -- one spelling for both the line UI and the
/// TUI picker's hint.
pub def Commands.turns_label (n : I64) : String :=
    if n == 1 then "1 turn" else String.concat (I64.to_string n) " turns"

/// One picker/list row: `[current] name -- description (N turns · model) id`,
/// then ` in <repo>` when listing every repo's sessions.
def session_line (current : String) (all : Bool) (i : SessionInfo) : String :=
    let id : String := i.id in
    let name : String := i.name in
    let desc : String := i.description in
    let turns : I64 := i.turns in
    let model : String := i.model in
    let mark : String := if String.beq current id then "[current] " else "          " in
    let label : String := if String.is_empty desc then name else String.concat name (String.concat " -- " desc) in
    let stats : String := String.concat (Commands.turns_label turns) (String.concat " · " model) in
    let line : String := String.concat "  " (String.concat mark (String.concat label
        (String.concat "  (" (String.concat stats (String.concat ") " id))))) in
    if all then String.concat line (Commands.place_suffix i.place) else line

/// ` in <repo>`, or ` in (unknown)` for a session saved before places were
/// recorded.
pub def Commands.place_suffix (place : Option SessionPlace) : String :=
    match place {
        Option.none => " in (unknown)",
        Option.some p => String.concat " in " (Path.to_string p.repo),
    }

/// One page of the `/resume` picker: the sessions on it plus whether
/// newer/older pages exist. Pure, so the TUI's paging is unit-testable
/// without a terminal.
pub struct SessionPage {
    page : I64,
    rows : List SessionInfo,
    has_newer : Bool,
    has_older : Bool,
}

#[partial]
def page_len (xs : List SessionInfo) : I64 :=
    match xs {
        List.empty => 0,
        List.cons _ rest => 1 + page_len rest,
    }

#[partial]
def page_take (n : I64) (xs : List SessionInfo) : List SessionInfo :=
    if n < 1 then List.empty
    else match xs {
        List.empty => List.empty,
        List.cons x rest => List.cons x (page_take (n - 1) rest),
    }

#[partial]
def page_drop (n : I64) (xs : List SessionInfo) : List SessionInfo :=
    if n < 1 then xs
    else match xs {
        List.empty => xs,
        List.cons _ rest => page_drop (n - 1) rest,
    }

pub def Commands.session_page (page_size : I64) (page : I64) (infos : List SessionInfo) : SessionPage :=
    let size : I64 := if page_size < 1 then 1 else page_size in
    let p : I64 := if page < 0 then 0 else page in
    let start : I64 := p * size in
    let total : I64 := page_len infos in
    let rows : List SessionInfo := page_take size (page_drop start infos) in
    let end : I64 := start + page_len rows in
    let newer : Bool := I64.gt p 0 in
    let older : Bool := I64.lt end total in
    let sp : SessionPage := { page := p, rows := rows, has_newer := newer, has_older := older } in
    sp

#[partial]
def session_lines_go (current : String) (all : Bool) (infos : List SessionInfo) (acc : List String) : List String :=
    match infos {
        List.empty => List.reverse acc,
        List.cons i rest => session_lines_go current all rest (List.cons (session_line current all i) acc),
    }

/// What a session list covers: this repo's sessions, or (`all`, or no
/// known place) every session under the root.
def sessions_scope (s : StoreState) (place : Option SessionPlace) (all : Bool) : String :=
    match place {
        Option.some p => if all then String.concat "sessions under " (Path.to_string s.root)
            else String.concat "sessions in " (Path.to_string p.repo),
        Option.none => String.concat "sessions under " (Path.to_string s.root),
    }

def sessions_text (s : StoreState) (place : Option SessionPlace) (all : Bool) (infos : List SessionInfo) : String :=
    let current : String := s.id in
    let head : String := String.concat (sessions_scope s place all) " (newest first):" in
    let body : String := List.intercalate "\n" (session_lines_go current all infos List.empty) in
    let more : String := if all then "" else "; /resume --all lists every repo's" in
    String.concat head (String.concat "\n" (String.concat body
        (String.concat "\nresume one with /resume <id> (the TUI's bare /resume opens a picker)" more)))

/// The sessions `/resume` offers: this repo's, or every one with `all`.
pub def Commands.sessions_for (place : Option SessionPlace) (all : Bool) (infos : List SessionInfo) : List SessionInfo :=
    if all then infos else Store.sessions_in place infos

def list_sessions_effect (st : WeaverState) (all : Bool) : IO (Result WeaverError Effect) :=
    match st.store {
        Option.none => respond st "session persistence unavailable (HOME unset or ~/.weaver/sessions unwritable)",
        Option.some s => do {
            let every <- Store.list_sessions s.root;
            let infos : List SessionInfo := Commands.sessions_for st.place all every;
            match infos {
                List.empty => respond st (if all then "no saved sessions" else "no saved sessions in this repo (/resume --all lists every repo's)"),
                List.cons _ _ => respond st (sessions_text s st.place all infos),
            }
        },
    }

// ── /name and /describe ────────────────────────────────────────────────

def title_label (f : TitleField) : String :=
    match f {
        TitleField.title_name => "name",
        TitleField.title_description => "description",
    }

def title_stored (f : TitleField) (m : StoreMeta) : Option String :=
    match f {
        TitleField.title_name => m.name,
        TitleField.title_description => m.description,
    }

def title_derived (f : TitleField) (st : WeaverState) : Option String :=
    let s : Session := st.run.session in
    match f {
        TitleField.title_name => Store.derive_name s,
        TitleField.title_description => Store.derive_description s,
    }

def title_show (f : TitleField) (st : WeaverState) (m : StoreMeta) : IO (Result WeaverError Effect) :=
    let stored : Option String := title_stored f m in
    match stored {
        Option.some v => respond st (String.concat (title_label f) (String.concat ": " v)),
        Option.none => match title_derived f st {
            Option.some v => respond st (String.concat (title_label f) (String.concat ": " v)),
            Option.none => respond st (String.concat (title_label f)
                ": (none yet -- it derives from the first user message, and the description from the first assistant reply)"),
        },
    }

def title_set (f : TitleField) (st : WeaverState) (dir : Path) (text : String) : IO (Result WeaverError Effect) := do {
    let value : Option String := if String.beq text "-" then Option.none else Option.some text;
    let w <- Store.write_title dir f value;
    match w {
        Result.err e => IO.pure (Result.err (WeaverError.io e)),
        Result.ok _ => do {
            let msg : String := match value {
                Option.none => String.concat (title_label f) " cleared (it re-derives on the next turn)",
                Option.some v => String.concat (title_label f) (String.concat ": " v),
            };
            respond st msg
        },
    }
}

/// The name the top of the screen shows: `/name` or the generated title
/// (the store's meta), else the first message's.
pub def Commands.session_name (st : WeaverState) : IO (Option String) :=
    match st.store {
        Option.none => IO.pure (Store.derive_name st.run.session),
        Option.some s => do {
            let r <- Store.read_meta s.dir;
            IO.pure (match r {
                Result.ok m => match m.name {
                    Option.some n => Option.some n,
                    Option.none => Store.derive_name st.run.session,
                },
                Result.err _ => Store.derive_name st.run.session,
            })
        },
    }

/// A command's effect with the session name re-read: `/name`, `/resume`
/// and `/clear` all move it.
pub def Commands.with_name (r : Result WeaverError Effect) : IO (Result WeaverError Effect) :=
    match r {
        Result.err _ => IO.pure r,
        Result.ok e => do {
            let name <- Commands.session_name e.state;
            let st2 : WeaverState := { (e.state) with name := name };
            let e2 : Effect := { e with state := st2 };
            IO.pure (Result.ok e2)
        },
    }

/// `/name [<text>|-]` (and `/describe`): show the effective value, set
/// it, or clear it back to the derived one.
def cmd_title (f : TitleField) (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let text : String := String.trim arg;
    match st.store {
        Option.none => respond st (String.concat (title_label f) ": session persistence unavailable"),
        Option.some s => do {
            let meta_r <- Store.read_meta s.dir;
            match meta_r {
                Result.err e => IO.pure (Result.err (WeaverError.io e)),
                Result.ok m =>
                    if String.is_empty text
                    then title_show f st m
                    else title_set f st s.dir text,
            }
        },
    }
}

def cmd_name (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    cmd_title TitleField.title_name arg st

def cmd_describe (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    cmd_title TitleField.title_description arg st

/// The resumed session's prompt takes the files as they are now (what
/// the change notes have told this session), not the startup ones.
def resume_path (st : WeaverState) (p : Path) (label : String) : IO (Result WeaverError Effect) := do {
    let fs <- Instructions.current st.instr_seen st.instructions;
    let st2 : WeaverState := { st with instructions := fs };
    let isd <- IO.is_dir p;
    if isd then resume_dir st2 p label else resume_by_id st2 label;
}

def resume_by_id (st : WeaverState) (label : String) : IO (Result WeaverError Effect) :=
    match st.store {
        Option.none => resume_file st label,
        Option.some s => resume_by_id_store st s label,
    }

def resume_by_id_store (st : WeaverState) (s : StoreState) (label : String) : IO (Result WeaverError Effect) := do {
    let cand : Path := Store.session_dir s.root label;
    let isd <- IO.is_dir cand;
    if isd then resume_dir st cand label else resume_file st label;
}

def resume_dir (st : WeaverState) (p : Path) (label : String) : IO (Result WeaverError Effect) := do {
    // A session saved before the scratch dir existed gets one now.
    let _ <- Store.ensure_scratch p;
    let r <- Store.load_session_base p;
    match r {
        Result.err e => IO.pure (Result.err (WeaverError.io e)),
        Result.ok pr => match pr {
            Pair.pair s base => do {
                // A session switch starts with no grants; the captured plan
                // travels with the session directory.
                let _ <- Permissions.clear st.grants;
                let plan <- Store.read_plan p;
                // Fold the older prefix before the session lands, so the
                // first resumed turn already pays the digest, not the whole
                // session; a failure to persist only notes it.
                let folded <- Commands.fold_resume st s p base;
                let e0 : Effect := resume_effect st folded.session (store_for_dir p st) label;
                let e1 : Effect := { e0 with output := note_before folded.note e0.output };
                let st1 : WeaverState := Commands.set_plan e1.state plan;
                let e2 : Effect := { e1 with state := st1 };
                IO.pure (Result.ok e2)
            },
        }
    }
}

/// One resume's fold: the (possibly unchanged) session plus the startup
/// note naming the digest. `Fold.fold_session` is pure; the write is
/// `Store.record_compacted`, so a second restart replays only the fold.
/// A failed write is a note, never a blocked resume: the in-memory
/// session is folded either way, and the next turn's own append still
/// lands (the base did not move, so nothing is lost).
pub struct FoldedResume {
    session : Session,
    note : Option String,
}

/// The fold with everything explicit: the store to commit through, the
/// block the history starts at, and the byte budget. Both resume entries
/// funnel here. The STARTUP path has a `Plan`, not a `WeaverState`, so it
/// passes its knobs directly rather than going through
/// `Commands.fold_resume`.
pub def Commands.fold_startup (store : Option StoreState) (s : Session) (dir : Path) (base : I64) (budget : I64) : IO FoldedResume :=
    match Fold.fold_session s dir base budget {
        Option.none => IO.pure (mk_folded s Option.none),
        Option.some out => do {
            let err <- record_compact store out;
            let d : String := Path.to_string dir;
            // `before - after` counts the NET message reduction; the
            // dropped messages are one more than that (the digest replaced
            // them).
            let dropped : I64 := out.before - out.after + 1i64;
            let line : String := Fold.digest_note dropped d;
            let full : Option String := Commands.join_notes (Option.some line) err;
            IO.pure (mk_folded out.session full)
        },
    }

/// The `/resume` command's fold: the store off the directory being opened,
/// the budget off the live state's `resume_fold`/`context_window`/
/// `compact_at`.
pub def Commands.fold_resume (st : WeaverState) (s : Session) (dir : Path) (base : I64) : IO FoldedResume :=
    Commands.fold_startup (store_for_dir dir st) s dir base
        (Fold.resume_budget st.resume_fold st.context_window st.compact_at)

def mk_folded (s : Session) (note : Option String) : FoldedResume :=
    let f : FoldedResume := { session := s, note := note } in
    f

def resume_file (st : WeaverState) (label : String) : IO (Result WeaverError Effect) := do {
    let r <- Session.load label;
    match r {
        Result.err e => IO.pure (Result.err (WeaverError.io e)),
        Result.ok s => resume_import st s label,
    }
}

/// A checkpoint file never carries a weaver plan (it is shuttle's
/// session format), so the resumed state starts with none.
def resume_import (st : WeaverState) (s : Session) (label : String) : IO (Result WeaverError Effect) :=
    match st.store {
        Option.none => do {
            let _ <- Permissions.clear st.grants;
            IO.pure (Result.ok (plan_cleared (resume_effect st s Option.none label)))
        },
        Option.some old => resume_import_into st s old label,
    }

def plan_cleared (e : Effect) : Effect :=
    let st1 : WeaverState := Commands.set_plan e.state Option.none in
    let e1 : Effect := { e with state := st1 } in
    e1

def resume_import_into (st : WeaverState) (s : Session) (old : StoreState) (label : String) : IO (Result WeaverError Effect) := do {
    let r <- Store.import_session old.root st.place s;
    match r {
        Result.err e => IO.pure (Result.err (WeaverError.io e)),
        Result.ok ns => do {
            let _ <- Permissions.clear st.grants;
            IO.pure (Result.ok (plan_cleared (resume_effect st s (Option.some ns) label)))
        },
    }
}

/// The budget spans halves and the resumed config re-resolves the
/// CURRENT provider's direct key (a checkpoint never carries one).
/// The store is installed BEFORE the prompt is rebuilt: the scratch path
/// in the system prompt must be the resumed session's own.
def resume_effect (st : WeaverState) (s : Session) (store : Option StoreState) (label : String) : Effect :=
    let with_store : WeaverState := set_store st store in
    let keyed : Session := rekey_session with_store s in
    // The resumed session talks to ITS provider: the label and the
    // catalogue follow the saved config, not the flag this run started
    // with.
    let prov : String := Weaver.provider_of st.providers st.provider s.config in
    let st2 : WeaverState := set_session with_store keyed st.budget in
    let st3 : WeaverState := { st2 with provider := prov } in
    let out : String := String.concat "resumed " label in
    if st.budget - s.turns < 1
    then Effect.reset st3 (String.concat out " -- the whole turn budget is already spent")
    else Effect.reset st3 out

/// The resumed session also takes this run's instruction files: the
/// prompt cache is cold after a resume anyway.
def rekey_session (st : WeaverState) (s : Session) : Session :=
    let s2 : Session := { s with config := rekey_config st s.config, system_prompt := Commands.system_prompt st st.instructions } in
    s2

/// The startup note in front of a command's own output: the fold line,
/// then the `resumed <id>` line (the two are one transcript block).
def note_before (note : Option String) (output : String) : String :=
    match note {
        Option.none => output,
        Option.some n => String.concat n (String.concat "\n" output),
    }

/// The store for a directory opened in place: keep the CURRENT root so
/// `/clear` afterwards creates a sibling where `--resume` would, and
/// fall back to the directory's parent when no store is open.
def store_for_dir (p : Path) (st : WeaverState) : Option StoreState :=
    match st.store {
        Option.some cur => Option.some (store_at_root cur.root p),
        Option.none => store_at_parent p,
    }

def store_at_root (root : Path) (dir : Path) : StoreState :=
    let s : StoreState := { root := root, dir := dir, id := Store.base_name dir } in
    s

def store_at_parent (p : Path) : Option StoreState :=
    match Path.parent p {
        Option.none => Option.none,
        Option.some root => Option.some (store_at_root root p),
    }

/// The redaction contract's other half: a save file carries only
/// `api_key_env` (the direct key must never cross a `/save`), so the
/// resumed config re-resolves the CURRENT provider's direct key from
/// the merged `[api_keys]` table (the state's `keys`), env-second as
/// everywhere else.
def rekey_config (st : WeaverState) (cfg : ProviderConfig) : ProviderConfig :=
    let prov : String := Weaver.provider_of st.providers st.provider cfg in
    let keyed : ProviderConfig := { cfg with api_key := Map.lookup prov st.keys } in
    let clamped : ProviderConfig := clamp_for st prov keyed in
    match Weaver.migrate_max_tokens (Providers.find prov st.providers) prov clamped {
        Pair.pair migrated _ => migrated,
    }

/// `/clear`: drop the transcript and the accounting, keep the config
/// and the tools. The turn budget resets to the full amount. With a
/// store, a NEW session directory starts and the old one stays
/// resumable.
def cmd_clear (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let base : Session := st.run.session;
    // The new session's prompt carries the files as they are now, which
    // folds in any change the turns only saw as notes.
    let fs <- Instructions.current st.instr_seen st.instructions;
    let fresh : Session := clear_session base (Commands.system_prompt st fs);
    // A new session has no plan: the old one belongs to the session that
    // produced it (and its store directory, when persistence is on).
    let st2 : WeaverState := Commands.set_plan (set_session { st with instructions := fs } fresh st.budget) Option.none;
    let _ <- Permissions.clear st.grants;
    match st.store {
        Option.none => do {
            // No store: the list lives in a per-process file; empty it.
            let _ <- Todo.write Option.none List.empty;
            IO.pure (Result.ok (Effect.reset st2 "cleared"))
        },
        Option.some s => clear_with_store st2 s fresh,
    }
}

def clear_session (s : Session) (prompt : String) : Session :=
    let s2 : Session := { s with history := List.empty, turns := 0, spent := usage_zero, system_prompt := prompt } in
    s2

def clear_with_store (st : WeaverState) (s : StoreState) (fresh : Session) : IO (Result WeaverError Effect) := do {
    let r <- Store.new_session s.root st.place fresh;
    match r {
        Result.err e => IO.pure (Result.ok (Effect.reset (set_store st Option.none) (String.concat "cleared (persistence disabled: " (String.concat e ")")))),
        Result.ok ns => clear_rebuilt st ns fresh,
    }
}

/// The new session's prompt must name ITS scratch dir, so rebuild it
/// after the store is installed (the `fresh` prompt was built with the
/// old one).
def clear_rebuilt (st : WeaverState) (ns : StoreState) (fresh : Session) : IO (Result WeaverError Effect) := do {
    let st_ns : WeaverState := set_store st (Option.some ns);
    let fresh2 : Session := { fresh with system_prompt := Commands.system_prompt st_ns st.instructions };
    IO.pure (Result.ok (Effect.reset (set_session st_ns fresh2 st.budget) "cleared"))
}

/// `/quit`: the loop's exit flag. Disposal (MCP servers) is the
/// entry's job -- the command only says stop.
/// `/compact [instructions]`: summarize the context now. The summary
/// replaces the model's history (a system message plus a recent tail);
/// the visible transcript is untouched.
def cmd_compact (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let threshold : I64 := Compact.threshold st.context_window st.compact_at;
    let r <- Compact.compact st.run.session.config st.run.session threshold arg sleepIO;
    match r {
        Result.err e => return (Result.err (WeaverError.of_shuttle e)),
        Result.ok out => do {
            // A manual `/compact` is the immediate retry the backoff
            // deliberately does not offer, so clear the failure mark.
            let st2 : WeaverState := { (apply_compact st out) with compact_failed_at := 0 };
            let note <- record_compact st.store out;
            return (Result.ok (Effect.ok st2 (compact_message out note)))
        }
    }
}

/// The compacted session as state (the same seam autocompact uses).
def apply_compact (st : WeaverState) (out : Compact.Outcome) : WeaverState :=
    // Bind the base first: a struct update on a field access (`{ st.run
    // with ... }`) parses under the self-hosted compiler but not the
    // Rust host, which the CI completeness step runs.
    let base : RunState := st.run in
    let run2 : RunState := { base with session := out.session } in
    // The compacted context is the new baseline; the pre-compaction
    // request size would keep the status line (and the next autocompact
    // check) at the old, too-large number.
    let st2 : WeaverState := { st with run := run2, last_context := out.tokens } in
    st2

/// Persist a compacted history into the session store (a no-op without
/// one); the error, when any, is reported but the compaction stands.
def record_compact (store : Option StoreState) (out : Compact.Outcome) : IO (Option String) :=
    match store {
        Option.none => IO.pure Option.none,
        Option.some s => do {
            let r <- Store.record_compacted s out.session;
            match r {
                Result.err e => IO.pure (Option.some e),
                Result.ok _ => IO.pure Option.none,
            }
        },
    }

def compact_message (out : Compact.Outcome) (note : Option String) : String :=
    let base : String := String.concat "compacted: "
        (String.concat (I64.to_string out.before) (String.concat " → "
            (String.concat (I64.to_string out.after) (String.concat " messages (~"
                (String.concat (I64.to_string out.tokens) " tokens)"))))) in
    match note {
        Option.none => base,
        Option.some e => String.concat base (String.concat " (history not saved: " (String.concat e ")")),
    }

/// Autocompact: before a turn, when the estimate crosses the configured
/// threshold, summarize and return the compacted state plus a note for
/// the transcript. A failed summarization leaves the session untouched
/// and only notes it -- a turn must still run.
///
/// A failure is remembered (`compact_failed_at`) so the next turn does not
/// re-send the same oversized prompt: since failing leaves the session over
/// the threshold, an unguarded retry would bill a full output budget per
/// turn and compact nothing. The retry waits for the context to grow by
/// another tail budget; `/compact` is the immediate path.
pub def Commands.autocompact (st : WeaverState) : IO (Pair WeaverState (Option String)) := do {
    let threshold : I64 := Compact.threshold st.context_window st.compact_at;
    // The REAL last request size wins when it is larger than the byte
    // heuristic: a provider's tokenizer is the authority on how close the
    // next send is to the window.
    let used : I64 := Commands.context_used st;
    if I64.lt threshold 1 || I64.lt used threshold
    then return (Pair.pair st Option.none)
    // A failure leaves the session OVER the threshold, so without a backoff
    // every following turn re-sends the same oversized prompt: a full
    // output budget spent per turn to compact nothing. Retry only once the
    // context has grown by another tail budget, and let `/compact` (which
    // bypasses this) be the immediate retry when the cause was fixed.
    else if Bool.and (I64.lt 0 st.compact_failed_at)
        (I64.lt used (st.compact_failed_at + Compact.keep_budget threshold))
    then return (Pair.pair st Option.none)
    else do {
        let r <- Compact.compact st.run.session.config st.run.session threshold "" sleepIO;
        match r {
            Result.err e => do {
                let st_f : WeaverState := { st with compact_failed_at := used };
                return (Pair.pair st_f (Option.some (String.concat "context compaction failed (will retry after the context grows): " e)))
            },
            Result.ok out => do {
                let st2 : WeaverState := { (apply_compact st out) with compact_failed_at := 0 };
                let note <- record_compact st.store out;
                return (Pair.pair st2 (Option.some (compact_message out note)))
            }
        }
    }
}

/// `/thinking [on|off]`: ask for the provider's reasoning channel
/// (Anthropic extended thinking; an OpenAI-compatible server streams
/// `reasoning_content` when it has one regardless). The flag rides the
/// session config, so a `/provider` switch inherits it and a save keeps
/// it.
def cmd_thinking (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg
    then respond st (thinking_state_text st)
    else if String.beq arg "on" then respond (set_thinking st true) "thinking: on"
    else if String.beq arg "off" then respond (set_thinking st false) "thinking: off"
    else respond st "thinking: on | off"

def thinking_state_text (st : WeaverState) : String :=
    if st.run.session.config.thinking then "thinking: on" else "thinking: off"

def set_thinking (st : WeaverState) (b : Bool) : WeaverState :=
    let cfg : ProviderConfig := st.run.session.config in
    let cfg2 : ProviderConfig := { cfg with thinking := b } in
    let cur : Session := st.run.session in
    let sess : Session := { cur with config := cfg2 } in
    let base : RunState := st.run in
    let run2 : RunState := { base with session := sess } in
    let st2 : WeaverState := { st with run := run2 } in
    st2

// ── /settings ──────────────────────────────────────────────────────────

pub type SettingKind {
    setting_cycle,
    setting_toggle,
    setting_number,
}

pub struct SettingRow {
    key : String,
    label : String,
    value : String,
    kind : SettingKind,
}

/// The editable settings, in display order. Provider/model are NOT here:
/// they already have `/provider` and `/model` (the model row opens the
/// picker); saving still writes their current values.
pub def Commands.setting_rows (st : WeaverState) : List SettingRow :=
    let cfg : ProviderConfig := st.run.session.config in
    let think_text : String := if cfg.thinking then "on" else "off" in
    let r0 : SettingRow := { key := "mode", label := "Approval mode", value := Mode.show st.mode, kind := SettingKind.setting_cycle } in
    let r1 : SettingRow := { key := "thinking", label := "Reasoning channel", value := think_text, kind := SettingKind.setting_toggle } in
    let r2 : SettingRow := { key := "max_tokens", label := "Output budget", value := I64.to_string cfg.max_tokens, kind := SettingKind.setting_number } in
    let r3 : SettingRow := { key := "max_turns", label := "Turn budget", value := I64.to_string st.budget, kind := SettingKind.setting_number } in
    let r4 : SettingRow := { key := "context_window", label := "Context window", value := I64.to_string st.context_window, kind := SettingKind.setting_number } in
    let r5 : SettingRow := { key := "compact_at", label := "Autocompact at (%)", value := I64.to_string st.compact_at, kind := SettingKind.setting_number } in
    let r6 : SettingRow := { key := "resume_fold", label := "Resume fold tail (tokens)", value := fold_value_text st, kind := SettingKind.setting_number } in
    let r7 : SettingRow := { key := "auto_on_danger", label := "Auto mode on a dangerous verdict", value := AutoDanger.show st.auto_on_danger, kind := SettingKind.setting_cycle } in
    let safe_text : String := if st.auto_safety then "on" else "off" in
    let r8 : SettingRow := { key := "auto_safety", label := "Auto mode safety net", value := safe_text, kind := SettingKind.setting_toggle } in
    let r9 : SettingRow := { key := "effort", label := "Reasoning effort", value := Commands.effort_text cfg.effort,
        kind := SettingKind.setting_cycle } in
    [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]

/// The `/settings` cycle: the model's default first, then every level.
pub def Commands.effort_choices : List (Option Effort) :=
    List.append [Option.none] (List.map (fn (e : Effort) => Option.some e) Effort.all)

pub def Commands.effort_text (e : Option Effort) : String :=
    match e {
        Option.none => "default",
        Option.some level => Effort.text level,
    }

/// A typed effort value, or none when it names neither a level nor the
/// default. The inner `Option` is "no level", the outer "not a value at
/// all" -- `/settings effort default` is a choice, `/settings effort loud`
/// is not.
pub def Commands.parse_effort (v : String) : Option (Option Effort) :=
    let t : String := String.trim v in
    if Bool.or (t == "default") (Bool.or (t == "off") (String.is_empty t)) then Option.some Option.none
    else match Effort.parse t {
        Option.none => Option.none,
        Option.some level => Option.some (Option.some level),
    }

/// The choice after `e` in the cycle, wrapping to the default.
pub def Commands.next_effort (e : Option Effort) : Option Effort :=
    next_effort_in e Commands.effort_choices

#[partial]
def next_effort_in (e : Option Effort) (ls : List (Option Effort)) : Option Effort :=
    match ls {
        List.empty => Option.none,
        List.cons l rest =>
            if Commands.effort_text l == Commands.effort_text e
            then (match rest { List.cons n _ => n, List.empty => Option.none })
            else next_effort_in e rest,
    }

def set_effort (st : WeaverState) (e : Option Effort) : WeaverState :=
    let cfg : ProviderConfig := st.run.session.config in
    let cfg2 : ProviderConfig := { cfg with effort := e } in
    let cur : Session := st.run.session in
    let sess : Session := { cur with config := cfg2 } in
    let base : RunState := st.run in
    let run2 : RunState := { base with session := sess } in
    let st2 : WeaverState := { st with run := run2 } in
    st2

/// The fold row's value: the resolved budget, or "auto" when the setting
/// is unset and the window decides (0 means folding is off).
def fold_value_text (st : WeaverState) : String :=
    match st.resume_fold {
        Option.none => "auto",
        Option.some n => I64.to_string n,
    }

/// The `/settings max_tokens` reply names the EFFECTIVE value: a
/// provider's ceiling may have clamped what was asked for.
def max_tokens_reply (st : WeaverState) (n : I64) : Result String (Pair WeaverState String) :=
    let st2 : WeaverState := set_max_tokens st n in
    let eff : I64 := st2.run.session.config.max_tokens in
    let note : String := if eff == n then "" else String.concat " (the provider's limit is " (String.concat (I64.to_string eff) ")") in
    Result.ok (Pair.pair st2 (String.concat "max_tokens: " (String.concat (I64.to_string eff) note)))

/// Apply one setting by name. A value the knob rejects is an ordinary
/// command-output error (the session stays as it was).
pub def Commands.apply_setting (st : WeaverState) (key : String) (value : String) : Result String (Pair WeaverState String) :=
    if key == "mode"
    then match Mode.parse (String.trim value) {
        Option.none => Result.err (String.concat "unknown mode: " value),
        Option.some m => Result.ok (Pair.pair (set_mode st m) (String.concat "mode: " (Mode.show m))),
    }
    else if key == "thinking"
    then if Bool.or (value == "on") (value == "true")
        then Result.ok (Pair.pair (set_thinking st true) "thinking: on")
        else if Bool.or (value == "off") (value == "false")
        then Result.ok (Pair.pair (set_thinking st false) "thinking: off")
        else Result.err "thinking: on | off"
    else if key == "max_tokens"
    then match parse_i64 value {
        Option.none => Result.err "max_tokens must be a number",
        Option.some n =>
            if I64.lt n 16 then Result.err "max_tokens must be at least 16"
            else max_tokens_reply st n,
    }
    else if key == "max_turns"
    then match parse_i64 value {
        Option.none => Result.err "max_turns must be a number",
        Option.some n =>
            if I64.lt n st.run.session.turns
            then Result.err "max_turns cannot be below the turns already spent"
            else Result.ok (Pair.pair (set_budget st n) (budget_line (set_budget st n))),
    }
    else if key == "context_window"
    then match parse_i64 value {
        Option.none => Result.err "context_window must be a number (0 disables autocompact)",
        Option.some n =>
            if I64.lt n 0 then Result.err "context_window cannot be negative"
            else Result.ok (Pair.pair (set_window st n) (String.concat "context_window: " (I64.to_string n))),
    }
    else if key == "compact_at"
    then match parse_i64 value {
        Option.none => Result.err "compact_at must be a percentage",
        Option.some n =>
            if Bool.or (I64.lt n 0) (I64.gt n 100) then Result.err "compact_at must be 0..100"
            else Result.ok (Pair.pair (set_compact_at st n) (String.concat "compact_at: " (String.concat (I64.to_string n) "%"))),
    }
    else if key == "resume_fold"
    then match parse_i64 value {
        Option.none => Result.err "resume_fold must be a token budget (0 disables folding)",
        Option.some n =>
            if I64.lt n 0 then Result.err "resume_fold cannot be negative"
            else Result.ok (Pair.pair (set_resume_fold st n) (String.concat "resume_fold: " (I64.to_string n))),
    }
    else if key == "auto_on_danger"
    then match AutoDanger.parse (String.trim value) {
        Option.none => Result.err "auto_on_danger: deny | ask",
        Option.some d =>
            let st2 : WeaverState := { st with auto_on_danger := d } in
            Result.ok (Pair.pair st2 (String.concat "auto_on_danger: " (AutoDanger.show d))),
    }
    else if key == "auto_safety"
    then if Bool.or (value == "on") (value == "true")
        then Result.ok (Pair.pair (set_auto_safety st true) "auto_safety: on (danger scan and classifier)")
        else if Bool.or (value == "off") (value == "false")
        then Result.ok (Pair.pair (set_auto_safety st false) "auto_safety: off (auto runs every tool unasked)")
        else Result.err "auto_safety: on | off"
    else if key == "effort"
    then match Commands.parse_effort value {
        Option.none => Result.err "effort: default | low | medium | high | xhigh | max",
        Option.some e => Result.ok (Pair.pair (set_effort st e) (String.concat "effort: " (Commands.effort_text e))),
    }
    else Result.err (String.concat "unknown setting: "
        (String.concat key (String.concat " (mode | thinking | effort | max_tokens | max_turns | context_window"
            " | compact_at | resume_fold | auto_on_danger | auto_safety)")))

/// Step a cycling setting (mode, thinking) to its next value: the
/// dialog's Enter on those rows. Number settings are typed instead.
pub def Commands.cycle_setting (st : WeaverState) (key : String) : Result String (Pair WeaverState String) :=
    if key == "mode"
    then Commands.apply_setting st key (Mode.show (Mode.cycle st.mode))
    else if key == "thinking"
    then Commands.apply_setting st key (if st.run.session.config.thinking then "off" else "on")
    else if key == "auto_on_danger"
    then Commands.apply_setting st key (match st.auto_on_danger { AutoDanger.refuse_it => "ask", AutoDanger.ask_human => "deny" })
    else if key == "auto_safety"
    then Commands.apply_setting st key (if st.auto_safety then "off" else "on")
    else if key == "effort"
    then Commands.apply_setting st key (Commands.effort_text (Commands.next_effort st.run.session.config.effort))
    else Result.err (String.concat "not a cycling setting: " key)

def settings_update (st : WeaverState) : SettingsUpdate :=
    let cfg : ProviderConfig := st.run.session.config in
    let u : SettingsUpdate := {
        mode := Option.some (Mode.show st.mode),
        provider := Option.some st.provider,
        model := Option.some cfg.model,
        max_turns := Option.some st.budget,
        thinking := Option.some cfg.thinking,
        max_tokens := Option.some cfg.max_tokens,
        context_window := Option.some st.context_window,
        compact_at := Option.some st.compact_at,
        resume_fold := st.resume_fold,
        auto_on_danger := Option.some (AutoDanger.show st.auto_on_danger),
        auto_safety := Option.some st.auto_safety,
        effort := cfg.effort,
    } in
    u

def settings_text (st : WeaverState) : String :=
    let rows : List String := List.map (fn (r : SettingRow) => String.concat "  " (String.concat r.label (String.concat ": " r.value))) (Commands.setting_rows st) in
    let cfg : ProviderConfig := st.run.session.config in
    let head : String := String.concat "settings: " (String.concat st.provider (String.concat "/" cfg.model)) in
    let body : String := String.concat head (String.concat "\n" (List.intercalate "\n" rows)) in
    String.concat body "\n  /settings <key> <value> | save project|global"

def cmd_settings (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let trimmed : String := String.trim arg;
    if String.is_empty trimmed
    then respond st (settings_text st)
    else match split_command trimmed {
        Pair.pair word rest =>
            if word == "save"
            then settings_save (String.trim rest) st
            else match Commands.apply_setting st word (String.trim rest) {
                Result.err e => respond st e,
                Result.ok pr => match pr { Pair.pair st2 out => respond st2 out },
            },
    }
}

def settings_save (target : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let r <- Settings.save target (settings_update st);
    match r {
        Result.ok msg => respond st msg,
        Result.err e => respond st e,
    }
}

/// The request projection (`RunState.send_history`): what ONE model call
/// sends. The stored history is untouched -- it stays append-only, which
/// the store's turn-delta accounting depends on -- only the bytes on the
/// wire are shaped. The budget is autocompact's own threshold, so the two
/// agree: past it, the OLDEST tool results become the trim stub first
/// (`shuttle::context.trim`), the newest turn always stays legible, and a window of
/// 0 (autocompact off) leaves the projection the identity. This finally
/// gives the shipped trimmer its caller.
pub def Commands.send_history_projector (budget : I64) : List Message -> List Message :=
    if I64.lt budget 1i64
    then fn (h : List Message) => h
    else fn (h : List Message) => trim budget h

/// The projector for the CURRENT state: the budget is autocompact's
/// own threshold, so a trimmed request fits exactly the room a compaction
/// would leave.
pub def Commands.send_history_for (st : WeaverState) : List Message -> List Message :=
    Commands.send_history_projector (Compact.threshold st.context_window st.compact_at)

/// How many times one turn continues a reply cut off mid-text.
pub def Commands.cutoff_continues : I64 := 2

/// The most a cut-off reply's resend may raise `max_tokens` to
/// (`RunState.output_ceiling`): the provider's own cap, else 32768.
pub def Commands.output_ceiling_for (st : WeaverState) : I64 :=
    match Weaver.output_cap_opt st.providers st.provider {
        Option.some cap => cap,
        Option.none => 32768,
    }

// ── /permissions ───────────────────────────────────────────────────────

def cap_parse (s : String) : Option Capability :=
    if s == "read" then Option.some Capability.read
    else if s == "write" then Option.some Capability.write
    else if s == "exec" then Option.some Capability.exec
    else if s == "net" then Option.some Capability.net
    else Option.none

/// `here`/`repo` is the scoped grant; `any`/`anywhere` is the whole
/// session; omitted defaults to `here` (the safer one).
def scope_parse (s : String) : Option PermScope :=
    if Bool.or (s == "here") (s == "repo") then Option.some PermScope.repo
    else if Bool.or (s == "any") (s == "anywhere") then Option.some PermScope.anywhere
    else if String.is_empty s then Option.some PermScope.repo
    else Option.none

/// `/permissions` -- list, pre-grant, or revoke the session's approval
/// grants. The grants are weaver's own (shuttle's `always` cache stays
/// empty), so this command is the whole management surface.
def cmd_permissions (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let trimmed : String := String.trim arg;
    if String.is_empty trimmed
    then do {
        let gs <- Permissions.get st.grants;
        respond st (permissions_text st gs)
    }
    else permissions_arg trimmed st
}

def permissions_arg (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match split_command arg {
        Pair.pair word rest =>
            if word == "revoke"
            then permissions_revoke (String.trim rest) st
            else if word == "allow"
            then permissions_allow (String.trim rest) st
            else respond st "usage: /permissions | allow <cap> [here|any] | revoke <cap|all> [here|any]",
    }

def permissions_allow (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match split_command arg {
        Pair.pair cap_s scope_s =>
            match cap_parse cap_s {
                Option.none => respond st (String.concat "unknown capability: " (String.concat cap_s " (read | write | exec | net)")),
                Option.some cap =>
                    match scope_parse scope_s {
                        Option.none => respond st "unknown scope: here | any",
                        Option.some scope => do {
                            let g : PermGrant := { cap := cap, scope := scope };
                            let _ <- Permissions.add st.grants g;
                            respond st (String.concat "permissions: added " (PermGrant.describe g))
                        },
                    },
            },
    }

def permissions_revoke (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if arg == "all"
    then do {
        let _ <- Permissions.clear st.grants;
        respond st "permissions: all grants revoked"
    }
    else match split_command arg {
        Pair.pair cap_s scope_s =>
            match cap_parse cap_s {
                Option.none => respond st (String.concat "unknown capability: " (String.concat cap_s " (read | write | exec | net)")),
                Option.some cap =>
                    if String.is_empty scope_s
                    then do {
                        // No scope named: both of this capability's grants.
                        let _ <- Permissions.revoke_cap st.grants cap;
                        respond st (String.concat "permissions: revoked all " (String.concat (cap_name cap) ""))
                    }
                    else match scope_parse scope_s {
                        Option.none => respond st "unknown scope: here | any",
                        Option.some scope => do {
                            let _ <- Permissions.revoke st.grants cap scope;
                            let g : PermGrant := { cap := cap, scope := scope };
                            respond st (String.concat "permissions: revoked " (PermGrant.describe g))
                        },
                    },
            },
    }

pub def permissions_text (st : WeaverState) (gs : List PermGrant) : String :=
    Permissions.render (Place.cwd_of st.place) (Mode.show st.mode) gs

/// `/settings max_tokens`: the user chose this value, so it is no longer
/// weaver's own default (`max_tokens_auto := false`) and the resume
/// migration must not raise it.
pub def set_max_tokens (st : WeaverState) (n : I64) : WeaverState :=
    let cfg : ProviderConfig := st.run.session.config in
    let chosen : ProviderConfig := { cfg with max_tokens := n, max_tokens_auto := false } in
    let cfg2 : ProviderConfig := clamp_for st st.provider chosen in
    let cur : Session := st.run.session in
    let sess : Session := { cur with config := cfg2 } in
    let base : RunState := st.run in
    let run2 : RunState := { base with session := sess } in
    let st2 : WeaverState := { st with run := run2 } in
    st2

def set_auto_safety (st : WeaverState) (b : Bool) : WeaverState :=
    let st2 : WeaverState := { st with auto_safety := b } in
    st2

def set_window (st : WeaverState) (n : I64) : WeaverState :=
    let st2 : WeaverState := { st with context_window := n } in
    st2

def set_compact_at (st : WeaverState) (n : I64) : WeaverState :=
    let st2 : WeaverState := { st with compact_at := n } in
    st2

/// `/settings resume_fold`: the fold's own budget. 0 disables folding;
/// any other value is the verbatim tail kept on a resume.
def set_resume_fold (st : WeaverState) (n : I64) : WeaverState :=
    let st2 : WeaverState := { st with resume_fold := Option.some n } in
    st2

/// A provider switch keeps the session's reasoning preference and output
/// budget: the new preset's own values are replaced by the ones the user
/// chose.
def inherit_thinking (st : WeaverState) (cfg : ProviderConfig) : ProviderConfig :=
    let cur : ProviderConfig := st.run.session.config in
    let cfg2 : ProviderConfig := { cfg with thinking := cur.thinking, max_tokens := cur.max_tokens,
        max_tokens_auto := cur.max_tokens_auto, effort := cur.effort } in
    cfg2

def cmd_quit (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    let st2 : WeaverState := set_quit st in
    respond st2 "bye"

/// `/help`: the whole table, one line per command.
def cmd_help (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    respond st help_text

/// `/trust`: record that the user trusts this project, the same record
/// the startup question writes. Project settings apply from the next start.
def cmd_trust (_arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if st.trusted then respond st "this project is already trusted"
    else match st.place {
        Option.none => respond st "no project here to trust (PWD is unset)",
        Option.some p => trust_place st p,
    }

def trust_place (st : WeaverState) (p : SessionPlace) : IO (Result WeaverError Effect) := do {
    let items <- Trust.items p;
    let rp <- Trust.record_path;
    let saved <- Trust.remember rp p.repo items;
    let user <- Instructions.user_path;
    let fs <- Instructions.discover user st.place true;
    let _ <- Instructions.reset st.instr_seen fs;
    let root <- Skills.user_root;
    let scan <- Skills.discover root st.place true;
    let st1 : WeaverState := { st with trusted := true, skills := scan.skills };
    let st2 : WeaverState := with_instructions st1 fs;
    respond st2 (String.concat_list ["trusted ", Path.to_string p.repo,
        if saved then "" else " for this session (HOME is unset, so it is not recorded)",
        "; .weaver/config.toml applies from the next start",
        trust_loaded_text fs])
}

def trust_loaded_text (fs : List InstrFile) : String :=
    match Instructions.note fs {
        Option.none => "",
        Option.some n => String.concat_list ["\n", n, " (the system prompt changed, so the prompt cache starts cold)"],
    }

/// `fs` as the session's instruction files, and its system prompt rebuilt.
pub def with_instructions (st : WeaverState) (fs : List InstrFile) : WeaverState :=
    let run : RunState := st.run in
    let sess : Session := { (run.session) with system_prompt := Commands.system_prompt st fs } in
    let run2 : RunState := { run with session := sess } in
    { st with instructions := fs, run := run2 }

/// `/memory`: the instruction files this session has, where they came
/// from and how big they are; `/memory reload` re-reads them into the
/// system prompt now.
def cmd_memory (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if arg == "reload" then memory_reload st
    else if String.is_empty arg then memory_list st
    else IO.pure (Result.err (WeaverError.usage "/memory [reload]"))

def memory_list (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let fs <- Instructions.current st.instr_seen st.instructions;
    respond st (Commands.memory_text st.instructions fs st.trusted)
}

/// One line per file, attached ones marked; with none, where weaver looks.
pub def Commands.memory_text (start : List InstrFile) (fs : List InstrFile) (trusted : Bool) : String :=
    match fs {
        List.empty => List.intercalate "\n" [
            "no AGENTS.md loaded. weaver reads $XDG_CONFIG_HOME/weaver/AGENTS.md (or ~/.config/weaver/AGENTS.md),",
            if trusted then "and AGENTS.md from the repo root down to the cwd; a deeper one is attached when a tool reaches its directory"
            else "and, once the project is trusted (/trust), the project's AGENTS.md files"],
        List.cons _ _ => List.intercalate "\n" (List.map (fn (f : InstrFile) => memory_line start f) fs),
    }

def memory_line (start : List InstrFile) (f : InstrFile) : String :=
    if List.any (fn (g : InstrFile) => Path.beq g.path f.path) start
    then Instructions.label f
    else String.concat (Instructions.label f) " (attached)"

def memory_reload (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let user <- Instructions.user_path;
    let fs <- Instructions.discover user st.place st.trusted;
    let _ <- Instructions.reset st.instr_seen fs;
    let st2 : WeaverState := with_instructions st fs;
    respond st2 (String.concat_list [
        match Instructions.note fs { Option.some n => n, Option.none => "instructions: none found" },
        "\nreloaded into the system prompt (the prompt cache starts cold)"])
}

def help_text : String :=
    List.intercalate "\n" [
        "/mode [manual|plan|allow_edit|auto]  show or set the approval mode",
        "/budget [n]                          show or raise the model-call budget",
        "/model [name]                        show/pick or set the model",
        "/provider [ollama|mistral|openrouter|anthropic|mock] [model]  show or set the provider",
        "/plan [approve manual|allow_edit|auto]  show the current plan; approve drops plan mode",
        "/plans [all|show|load|done|abandon <n>]  stored plans: list, view, load into this session, close",
        "/permissions [allow|revoke ...]      list or manage session approval grants",
        "/settings [<key> <value>|save project|global]  change or save settings",
        "/tools                               list tools with their capability tags",
        "/trust                               trust this project's AGENTS.md and .weaver/config.toml",
        "/memory [reload]                     the loaded AGENTS.md files; reload re-reads them into the prompt",
        "/skills [reload]                     the installed skills; reload rescans their folders",
        "/<skill> [args]                      run a turn with a skill's instructions",
        "/tasks [kill <id>]                    background processes and subagent runs (TUI monitor;",
        "                                     f hides finished, PgUp/PgDn scrolls, Ctrl+B sends the",
        "                                     shell command a turn waits on there)",
        "/todos                               the task's todo list (Ctrl+T folds it in the TUI)",
        "/thinking [on|off]                   show or set the reasoning channel",
        "/log                                 the debug log path, tail and crash note",
        "/mcp                                 list mounted MCP servers",
        "/save <file>                         checkpoint the session as a JSON file",
        "/resume [<id|file>|--all]            list this repo's sessions (TUI picker) or continue an id/file",
        "/name [<text>|-]                     show, set or clear this session's name",
        "/describe [<text>|-]                 show, set or clear this session's description",
        "/clear                               start a new session and reset the budget",
        "/compact [instructions]              summarize the context and keep a recent tail",
        "/btw <question>                      ask about the session without interrupting the task",
        "! <command>                          run a shell command now; its output joins your next message",
        "/help (or /h)                        this table",
        "/quit (or /q)                        exit (MCP servers are disposed)",
    ]

def unknown_effect (cmd : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    respond st (String.concat "unknown command: " (String.concat cmd " (try /help)"))

// ── WeaverState updates ──────────────────────────────────────────────────────
// Every update binds an annotated local (the bare `{ x with ... }` in an
// argument position is a checker hazard), and every nested update goes
// through its own def so no pattern is more than one constructor deep.

def set_mode (st : WeaverState) (m : Mode) : WeaverState :=
    let st2 : WeaverState := { st with mode := m } in
    st2

/// Raise the total budget and recompute the remaining turns from it --
/// the same `max 0 (total - spent)` rule `/resume` uses.
def set_budget (st : WeaverState) (n : I64) : WeaverState :=
    let remaining : I64 := if n - st.run.session.turns < 0 then 0 else n - st.run.session.turns in
    let run2 : RunState := { (st.run) with turns_left := remaining } in
    let st2 : WeaverState := { st with budget := n, run := run2 } in
    st2

def set_quit (st : WeaverState) : WeaverState :=
    let st2 : WeaverState := { st with quit := true } in
    st2

/// Record the non-recoverable error that ended the run: the dumb loop
/// sets it, `main` reads it for the exit code.
def set_fatal (st : WeaverState) (e : WeaverError) : WeaverState :=
    let st2 : WeaverState := { st with fatal := Option.some e } in
    st2

pub def Commands.set_model (st : WeaverState) (model : String) : WeaverState :=
    let raw : ProviderConfig := { (st.run.session.config) with model := model } in
    let cfg2 : ProviderConfig := clamp_for st st.provider raw in
    let s2 : Session := { (st.run.session) with config := cfg2 } in
    let run2 : RunState := { (st.run) with session := s2 } in
    let st2 : WeaverState := { st with run := run2 } in
    st2

/// A config's output budget clamped to what `provider` accepts. The spec
/// comes from the state's table; a provider the table does not know is
/// left alone (`clamp_cfg`'s own rule).
def clamp_for (st : WeaverState) (provider : String) (cfg : ProviderConfig) : ProviderConfig :=
    match Weaver.clamp_cfg (Providers.find provider st.providers) provider cfg {
        Pair.pair c _ => c,
    }

def set_config (st : WeaverState) (cfg : ProviderConfig) (provider : String) : WeaverState :=
    let cfg2 : ProviderConfig := clamp_for st provider cfg in
    let s2 : Session := { (st.run.session) with config := cfg2 } in
    let run2 : RunState := { (st.run) with session := s2 } in
    let st2 : WeaverState := { st with run := run2, provider := provider } in
    st2

/// Swap the whole session and recompute the remaining budget from the
/// total: `turns_left := max 0 (budget - session.turns)`.
def set_store (st : WeaverState) (s : Option StoreState) : WeaverState :=
    let st2 : WeaverState := { st with store := s } in
    st2

def set_session (st : WeaverState) (s : Session) (budget : I64) : WeaverState :=
    let remaining : I64 := if budget - s.turns < 0 then 0 else budget - s.turns in
    // A session switch clears the `always` cache (the approval is
    // per-session by definition) and the last request's real size: the
    // new session's context is unknown until its first turn, and a stale
    // number from the old one makes the next autocompact summarize a
    // one-message history.
    let run2 : RunState := { (st.run) with session := s, turns_left := remaining, always := List.empty } in
    let st2 : WeaverState := { st with run := run2, last_context := 0 } in
    st2

// ── stored plans (`plan_file.mo`) ───────────────────────────────────────

/// The plan file this session is linked to, if any.
pub def Commands.linked_plan (st : WeaverState) : IO (Option String) :=
    match st.store {
        Option.none => IO.pure Option.none,
        Option.some s => PlanFile.linked s,
    }

/// Set the linked plan's status; a notice when that failed.
pub def Commands.mark_linked (st : WeaverState) (status : String) (why : String) : IO (Option String) := do {
    let linked <- Commands.linked_plan st;
    match linked {
        Option.none => IO.pure Option.none,
        Option.some path => mark_at st path status why,
    }
}

def mark_at (st : WeaverState) (path : String) (status : String) (why : String) : IO (Option String) :=
    match st.plan_repo {
        Option.none => IO.pure Option.none,
        Option.some r => do {
            let res <- PlanRepo.set_status r path status why;
            match res {
                Result.ok _ => IO.pure Option.none,
                Result.err e => IO.pure (Option.some (String.concat "[plan not updated: " (String.concat e "]"))),
            }
        },
    }

def project_of (st : WeaverState) : String :=
    match st.place {
        Option.none => "",
        Option.some p => Path.to_string p.repo,
    }

/// Persist a plan-mode turn's text: the session meta (what `/resume`
/// restores) and the plan repo (what any later session can load). Never
/// blocks the turn; the answer is a notice when storing failed.
pub def Commands.store_plan (st : WeaverState) (text : String) : IO (Option String) :=
    match st.store {
        Option.none => IO.pure Option.none,
        Option.some s => do {
            let _ <- Store.write_plan s.dir text;
            store_in_repo st s text
        },
    }

/// The turn's captured plan, if any, stored.
pub def Commands.store_turn_plan (st : WeaverState) (plan : Option String) : IO (Option String) :=
    match plan {
        Option.none => IO.pure Option.none,
        Option.some text => Commands.store_plan st text,
    }

/// Two optional notices as one.
pub def Commands.join_notes (a : Option String) (b : Option String) : Option String :=
    match b {
        Option.none => a,
        Option.some n => match a {
            Option.none => Option.some n,
            Option.some x => Option.some (String.concat x (String.concat "\n" n)),
        },
    }

def store_in_repo (st : WeaverState) (s : StoreState) (text : String) : IO (Option String) :=
    match st.plan_repo {
        Option.none => IO.pure Option.none,
        Option.some r => do {
            let out <- PlanRepo.capture r s st.run.session.config.model (project_of st) text;
            IO.pure out.notice
        },
    }

/// A user note appended to the history (the model sees it next turn).
pub def Commands.note_into_state (st : WeaverState) (note : String) : WeaverState :=
    let msg : Message := { role := Role.user, content := [Content.text note] } in
    let base : Session := st.run.session in
    let hist : List Message := base.history in
    let sess : Session := { base with history := List.append hist [msg] } in
    let run0 : RunState := st.run in
    let run2 : RunState := { run0 with session := sess } in
    { st with run := run2 }

pub def Commands.persist_note (st : WeaverState) (note : String) : IO Unit :=
    match st.store {
        Option.none => IO.pure unit,
        Option.some s => do {
            let _ <- Store.append_history_note s st.run.session note;
            IO.pure unit
        },
    }

/// The note a loaded plan reaches the model as.
pub def Commands.plan_note (path : String) (d : PlanDoc) : String :=
    let next : String := if String.is_empty d.meta.next_action then "" else String.concat "\nNext action: " d.meta.next_action in
    String.concat_list ["Stored plan (", d.meta.status, ", ", path, "):", next, "\n\n", d.body]

def plans_usage : String :=
    "usage: /plans [all] | /plans show|load|done|abandon <n|slug|path>"

def no_repo : String :=
    "no plan repo: set [plans] repo in ~/.weaver/config.toml, or WEAVER_PLAN_REPO"

/// `/plans`: list this project's stored plans (`all`: every project's),
/// show one, load one into this session, or close one.
def cmd_plans (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    match st.plan_repo {
        Option.none => respond st no_repo,
        Option.some r => plans_arg r (String.trim arg) st,
    }

def plans_arg (r : PlanRepo) (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if String.is_empty arg then plans_list r false st
    else if arg == "all" then plans_list r true st
    else match split_command arg {
        Pair.pair word key =>
            if Bool.not (is_plans_verb word) then respond st plans_usage
            else if String.is_empty key then respond st plans_usage
            else plans_find r word key st,
    }

def is_plans_verb (w : String) : Bool :=
    w == "show" || w == "load" || w == "done" || w == "abandon"

def list_for (r : PlanRepo) (all : Bool) : IO (List PlanEntry) :=
    if all then PlanRepo.list_all r else PlanRepo.list r

def plans_list (r : PlanRepo) (all : Bool) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let es <- list_for r all;
    respond st (Commands.plans_listing r all es)
}

#[partial]
def numbered (n : I64) (es : List PlanEntry) : List String :=
    match es {
        List.empty => List.empty,
        List.cons e rest => List.cons (PlanEntry.line n e) (numbered (n + 1) rest),
    }

/// This project's plans are numbered (`/plans load 2`); every project's
/// are listed by path, which the same commands take.
pub def Commands.plans_listing (r : PlanRepo) (all : Bool) (es : List PlanEntry) : String :=
    let place : String := if all then r.root else r.dir in
    let lines : List String := if all then List.map with_path_line es else numbered 1 es in
    match es {
        List.empty => String.concat "no stored plans in " (String.concat place " (plan mode captures one; /plans all lists every project)"),
        List.cons _ _ => String.concat "plans in " (String.concat place (String.concat ":\n" (List.intercalate "\n" lines))),
    }

def with_path_line (e : PlanEntry) : String :=
    String.concat_list ["- ", String.drop 3 (PlanEntry.line 1 e), "\n  ", e.path]

/// `n` (this project's listing), a path, or a slug fragment of the file
/// name -- the newest match wins.
pub def Commands.find_plan (r : PlanRepo) (key : String) : IO (Option String) :=
    match parse_i64 key {
        Option.some n => do {
            let es <- PlanRepo.list r;
            IO.pure (nth_path n es)
        },
        Option.none =>
            if String.contains key "/" then path_if_plan key
            else slug_anywhere r key,
    }

/// A slug names this project's plan first, else any project's.
def slug_anywhere (r : PlanRepo) (key : String) : IO (Option String) := do {
    let es <- PlanRepo.list r;
    match slug_match key es {
        Option.some p => IO.pure (Option.some p),
        Option.none => do {
            let all <- PlanRepo.list_all r;
            IO.pure (slug_match key all)
        },
    }
}

def path_if_plan (key : String) : IO (Option String) := do {
    let d <- PlanFile.read key;
    match d {
        Option.none => IO.pure Option.none,
        Option.some _ => IO.pure (Option.some key),
    }
}

#[partial]
def nth_path (n : I64) (es : List PlanEntry) : Option String :=
    match es {
        List.empty => Option.none,
        List.cons e rest => if n == 1 then Option.some e.path else nth_path (n - 1) rest,
    }

#[partial]
def slug_match (key : String) (es : List PlanEntry) : Option String :=
    match es {
        List.empty => Option.none,
        List.cons e rest => if String.contains (Path.file_name (Path.path e.path)) key then Option.some e.path else slug_match key rest,
    }

def plans_find (r : PlanRepo) (word : String) (key : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let found <- Commands.find_plan r key;
    match found {
        Option.none => respond st (String.concat "no stored plan " (String.concat key " -- /plans lists them")),
        Option.some path => plans_act r word path st,
    }
}

def plans_act (r : PlanRepo) (word : String) (path : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if word == "show" then plans_show path st
    else if word == "load" then plans_load r path st
    else if word == "done" then plans_close r path "done" st
    else plans_close r path "abandoned" st

def plans_show (path : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let d <- PlanFile.read path;
    match d {
        Option.none => respond st (String.concat "could not read " path),
        Option.some doc => respond st (String.concat (String.concat path "\n\n") doc.body),
    }
}

def plans_close (r : PlanRepo) (path : String) (status : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let res <- PlanRepo.set_status r path status "";
    match res {
        Result.err e => respond st e,
        Result.ok d => respond st (String.concat_list ["plan ", d.meta.title, ": ", status]),
    }
}

def plans_load (r : PlanRepo) (path : String) (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let res <- Commands.load_plan r path st;
    match res {
        Result.err e => respond st e,
        Result.ok st2 => respond st2 (String.concat_list ["loaded plan ", path, " -- the model sees it with your next message"]),
    }
}

/// Bring a stored plan into this session: it becomes `/plan`'s plan, the
/// session is linked to the file (so a revision or the `plan` tool
/// updates it) and recorded in its `sessions`, and the plan reaches the
/// model as a note.
pub def Commands.load_plan (r : PlanRepo) (path : String) (st : WeaverState) : IO (Result String WeaverState) := do {
    let d <- PlanFile.read path;
    match d {
        Option.none => IO.pure (Result.err (String.concat "could not read " path)),
        Option.some doc => load_doc r path doc st,
    }
}

def load_doc (r : PlanRepo) (path : String) (doc : PlanDoc) (st : WeaverState) : IO (Result String WeaverState) := do {
    let _ <- link_and_record r path st;
    let note : String := Commands.plan_note path doc;
    let st1 : WeaverState := Commands.set_plan st (Option.some doc.body);
    let _ <- Commands.persist_note st1 note;
    IO.pure (Result.ok (Commands.note_into_state st1 note))
}

def link_and_record (r : PlanRepo) (path : String) (st : WeaverState) : IO Unit :=
    match st.store {
        Option.none => IO.pure unit,
        Option.some s => do {
            let _ <- PlanFile.link s path;
            let _ <- PlanRepo.add_session r path s.id;
            IO.pure unit
        },
    }

// ── Agent Skills (`skills.mo`) ──────────────────────────────────────────

/// The session's system prompt: weaver's own, the instruction files, and
/// the skill index.
pub def Commands.system_prompt (st : WeaverState) (fs : List InstrFile) : String :=
    Skills.with_index (Prompt.system_at fs (Store.scratch_of st.store)) st.skills

/// The table's command words. Kept apart from the table so `/skills`
/// (one of its handlers) can check a clash without a cycle through it;
/// `test_builtin_names_match_the_table` keeps the two in step.
pub def Commands.builtin_names : List String :=
    ["/btw", "/budget", "/clear", "/compact", "/h", "/help", "/mcp", "/mode",
        "/model", "/name", "/describe", "/permissions", "/settings", "/skills",
        "/plan", "/plans", "/plugins", "/provider", "/providers", "/q", "/quit", "/resume",
        "/save", "/log", "/processes", "/tasks", "/procs", "/thinking",
        "/todos", "/tools", "/trust", "/memory"]

def is_command_name (name : String) : Bool :=
    List.any (fn (n : String) => n == String.concat "/" name) Commands.builtin_names

/// Skills whose `/<name>` a built-in command shadows.
pub def Commands.skill_clashes (ss : List Skill) : List String :=
    List.map (fn (sk : Skill) => sk.name) (List.filter (fn (sk : Skill) => is_command_name sk.name) ss)

/// `/skills` lists them; `/skills reload` rescans the folders and rebuilds
/// the system prompt.
def cmd_skills (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if arg == "reload" then skills_reload st
    else if String.is_empty arg then respond st (Skills.listing st.skills List.empty (Commands.skill_clashes st.skills))
    else IO.pure (Result.err (WeaverError.usage "/skills [reload]"))

def skills_reload (st : WeaverState) : IO (Result WeaverError Effect) := do {
    let root <- Skills.user_root;
    let scan <- Skills.discover root st.place st.trusted;
    let st2 : WeaverState := Commands.with_skills st scan.skills;
    respond st2 (String.concat (Skills.listing scan.skills scan.skipped (Commands.skill_clashes scan.skills))
        "\nreloaded into the system prompt (the prompt cache starts cold)")
}

/// `/plugins` lists what weaver found and what is mounted; `/plugins
/// reload` rescans. The scan is the same trust-gated discovery the skills
/// use, and the listing names WHY a project directory was skipped rather
/// than going quiet -- "my plugin is not loading" is the question this
/// answers.
///
/// Reload does not unmount: `dlclose` under a running command is the
/// quiescence problem `dynamic-loading.md` Phase 3 names, and weaver cannot
/// prove a plugin is not mid-turn. So a second `/plugins reload` reports
/// what stays mounted instead of pretending to swap it.
/// A `PluginFile`'s path. A named def rather than `fn pf => pf.path`: a
/// field access on a lambda parameter types as an unknown record, which is
/// the `cannot resolve { .. }` the checker reports.
def plugin_path (pf : PluginFile) : String :=
    let p : PluginFile := pf in
    p.path

def cmd_plugins (arg : String) (st : WeaverState) : IO (Result WeaverError Effect) :=
    if Bool.and (Bool.not (String.is_empty arg)) (Bool.not (String.beq arg "reload"))
    then IO.pure (Result.err (WeaverError.usage "/plugins [reload]"))
    else do {
        let root <- Plugins.user_root;
        // The RESULT IS ANNOTATED. `let scan <- Plugins.discover ...` with no
        // annotation leaves the binder's type unresolved, and every later
        // `scan.found` is then `cannot resolve { .. }: the matched value's type
        // isn't known here` -- which reads like a record problem rather than a
        // missing ascription on the line above.
        let scan : PluginScan <- Plugins.discover root (plugins_cwd st.place) st.trusted;
        let loaded : List String := plugins_paths scan.found;
        let lines : List String := Plugins.describe scan loaded;
        // `List.intercalate (sep) (lines)` -- separator FIRST, and it JOINS
        // into one String, so no outer `String.concat_list` is needed.
        let body : String := List.intercalate "\n"
            (List.append lines (Plugins.reload_note loaded));
        respond st body
    }

/// The paths of `files`. A named def rather than an inline lambda: a field
/// access on a lambda's parameter types as an unknown record, which is the
/// same `cannot resolve { .. }` the annotation above addresses.
def plugins_paths (files : List PluginFile) : List String := List.map plugin_path files

/// The working directory from a place, as the `Option Path` `Plugins.discover`
/// takes.
///
/// A named def because the field access has to happen OUTSIDE a lambda and
/// outside `plugins.mo` (which may not import `Place`), and an `Option` because
/// "no session cwd is known" is a real answer: `Plugins.scan_project` scans
/// NOTHING for it rather than treating it as `./`. The place's own `cwd` is
/// already a validated `Path` (`Place.probe` used `Path.of`), so nothing here
/// constructs one.
def plugins_cwd (p : Option SessionPlace) : Option Path := Place.cwd_of p

/// `ss` as the session's skills, and its system prompt rebuilt.
pub def Commands.with_skills (st : WeaverState) (ss : List Skill) : WeaverState :=
    let st1 : WeaverState := { st with skills := ss } in
    with_instructions st1 st1.instructions

/// `/<name> [args]` for a skill (and not a built-in command): the turn's
/// text, or why the skill could not be loaded. None for anything else.
pub def Commands.skill_turn (st : WeaverState) (line : String) : IO (Option (Result String String)) :=
    match split_command line {
        Pair.pair cmd arg =>
            if is_command_name (String.drop 1 cmd) then IO.pure Option.none
            else skill_named st (String.drop 1 cmd) arg,
    }

def skill_named (st : WeaverState) (name : String) (arg : String) : IO (Option (Result String String)) :=
    match Skills.find st.skills name {
        Option.none => IO.pure Option.none,
        Option.some sk => do {
            let r <- Skills.expand sk arg;
            IO.pure (Option.some r)
        },
    }
