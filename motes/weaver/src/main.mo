/// Weaver's entry -- weaver.md Phase 3: parse the provider/model and
/// budget flags, mount the MCP servers (disposal on EVERY exit path --
/// a failed mount, EOF and `/quit` all tear the children down), build
/// the registry and the initial state, and hand control to the dumb
/// loop. Line I/O only: the TUI is Phase 4, gated on terminal-ui's
/// missing natives.
///
/// The MCP mount machinery is Weaver's port of shuttle `main.mo`'s --
/// it is package-private there, and Weaver is exactly the consumer the
/// seam was left for. `--mcp` is repeatable, bare executable, same
/// contract; proxy tools are tagged `exec` (a server's catalogue is
/// arbitrary code), the conservative default Weaver's settings
/// (Phase 6) override per server.
use mcp_client::protocol {McpClientInfo, McpTool}
use mcp_client::server {McpServer, Server.connect, Server.list_tools, Server.call, Server.dispose}
use shuttle::gate {Capability, Gate, Gate.auto}
use shuttle::registry {ToolRegistry, ToolRegistry.empty}
use shuttle::agent {RunState, silent_sleep, silent_usage, silent_stop, silent_inbox, silent_side_spend}
use shuttle::session {Session, Session.load}
use shuttle::context {usage_zero}
use shuttle::provider {ProviderConfig}
use shuttle::message_types {Content}
use shuttle::tool {ToolSpec, ToolImpl}
use shuttle::tools::file_tools {ReadTool.impl, WriteTool.impl, EditTool.impl}
use weaver::diff_tool {DiffTool.wrap}
use shuttle::tools::search_tools {GrepTool.impl, GlobTool.impl}
use weaver::shell_tool {WeaverShell.impl, WeaverShell.never_stop}
use clap::parse {Cli.run}
// Wildcards: the derive's defs (decode_weavercli) are macro-generated,
// and a named import of one does not resolve in the self-hosted loader.
use weaver::cli {*}
use weaver::cli_spec {
    weaver_cli_spec, WeaverCli.provider_text, WeaverCli.model_text, WeaverCli.max_turns_of,
    WeaverCli.resume_text, WeaverCli.resume_asked, WeaverCli.cont_of, WeaverCli.no_color_of,
    WeaverCli.mcps, WeaverCli.version, WeaverCli.trust_of, WeaverCli.plan_of, WeaverCli.mode_of,
}
use weaver::plan_file {PlanRepo, PlanRepo.resolve}
use weaver::skills {Skill, SkillScan, Skills.discover, Skills.user_root, Skills.with_index, Skills.note}
use weaver::commands {
    WeaverState, MountedCommand, Commands.set_plan, Commands.session_name,
    Commands.find_plan, Commands.load_plan, Commands.join_notes,
    Commands.fold_startup, FoldedResume, with_instructions,
}
use weaver::fold {Fold.resume_budget}
use weaver::monad_tools {MonadCheck.tool, MonadEval.tool, MonadTools.binary}
use weaver::store {
    StoreState, TLine, TLine.plain, TLine.user_line, Transcript,
    Store.sessions_root, Store.ensure_root, Store.new_session, Store.load_session, Store.load_session_base,
    Store.import_session, Store.session_dir, Store.latest_session, Store.startup_transcript,
    Store.base_name, Store.append_transcript, Store.append_note, Store.read_live, Store.discard_live,
    Store.read_plan, Store.read_meta, Store.ensure_scratch,
    Transcript.empty, Transcript.append, Transcript.next_block,
}
use weaver::theme {theme_split_lines}
use weaver::dumb {Dumb.run, Dumb.poll_sleep}
use weaver::policy {Mode, Mode.resolve, Mode.is_auto, AutoDanger, AutoDanger.parse, Verdict}
use weaver::providers {
    ProviderSpec, Providers.find, Providers.default_table,
    Providers.names_of_keys, Weaver.preset, Weaver.provider_of,
    Weaver.default_max_tokens,
    Weaver.default_tokens_for, Weaver.clamp_cfg, Weaver.migrate_max_tokens,
    Weaver.default_max_turns, Weaver.default_window, Weaver.default_window_fallback, Weaver.with_api_key,
}
use weaver::provider_file {ProviderFile.load_trusted, ProviderFile.load_project, LoadedProviders, ProviderTable}
use weaver::key_source {KeySource.resolve, KeyBackend, ResolvedKey}
use std::map {BTreeMap}
use std::ref {Ref, Ref.new}
use weaver::permissions {PermGrant}
use weaver::place {SessionPlace, Place.probe, Place.cwd_of, Place.moved_note}
use weaver::settings {
    Settings, Settings.load_global, Settings.load_project, Settings.combine,
    Settings.cap_of, Settings.validate, Loaded, Loaded.empty, Settings.service,
    Settings.service_settings,
}
use weaver::trust {TrustOutcome, TrustStart, Trust.decide, Trust.record_path, Trust.forced_by, Trust.start}
use weaver::instructions {InstrFile, Instructions.user_path, Instructions.discover, Instructions.note, Prompt.system}
use tui::terminal {Terminal.enter_raw_mode, Terminal.leave_raw_mode}
use weaver::error {WeaverError, WeaverError.show}
use weaver::tui_app {Tui.run_resumed, Tui.run_booting, Tui.booted}
use weaver::model {Booted, BootStage}
use std::concurrent::combine {sleepIO}
use std::concurrent::cancel {Cancel}
use log::logger {Logger}
use weaver::logs {
    LogSetup, Logs.setup, Logs.finish, Logs.info, Logs.error, Logs.log_rss,
    Logs.now_ms, Logs.phase_at, Logs.record_events,
}
use weaver::process_tools {
    ReadProcessTool.impl, KillProcessTool.impl, ListProcessesTool.impl,
}
use weaver::procs {Procs.shutdown}
use init::transformers {ResultT}
use json::json {Json}
use std::io {IO.write_stdout, IO.flush_stdout, IO.read_line, IO.write_stderr, IO.get_env, IO.is_dir}
use std::stream {StreamError}
use std::path {Path, Path.of, Path.to_string}
use std::list {List.intercalate, List.any}
use std::map {Map}

/// The registry Weaver ships: all six built-ins (a coding agent's whole
/// point is the write/edit pair; shuttle's own CLI ships only the
/// read-side four) plus the Monad-aware tools and every `--mcp` mount's
/// proxies. The Monad tools run `monad_bin` (`MonadTools.binary`); the
/// eval buffer is a per-session Ref (created in `run_plan`), so
/// `monad_eval` definitions accumulate.
def weaver_registry (log : Option Logger) (monad_bin : String) (eval_buf : Ref (List String)) (root : Option String) : ToolRegistry :=
    ToolRegistry.register (MonadEval.tool monad_bin eval_buf root)
        (ToolRegistry.register (MonadCheck.tool monad_bin root)
            (ToolRegistry.register ReadProcessTool.impl
                (ToolRegistry.register (KillProcessTool.impl log)
                    (ToolRegistry.register ListProcessesTool.impl
                        (ToolRegistry.register (WeaverShell.impl log WeaverShell.never_stop Option.none)
                            (ToolRegistry.register (DiffTool.wrap EditTool.impl)
                                (ToolRegistry.register (DiffTool.wrap WriteTool.impl)
                                    (ToolRegistry.register GlobTool.impl
                                        (ToolRegistry.register GrepTool.impl
                                            (ToolRegistry.register ReadTool.impl ToolRegistry.empty))))))))))

/// `IO.write_stderr` does not append a newline; every one-line
/// diagnostic this entry prints goes through here.
def write_errln (s : String) : IO Unit :=
    IO.write_stderr (String.concat s "\n")

/// The single stdout sink: the prompt, the streamed model text and the
/// command output all go through one flushed write, so piped runs see
/// each fragment as it happens. The reserved out-of-band tags the loop
/// and providers ride `emit` with are handled here: activity status is
/// dropped (the line UI has no live row) and reasoning is printed
/// without its control bytes.
def stdout_write (s : String) : IO Unit :=
    if String.starts_with "\u{1}activity\u{2}" s
    then IO.pure unit
    else if String.starts_with "\u{1}toolerror\u{2}" s
    then IO.pure unit
    else do {
        let thinking_tag : String := "\u{1}thinking\u{2}";
        let text : String :=
            if String.starts_with thinking_tag s
            then String.slice s (String.length thinking_tag) (String.length s - String.length thinking_tag)
            else s;
        IO.write_stdout text;
        IO.flush_stdout
    }

/// How this run identifies itself to MCP servers in the `initialize`
/// handshake.
def client_info : McpClientInfo := { name := "weaver", version := WeaverCli.version }

/// A validated start: provider config resolved, budget parsed.
struct Plan {
    provider : String,
    /// Every provider this run may use (`provider_file.mo`): the built-in
    /// table, overridden by `~/.weaver/providers.toml` and then by the
    /// project's. Threaded here so the entry path, `/provider` and a
    /// resumed session all resolve names against ONE table.
    providers : BTreeMap String ProviderSpec := BTreeMap.empty,
    /// The merged `[api_keys]` table from `providers.toml`.
    keys : BTreeMap String String := BTreeMap.empty,
    /// Where keys come from: file, keyring, a secrets-manager command,
    /// or the environment (`key_source.mo`).
    backend : KeyBackend := KeyBackend.default,
    cfg : ProviderConfig,
    max_turns : I64,
    mcps : List String,
    resume : String,
    cont : Bool,
    /// Autocompact: the estimated-token threshold is
    /// `context_window * compact_at / 100`; a zero window disables it.
    context_window : I64,
    compact_at : I64,
    /// The resume-time fold's tail budget (`fold.mo`). None = the
    /// window-derived default; 0 disables folding.
    resume_fold : Option I64 := Option.none,
    /// Startup warnings the run should show, one per line: settings
    /// problems (unknown keys, parse failures), a configured model that
    /// did not belong to the provider, and the crash note.
    model_note : Option String,
    /// The project is trusted for this run (`trust.mo`).
    trusted : Bool := false,
    /// The AGENTS.md files the system prompt carries (`instructions.mo`).
    instructions : List InstrFile := List.empty,
    /// `--plan`: a stored plan to load at startup (`plan_file.mo`).
    plan_key : Option String := Option.none,
    /// The startup approval mode (`--mode`, else the settings').
    mode : Mode := Mode.manual,
    /// `--mode auto --plan <key>`: start the plan's first turn itself.
    auto_start : Bool := false,
    /// The discovered Agent Skills (`skills.mo`).
    skills : List Skill := List.empty,
}

/// The start plan, resolved RUNTIME -> PROJECT -> GLOBAL -> default:
/// a flag always wins over a settings file, a settings file over the
/// built-in floor (ollama / the provider's default model / the
/// provider-aware turn and window defaults).
/// Phase 9: a bad plan is a `config` error -- the run was misshapen
/// before it started, and `main` exits 1 on it.
def plan_of (s : Settings) (ws : List WeaverError) (c : WeaverCli) (pt : ProviderTable) : Result WeaverError Plan :=
    match Settings.validate s {
        Result.err e => Result.err (WeaverError.config e),
        Result.ok _ => plan_validated s ws c pt,
    }

def plan_validated (s : Settings) (ws : List WeaverError) (c : WeaverCli)
    (pt : ProviderTable) : Result WeaverError Plan :=
    if Bool.and (WeaverCli.cont_of c) (WeaverCli.resume_asked c)
    then Result.err (WeaverError.config "--resume and --continue are mutually exclusive")
    else match Mode.resolve (WeaverCli.mode_of c) s.mode {
        Result.err e => Result.err (WeaverError.config e),
        Result.ok mode => plan_resolved s ws c mode pt,
    }

def plan_resolved (s : Settings) (ws : List WeaverError) (c : WeaverCli) (mode : Mode)
    (pt : ProviderTable) : Result WeaverError Plan :=
    let provider : String := resolve_provider s (WeaverCli.provider_text c) in
    let model : String := resolve_model s (WeaverCli.model_text c) in
    // Settings warnings (unknown keys, parse failures) ride the same
    // startup note, so the TUI shows them in its first block instead
    // of losing them behind the alternate screen.
    let base : Option String := warnings_note ws in
    // The configured model is used as-is: whether the provider serves
    // it is the provider's answer (/models asks), never a name table's.
    match Weaver.preset pt.table pt.keys provider model {
        Result.err e => Result.err (WeaverError.config e),
        Result.ok cfg => plan_turns s c mode pt provider (effective_cfg pt.table s cfg) base,
    }

/// Settings warnings as note lines, in order; `none` when there are
/// none.
#[partial]
def warning_lines (ws : List WeaverError) (acc : List String) : List String :=
    match ws {
        List.empty => List.reverse acc,
        List.cons w rest => warning_lines rest (List.cons (String.concat "warning: " (WeaverError.show w)) acc),
    }

def warnings_note (ws : List WeaverError) : Option String :=
    match ws {
        List.empty => Option.none,
        List.cons _ _ => Option.some (List.intercalate "\n" (warning_lines ws List.empty)),
    }

/// The settings' runtime knobs (reasoning channel, output budget)
/// applied to a resolved config: one place, so startup and `/provider`
/// agree on the defaults. The output budget floors at weaver's own
/// default, not the preset's 512 -- `/provider` preserves it through
/// `inherit_thinking`, and `/settings` changes it live.
def effective_cfg (providers : BTreeMap String ProviderSpec) (s : Settings) (cfg : ProviderConfig) : ProviderConfig :=
    let cfg0 : ProviderConfig := match s.effort {
        Option.none => cfg,
        Option.some e => { cfg with effort := Option.some e },
    } in
    let cfg1 : ProviderConfig := match s.thinking {
        Option.none => cfg0,
        Option.some b => { cfg0 with thinking := b },
    } in
    match s.max_tokens {
        // The DEFAULT is provider-aware, so it never trips the clamp note.
        // It is weaver's choice (`max_tokens_auto := true`), so a later
        // default raise migrates it; a settings value is the user's.
        Option.none => { cfg1 with
            max_tokens := Weaver.default_tokens_for
                (Providers.find (Weaver.provider_of providers "" cfg1) providers),
            max_tokens_auto := true },
        Option.some n => { cfg1 with max_tokens := n, max_tokens_auto := false },
    }

def resolve_provider (s : Settings) (flag : String) : String :=
    if String.is_empty flag
    then match s.provider { Option.some p => p, Option.none => "ollama" }
    else flag

/// "" reaches `Weaver.preset` as-is: the preset itself falls back to
/// the provider's default model.
def resolve_model (s : Settings) (flag : String) : String :=
    if String.is_empty flag
    then match s.model { Option.some m => m, Option.none => "" }
    else flag

def plan_turns (s : Settings) (c : WeaverCli) (mode : Mode) (pt : ProviderTable)
    (provider : String) (cfg : ProviderConfig) (note : Option String)
    : Result WeaverError Plan :=
    let window : I64 := resolve_window s pt.table provider in
    match Weaver.clamp_cfg (Providers.find provider pt.table) provider cfg {
        Pair.pair cfg2 clamp_note =>
            let note2 : Option String := Commands.join_notes note clamp_note in
            match resolve_max_turns s (WeaverCli.max_turns_of c) {
                Result.err e => Result.err (WeaverError.config e),
                Result.ok n => plan_done pt provider cfg2 n c mode note2 window
                    (resolve_compact_at s) (resume_fold_of s),
            },
    }

/// The context window the autocompact estimate is a fraction of. No
/// provider API reports one, so an explicit setting wins and the
/// provider's own default is the floor; 0 disables autocompact.
def resolve_window (s : Settings) (providers : BTreeMap String ProviderSpec) (provider : String) : I64 :=
    match s.context_window {
        Option.some n => n,
        Option.none => match Providers.find provider providers {
            Option.some spec => Weaver.default_window spec,
            Option.none => Weaver.default_window_fallback,
        },
    }

def resolve_compact_at (s : Settings) : I64 :=
    match s.compact_at { Option.some n => n, Option.none => 80 }

/// `--max-turns` is an `I64` in the derived CLI, so a non-number is
/// already a usage error (exit 2) before this runs; the settings file's
/// value takes the same floor.
def resolve_max_turns (s : Settings) (flag : Option I64) : Result String I64 :=
    match flag {
        Option.some n => turn_cap n,
        Option.none => turn_cap (match s.max_turns { Option.some n => n, Option.none => Weaver.default_max_turns }),
    }

def turn_cap (n : I64) : Result String I64 :=
    if n < 1 then Result.err "--max-turns must be at least 1" else Result.ok n

/// Auto-start only when the run was named a plan at startup: resuming a
/// session with auto in its settings must never start working by itself.
def auto_start_of (mode : Mode) (key : Option String) : Bool :=
    match key {
        Option.none => false,
        Option.some _ => Mode.is_auto mode,
    }

def plan_done (pt : ProviderTable) (provider : String) (cfg : ProviderConfig)
    (n : I64) (c : WeaverCli) (mode : Mode) (note : Option String) (window : I64)
    (compact_at : I64) (resume_fold : Option I64) : Result WeaverError Plan :=
    let key : Option String := WeaverCli.plan_of c in
    let p : Plan := {
        provider := provider,
        providers := pt.table,
        keys := pt.keys,
        backend := pt.backend,
        cfg := cfg,
        max_turns := n,
        mcps := WeaverCli.mcps c,
        resume := WeaverCli.resume_text c,
        cont := WeaverCli.cont_of c,
        context_window := window,
        compact_at := compact_at,
        resume_fold := resume_fold,
        model_note := note,
        plan_key := key,
        mode := mode,
        auto_start := auto_start_of mode key,
    } in
    Result.ok p

// ── MCP mounting (shuttle main.mo's machinery, ported) ─────────────────

/// A mounted server's proxy tools default to `exec` -- a server's
/// catalogue is arbitrary code -- unless settings override it for this
/// server, the per-server trust decision `.weaver/config.toml`'s
/// `mcp_caps` records.
def server_cap (s : Settings) (cmd : String) : Capability :=
    match Settings.cap_of cmd s {
        Option.some c => c,
        Option.none => Capability.exec,
    }

def mcp_proxy_run (server : McpServer) (tool : String) : String -> Json -> ResultT String IO Content :=
    fn (call_id : String) (input : Json) => ResultT.mk (do {
        let r <- Server.call server tool input;
        return (match r {
            Result.err e => Result.err (String.concat "mcp call failed: " e),
            Result.ok p => match p {
                Pair.pair _ res => Result.ok (Content.tool_result call_id res.text res.is_error),
            },
        })
    })

def mcp_tool_impl (server : McpServer) (t : McpTool) (cap : Capability) : ToolImpl :=
    let spec : ToolSpec := { name := t.name, description := t.description, schema := t.schema } in
    let impl : ToolImpl := { spec := spec, cap := cap, run := mcp_proxy_run server t.name } in
    impl

#[partial]
def register_mcp_tools (reg : ToolRegistry) (server : McpServer) (cap : Capability) (tools : List McpTool) : ToolRegistry :=
    match tools {
        List.empty => reg,
        List.cons t rest => register_mcp_tools (ToolRegistry.register (mcp_tool_impl server t cap) reg) server cap rest,
    }

/// The names already registered -- built-ins plus every earlier mount.
def taken_names (reg : ToolRegistry) : List String :=
    List.map (fn (t : ToolSpec) => t.name) (ToolRegistry.specs reg)

#[partial]
def name_taken (name : String) (taken : List String) : Bool :=
    match taken {
        List.empty => false,
        List.cons n rest => if n == name then true else name_taken name rest,
    }

#[partial]
def collision_walk (taken : List String) (tools : List McpTool) : List String :=
    match tools {
        List.empty => List.empty,
        List.cons t rest =>
            let taken2 : List String := List.append taken [t.name] in
            if name_taken t.name taken
            then List.append [t.name] (collision_walk taken2 rest)
            else collision_walk taken2 rest,
    }

#[partial]
def warn_collisions (reg : ToolRegistry) (tools : List McpTool) : IO Unit :=
    warn_each (collision_walk (taken_names reg) tools)

#[partial]
def warn_each (names : List String) : IO Unit :=
    match names {
        List.empty => IO.pure unit,
        List.cons n rest => do {
            write_errln (String.concat "warning: mcp tool '" (String.concat n "' shadows an existing tool of the same name; the mcp tool wins"));
            warn_each rest
        }
    }

/// Mount every `--mcp` command, in order. On any failure the already
/// mounted servers are disposed before the error returns (a failed
/// connect/list has already torn its own child down -- the stdio
/// module's failure-is-teardown contract). Phase 9: a failed mount is
/// an `mcp` error -- fatal by classification, `main` exits 1 on it.
#[partial]
def mount_all (client : McpClientInfo) (cmds : List String) (s : Settings) (reg : ToolRegistry) (servers : List McpServer) : IO (Result WeaverError (Pair ToolRegistry (List McpServer))) :=
    match cmds {
        List.empty => IO.pure (Result.ok (Pair.pair reg servers)),
        List.cons cmd rest => do {
            let c <- Server.connect client cmd [];
            mount_connected client rest s (server_cap s cmd) reg servers c
        },
    }

def mount_connected (client : McpClientInfo) (rest : List String) (s : Settings) (cap : Capability) (reg : ToolRegistry) (servers : List McpServer) (c : Result String McpServer) : IO (Result WeaverError (Pair ToolRegistry (List McpServer))) :=
    match c {
        Result.err e => mount_fail servers (String.concat "mcp connect failed: " e),
        Result.ok m => mount_list client rest s cap reg servers m,
    }

#[partial]
def mount_list (client : McpClientInfo) (rest : List String) (s : Settings) (cap : Capability) (reg : ToolRegistry) (servers : List McpServer) (m : McpServer) : IO (Result WeaverError (Pair ToolRegistry (List McpServer))) := do {
    let r <- Server.list_tools m;
    mount_listed client rest s cap reg servers m r
}

#[partial]
def mount_listed (client : McpClientInfo) (rest : List String) (s : Settings) (cap : Capability) (reg : ToolRegistry) (servers : List McpServer) (m : McpServer) (r : Result String (Pair McpServer (List McpTool))) : IO (Result WeaverError (Pair ToolRegistry (List McpServer))) :=
    match r {
        Result.err e => mount_fail servers (String.concat "mcp tools/list failed: " e),
        Result.ok p => match p {
            Pair.pair m2 tools => do {
                let _ <- warn_collisions reg tools;
                mount_all client rest s (register_mcp_tools reg m2 cap tools) (List.cons m2 servers)
            },
        },
    }

def mount_fail (servers : List McpServer) (e : String) : IO (Result WeaverError (Pair ToolRegistry (List McpServer))) := do {
    let _ <- dispose_all servers;
    IO.pure (Result.err (WeaverError.mcp e))
}

#[partial]
def dispose_all (servers : List McpServer) : IO Unit :=
    match servers {
        List.empty => IO.pure unit,
        List.cons m rest => do {
            let _ <- Server.dispose m;
            dispose_all rest
        }
    }

// ── The session ────────────────────────────────────────────────────────

/// A fresh session: nothing spent, no history.
def fresh_session (p : Plan) (reg : ToolRegistry) : Session :=
    let s : Session := { config := p.cfg, system_prompt := Skills.with_index (Prompt.system p.instructions) p.skills, tools := ToolRegistry.specs reg, history := List.empty, turns := 0, spent := usage_zero } in
    s

/// The loaded session with its key re-resolved from this run's settings
/// (a checkpoint never carries one) and its system prompt rebuilt from
/// this run's instruction files. The saved model is kept as-is: it
/// A resumed session's re-keyed config, and the note to show when the
/// budget moved. A named type rather than a bare `Pair`: the nested
/// `Pair Session (Option String)` is also a parse error in this
/// position.
pub struct Rekeyed {
    session : Session,
    note : Option String,
}

/// Clamp a resumed config to the provider's ceiling, then raise
/// weaver's own legacy budget. A pure def because BOTH steps are
/// `match ... { }` expressions, and a `match` used as a statement inside
/// an `IO` do-block is a parse error (see the parser bug plan).
def rekeyed_config (spec : Option ProviderSpec) (prov : String) (cfg : ProviderConfig)
    : Pair ProviderConfig (Option String) :=
    let clamped : ProviderConfig := pair_first (Weaver.clamp_cfg spec prov cfg) in
    Weaver.migrate_max_tokens spec prov clamped

def pair_first (p : Pair ProviderConfig (Option String)) : ProviderConfig :=
    match p { Pair.pair c _ => c }

def pair_second (p : Pair ProviderConfig (Option String)) : Option String :=
    match p { Pair.pair _ n => n }

/// A session with a new config and prompt. A def rather than an inline
/// `{ sess with ... }`: a struct literal inside an `IO` do-block is a
/// parse error (see the parser bug plan), and `rekey_loaded` is now one.
def session_with_config (sess : Session) (cfg : ProviderConfig) (prompt : String) : Session :=
    let out : Session := { sess with config := cfg, system_prompt := prompt } in
    out

/// was what that session ran with, and availability is the provider's
/// answer, not a name table's. The key comes from the provider the
/// SAVED config talks to, not from this run's flag: a session resumed
/// without `--provider` still sends to the vendor it was saved under.
def rekey_loaded (p : Plan) (s : Settings) (sess : Session) : IO Rekeyed := do {
    // A do-block's `let` takes `;`, NOT `in`: the `in` form is for a
    // pure `:=` body.
    let cfg0 : ProviderConfig := sess.config;
    let prov : String := Weaver.provider_of p.providers p.provider cfg0;
    let file_key : Option String := Map.lookup prov p.keys;
    let rk <- KeySource.resolve p.backend prov file_key cfg0.api_key_env;
    IO.pure (rekey_pure p sess cfg0 prov rk)
}

/// The pure half of `rekey_loaded`: everything except reading the key.
/// Kept apart because the key is the ONE step that needs IO, and a
/// do-block with a single bind plus one expression is the shape that
/// parses.
def rekey_pure (p : Plan) (sess : Session) (cfg0 : ProviderConfig) (prov : String) (rk : ResolvedKey) : Rekeyed :=
    let cfg1 : ProviderConfig := Weaver.with_api_key cfg0 rk.key in
    let spec : Option ProviderSpec := Providers.find prov p.providers in
    let migrated : Pair ProviderConfig (Option String) := rekeyed_config spec prov cfg1 in
    let cfg2 : ProviderConfig := pair_first migrated in
    let note : Option String := pair_second migrated in
    let sess2 : Session := session_with_config sess cfg2 (Skills.with_index (Prompt.system p.instructions) p.skills) in
    let out : Rekeyed := { session := sess2, note := note } in
    out

/// The initial interactive state: the opened session, the remaining
/// budget, the settings' mode (manual is the safe default; `/mode`
/// changes it), and a gate rebuilt from the mode before every turn --
/// `Gate.auto` here is never consulted.
def initial_state (p : Plan) (reg : ToolRegistry) (s : Settings) (colors : Bool) (store : Option StoreState) (session : Session) (grants : Option (Ref (List PermGrant))) (place : Option SessionPlace) : WeaverState :=
    let left : I64 := if p.max_turns - session.turns < 0 then 0 else p.max_turns - session.turns in
    let run : RunState := { session := session, reg := reg, turns_left := left, emit := stdout_write, gate := Gate.auto, always := List.empty, retries := 3, sleep_ms := Dumb.poll_sleep, on_usage := silent_usage, should_stop := silent_stop, inbox := silent_inbox, side_spend := silent_side_spend, stopped := false, last_stop := Option.none } in
    let prov : String := Weaver.provider_of p.providers p.provider session.config in
    let st : WeaverState := {
        run := run,
        mode := p.mode,
        provider := prov,
        providers := p.providers,
        backend := p.backend,
        budget := p.max_turns,
        context_window := p.context_window,
        compact_at := p.compact_at,
        resume_fold := p.resume_fold,
        plan := Option.none,
        last_context := 0,
        grants := grants,
        place := place,
        mcps := p.mcps,
        keys := p.keys,
        catalog := BTreeMap.empty,
        quit := false,
        colors := colors,
        fatal := Option.none,
        name := Option.none,
        trusted := p.trusted,
        instructions := p.instructions,
        instr_seen := Option.none,
        store := store,
        auto_on_danger := auto_on_danger_of s,
        verdicts := Option.none,
        plan_repo := Option.none,
        skills := p.skills,
        auto_start := p.auto_start,
        auto_failures := Option.none,
        auto_safety := auto_safety_of s,
        mounted := Option.none,
        auto_progress := Option.none,
        fatal_out := Option.none,
        shell_notes := List.empty,
        cancel_slot := Option.none,
    } in
    st

/// The dumb UI's palette switch: `NO_COLOR` set anywhere is off --
/// the informal standard; there is no tty probe (a piped consumer sets
/// NO_COLOR) and no other env/CLI surface.
def colors_probe : IO Bool := do {
    let nc <- IO.get_env "NO_COLOR";
    return (match nc { Option.none => true, Option.some _ => false })
}

// ── startup's two shared cells ──────────────────────────────────────────
// While startup runs, the boot fiber and the UI loop hand each other two
// things, and each cell has exactly ONE writer:
//
//   * `stage`  -- the fiber writes a `BootStage` (model.mo: either the box's
//                 line or the trust question itself); `boot_poll` reads it.
//   * `answer` -- the loop writes the dialog's `TrustOutcome`; the fiber
//                 blocks on it.
//
// That split is why the trust question no longer runs before the first
// frame. `Trust.start` forks `git ls-files` and reads every AGENTS.md, and
// `Place.probe` before it forks `git rev-parse`; the loading box is what the
// user should be looking at while those happen. The fiber starts on the first
// tick, does both forks, publishes `ask` if there is a question, and waits
// here -- one fiber and one chain, not a restart per answer.

pub def main (args : List String) : IO I64 := do {
    // The phase clock's baseline. Everything below logs its own cost
    // against the previous phase, so the `ev=boot_phase` lines add up to
    // the run's startup and one line names the step that regressed.
    let t0 <- Logs.now_ms;
    let setup <- Logs.setup;
    let _ <- Logs.info setup.log (String.concat "ev=process_start argv=" (I64.to_string (List.length args)));
    Logs.log_rss setup.log "start";
    let t1 <- Logs.phase_at setup.log "log_setup" t0;
    let colors_on_main <- colors_probe;
    let global <- Settings.load_global;
    let t2 <- Logs.phase_at setup.log "settings" t1;
    // `main_trusted` continues the same clock: the phases a user waits
    // through before the box are named from there.
    let code <- Cli.run weaver_cli_spec args decode_weavercli
        (fn (c : WeaverCli) => main_trusted setup colors_on_main global c t2);
    Logs.finish setup.log code;
    IO.pure code
}

/// Phase 9's settings visibility: parse failures and unknown keys are
/// logged here and ride the startup note -- the TUI's first transcript
/// block, or stderr for the line-based fallback. They no longer write
/// stderr directly, which the TUI's alternate screen hid.
#[partial]
def warn_one (log : Option Logger) (w : WeaverError) (rest : List WeaverError) : IO Unit := do {
    Logs.info log (String.concat "ev=settings_warning " (WeaverError.show w));
    warn_settings log rest
}

#[partial]
def warn_settings (log : Option Logger) (ws : List WeaverError) : IO Unit :=
    match ws {
        List.empty => IO.pure unit,
        List.cons w rest => warn_one log w rest,
    }

/// The startup line for keys that came from the PROJECT's
/// `providers.toml`: they are plaintext in a repo, and the deliberate act
/// the entry represents is worth naming once. (The global file is the
/// recommended home; no warning for it.) It rides the startup note: the
/// TUI's first transcript block, or stderr for the line-based fallback.
def project_keys_note (project : LoadedProviders) : Option String :=
    let names : List String := Providers.names_of_keys project.keys in
    match names {
        List.empty => Option.none,
        List.cons _ _ =>
            Option.some (String.concat "warning: api key(s) for "
                (String.concat (List.intercalate ", " names)
                    " came from .weaver/providers.toml -- plaintext in the repo; the global ~/.weaver/providers.toml is the recommended home")),
    }

/// A `config.toml` that still carries `[api_keys]` is told where they
/// went. The key is no longer a settings key at all, so the generic
/// unknown-key warning cannot say anything useful about it -- this is the
/// one line that can. It is a NOTE, not a refusal: the run proceeds and
/// the old table is simply ignored.
def moved_keys_note (warnings : List WeaverError) : Option String :=
    if List.any (fn (w : WeaverError) => String.contains (WeaverError.show w) "api_keys") warnings
    then Option.some (String.concat "warning: [api_keys] in config.toml is no longer read -- keys moved to "
        "providers.toml; run /providers init and put them there")
    else Option.none

/// Phase 19: the project's files load only once the user trusts the
/// project, so the trust question comes before `.weaver/config.toml` is
/// read. `--trust` or `WEAVER_TRUST=1` trusts this run without asking.
///
/// On a terminal the TUI opens FIRST: the trust question is a dialog, and
/// the rest of startup (settings, MCP mounts, the resume fold) runs on a
/// fiber behind a loading box. Without one, the line UI asks on stdin and
/// starts in order, as before.
/// The place is probed for the LINE UI only, before it starts. The TUI does
/// not wait for it: `Place.probe` forks `git rev-parse`, and the loading box
/// is what the user should be looking at while that runs -- so the tty path
/// hands `main_booting` no place at all and the boot fiber resolves it (see
/// `boot_run`). That is also why `Trust.start` moved: it reads every
/// AGENTS.md and forks `git ls-files`, and none of it is needed to paint a
/// box that shows the loader.
def main_trusted (setup : LogSetup) (colors : Bool) (global : Loaded) (c : WeaverCli) (t0 : I64) : IO I64 := do {
    let tty <- tty_probe unit;
    if tty then main_booting setup colors global c t0
    else do {
        let place <- Place.probe;
        let _ <- Logs.phase_at setup.log "place_probe" t0;
        let env <- IO.get_env "WEAVER_TRUST";
        let forced : Bool := Trust.forced_by (WeaverCli.trust_of c) env;
        let rp <- Trust.record_path;
        main_lines setup colors global c place forced rp
    }
}

/// The line UI's start: the stdin trust question, then the chain in order.
def main_lines (setup : LogSetup) (colors : Bool) (global : Loaded) (c : WeaverCli) (place : Option SessionPlace)
    (forced : Bool) (rp : Option Path) : IO I64 := do {
    // The line UI has no box to hide the log scan behind, and its order is the
    // sequential one it always had: scan (the crash note goes into
    // `LogSetup.crash`, where every consumer already reads it), then ask.
    let setup2 <- Logs.record_events setup;
    let outcome <- Trust.decide rp place forced tty_probe stdin_line prompt_write;
    let log : Option Logger := setup2.log;
    main_decided setup2 colors global c place outcome no_stage
        (fn (pr : Prepared) => run_prepared log pr) fail_line
}

def no_stage (_ : String) : IO Unit := IO.pure unit

/// An untrusted run with no note: where a start that never heard an answer
/// falls back to. It loads no project files, which is the safe direction.
def untrusted : TrustOutcome := { trusted := false, note := Option.none }

/// The line UI's failure: the message on stderr, exit 1.
def fail_line (msg : String) : IO I64 := do {
    write_errln msg;
    return 1
}

/// Everything after the trust decision, up to a prepared session. `ready`
/// runs it (the line UI) or hands it to the booting TUI; `fail` reports a
/// startup error; `stage` names the step for the loading box.
def main_decided {R : Type} (setup : LogSetup) (colors : Bool) (global : Loaded) (c : WeaverCli)
    (place : Option SessionPlace) (outcome : TrustOutcome)
    (stage : String -> IO Unit) (ready : Prepared -> IO R) (fail : String -> IO R) : IO R := do {
    let _ <- Logs.info setup.log (String.concat "ev=trust trusted=" (if outcome.trusted then "true" else "false"));
    let _ <- stage "reading the project settings";
    let project <- if outcome.trusted then Settings.load_project else IO.pure Loaded.empty;
    let loaded : Loaded := Settings.combine global project;
    let _ <- warn_settings setup.log loaded.warnings;
    let user <- Instructions.user_path;
    let fs <- Instructions.discover user place outcome.trusted;
    let _ <- Logs.info setup.log (String.concat "ev=instructions files=" (I64.to_string (List.length fs)));
    let skill_root <- Skills.user_root;
    let scan <- Skills.discover skill_root place outcome.trusted;
    let _ <- Logs.info setup.log (String.concat "ev=skills count=" (I64.to_string (List.length scan.skills)));
    let _ <- stage "reading the providers";
    let pt <- ProviderFile.load_trusted outcome.trusted;
    let _ <- warn_settings setup.log pt.warnings;
    let proj <- if outcome.trusted then ProviderFile.load_project else IO.pure LoadedProviders.empty;
    let keys : Option String := project_keys_note proj;
    let moved : Option String := moved_keys_note loaded.warnings;
    let decided : TrustOutcome := { outcome with note := join_notes keys (join_notes moved outcome.note) };
    main_plan setup colors loaded.settings loaded.warnings c place decided fs scan pt stage ready fail
}

/// The TUI's start: a placeholder state from the global settings alone (no
/// store, no tools yet) opens the UI at once; the trust dialog and the boot
/// fiber do the rest. A global settings error still fails before the UI.
def main_booting (setup : LogSetup) (colors : Bool) (global : Loaded) (c : WeaverCli) (t0 : I64) : IO I64 := do {
    // The UI opens before any file is read, so the placeholder plan gets
    // the BUILT-IN table: the placeholder's config is the global
    // settings' own, and the real table (with `providers.toml` merged)
    // arrives with the boot fiber's own plan.
    let boot_pt : ProviderTable := ProviderTable.mk Providers.default_table
        KeyBackend.default BTreeMap.empty List.empty;
    match plan_of global.settings global.warnings c boot_pt {
        Result.err e => do {
            write_errln (String.concat "error: " (WeaverError.show e));
            Logs.error setup.log (String.concat "ev=config_error " (WeaverError.show e));
            return 1
        },
        Result.ok p0 => boot_with setup colors global c t0 p0,
    }
}

def boot_with (setup : LogSetup) (colors : Bool) (global : Loaded) (c : WeaverCli) (t0 : I64) (p0 : Plan) : IO I64 := do {
    let effective : Bool := Bool.and colors (Bool.not (WeaverCli.no_color_of c));
    let reg0 : ToolRegistry := ToolRegistry.empty;
    let fresh : Session := fresh_session p0 reg0;
    // No place: the box does not need one (`Place.moved_note` is only ever
    // asked of the REAL state, after boot), and probing it here would fork
    // `git` before the first frame.
    let st0 : WeaverState := initial_state p0 reg0 global.settings effective Option.none fresh Option.none Option.none;
    let stage <- Ref.new BootStage.starting;
    let no_answer : Option TrustOutcome := Option.none;
    let answer <- Ref.new no_answer;
    let none_done : Option (Result String Booted) := Option.none;
    let slot <- Ref.new none_done;
    let boot : Unit -> IO (Result String Booted) :=
        fn (_ : Unit) => boot_run setup colors global c stage answer slot t0;
    let _ <- Tui.run_booting setup.log st0 boot stage answer t0;
    after_boot slot
}

/// The boot fiber's body: the place, the trust decision, then the shared
/// chain. Its result is also left in `slot` for `main` (the TUI may have
/// quit before it finished).
///
/// This is the first thing that runs behind the loading box, which is why the
/// two forks live here: `Place.probe` is `git rev-parse` and `Trust.start` is
/// `git ls-files` plus every AGENTS.md and skill folder. Both used to run
/// before the first frame.
def boot_run (setup : LogSetup) (colors : Bool) (global : Loaded) (c : WeaverCli)
    (stage : Ref BootStage) (answer : Ref (Option TrustOutcome))
    (slot : Ref (Option (Result String Booted))) (t0 : I64) : IO (Result String Booted) := do {
    // The log scan (an earlier run's crash, a stale marker, the retention
    // prune) used to run in `main`, before the box could paint. It is several
    // directory reads plus `rm` and `kill -0` forks, so it belongs behind it.
    // The crash note lands in `LogSetup.crash`, the same field it always did.
    let t1 <- stage_set setup.log stage "scanning earlier runs" t0;
    let setup2 <- Logs.record_events setup;
    let t1b <- Logs.phase_at setup2.log "log_scan" t1;
    let _ <- stage_set setup2.log stage "locating the session" t1b;
    let place <- Place.probe;
    let t2 <- Logs.phase_at setup2.log "place_probe" t1b;
    let env <- IO.get_env "WEAVER_TRUST";
    let forced : Bool := Trust.forced_by (WeaverCli.trust_of c) env;
    let rp <- Trust.record_path;
    let _ <- stage_set setup2.log stage "checking the project's trust" t2;
    let start <- Trust.start rp place forced;
    let t3 <- Logs.phase_at setup2.log "trust" t2;
    let outcome <- trust_outcome setup2 stage answer start t3;
    // The stage closure used to be pinned to `t3`, the TRUST boundary, for the
    // whole rest of the boot. Every phase line after it (`reading the project
    // settings`, `reading the providers`, the session steps, `loading the
    // transcript`) therefore reported time-since-trust, not its own cost, and
    // the last of them absorbed everything -- which is how "loading the
    // transcript" came to read 80 s (the transcript load was not the culprit;
    // it is 116 block reads for a 16k-line session, a few milliseconds). The
    // closure now rebases on every call, so each line is its own step's cost
    // and the last one (`ready`) names the tail.
    let base <- Ref.new t3;
    let r <- main_decided setup2 colors global c place outcome
        (fn (t : String) => do {
            let b <- Ref.get base;
            let nb <- stage_set setup2.log stage t b;
            let _ <- Ref.set base nb;
            IO.pure unit
        })
        booted_ready booted_fail;
    let _ <- Ref.set slot (Option.some r);
    IO.pure r
}

/// The fiber's trust step. A SETTLED outcome is used at once. A QUESTION is
/// published as a `BootStage.ask`, and then awaited: only the app loop may
/// open the dialog, because the dialog owns the terminal and the loop is what
/// reads stdin.
def trust_outcome (setup : LogSetup) (stage : Ref BootStage) (answer : Ref (Option TrustOutcome))
    (start : TrustStart) (t0 : I64) : IO TrustOutcome :=
    match start {
        TrustStart.trust_settled o => IO.pure o,
        TrustStart.trust_ask ask => do {
            let _ <- Ref.set stage (BootStage.ask ask);
            let _ <- Logs.phase_at setup.log "trust_ask" t0;
            await_answer answer 0;
            let a <- Ref.get answer;
            match a {
                Option.some o => IO.pure o,
                // The wait gave up: proceed untrusted, which loads nothing.
                Option.none => IO.pure untrusted,
            }
        },
    }

/// The answer cell, polled at the tick cadence. Bounded to the same minute
/// `await_boot` allows, so a quit during the question still exits; past that
/// the start proceeds untrusted rather than hanging forever.
#[partial]
def await_answer (answer : Ref (Option TrustOutcome)) (waited : I64) : IO Unit := do {
    let a <- Ref.get answer;
    let filled : Bool := match a { Option.some _ => true, Option.none => false };
    if Bool.or filled (I64.gt waited 600) then IO.pure unit
    else do {
        let _ <- sleepIO 100;
        await_answer answer (waited + 1)
    }
}

/// One stage write plus its phase line. The box shows `name`; the log gets the
/// time since `t0`, which is returned as the next baseline.
def stage_set (log : Option Logger) (stage : Ref BootStage) (name : String) (t0 : I64) : IO I64 := do {
    let _ <- Ref.set stage (BootStage.busy name);
    Logs.phase_at log name t0
}

def booted_ready (pr : Prepared) : IO (Result String Booted) := do {
    let servers : List McpServer := pr.servers;
    let b <- Tui.booted pr.state pr.transcript (fn (_ : Unit) => dispose_all servers);
    IO.pure (Result.ok b)
}

def booted_fail (msg : String) : IO (Result String Booted) := IO.pure (Result.err msg)

/// After the TUI closed: the boot's result decides the cleanup and the
/// exit code. A quit during startup waits (up to a minute) for the boot to
/// finish, so its MCP servers still come down.
def after_boot (slot : Ref (Option (Result String Booted))) : IO I64 := do {
    let done <- await_boot slot 0;
    finish_boot done
}

/// Poll the slot every 100 ms, up to a minute; `none` if it never fills.
#[partial]
def await_boot (slot : Ref (Option (Result String Booted))) (waited : I64) : IO (Option (Result String Booted)) := do {
    let d <- Ref.get slot;
    let filled : Bool := match d { Option.some _ => true, Option.none => false };
    if Bool.or filled (I64.gt waited 600) then IO.pure d
    else do {
        let _ <- if waited == 0 then write_errln "weaver: waiting for startup to finish..." else IO.pure unit;
        let _ <- sleepIO 100;
        await_boot slot (waited + 1)
    }
}

def finish_boot (done : Option (Result String Booted)) : IO I64 :=
    match done {
        Option.none => fail_line "error: weaver's startup did not finish",
        Option.some r => match r {
            Result.err e => fail_line e,
            Result.ok b => finish_booted b,
        },
    }

def finish_booted (b : Booted) : IO I64 := do {
    let st : WeaverState := b.state;
    let fatal_after <- match st.fatal_out {
        Option.none => IO.pure Option.none,
        Option.some r => Ref.get r,
    };
    let _ <- Procs.shutdown;
    let _ <- b.dispose unit;
    exit_of_fatal st fatal_after
}

/// Stdin is a terminal: raw mode can be entered (and is left at once,
/// flushing pending input), so only a start with a question runs it.
/// It and `stdin_line` are thunks for `Trust.decide`: a zero-argument
/// `IO` def passed as an argument runs at the call when compiled.
def tty_probe (_ : Unit) : IO Bool := do {
    let is_tty <- Terminal.enter_raw_mode;
    let _ <- if is_tty then Terminal.leave_raw_mode else IO.pure false;
    IO.pure is_tty
}

def stdin_line (_ : Unit) : IO (Option String) := read_stdin_line

def prompt_write (s : String) : IO Unit := do {
    IO.write_stdout s;
    IO.flush_stdout
}

/// Two startup notes as one, either possibly absent.
def join_notes (a : Option String) (b : Option String) : Option String :=
    match a {
        Option.none => b,
        Option.some x => match b {
            Option.none => a,
            Option.some y => Option.some (String.concat_list [x, "\n", y]),
        },
    }

def main_plan {R : Type} (setup : LogSetup) (colors : Bool) (s : Settings) (ws : List WeaverError) (c : WeaverCli)
    (place : Option SessionPlace) (outcome : TrustOutcome) (fs : List InstrFile) (scan : SkillScan)
    (pt : ProviderTable)
    (stage : String -> IO Unit) (ready : Prepared -> IO R) (fail : String -> IO R) : IO R :=
    let effective : Bool := Bool.and colors (Bool.not (WeaverCli.no_color_of c)) in
    match plan_of s ws c pt {
        Result.err e => do {
            Logs.error setup.log (String.concat "ev=config_error " (WeaverError.show e));
            fail (String.concat "error: " (WeaverError.show e))
        },
        Result.ok p =>
            let trusted : Plan := { p with trusted := outcome.trusted, instructions := fs, skills := scan.skills,
                model_note := join_notes p.model_note (join_notes outcome.note (join_notes (Instructions.note fs) (Skills.note scan))) } in
            run_plan setup effective trusted s place stage ready fail,
    }

def run_plan {R : Type} (setup : LogSetup) (colors : Bool) (p : Plan) (s : Settings) (place : Option SessionPlace)
    (stage : String -> IO Unit) (ready : Prepared -> IO R) (fail : String -> IO R) : IO R := do {
    let monad_bin <- MonadTools.binary;
    let empty_buf : List String := List.empty;
    let eval_buf <- Ref.new empty_buf;
    let _ <- if List.is_empty p.mcps then IO.pure unit
        else stage (String.concat_list ["connecting ", I64.to_string (List.length p.mcps), " MCP server(s)"]);
    let r <- mount_all client_info p.mcps s (weaver_registry setup.log monad_bin eval_buf (cwd_text place)) [];
    mounted_plan setup colors p s place r stage ready fail
}

/// The monad tools resolve buffers against the working directory as text.
def cwd_text (place : Option SessionPlace) : Option String :=
    match Place.cwd_of place {
        Option.none => Option.none,
        Option.some c => Option.some (Path.to_string c),
    }

/// `mount_all` disposes the mounted servers itself on error, so the
/// failure arm reports and nothing else.
def mounted_plan {R : Type} (setup : LogSetup) (colors : Bool) (p : Plan) (s : Settings)
    (place : Option SessionPlace) (r : Result WeaverError (Pair ToolRegistry (List McpServer)))
    (stage : String -> IO Unit) (ready : Prepared -> IO R) (fail : String -> IO R) : IO R :=
    match r {
        Result.err e => do {
            Logs.error setup.log (String.concat "ev=mount_error " (WeaverError.show e));
            fail (String.concat "error: " (WeaverError.show e))
        },
        Result.ok pr => match pr {
            Pair.pair reg servers => start_loop setup colors p s place reg servers stage ready fail,
        },
    }

/// A start with its optional store and the startup note (the
/// persistence degradation warning, when there is one).
struct OpenedSession {
    store : Option StoreState,
    session : Session,
    note : Option String,
}

/// Open (or resume and fold) the session, then assemble the state. The
/// mounted MCP servers ride `Prepared`, so whoever runs the session takes
/// them down on every exit path; a failed open disposes them here.
def start_loop {R : Type} (setup : LogSetup) (colors : Bool) (p : Plan) (s : Settings) (place : Option SessionPlace)
    (reg : ToolRegistry) (servers : List McpServer)
    (stage : String -> IO Unit) (ready : Prepared -> IO R) (fail : String -> IO R) : IO R := do {
    let root_opt <- Store.sessions_root;
    let step : String :=
        if resume_requested p then "resuming the session (folding older turns)" else "opening a new session";
    let _ <- stage step;
    let opened <- open_session root_opt place p s reg;
    match opened {
        Result.err e => fail_started servers e fail,
        Result.ok o => do {
            let _ <- stage "loading the transcript";
            let pr <- prepare_opened setup colors p s place reg servers (with_model_note p.model_note o);
            ready pr
        },
    }
}

/// The provider-model warning rides the session note: one line in the TUI's
/// first transcript block, and stderr for the line-based fallback.
def with_model_note (note : Option String) (o : OpenedSession) : OpenedSession :=
    match note {
        Option.none => o,
        Option.some n =>
            let combined : Option String := match o.note {
                Option.none => Option.some n,
                Option.some old => Option.some (String.concat n (String.concat "\n" old)),
            } in
            { o with note := combined },
    }

def fail_started {R : Type} (servers : List McpServer) (e : WeaverError) (fail : String -> IO R) : IO R := do {
    let _ <- dispose_all servers;
    fail (String.concat "error: " (WeaverError.show e))
}

/// The plan a resumed session last captured, when persistence is on.
def stored_plan (store : Option StoreState) : IO (Option String) :=
    match store {
        Option.none => IO.pure Option.none,
        Option.some s => Store.read_plan s.dir,
    }

/// The configured answer to a dangerous verdict; deny when unset or
/// unrecognized.
def auto_on_danger_of (s : Settings) : AutoDanger :=
    match s.auto_on_danger {
        Option.none => AutoDanger.refuse_it,
        Option.some v => match AutoDanger.parse v {
            Option.some d => d,
            Option.none => AutoDanger.refuse_it,
        },
    }

/// The configured resume-fold budget; none means the window decides
/// (`Fold.resume_budget`), so a `context_window`/`compact_at` change
/// moves the fold with autocompact.
def resume_fold_of (s : Settings) : Option I64 :=
    s.resume_fold

/// The startup resume's fold budget: the plan's own knobs, resolved the
/// same way `/settings resume_fold` resolves them. A named helper (rather
/// than the call inline) because the caller sits inside a nested
/// match/do, where the checker cannot resolve the option match's struct
/// update.
def resume_budget_of (p : Plan) : I64 :=
    Fold.resume_budget p.resume_fold p.context_window p.compact_at

/// The configured auto safety net; on when the settings do not say.
def auto_safety_of (s : Settings) : Bool :=
    match s.auto_safety {
        Option.none => true,
        Option.some b => b,
    }

/// A prepared session: its state, the startup transcript, the opened
/// store/note, and the MCP servers to take down when it ends.
struct Prepared {
    state : WeaverState,
    transcript : Transcript,
    opened : OpenedSession,
    servers : List McpServer,
}

def prepare_opened (setup : LogSetup) (colors : Bool) (p : Plan) (s : Settings) (place : Option SessionPlace)
    (reg : ToolRegistry) (servers : List McpServer) (o : OpenedSession) : IO Prepared := do {
    let o2 : OpenedSession := with_crash_note setup.crash o;
    let empty_grants : List PermGrant := List.empty;
    let grants <- Ref.new empty_grants;
    let no_verdicts : BTreeMap String Verdict := BTreeMap.empty;
    let verdicts <- Ref.new no_verdicts;
    let instr_seen <- Ref.new p.instructions;
    let zero_failures : I64 := 0;
    let failures <- Ref.new zero_failures;
    // Phase 7's one mount site: every session starts with an empty mounted
    // command list, and a plugin/MCP mount appends to this same ref.
    let empty_mounts : List MountedCommand := List.empty;
    let mounts <- Ref.new empty_mounts;
    // Auto mode's no-progress streak and the TUI's fatal out-parameter.
    let zero_progress : Pair I64 String := Pair.pair 0 "";
    let progress <- Ref.new zero_progress;
    let no_fatal : Option WeaverError := Option.none;
    let fatal_slot <- Ref.new no_fatal;
    // The running turn's cancellation token: `drive_tui` stores it, Esc and
    // the monitor fire it.
    let no_cancel : Option Cancel := Option.none;
    let cancel_slot <- Ref.new no_cancel;
    let plan <- stored_plan o.store;
    // Phase 7's settings mount point: the knobs reach the session through
    // the service, so a plugin reads the same resolved record later.
    let resolved : Settings := Settings.service_settings (Settings.service s);
    let st0 : WeaverState := initial_state p reg resolved colors o.store o.session (Option.some grants) place;
    let st1 : WeaverState := Commands.set_plan st0 plan;
    let name <- Commands.session_name st1;
    let repo <- plan_repo_of s place;
    let st_r0 : WeaverState := { st1 with name := name, instr_seen := Option.some instr_seen, verdicts := Option.some verdicts, plan_repo := repo, auto_failures := Option.some failures, mounted := Option.some mounts, auto_progress := Option.some progress, fatal_out := Option.some fatal_slot, cancel_slot := Option.some cancel_slot };
    // The prompt is rebuilt now that the store (and so the scratch path)
    // is known: the session object was built before it existed.
    let st_r : WeaverState := with_instructions st_r0 st_r0.instructions;
    let loaded <- plan_at_start st_r p.plan_key;
    let st : WeaverState := loaded.state;
    let o3 : OpenedSession := { o2 with note := Commands.join_notes o2.note loaded.note };
    let _ <- Logs.info setup.log (String.concat "ev=session_open session=" (session_label o));
    let tr0 <- startup_transcript o3;
    let out : Prepared := { state := st, transcript := tr0, opened := o3, servers := servers };
    IO.pure out
}

/// The line UI's session (or the TUI's, when it finds no terminal after
/// all): the one place it ends, whatever ended it -- EOF on stdin, `/quit`,
/// or a crashed loop -- and the mounted MCP servers come down on every
/// path. Phase 9: the exit code follows the state -- a fatal error
/// recorded mid-session exits 1.
def run_prepared (log : Option Logger) (pr : Prepared) : IO I64 := do {
    let st : WeaverState := pr.state;
    let ran_tui <- Tui.run_resumed log st pr.transcript;
    // The TUI's own model is gone once the app closes; a fatal error it
    // recorded decides the exit code (a TUI fatal used to exit 0).
    let fatal_after <- match st.fatal_out {
        Option.none => IO.pure Option.none,
        Option.some r => Ref.get r,
    };
    let _ <- if Bool.not ran_tui then announce_note pr.opened else IO.pure unit;
    let final <- run_fallback ran_tui st;
    let _ <- Procs.shutdown;
    let _ <- dispose_all pr.servers;
    exit_of_fatal final fatal_after
}

/// The plan repo: `WEAVER_PLAN_REPO`, else the `[plans]` settings, else
/// `~/.weaver/plans`; a project's plans go in their own directory.
def plan_repo_of (s : Settings) (place : Option SessionPlace) : IO (Option PlanRepo) := do {
    let env <- IO.get_env "WEAVER_PLAN_REPO";
    let home <- IO.get_env "HOME";
    let project : Option String := match place {
        Option.none => Option.none,
        Option.some pl => Option.some (Path.to_string pl.repo),
    };
    IO.pure (PlanRepo.resolve env home s.plans project)
}

/// The state after `--plan`, and what to tell the user.
struct PlanStart {
    state : WeaverState,
    note : Option String,
}

def plan_start (st : WeaverState) (note : Option String) : PlanStart :=
    let p : PlanStart := { state := st, note := note } in
    p

/// `--plan`: load the named stored plan, and say what happened.
def plan_at_start (st : WeaverState) (key : Option String) : IO PlanStart :=
    match key {
        Option.none => IO.pure (plan_start st Option.none),
        Option.some k => match st.plan_repo {
            Option.none => IO.pure (plan_start st (Option.some "--plan: no plan repo (set [plans] repo, or WEAVER_PLAN_REPO)")),
            Option.some r => plan_found st r k,
        },
    }

def plan_found (st : WeaverState) (r : PlanRepo) (k : String) : IO PlanStart := do {
    let found <- Commands.find_plan r k;
    match found {
        Option.none => IO.pure (plan_start st (Option.some (String.concat "--plan: no stored plan " (String.concat k " (/plans lists them)")))),
        Option.some path => plan_loaded st r path,
    }
}

def plan_loaded (st : WeaverState) (r : PlanRepo) (path : String) : IO PlanStart := do {
    let res <- Commands.load_plan r path st;
    match res {
        Result.err e => IO.pure (plan_start st (Option.some (String.concat "--plan: " e))),
        Result.ok st2 => IO.pure (plan_start st2 (Option.some (String.concat "loaded plan " (String.concat path " -- the model sees it with your first message")))),
    }
}

/// The degradation note rides the transcript for the TUI (where the
/// first frame shows it) and stderr for the line-based fallback.
def announce_note (o : OpenedSession) : IO Unit :=
    match o.note {
        Option.none => IO.pure unit,
        Option.some n => IO.write_stderr (String.concat "warning: " (String.concat n "\n")),
    }

/// The startup note with a store: persisted, so the in-memory transcript
/// and the store index stay in step (an in-memory-only note disabled
/// persistence for the whole session with "transcript log out of sync").
def stored_startup (s : StoreState) (tr : Transcript) (note : Option String) : IO Transcript :=
    match note {
        Option.none => IO.pure tr,
        Option.some n => Store.append_note s tr (List.map TLine.plain (theme_split_lines n)),
    }

def startup_transcript (o : OpenedSession) : IO Transcript :=
    match o.store {
        Option.none => IO.pure (note_block Transcript.empty o.note),
        Option.some s => do {
            let tr <- Store.startup_transcript s.dir;
            let live <- Store.read_live s;
            let tr2 <- absorb_live s tr live;
            stored_startup s tr2 o.note
        },
    }

/// A `live.txt` left behind by a crash: shown as a read-only block, then
/// persisted so it appears once, and never fed to the model.
def absorb_live (s : StoreState) (tr : Transcript) (live : Option String) : IO Transcript :=
    match live {
        Option.none => IO.pure tr,
        Option.some text => do {
            let block : List TLine := Transcript.next_block tr (List.cons (TLine.plain "[interrupted turn output]") (List.map TLine.plain (theme_split_lines text)));
            let total : I64 := tr.total;
            let r <- Store.append_transcript s.dir total block;
            let tr2 : Transcript := Transcript.append tr block;
            // Show the residue either way; delete it only once it is
            // durable (it is the only copy of the interrupted output).
            match r {
                Result.err _ => IO.pure tr2,
                Result.ok _ => absorb_kept s tr2,
            }
        },
    }

def absorb_kept (s : StoreState) (tr : Transcript) : IO Transcript := do {
    let _ <- Store.discard_live s;
    IO.pure tr
}

def note_block (tr : Transcript) (note : Option String) : Transcript :=
    match note {
        Option.none => tr,
        Option.some n =>
            let block : List TLine := Transcript.next_block tr (List.map TLine.plain (theme_split_lines n)) in
            Transcript.append tr block,
    }

def resume_requested (p : Plan) : Bool :=
    Bool.or (Bool.not (String.is_empty p.resume)) p.cont

def open_session (root_opt : Option Path) (place : Option SessionPlace) (p : Plan) (s : Settings) (reg : ToolRegistry) : IO (Result WeaverError OpenedSession) :=
    match root_opt {
        Option.none => open_no_root p reg,
        Option.some root => open_with_root root place p s reg,
    }

def open_no_root (p : Plan) (reg : ToolRegistry) : IO (Result WeaverError OpenedSession) :=
    if resume_requested p
    then IO.pure (Result.err (WeaverError.config "session persistence unavailable: HOME is unset or unwritable"))
    else IO.pure (Result.ok (degraded "session persistence unavailable (HOME unset); this run is in-memory" p reg))

def open_with_root (root : Path) (place : Option SessionPlace) (p : Plan) (s : Settings) (reg : ToolRegistry) : IO (Result WeaverError OpenedSession) := do {
    let ok <- Store.ensure_root root;
    if Bool.not ok then open_unwritable p reg
    else if resume_requested p then resume_open root place p s reg
    else fresh_open root place p reg
}

def open_unwritable (p : Plan) (reg : ToolRegistry) : IO (Result WeaverError OpenedSession) :=
    if resume_requested p
    then IO.pure (Result.err (WeaverError.config "session persistence unavailable: the sessions root is not writable"))
    else IO.pure (Result.ok (degraded "session persistence unavailable (the sessions root is not writable); this run is in-memory" p reg))

def degraded (note : String) (p : Plan) (reg : ToolRegistry) : OpenedSession :=
    let o : OpenedSession := { store := Option.none, session := fresh_session p reg, note := Option.some note } in
    o

def opened (store : Option StoreState) (s : Session) : OpenedSession :=
    let o : OpenedSession := { store := store, session := s, note := Option.none } in
    o

def opened_note (store : Option StoreState) (s : Session) (note : Option String) : OpenedSession :=
    let o : OpenedSession := { store := store, session := s, note := note } in
    o

def fresh_open (root : Path) (place : Option SessionPlace) (p : Plan) (reg : ToolRegistry) : IO (Result WeaverError OpenedSession) := do {
    let sess : Session := fresh_session p reg;
    let r <- Store.new_session root place sess;
    match r {
        Result.err e => IO.pure (Result.ok (degraded (String.concat "session persistence disabled: " e) p reg)),
        Result.ok st => IO.pure (Result.ok (opened (Option.some st) sess)),
    }
}

def store_at (root : Path) (dir : Path) : StoreState :=
    let s : StoreState := { root := root, dir := dir, id := Store.base_name dir } in
    s

def resume_open (root : Path) (place : Option SessionPlace) (p : Plan) (s : Settings) (reg : ToolRegistry) : IO (Result WeaverError OpenedSession) :=
    if p.cont then resume_latest root place p s reg else resume_token root place p s

/// `--continue` resumes the latest session of this repo; with none there,
/// it starts a fresh one and says so.
def resume_latest (root : Path) (place : Option SessionPlace) (p : Plan) (s : Settings) (reg : ToolRegistry) : IO (Result WeaverError OpenedSession) := do {
    let l <- Store.latest_session root place;
    match l {
        Option.none => fresh_noted root place p reg,
        Option.some id => resume_dir root place (Store.session_dir root id) p s,
    }
}

def fresh_noted (root : Path) (place : Option SessionPlace) (p : Plan) (reg : ToolRegistry) : IO (Result WeaverError OpenedSession) := do {
    let r <- fresh_open root place p reg;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok o => IO.pure (Result.ok (with_model_note (Option.some (no_session_note place)) o)),
    }
}

def no_session_note (place : Option SessionPlace) : String :=
    match place {
        Option.none => "no session to continue; starting a new one",
        Option.some pl => String.concat "no session to continue in " (String.concat (Path.to_string pl.repo) "; starting a new one"),
    }

def resume_token (root : Path) (place : Option SessionPlace) (p : Plan) (s : Settings) : IO (Result WeaverError OpenedSession) :=
    match Path.of p.resume {
        Result.err e => IO.pure (Result.err (WeaverError.config (PathError.to_string e))),
        Result.ok path => resume_token_path root place path p s,
    }

def resume_token_path (root : Path) (place : Option SessionPlace) (path : Path) (p : Plan) (s : Settings) : IO (Result WeaverError OpenedSession) := do {
    let isd <- IO.is_dir path;
    if isd then resume_dir root place path p s
    else resume_token_candidate root place p s
}

def resume_token_candidate (root : Path) (place : Option SessionPlace) (p : Plan) (s : Settings) : IO (Result WeaverError OpenedSession) := do {
    let cand : Path := Store.session_dir root p.resume;
    let isd <- IO.is_dir cand;
    if isd then resume_dir root place cand p s else resume_file root place p s
}

def resume_dir (root : Path) (place : Option SessionPlace) (dir : Path) (p : Plan) (s : Settings) : IO (Result WeaverError OpenedSession) := do {
    // A session saved before the scratch dir existed gets one now.
    let _ <- Store.ensure_scratch dir;
    let r <- Store.load_session_base dir;
    let meta <- Store.read_meta dir;
    let moved : Option String := match meta {
        Result.err _ => Option.none,
        Result.ok m => Place.moved_note place m.place,
    };
    match r {
        Result.err e => IO.pure (Result.err (WeaverError.io e)),
        Result.ok pr => match pr {
            Pair.pair sess base => do {
                // Fold the older prefix before the session lands: the first
                // resumed turn pays the digest, not the whole session. The
                // write is best-effort -- a note, never a blocked resume.
                let folded <- Commands.fold_startup (Option.some (store_at root dir)) sess dir base (resume_budget_of p);
                let note : Option String := Commands.join_notes moved folded.note;
                let rekeyed <- rekey_loaded p s folded.session;
                match rekeyed {
                    { session := sess2, note := rnote } => IO.pure (Result.ok
                        (opened_note (Option.some (store_at root dir)) sess2
                            (Commands.join_notes note rnote))),
                }
            },
        },
    }
}

def resume_file (root : Path) (place : Option SessionPlace) (p : Plan) (s : Settings) : IO (Result WeaverError OpenedSession) := do {
    let r <- Session.load p.resume;
    match r {
        Result.err e => IO.pure (Result.err (WeaverError.io e)),
        Result.ok sess => resume_import_file root place p s sess,
    }
}

def resume_import_file (root : Path) (place : Option SessionPlace) (p : Plan) (s : Settings) (sess : Session) : IO (Result WeaverError OpenedSession) := do {
    let imp <- Store.import_session root place sess;
    match imp {
        Result.err e => IO.pure (Result.err (WeaverError.io e)),
        Result.ok st => do {
            let rekeyed <- rekey_loaded p s sess;
            match rekeyed {
                { session := sess2, note := note } => IO.pure (Result.ok (opened_note (Option.some st) sess2 note)),
            }
        },
    }
}

/// The session's id (its directory's base name), or "-" without a store.
def session_label (o : OpenedSession) : String :=
    match o.store {
        Option.some s => Store.base_name s.dir,
        Option.none => "-",
    }

/// One stderr line for a detected crash (the log carries the details).
def announce_crash (crash : Option String) : IO Unit :=
    match crash {
        Option.none => IO.pure unit,
        Option.some c => IO.write_stderr (String.concat "warning: " (String.concat c "\n")),
    }

/// The crash warning rides the same startup note as the model warning.
def with_crash_note (crash : Option String) (o : OpenedSession) : OpenedSession :=
    match crash {
        Option.none => o,
        Option.some c =>
            let combined : Option String := match o.note {
                Option.none => Option.some c,
                Option.some old => Option.some (String.concat c (String.concat "\n" old)),
            } in
            { o with note := combined },
    }

/// The process exit code: a fatal error recorded by the TUI wins over the
/// folded state (the TUI's `set_fatal` never reaches `st`).
def exit_of_fatal (final : WeaverState) (fatal : Option WeaverError) : IO I64 :=
    match fatal {
        Option.some _ => IO.pure 1,
        Option.none => exit_of final,
    }

def exit_of (st : WeaverState) : IO I64 :=
    match st.fatal {
        Option.some _ => IO.pure 1,
        Option.none => IO.pure 0,
    }

def run_fallback (ran_tui : Bool) (st : WeaverState) : IO WeaverState :=
    if ran_tui
    then IO.pure st
    else Dumb.run Option.none (fn (_ : Unit) => read_stdin_line) stdout_write st

/// The dumb loop's line source. A stdin read error ends the session like
/// end of input, but is named on stderr first rather than passing for it.
def read_stdin_line : IO (Option String) := do {
    let r <- IO.read_line;
    line_or_reported r
}

def line_or_reported (r : Result StreamError (Option String)) : IO (Option String) :=
    match r {
        Result.ok line => IO.pure line,
        Result.err e => do {
            IO.write_stderr ("weaver: reading stdin failed: " ++ e.message ++ "\n");
            return Option.none
        }
    }
