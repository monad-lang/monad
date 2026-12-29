// ply -- the editor binary (code-editor.md Phase 4).
//
// THIS FILE IS THE WHOLE IO SIDE. Everything below it is a pure library:
// `model.mo`/`transaction.mo` hold the text, `commands.mo` the pure step,
// `view.mo` the frame. The binary's job is the glue -- read the file,
// build the state, hand it to `tui::run_app` -- plus the argv and the
// error path.
//
// `main (args : List String) : IO I64`, not `IO Unit`: a usage error and a
// missing file are exit codes, so a built `ply nope` fails the way a shell
// script expects. The conventional target path is `src/main.mo` and the
// mote declares no `[[bin]]` table, so `monad build motes/ply` finds this
// file with no manifest edit (`Mote.bin_targets`).
//
// NO CLI PARSER DEPENDENCY. `ply [path]` is one positional: `motes/clap`
// would be a mote dependency for an `if`, and a new dependency is not free
// -- `motes/clap` is still in `[affine] mode = "warn"`, and an ownership
// build refuses a closure containing one.
//
// A MISSING FILE IS AN ERROR, NOT AN EMPTY BUFFER: `IO.read_file` answers
// `Result.err`, and this prints one line and exits 1. Opening a
// nonexistent path as a scratch buffer would silently turn `ply typo.mo`
// into an empty buffer whose save then creates the file.

use lib::model {Attachment, Document, Document.of_text, Document.of_file,
    Document.language_for_path, Document.language_of, Document.text_of,
    Document.path_of, EditorState, EditorState.init, EditorState.with_bindings,
    EditorState.with_options, EditorState.with_lsp_command,
    EditorState.with_attachment, EditorState.attachments_of, EditorState.active_language,
    EditorState.languages_of,

    EditorState.with_status, EditorState.with_announced, EditorMsg, on_event}
use lib::commands {update, Registry.default, unknown_commands}

use lib::view {View.view}
use lib::lsp_client {LspSession, LspSession.new}
use lib::lsp_transport {LspTransport.start, LspTransport.handshake, LspTransport.dispose,
    LspTransport.did_open, LspTransport.close}
use std::process {Child}

use std::list {List.contains_by}
use lib::config {Config, Config.empty, Config.parse, Config.merge, Config.bindings_of_all,
    Config.problems_of_all, Config.options_of_all, Config.lsp_of_all, Options,
    LspCommand}

use std::path {Path}
use toolkit::docstore {docstore_uri_of_path}
use lib::keymap {Binding, Keymap.default_bindings}
use lib::languages {Languages, LanguageServer, LoadedLanguages, Languages.empty,
    Languages.merge, Languages.parse, Languages.servers_of, ParseProblems,
    ParseProblems.show}
use tui::tui {App, run_app}
use tui::terminal {Terminal.size}
use std::stream {StreamError, StreamError.is_not_found}

// ── argv ─────────────────────────────────────────────────────────────────

/// `ply [path]`: the optional first positional, and nothing else.
/// Anything past it is a usage error -- a second path silently ignored
/// would look like "the file I meant to open was not the one that
/// opened".
pub def main (args : List String) : IO I64 :=
    match args {
        List.empty => open_scratch,
        List.cons path rest => open_path path rest
    }

def open_path (path : String) (rest : List String) : IO I64 :=
    match rest {
        List.cons extra _ => usage_error extra,
        List.empty => open_file path
    }

/// A usage error: the extra argument, then how to call this program.
def usage_error (extra : String) : IO I64 := do {
    IO.write_stderr (String.concat "ply: unexpected argument: " (String.concat extra usage_tail));
    return 1
}

def usage_tail : String := "\nusage: ply [path]\n"

// ── Opening ──────────────────────────────────────────────────────────────

/// No path: a scratch buffer. The editor is still an editor with no file
/// (`Space w` refuses -- there is nowhere to write), so this is a
/// legitimate way to run it, not an error.
def open_scratch : IO I64 := do {
    let doc : Document := Document.of_text "";
    run_sized doc
}

/// Open `path`: read it, derive the language from its extension, and
/// run. A read failure is the exit path.
def open_file (path : String) : IO I64 := do {
    let r <- IO.read_file (Path.path path);
    match r {
        Result.err e => read_failed path e,
        Result.ok text => do {
            let doc : Document := opened_doc path text;
            run_sized doc
        }
    }
}

/// The read failure: one stderr line, exit 1. `StreamError.message` is the
/// OS text, so the user sees "No such file or directory" rather than a
/// kind code they would have to look up.
def read_failed (path : String) (e : StreamError) : IO I64 := do {
    IO.write_stderr ("ply: " ++ path ++ ": " ++ e.message ++ "\n");
    return 1
}

/// The document an opened file becomes. DELEGATES to `model.mo`'s
/// `Document.of_file`, because `:e <path>` (Phase 5) opens files too and the
/// two paths must build the same document for one file -- the argv path
/// exiting on a read failure and the `:e` path reporting it is the only
/// difference between them.
pub def opened_doc (path : String) (text : String) : Document :=
    Document.of_file path text

/// The language name — `model.mo` owns it, so the binary and the command
/// line cannot disagree about how a file highlights.
pub def language_for_path (path : String) : String :=
    Document.language_for_path path

// ── The run ──────────────────────────────────────────────────────────────

/// Size the editor from the terminal and run it. The size is DESTRUCTURED
/// once: `Pair` is not `Copy`, so reading it twice through two accessors
/// would spend the affine budget twice.
///
/// THE CONFIG IS READ HERE, after the size, so a `config.toml` that cannot be
/// read reports on a status line the user can see (`run_editor` paints one
/// in the first frame) rather than on a terminal that has not started.
def run_sized (doc : Document) : IO I64 := do {
    let size <- Terminal.size;
    match size {
        Pair.pair rows cols => do {
            let base : EditorState := EditorState.init doc rows cols;
            let configured <- apply_config base;
            run_editor configured
        }
    }
}

// ── config.toml ────────────────────────────────────────────────────
//
// TWO LAYERS, GLOBAL THEN PROJECT, and the merge is the keymap's LAST-match
// rule over appended rows (`Config.merge`, which says so). The DEFAULTS are
// the first layer, so a `config.toml` rebinds a key without having to restate
// the whole table.
//
// A MISSING FILE IS NOT AN ERROR and not a problem line: most users have no
// `config.toml`, and reporting "no such file" on every start would train them to
// ignore the status line. A file that EXISTS but cannot be parsed or names a
// key this editor does not have IS reported -- those are mistakes, and the
// message names the row.

/// The global config's path: `$XDG_CONFIG_HOME/ply/config.toml`, falling back to
/// `$HOME/.config/ply/config.toml`. `none` when neither variable is set, which
/// is a headless environment, not an error.
def global_config_path : IO (Option String) := do {
    let xdg <- IO.get_env "XDG_CONFIG_HOME";
    let home <- IO.get_env "HOME";
    return (global_config_from xdg home)
}

/// The global path from the two environment readings.
def global_config_from (xdg : Option String) (home : Option String) : Option String :=
    match xdg {
        Option.some dir => ply_nonempty_dir dir "XDG_CONFIG_HOME",
        Option.none =>
            match home {
                Option.some dir => ply_nonempty_dir dir "HOME",
                Option.none => Option.none
            }
    }

/// `<dir>/.config/ply/config.toml` for `HOME`, `<dir>/ply/config.toml` for an XDG
/// root -- i.e. the XDG rule applied once. An empty variable is treated as
/// unset: `HOME=` is a real (if broken) environment, and joining onto it would
/// give a path rooted at the cwd.
def ply_nonempty_dir (dir : String) (var : String) : Option String :=
    if String.is_empty dir
    then Option.none
    else if String.beq var "XDG_CONFIG_HOME"
    then Option.some (String.concat dir "/ply/config.toml")
    else Option.some (String.concat dir "/.config/ply/config.toml")

/// The project config's path: `config.toml` in the process's cwd. One fixed
/// name, not a search up the tree -- a project config that a parent directory
/// supplies is a surprise, and the plan asks for "global, then project".
def project_config_path : String := "config.toml"

/// Read and apply the config layers to `st`: the global file, then the
/// project file, then report every problem line the two produced.
///
/// THE BINDING TABLE IS COMPOSED ONCE, here: defaults first, then each
/// layer's rows (`Config.bindings_of_all`), because the keymap keeps the LAST
/// match and the layers are appended in precedence order.
def apply_config (st : EditorState) : IO EditorState := do {
    let global_path <- global_config_path;
    let global <- read_config_at global_path label_config;
    let project <- read_config_at (Option.some project_config_path) project_config_path;
    // The layer list is read twice (its rows, its problems), so one
    // `Shared` handle serves both -- the affine rule's own remedy.
    let layers :=
        List.cons global (List.cons project List.empty);
    let bindings : List Binding :=
        List.append Keymap.default_bindings (Config.bindings_of_all layers);
    let options : Options := Config.options_of_all layers Options.default;
    let server : Option LspCommand := Config.lsp_of_all layers Option.none;
    // THE LANGUAGES, from the same two directories: `languages.toml` beside the
    // `config.toml` this editor already reads. A separate file rather than a table
    // in `config.toml` because they answer different questions -- one is "how does
    // the editor behave", the other "what is a language" -- and because a language
    // registry is something a user copies from documentation wholesale, which is
    // unpleasant to do inside a hand-maintained keymap.
    let langs_loaded <- read_languages_all;
    let langs := langs_loaded;
    let table : EditorState :=
        EditorState.with_languages
            (EditorState.with_lsp_command
                (EditorState.with_options (EditorState.with_bindings st bindings) options)
                server)
            (LoadedLanguages.registry_of langs);
    // THE LAYERS' PROBLEM LINES, PLUS ONE FOR EACH COMMAND NAME NOBODY CAN RUN.
    // `unknown_commands` lives in `commands.mo`, beside the registry it checks
    // against, because `config.mo` cannot import the registry (that would be a
    // module cycle). A name the registry does not have is reported rather than
    // left to fail silently the first time the key is pressed: that is a dead key,
    // and a dead key is exactly what `config.mo`'s own doctrine calls the worst
    // possible config outcome.
    let unknown : List String :=
        unknown_commands (Config.bindings_of_all layers)
            Registry.default label_config;
    // THE LANGUAGES FILE'S OWN PROBLEMS JOIN THE SAME LIST, so a broken
    // `languages.toml` reports through the one status-line mechanism the config
    // already has rather than growing a second one.
    let problems : List String :=
        List.append (Config.problems_of_all layers)
            (List.append unknown (LoadedLanguages.problems_of langs));
    return (report_config table problems)

}

/// Both `languages.toml` layers: the global file, then the project file, merged in
/// that order.
///
/// THE PROJECT FILE WINS BY APPEND, `Languages.merge`'s rule, and it needs to: the
/// global file says what a language IS, and a project may want a different grammar
/// build or a server with different arguments for the same language.
def read_languages_all : IO LoadedLanguages := do {
    let global_path <- global_config_path;
    let langs_path : Option String := languages_path_beside global_path;
    let global <- read_languages_at langs_path;
    let project <- read_languages_at (Option.some project_languages_path);
    return (LoadedLanguages.merge global project)
}

/// `languages.toml` beside the `config.toml` path: same directory, which is what
/// makes "ply's config directory" one concept rather than two.
def languages_path_beside (config : Option String) : Option String :=
    match config {
        Option.none => Option.none,
        Option.some p => Option.some (languages_sibling p)
    }

/// `.../config.toml` -> `.../languages.toml`. The directory prefix is everything
/// before the last `/`; a path with no `/` is the bare name.
def languages_sibling (p : String) : String :=
    String.concat (ply_dir_prefix p) "languages.toml"

/// Everything up to and including the last `/`, or `""` when there is none.
pub def ply_dir_prefix (p : String) : String :=
    ply_dir_prefix_go p (String.length p) (0 - 1)

#[terminating]
def ply_dir_prefix_go (p : String) (i : I64) (slash : I64) : String :=
    if Bool.not (0 < i)
    then if slash < 0 then "" else String.slice p 0 (slash + 1)
    else
        if I64.beq (String.byte_at p (i - 1)) 47
        then String.slice p 0 i
        else ply_dir_prefix_go p (i - 1) slash

/// The project `languages.toml`: beside the project `config.toml`, in the cwd.
def project_languages_path : String := "languages.toml"

/// One `languages.toml`: empty when absent, parsed when present, one problem line
/// when it will not read or has a bad row.
def read_languages_at (path : Option String) : IO LoadedLanguages :=
    match path {
        Option.none => read_languages_nothing,
        Option.some p => read_languages_file p
    }

/// The no-path answer, in its own def: a `return` as a bare `match` arm inside a
/// `do` body is the shape the self-hosted loader refuses (`read_config_nothing`'s
/// note says the same).
def read_languages_nothing : IO LoadedLanguages := do {
    return (LoadedLanguages.mk Languages.empty List.empty)
}

/// The existing/missing/broken cases, decided by the READ rather than by a
/// `file_exists` probe first.
///
/// One syscall, not two, and no TOCTOU window between them: `read_file` answers
/// `StreamError.is_not_found` for the case the probe was there to detect, and
/// "absent" is exactly "not found" -- a PERMISSION error on an existing file is
/// a mistake the user made and gets its problem line, which the probe's answer
/// could not distinguish from absence.
def read_languages_file (p : String) : IO LoadedLanguages := do {
    let r <- IO.read_file (Path.unsafe p);
    match r {
        Result.ok text => return languages_parsed p text,
        Result.err e => read_languages_problem e
    }
}

/// A `languages.toml` that will not read: absent is not a problem (most users
/// have no `languages.toml`), and anything else is one.
///
/// A PLAIN DEF, not a `do` body: a `let` followed by a bare `if` as the last
/// step of a `do` block is reported as `expected '('` at the `do` (the defect
/// `plans/library-ideas/code-editor.md` records among ply's bug patterns), so
/// the branch is the def's whole expression and each side is its own small def.
def read_languages_problem (e : StreamError) : IO LoadedLanguages :=
    if StreamError.is_not_found e
    then read_languages_nothing
    else read_languages_broken e

/// The one problem line a broken `languages.toml` earns.
def read_languages_broken (e : StreamError) : IO LoadedLanguages := do {
    return (LoadedLanguages.mk Languages.empty
        (List.cons (String.concat label_languages e.message) List.empty))
}

/// A parsed file: its registry, plus the sentence for a parse failure.
def languages_parsed (p : String) (text : String) : LoadedLanguages :=
    let _p := p in
    match Languages.parse text {
        Result.ok l => LoadedLanguages.mk l List.empty,
        Result.err why =>
            LoadedLanguages.mk Languages.empty
                (List.cons (ParseProblems.show why) List.empty)
    }

/// The languages file's name, as problem lines spell it -- one def, so a user
/// reading `languages.toml: ...` can find the file (the rule `label_config` states).
pub def label_languages : String := "languages.toml: "

/// Read one config file. A path of `none` (no global config location) or a
/// MISSING file answers the empty config; a file that will not read answers
/// one problem line, because the user wrote it and expects it to work.
def read_config_at (path : Option String) (label : String) : IO Config :=
    match path {
        Option.none => read_config_nothing,
        Option.some p => read_config_file p label
    }

/// The `none` path's answer: no global config location, so no config.
///
/// A NAMED DEF rather than `return Config.empty` inline: a `return` as a bare
/// `match` arm inside a `do` body is the shape the self-hosted loader refuses.
def read_config_nothing : IO Config := do {
    return Config.empty
}

/// One config file: the empty config when it does not exist (most users have
/// no `config.toml`), the parsed config when it does, one problem line when it
/// exists but will not read.
///
/// ONE READ, not a `file_exists` probe followed by one. The probe was two
/// syscalls and a TOCTOU window for an answer the read already carries:
/// `StreamError.is_not_found` IS "this file does not exist", and every other
/// error is a file the user wrote wrong and wants to hear about. `Path.unsafe`
/// is the boundary constructor for a string that came from an env var or a
/// constant -- `std::path`'s own rule (see `Path.unsafe`'s doc).
def read_config_file (p : String) (label : String) : IO Config := do {
    let r <- IO.read_file (Path.unsafe p);
    match r {
        Result.ok text => return Config.parse text label,
        Result.err e => read_config_problem e
    }
}

/// A `config.toml` that will not read: absent is the empty config, anything
/// else is one problem line naming the path. A plain def for the reason
/// `read_languages_problem` states.
def read_config_problem (e : StreamError) : IO Config :=
    if StreamError.is_not_found e
    then read_config_nothing
    else write_config_problem e

/// The problem line for a config that exists but will not read, as an `IO`
/// action so `read_config_problem`'s two arms have one type.
def write_config_problem (e : StreamError) : IO Config := do {
    return config_read_problem_from e
}

/// The same problem line, as the value.
def config_read_problem_from (e : StreamError) : Config :=
    Config.parse (String.concat "# " (String.concat label_config
        (String.concat ": " e.message))) label_problem

/// The config for a file that exists but will not read: one problem line.
///
/// Built as a parsed empty config plus a problem line, so `Config`'s field
/// list stays in one module -- a struct literal here would be the two-host
/// literal hazard.
def config_read_problem (path : String) (e : StreamError) : Config :=
    Config.parse (String.concat "# " (String.concat path (String.concat ": " e.message))) label_problem

/// The config file's name, as problem lines spell it. ONE DEF, so the two layers'
/// reports, the read-failure label and `project_config_path` cannot drift apart --
/// a user reading `config.toml: ...` has to be able to find the file it names.
pub def label_config : String := "config.toml"

/// The label `config_read_problem` reports under.
def label_problem : String := label_config

/// Put the first config problem on the status line, or leave the state alone
/// when there were none.
///
/// ONE LINE, NOT A LIST: the status line is one row, and a config with three
/// bad rows would otherwise scroll the terminal. The first problem is the one
/// to fix; the rest are the same fix repeated.
def report_config (st : EditorState) (problems : List String) : EditorState :=
    match problems {
        List.empty => st,
        List.cons first _ => EditorState.with_status st ("config: " ++ first)
    }

/// Hand the state to the loop. `tick_ms` is NEGATIVE: the editor is
/// input-driven, so the loop blocks until a key (or EOF) instead of
/// waking ten times a second to redraw nothing.
///
/// A piped run therefore terminates at EOF, and the loop's EOF path folds
/// the batch it already read (`tui.mo`'s `final_frame`) -- which is what
/// makes a scripted `Space w` really write before the process exits.
def run_editor (st : EditorState) : IO I64 := do {
    let attached <- lsp_attach st (EditorState.lsp_command_of st);
    let app : App EditorState EditorMsg := ply_app attached;
    let _ <- run_app app;
    // THE SERVERS ARE CLOSED BEFORE THIS PROCESS EXITS, not left to reap themselves.
    // A spawned child outliving the loop means its pipe and any thread the runtime
    // gave it are torn down by process exit rather than by us, which races the
    // collector during teardown (the crash this def exists to stop). Closing here is
    // one call per attachment and makes the ordering ours.
    let _ <- lsp_close attached;
    return 0
}

/// Close every attached server. `Proc.wait` reaps each; a scratch run with no server
/// has an empty list and costs one `match`.
///
/// EVERY ATTACHMENT, not the first: with one server per language there is more than one
/// process to reap, and reaping only the first would leave the others to process exit --
/// the teardown race the comment in `run_editor` names.
def lsp_close (st : EditorState) : IO I64 :=
    lsp_close_all (EditorState.attachments_of st) 0

#[terminating]
def lsp_close_all (as : List Attachment) (last : I64) : IO I64 :=
    match as {
        List.empty => IO.pure last,
        List.cons one rest => lsp_close_one rest (Attachment.transport_of one) last
    }

/// One attachment's process, when it has one. A transport-less attachment -- a session
/// that never got a server -- has nothing to reap.
#[partial]
def lsp_close_one (rest : List Attachment) (found : Option (Shared Child)) (last : I64)
    : IO I64 :=
    match found {
        Option.none => lsp_close_all rest last,
        Option.some t => do {
            let code <- LspTransport.close t;
            lsp_close_all rest code
        }
    }

// ── Attaching the LSP server (Phase 6) ───────────────────────────────────
//
// THE SERVER IS OPTIONAL AND NAMED BY THE ENVIRONMENT, because the editor must
// run where no server exists: `PLY_LSP_SERVER` is a command to spawn, and an
// unset variable simply means no LSP (every LSP key then reports the gate, the
// pre-Phase-6 behaviour). The same variable the transport tests use, so one
// name covers both.
//
// A FAILED ATTACH IS A STATUS LINE, NOT AN EXIT. A missing or unhappy server
// must not stop the editor: the user asked to edit a file, and losing the LSP
// is a downgrade rather than a failure. The sentence is the transport's own, so
// it says "No such file" rather than a kind code.
//
// THE HANDSHAKE HAPPENS BEFORE `run_app` and the handle lands in the state, so
// the pure update can capture it per request (`lsp_issue_cmd`). Keeping the
// spawn here -- the IO half -- is what lets `EditorState` stay a `Copy` value:
// only the `Shared Child` HANDLE goes into the record.

/// The server command's variable.
pub def lsp_server_var : String := "PLY_LSP_SERVER"

/// Attach the servers the registry names, plus the legacy configured one; otherwise
/// return `st`.
///
/// TWO SOURCES, AND THE REGISTRY WINS. A `languages.toml` `[language-server.<name>]` row
/// is the shape that can express several servers for several languages, so it is what
/// this def spawns. The `[lsp]` table in `config.toml` and `PLY_LSP_SERVER` are kept as
/// ONE MORE server -- the pre-registry surface, and the one the transport tests use --
/// and are tried only when the registry named nothing. Spawning both when both exist
/// would put two servers on one language, which is a coin flip for every request.
///
/// EVERY FAILURE IS A STATUS LINE and the other servers stay attached: one language's
/// misconfigured command must not take the editor's LSP away from the others.
def lsp_attach (st : EditorState) (configured : Option LspCommand) : IO EditorState :=
    // THE CONFIG'S `[lsp]` TABLE WINS OVER THE ENVIRONMENT, and the environment is the
    // fallback it has always been. That order is deliberate: a file in the project can
    // pin the server the project's sources need, while an operator with no config file
    // (or the transport tests) still names one variable.
    let named : Option (Pair String (List String)) := lsp_command_parts configured in
    match named {
        Option.some parts => lsp_attach_all st parts,
        Option.none => lsp_attach_env st
    }

/// Spawn the registry's servers, then the configured one if the registry named none.
///
/// THE CONFIGURED SERVER IS NOT ADDED WHEN THE REGISTRY HAS ONE, which is the decision
/// that keeps one process per language: a `languages.toml` that names `monad lsp` and a
/// `config.toml` `[lsp]` that also names it would otherwise spawn it twice, and the
/// second would refuse to start on the same root.
def lsp_attach_all (st : EditorState) (parts : Pair String (List String)) : IO EditorState := do {
    let from_registry <- lsp_attach_registry st;
    match EditorState.attachments_of from_registry {
        List.cons _ _ => return from_registry,
        List.empty => lsp_attach_split from_registry parts
    }
}

/// One attachment per `[language-server.<name>]` row, each spawned with the languages
/// that name it.
///
/// THE LANGUAGE LIST IS `Languages.languages_for_server`, so a server two languages name
/// gets ONE process serving both -- which is what `languages.toml`'s shared-table shape
/// was for. A row whose command will not spawn is reported and skipped, leaving the rest.
def lsp_attach_registry (st : EditorState) : IO EditorState :=
    lsp_attach_servers st (Languages.servers_of (EditorState.languages_of st))

#[partial]
def lsp_attach_servers (st : EditorState) (servers : List LanguageServer) : IO EditorState :=
    match servers {
        List.empty => IO.pure st,
        List.cons one rest => do {
            let shared := one;
            let name : String := LanguageServer.name_of shared;
            let command : String := LanguageServer.command_of shared;
            let args : List String := LanguageServer.args_of shared;
            let langs : List String :=
                Languages.languages_for_server (EditorState.languages_of st) name;
            let grown <- lsp_attach_one st name command args langs;
            lsp_attach_servers grown rest
        }
    }

/// Spawn one server and handshake it; the state grows by an attachment on success and by
/// a status line on failure.
///
/// THE LANGUAGE LIST IS PASSED THROUGH TO THE ATTACHMENT, so a buffer finds its server
/// by its own language name. An EMPTY list is kept rather than replaced: it means no
/// `[[language]]` row named this server, which is a real configuration (a row written
/// ahead of the language that will use it), and the attachment is still the first one a
/// buffer with no match falls back to.
def lsp_attach_one (st : EditorState) (server : String) (command : String)
    (args : List String) (langs : List String) : IO EditorState := do {
    let spawned <- LspTransport.start command args;
    match spawned {
        Result.err e => return (EditorState.with_status st (lsp_attach_failed e)),
        Result.ok t => lsp_attach_spawned st server langs t
    }
}

/// The handshake for the process just spawned, then the attachment.
def lsp_attach_spawned (st : EditorState) (server : String) (langs : List String)
    (t : Shared Child) : IO EditorState := do {
    let root : String := "file:///";
    let got <- LspTransport.handshake t
        (LspSession.new (EditorState.rows_of st) (EditorState.cols_of st)) root;
    match got {
        Result.err e => do {
            // NOTHING TO KEEP: a session that could not handshake has no recoverable
            // state, so its process is torn down rather than left holding a pipe nobody
            // reads.
            let _ <- LspTransport.dispose t;
            return (EditorState.with_status st (lsp_attach_failed e))
        },
        Result.ok session => lsp_attach_kept st server langs t session
    }
}

/// Keep the handshaked server: record the attachment, then tell it about the buffer.
///
/// `session` GOES TO AN ANNOTATED DEF for the reason the old attach path documented: a
/// binder out of `Result`'s GENERIC field is attributed with the DECLARED type variable,
/// so `LspSession`'s own `Copy` instance cannot match it in an unannotated position
/// (`plans/type-system/univalence.md`). As a written-type parameter it can.
def lsp_attach_kept (st : EditorState) (server : String) (langs : List String)
    (t : Shared Child) (session : LspSession) : IO EditorState :=
    let a : Attachment :=
        { server := server, languages := langs, transport := Option.some t,
            session := session } in
    let attached : EditorState := EditorState.with_attachment st a in
    // ANNOUNCE THE BUFFER TO THE SERVER THAT SERVES ITS LANGUAGE, and only to that one:
    // a `didOpen` sent to a rust-analyzer for a Monad buffer would make it diagnose a
    // language it cannot parse.
    lsp_attach_announce attached t session (EditorState.active_language st)
        (Attachment.languages_of a)

/// The announcement decision, split out so `langs` reaches only ONE def: it is read for
/// the membership test and nowhere else, because the attachment above already took it.
def lsp_attach_announce (st : EditorState) (t : Shared Child) (session : LspSession)
    (language : String) (langs : List String) : IO EditorState :=
    if lsp_serves language langs
    then lsp_open_buffers st t session
    else IO.pure st

/// Whether a server serving `langs` should be told about a buffer in `language`.
///
/// AN EMPTY LIST ANNOUNCES: it means no `[[language]]` row named this server, and such an
/// attachment is the one a buffer with no match falls back to
/// (`EditorState.attachment_for`), so it must be told about that buffer or the fallback
/// would attach a server that knows nothing.
def lsp_serves (language : String) (langs : List String) : Bool :=
    match langs {
        List.empty => true,
        List.cons one rest => lsp_serves_any language rest (String.beq one language)
    }

/// The membership walk over the rest, carrying what was found so each def reads `langs`
/// exactly once: reading it for `is_empty` and again for `contains` is two uses of one
/// binder, which the affine rule refuses for a `List`.
#[partial]
def lsp_serves_any (language : String) (langs : List String) (found : Bool) : Bool :=
    match langs {
        List.empty => found,
        List.cons one rest =>
            lsp_serves_any language rest (Bool.or found (String.beq one language))
    }

/// A configured command as `(program, args)`.
def lsp_command_parts (c : Option LspCommand) : Option (Pair String (List String)) :=
    match c {
        Option.none => Option.none,
        Option.some one =>
            // ONE HANDLE: the record is read twice (its program, its arguments).
            let shared := one in
            Option.some (Pair.pair (LspCommand.command_of shared)
                (LspCommand.args_of shared))
    }

/// Spawn the configured server, as a server whose language list is the ACTIVE buffer's.
///
/// THE LEGACY PATH GETS THE ACTIVE LANGUAGE rather than an empty list, so that a
/// `config.toml` `[lsp]` run still routes: a buffer in that language finds the
/// attachment, and one in another language falls back to it -- which is exactly the
/// behaviour before the registry existed.
def lsp_attach_split (st : EditorState) (parts : Pair String (List String)) : IO EditorState :=
    match parts {
        Pair.pair command args => lsp_attach_legacy st command args
    }

/// The environment half of `lsp_attach`: `PLY_LSP_SERVER` and one argument.
def lsp_attach_env (st : EditorState) : IO EditorState := do {
    let cmd <- IO.get_env lsp_server_var;
    match cmd {
        Option.none => return st,
        Option.some command => lsp_attach_legacy st command ["lsp"]
    }
}

/// A configured or environment-named server: spawn it, handshake, attach.
///
/// THE ARGUMENTS ARE THE FILE'S when the file named them, so a server that needs
/// `--stdio` gets it without anyone quoting it into one shell line; the environment path
/// passes `lsp`, which is this repository's own server's argument. The attachment records
/// the ACTIVE buffer's language as the one it serves, so a buffer in another language
/// falls back to it rather than being claimed by it -- the pre-registry behaviour.
def lsp_attach_legacy (st : EditorState) (command : String) (args : List String)
    : IO EditorState :=
    lsp_attach_one st (EditorState.active_language st) command args
        (List.cons (EditorState.active_language st) List.empty)

/// TELL THE SERVER ABOUT THE FIRST BUFFER, or it has nothing to have an opinion
/// about. A handshake only establishes who is talking; `didOpen` is what makes
/// the file exist on the server's side, and every diagnostic and answer is keyed
/// on a document it was told about.
///
/// THIS IS THE ONLY EAGER ANNOUNCEMENT. Every LATER buffer -- `:e`, a picker
/// accept, `:bn`, a `gd` that opened a file -- is announced by
/// `commands.mo`'s lifecycle, which rides `EditorMsg.lsp_idle` and therefore
/// reaches a buffer switch the attach path never sees. The split exists because
/// the attach path has no frame to fold a `Cmd` in: it runs BEFORE `run_app`, so
/// a command would be dropped. Sending this one here, and recording it in
/// `EditorState.announced` through `EditorState.with_announced`, is what stops
/// the lifecycle from sending it a second time (which the server would reject as
/// a re-open of a document it already holds).
///
/// A FAILURE IS A STATUS LINE AND A DISPOSE: a server that will not accept a
/// buffer is not worth keeping attached, and leaving it half-attached would make
/// each later `gd` fail slowly instead of saying why once.
///
/// A SCRATCH BUFFER (no path) IS NOT OPENED -- an untitled buffer has no URI a
/// server could key on, and inventing one would make the server's answers refer
/// to a file that does not exist.
def lsp_open_buffers (st : EditorState) (t : Shared Child) (session : LspSession)
    : IO EditorState := do {
    match EditorState.active_doc st {
        Option.none => return st,
        Option.some doc => do {
            // ONE SHARED HANDLE: a `Document` is not `Copy`, and this def reads
            // three of its fields (the path, the language, the text), so three
            // reads of one binder is exactly what the affine rule refuses.
            let sh := doc;
            match Document.path_of (sh) {
                Option.none => return st,
                Option.some path => do {
                    let uri : String := docstore_uri_of_path path;
                    let language : String := Document.language_of (sh);
                    let text : String := Document.text_of (sh);
                    let opened <- LspTransport.did_open t session uri language text;
                    lsp_opened_result st t uri opened
                }
            }
        }
    }
}

/// The `didOpen` outcome: keep the attachment and record the announcement, or
/// report and dispose.
///
/// RECORDING ON SUCCESS IS WHAT MAKES THE LIFECYCLE IDEMPOTENT -- see
/// `lsp_open_buffers`'s note. A failure records nothing, so a server that
/// refused the buffer is asked again the first time the buffer is focused
/// (rather than being believed to hold a document it rejected).
def lsp_opened_result (st : EditorState) (t : Shared Child) (uri : String)
    (r : Result String Unit) : IO EditorState := do {
    match r {
        Result.ok _u => return (EditorState.with_announced st uri),
        Result.err e => do {
            let _ <- LspTransport.dispose t;
            return (EditorState.with_status st (lsp_attach_failed e))
        }
    }
}

/// The attach failure's status line.
def lsp_attach_failed (e : String) : String :=
    String.concat "LSP: could not attach: " e

def ply_app (st : EditorState) : App EditorState EditorMsg :=
    App.app_ticked st on_event update View.view ply_tick_ms ply_tick_redraw
        ply_reads_input ply_paints

/// `App.app_ticked`'s `tick_redraw`: draw a tick-only batch ONLY when something
/// visible changed.
///
/// THIS IS THE WHOLE OF THE IDLE-COST FIX, and it matters exactly when a server is
/// attached. `ply_tick_ms` is 250 ms in that case (a blocked loop would never read
/// the server's stdout), so the loop wakes four times a second forever -- and
/// `App.app` draws on EVERY tick, which meant four full frames a second of
/// re-lexing, re-styling and re-diffing an editor nobody had touched.
///
/// `EditorState.changed_this_frame` is the answer, and it is a comparison rather
/// than a flag because `tick_redraw` sees the state BEFORE the batch folds
/// (`tui.mo`'s `app_ticked` note): the fold stamps `visible_frame` when it moves
/// something, so a tick that produced a diagnostic sees `visible_frame == frame`
/// and draws, while an `lsp_idle` that found nothing waiting leaves the stamp
/// behind and draws nothing.
///
/// A NON-TICK BATCH IS UNAFFECTED: `App.should_draw` checks `has_non_tick` before
/// it consults this predicate, so a keystroke always paints.
def ply_tick_redraw (st : EditorState) : Bool :=
    EditorState.changed_this_frame st

/// `App.app_ticked`'s `reads_input`: the editor always reads stdin. There is no
/// second painter to yield to -- the dialogs are painted by this same loop.
///
/// The `IO` shape is `tui`'s (weaver's version acks an overlay handshake); ply has
/// no such handshake, so the answer is constant.
def ply_reads_input (_st : EditorState) : IO Bool :=
    IO.pure true

/// `App.app_ticked`'s `paints`: this loop always owns the screen, for the same
/// reason. `false` would mean another process is drawing, and nothing in ply does.
def ply_paints (_st : EditorState) : Bool := true

/// `App.tick_ms`: A FRAME CLOCK IS NEEDED ONCE A SERVER IS ATTACHED.
///
/// With no server, a negative timeout is what an editor wants: block until the
/// user types, allocate nothing. With one, the loop is also the thing that reads
/// the server's stdout, and a blocked loop never would -- so a server that
/// published diagnostics while the user sat still would have them sit unread in
/// the pipe forever.
///
/// `ply_tick_ms` is therefore a real (if slow) clock, and `EditorMsg.tick`'s arm
/// does the read with a ZERO-timeout poll first, so an idle frame costs one poll
/// and never blocks the screen. 250 ms is well under a user's patience for a
/// squiggle and far above a keystroke's.
///
/// WHAT THAT CLOCK DOES **NOT** COST ANY MORE: the app is built with
/// `App.app_ticked` (see `ply_tick_redraw`), so an idle tick drains the pipe and
/// paints nothing. Before that, four full frames a second were rendered, styled and
/// diffed for a screen that had not changed.
pub def ply_tick_ms : I64 := 250

// ── Tests ────────────────────────────────────────────────────────────────
//
// A `main`-bearing file is safe in the test sweep: the driver renames the
// program's own `main` out of the way (`codegen/src/test_driver.mo`'s
// `rename_user_main`), so these run and the entry point never does.
//
// The extension table is the one piece of this file that is a DECISION
// rather than glue, so it is pinned here. The rest (argv, the read, the
// loop) is covered by the e2e fixture, which runs the real binary.

#[test]
def test_monad_extension_is_monad : Bool :=
    String.beq (language_for_path "motes/ply/src/main.mo") "monad"

#[test]
def test_other_extensions_are_text : Bool :=
    String.beq (language_for_path "README.md") "text"
        && String.beq (language_for_path "notes") "text"

/// `.mo` must be the EXTENSION, not a substring: a file named `demo`
/// (whose name merely ends in those letters) is not Monad source, and
/// neither is a bare `mo` (an extension needs its dot).
#[test]
def test_extension_must_be_the_suffix : Bool :=
    String.beq (language_for_path "demo") "text"
        && String.beq (language_for_path "/tmp/mo") "text"
        && String.beq (language_for_path "/tmp/a.mo") "monad"

/// The opened document carries the path it came from -- what `Space w`
/// writes to and what the status line shows.
#[test]
def test_opened_doc_keeps_its_path : Bool :=
    match Document.path_of (opened_doc "/tmp/a.mo" "x") {
        Option.some p => String.beq p "/tmp/a.mo",
        Option.none => false
    }
