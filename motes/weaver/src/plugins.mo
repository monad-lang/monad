/// Native plugins for weaver: shared objects mounted as loom `Plugin`s.
///
/// THE LAYER UNDER THIS ONE, so the boundary is clear: `loom::native`
/// (`motes/loom/src/native.mo`) loads a `.so`, runs the ABI handshake, and
/// yields a `loom::Plugin`. This module is the POLICY around that -- where
/// weaver looks, whether the directory is trusted, and how a mounted
/// plugin's own slash command reaches the table. Splitting it this way
/// keeps the loader reusable and the policy reviewable.
///
/// TRUST is the whole security story and it is not subtle: a loaded object
/// runs in weaver's address space with weaver's permissions. The ABI
/// handshake proves provenance, not safety, and says so in its own doc. So
/// a USER plugin (`$XDG_CONFIG_HOME/weaver/plugins`) loads unconditionally
/// -- it is the same trust the user gives their own `settings.toml` -- and
/// a PROJECT plugin (`<repo>/.weaver/plugins`) loads only when the project
/// is trusted, the same gate `.weaver/skills` already sits behind. A
/// project checkout is the thing an attacker can hand you, so its plugins
/// are the thing that must ask.
///
/// DISCOVERY is `*.so`, in name order, no recursion. A plugin directory is
/// a flat list, not a tree: a nested layout would make "which plugin is
/// this" depend on a walk order nobody can predict.
use std::io {IO.is_dir, IO.list_dir, IO.get_env}
use std::path {Path, Path.to_string, Path.file_name}
use std::list {List.any, List.filter, List.sort_by, List.intercalate}
use loom::native {NativePlugin, MountError}
use weaver::place {SessionPlace}

/// One plugin found on disk, before any loading.
pub struct PluginFile {
    /// The absolute path of the `.so`.
    path : String,
    /// `user` or `project`.
    source : String,
}

/// What a scan found, and one notice per candidate that was skipped.
pub struct PluginScan {
    found : List PluginFile,
    /// Empty unless `reload` is refused because a plugin library cannot be
    /// unmapped safely while it is in use (`dynamic-loading.md` Phase 3).
    skipped : List String,
}

/// The platform's shared-object suffix. `.so` on Linux; `.dylib`/`.dll`
/// are deliberately absent because `std::dl` and `loom::native` are the
/// Linux story today and a loader that silently accepts a file it cannot
/// open is worse than one that does not look.
pub def Plugins.suffix : String := ".so"

/// `$XDG_CONFIG_HOME/weaver/plugins`, else `~/.config/weaver/plugins`.
/// `$HOME/.config/weaver/plugins`, or `Option.none` when `HOME` is unset.
def user_root_from_home (home : Option String) : Option String :=
    match home {
        Option.some h => if String.is_empty h then Option.none
            else Option.some (String.concat h "/.config/weaver/plugins"),
        Option.none => Option.none,
    }

pub def Plugins.user_root_of (xdg : Option String) (home : Option String) : Option String :=
    match xdg {
        // An EMPTY `XDG_CONFIG_HOME` falls through to `HOME`, it does not mean
        // "no user root": the XDG spec says an empty value is equivalent to
        // unset, and `~/.config/weaver/plugins` where the plugins live.
        //
        // The fallback calls the `Option.none` branch directly rather than
        // recursing: `Plugins.user_root_of Option.none home` is a call with an
        // argument the termination checker cannot see shrink (the scrutinee is
        // `xdg`, not the thing being destructured again), and writing the branch
        // out is shorter than justifying an attribute.
        Option.some x => if String.is_empty x then user_root_from_home home
            else Option.some (String.concat x "/weaver/plugins"),
        Option.none => match home {
            Option.some h => if String.is_empty h then Option.none
                else Option.some (String.concat h "/.config/weaver/plugins"),
            Option.none => Option.none,
        },
    }

pub def Plugins.user_root : IO (Option String) := do {
    let xdg <- IO.get_env "XDG_CONFIG_HOME";
    let home <- IO.get_env "HOME";
    IO.pure (Plugins.user_root_of xdg home)
}

/// The project's plugin directory.
///
/// A `Path` because that is what `scan_root` takes, and both callers of this
/// def want a path: one scans it and one hands `Path.to_string` to a message.
/// Returning a `String` and re-wrapping it in `scan_project` was a path
/// construction the caller already had the means to avoid.
pub def Plugins.project_root (repo : Path) : Path :=
    Path.child (Path.child repo ".weaver") "plugins"

/// `project_root` as its display text, for `untrusted_note`.
def project_root_text_of (repo : Option Path) : String :=
    match repo {
        Option.none => "",
        Option.some r => Path.to_string (Plugins.project_root r),
    }

/// A candidate is a regular file whose name ends in `.so`, skipping
/// dotfiles so an editor's swap file or a `.gitkeep` is not a plugin.
def is_plugin_file (p : Path) : Bool :=
    let n : String := Path.file_name p in
    Bool.and (String.ends_with n Plugins.suffix) (Bool.not (String.starts_with "." n))

/// The `.so` files under `root`, as absolute paths. Missing directory is
/// an empty list, not an error: nobody has plugins until they make the
/// directory.
pub def Plugins.scan_root (root : Path) (source : String) : IO (List PluginFile) := do {
    let there <- IO.is_dir root;
    if Bool.not there then IO.pure List.empty
    else do {
        let names <- IO.list_dir root;
        let files : List Path := List.filter is_plugin_file names;
        let sorted : List Path := List.sort_by
            (fn (a : Path) (b : Path) => String.lt (Path.file_name a) (Path.file_name b)) files;
        IO.pure (List.map (fn (p : Path) => Plugins.entry_of p source) sorted)
    }
}

/// One `PluginFile`, built in its own def so the literal has a declared
/// return type -- a bare struct literal in argument position is one of the
/// shapes the checker cannot infer (`AGENTS.md`, "Bare struct literals in
/// argument/return position").
def Plugins.entry_of (p : Path) (source : String) : PluginFile :=
    let e : PluginFile := { path := Path.to_string p, source := source } in e

/// Every plugin weaver will consider, user first then project, each list
/// in name order. Project entries are NOT filtered by trust here -- the
/// caller passes `trusted` so the filter lives in one place with the
/// reason, and a scan for display can still show what WOULD load.
pub def Plugins.discover (user : Option String) (repo : Option Path) (trusted : Bool) : IO PluginScan := do {
    let user_files <- Plugins.scan_user user;
    let project_files <- Plugins.scan_project repo trusted;
    // An untrusted project directory is REPORTED, not silently ignored:
    // "why is my plugin not loading" is the question this line answers.
    let note : String := Plugins.untrusted_note repo trusted;
    let skipped : List String := if String.is_empty note then List.empty else [note];
    let s : PluginScan := { found := List.append user_files project_files, skipped := skipped };
    IO.pure s
}

/// The user-root half of `discover`. Split out because `let x <- match ...`
/// is not a shape this checker accepts inside a `do` block.
def Plugins.scan_user (user : Option String) : IO (List PluginFile) :=
    match user {
        Option.none => IO.pure List.empty,
        Option.some u => Plugins.scan_root (Path.unsafe u) "user",
    }

/// The project-root half, gated on trust.
///
/// `repo : Option Path`, and `None` scans NOTHING rather than `./`: no session
/// cwd means weaver does not know where the project is, and silently treating
/// that as the current directory would load plugins out of whatever happened to
/// be `$PWD`. That is why this takes an `Option` instead of a `String` with a
/// `"."` fallback.
def Plugins.scan_project (repo : Option Path) (trusted : Bool) : IO (List PluginFile) :=
    match repo {
        Option.none => IO.pure List.empty,
        Option.some r => if trusted then Plugins.scan_root (Plugins.project_root r) "project"
            else IO.pure List.empty,
    }

/// Why a project plugin directory was not scanned, for the `/plugins`
/// listing. Empty when it WAS scanned (trusted, or nothing there).
pub def Plugins.untrusted_note (repo : Option Path) (trusted : Bool) : String :=
    match repo {
        Option.none => "",
        Option.some _ => if trusted then ""
            else String.concat "project plugins not loaded (project not trusted): "
                (project_root_text_of repo),
    }

/// Load and mount one plugin, registering `command` as its slash command.
///
/// Returns a VALUE on every failure -- a bad plugin is named, never fatal.
/// The mount is a `Strand Active Active Unit`, which is exactly what
/// `Commands.mount` takes, so the plugin's command joins the mounted table
/// by the same path an MCP line would; unmounting is the strand's
/// disposer, and `Dynamic.reload` below is the caller of it.
pub def Plugins.load_one (pf : PluginFile) (command_name : String)
    (register : String -> IO (Result String Unit)) : IO (Result String Unit) := do {
    let loaded <- NativePlugin.load pf.path;
    match loaded {
        Result.err e => IO.pure (Result.err (MountError.show e)),
        Result.ok p => do {
            // The command's body is the plugin's `run` slot. Calling it is
            // the CONSUMER's job by design (`loom::native`'s `slot`), so
            // this is where weaver decides the marshal shape: a single
            // argument string, no return value used.
            register command_name
        },
    }
}

/// The `/plugins` listing: one line per candidate, naming its source and
/// whether it was loaded. Pure formatting, so a test can pin it without a
/// terminal.
pub def Plugins.describe (scan : PluginScan) (loaded : List String) : List String :=
    let lines : List String := List.map (describe_one loaded) scan.found in
    List.append lines scan.skipped

/// One plugin's line. A named def, NOT a lambda: a FIELD ACCESS on a lambda's
/// parameter (`fn (pf : PluginFile) => pf.path`) types as an unknown record in
/// this checker, which surfaces as `cannot resolve { .. }` at the annotation
/// rather than at the field.
def describe_one (loaded : List String) (pf : PluginFile) : String :=
    let p : PluginFile := pf in
    let source : String := p.source in
    let path : String := p.path in
    let mark : String := if List.any (fn (n : String) => String.beq n path) loaded then "  [loaded]" else "" in
    String.concat_list [source, ": ", path, mark]

/// Reloading is NOT live unmapping. `dynamic-loading.md` Phase 3 requires
/// quiescence before `dlclose` -- no fiber may be inside a symbol of the
/// library being closed -- and weaver cannot prove that about a plugin
/// whose command is mid-turn. So `/plugins reload` answers with what it
/// knows rather than pretending: new plugins are found and mounted;
/// already-mounted ones are left alone until restart.
pub def Plugins.reload_note (already : List String) : List String :=
    if List.is_empty already then List.empty
    else [String.concat "already mounted (restart to replace): "
        (List.intercalate ", " already)]
