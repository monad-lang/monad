/// `providers.toml` -- weaver's provider table as a file, so a user can
/// add a provider without a new weaver build. `providers.mo` owns the
/// table's TYPE and its built-in defaults and stays pure; this module is
/// the IO half: load, merge, seed, render.
///
/// Two files, in the same resolution order the settings use:
/// `~/.weaver/providers.toml` (the user's, seeded on first run) under
/// `.weaver/providers.toml` (the project's, read only once the project
/// is trusted -- a provider table can name a host, so it is project
/// input like `AGENTS.md`).
///
/// **The file is authoritative.** Once `~/.weaver/providers.toml`
/// exists, the built-ins in `providers.mo` are NOT merged in: deleting
/// an entry from the file has to mean the provider is gone, and a
/// silent fallback to the code table would make `ollama` impossible to
/// remove. The built-ins are used only when no file exists at all --
/// which is also what gets written on first run, so the two agree.
///
/// A malformed entry drops ITSELF (with a warning naming the entry), not
/// the file: an interactive tool must start over a config typo, the same
/// contract `settings.mo` already states.
use toml::toml {
    Toml.Value, Toml.ParseError, Toml.parse, Toml.get_string, Toml.get_integer,
    Toml.get_boolean, Toml.get_table, Toml.table_get, Toml.make_string, Toml.make_integer,
    Toml.make_table, Toml.to_string,
}
use shuttle::provider {Wire}
use weaver::providers {ProviderSpec, Providers.defaults, Providers.default_table, Providers.table_of, Providers.find}
use weaver::error {WeaverError}
use weaver::key_source {KeyBackend}
use std::io {IO.get_env, IO.read_file, IO.write_file, IO.file_exists}
use std::stream {StreamError, StreamError.is_not_found}
use std::path {Path, Path.of, Path.child}
use std::map {Map, BTreeMap, BTreeMap.to_list}
use std::list {List.intercalate}

/// The table key under which every provider entry lives:
/// `[providers.<name>]`. A top-level table named for the file's whole
/// purpose reads better in a file called `providers.toml` than six
/// sibling tables would, and it leaves room for future file-level keys.
pub def ProviderFile.root_key : String := "providers"

/// Where a provider's key lives in the same file: `[api_keys]`. Kept a
/// separate top-level table (not a field of the provider entry) so a key
/// can be added without touching the entry, and so a whole
/// `providers.toml` can be shared with the keys stripped out.
pub def ProviderFile.keys_key : String := "api_keys"

/// Where the global file lives, and the env var that moves it (tests use
/// it so a run never touches the real `$HOME`).
pub def ProviderFile.global_env : String := "WEAVER_PROVIDERS"

/// The project file, relative to the working directory.
pub def ProviderFile.project_path : String := ".weaver/providers.toml"

/// The global file, relative to `$HOME`.
pub def ProviderFile.global_rel : String := ".weaver/providers.toml"

/// A path from text, `none` when the text is not one (`Path.of` rejects the
/// empty string and nothing else). The boundary for an env var, a `$HOME` or
/// a literal: this module never reaches for the bare constructor, so every
/// `Path` it holds came through the validating one.
def ProviderFile.path_of_option (s : String) : Option Path :=
    match Path.of s {
        Result.err _ => Option.none,
        Result.ok p => Option.some p,
    }

/// The global file's path: `WEAVER_PROVIDERS` wins, else
/// `$HOME/.weaver/providers.toml`, else none (no HOME: nothing to read
/// and nothing to seed -- the built-ins serve the run).
///
/// A `Path`, not a `String`: the value is only ever handed to `IO`, which
/// takes one, so a `String` here would make every caller re-wrap it.
pub def ProviderFile.global_path : IO (Option Path) := do {
    let override <- IO.get_env ProviderFile.global_env;
    match override {
        Option.some p => IO.pure (ProviderFile.path_of_option p),
        Option.none => do {
            let home <- IO.get_env "HOME";
            IO.pure (match home {
                Option.none => Option.none,
                Option.some h => match ProviderFile.path_of_option h {
                    Option.none => Option.none,
                    Option.some hp => Option.some (Path.child hp ProviderFile.global_rel),
                },
            })
        },
    }
}

/// A loaded file: the entries it contributed, and what was wrong with it.
pub struct LoadedProviders {
    specs : List ProviderSpec,
    /// Where this file says keys come from (`key_source.mo`): a top-level
    /// `key_backend` / `key_command`. `none` means the default (`auto`).
    backend : Option KeyBackend,
    /// Did a file actually exist and parse? `resolve` needs this to tell
    /// "no file at all" (fall back to the built-ins) from "a file that
    /// lists nothing" (honour it -- a deleted entry must mean gone).
    present : Bool,
    /// The `[api_keys]` table of this file: provider name -> key. Keys
    /// live HERE rather than in `config.toml` because a provider's
    /// definition and its credential are one concern, and because this
    /// file is the one a user edits to add a provider.
    keys : BTreeMap String String,
    warnings : List WeaverError,
}

pub def LoadedProviders.empty : LoadedProviders := {
    specs := List.empty,
    present := false,
    backend := Option.none,
    keys := BTreeMap.empty,
    warnings := List.empty,
}

/// A file that existed and parsed, even if it listed nothing.
pub def LoadedProviders.of_text (text : String) : LoadedProviders :=
    let l : LoadedProviders := { (ProviderFile.parse text) with present := true } in
    l

// ── rendering ──────────────────────────────────────────────────────────

/// One spec as a TOML table. Optional fields are omitted when absent
/// rather than written as an empty string: an absent `wire` means
/// `openai`, and an absent `preferred_model` means "the API list
/// decides" -- writing `""` would be a third state neither field has.
pub def ProviderFile.spec_table (spec : ProviderSpec) : BTreeMap String Toml.Value :=
    let base : BTreeMap String Toml.Value :=
        Map.insert "base_url" (Toml.make_string spec.base_url) BTreeMap.empty in
    let with_env : BTreeMap String Toml.Value :=
        if String.is_empty spec.api_key_env
        then base
        else Map.insert "api_key_env" (Toml.make_string spec.api_key_env) base in
    let with_wire : BTreeMap String Toml.Value :=
        Map.insert "wire" (Toml.make_string (ProviderFile.wire_text spec.wire)) with_env in
    let with_model : BTreeMap String Toml.Value :=
        match spec.preferred_model {
            Option.none => with_wire,
            Option.some m => Map.insert "preferred_model" (Toml.make_string m) with_wire,
        } in
    let with_window : BTreeMap String Toml.Value :=
        match spec.context_window {
            Option.none => with_model,
            Option.some n => Map.insert "context_window" (Toml.make_integer n) with_model,
        } in
    let with_cap : BTreeMap String Toml.Value :=
        match spec.max_tokens_cap {
            Option.none => with_window,
            Option.some n => Map.insert "max_tokens_cap" (Toml.make_integer n) with_window,
        } in
    with_cap

/// The `[providers]` table for a whole spec list.
pub def ProviderFile.specs_table (specs : List ProviderSpec) : BTreeMap String Toml.Value :=
    let inner : BTreeMap String Toml.Value := ProviderFile.inner_table specs BTreeMap.empty in
    Map.insert ProviderFile.root_key (Toml.make_table inner) BTreeMap.empty

#[partial]
def ProviderFile.inner_table (specs : List ProviderSpec)
    (acc : BTreeMap String Toml.Value) : BTreeMap String Toml.Value :=
    match specs {
        List.empty => acc,
        List.cons s rest => ProviderFile.inner_table rest
            (Map.insert s.name (Toml.make_table (ProviderFile.spec_table s)) acc),
    }

/// One entry rendered as its own `[providers.<name>]` section -- what a
/// single-entry write-back needs, and what the render tests read.
pub def ProviderFile.render_spec_entry (spec : ProviderSpec) : String :=
    Toml.to_string (ProviderFile.specs_table [spec])

/// The document a fresh `providers.toml` gets: every built-in entry,
/// written out in full, so a user can read the shape and edit it rather
/// than being told about a table they cannot see.
pub def ProviderFile.render_defaults : String :=
    String.concat ProviderFile.header (Toml.to_string (ProviderFile.specs_table Providers.defaults))

def ProviderFile.header : String :=
    String.concat "# weaver's providers. THIS FILE IS AUTHORITATIVE: every provider a run\n"
        (String.concat "# may use is listed here, and an entry deleted from this file is gone.\n"
            (String.concat "# It was written once with weaver's built-ins; edit it freely, and use\n"
                (String.concat "# /providers to list what is configured. A project may add its own at\n"
                    (String.concat "# .weaver/providers.toml (read once the project is trusted).\n#\n"
                        (String.concat "# Adding a provider: copy an entry and change name/base_url. Any\n"
                            (String.concat "# OpenAI-compatible host works with the default wire; api_key_env names\n"
                                (String.concat "# the variable holding its key (omit it for a server that wants none).\n#\n"
                                    (String.concat "# Keys: [api_keys] below is the FALLBACK. Prefer the OS keyring\n"
                                        (String.concat "# (key_backend = \"keyring\", written by /providers key <name> <value>), or a\n"
                                            (String.concat "# secrets manager (key_backend = \"command\", key_command = \"op read ...\").\n"
                                                (String.concat "# auto (the default) tries file, then keyring, then api_key_env.\n\n"
                                                    "")))))))))))

// ── parsing ────────────────────────────────────────────────────────────

def ProviderFile.wire_text (w : Wire) : String :=
    match w {
        Wire.openai => "openai",
        Wire.anthropic => "anthropic",
        Wire.mock => "mock",
    }

def ProviderFile.wire_of (s : String) : Option Wire :=
    if s == "openai" then Option.some Wire.openai
    else if s == "anthropic" then Option.some Wire.anthropic
    else if s == "mock" then Option.some Wire.mock
    else Option.none

/// One entry, from its table. `name` comes from the table's KEY, so an
/// entry can never disagree with the name it is filed under.
///
/// A missing `base_url` is the one hard failure: without a host there is
/// nothing to talk to. An unknown `wire` is also fatal for the entry --
/// silently falling back to `openai` would send an Anthropic-shaped
/// request to an Anthropic host. Every other field falls back to its
/// default on a type mismatch, the `settings.mo` contract.
pub def ProviderFile.spec_of (name : String) (tbl : BTreeMap String Toml.Value) : Result String ProviderSpec :=
    match ProviderFile.str_at "base_url" tbl {
        Option.none => Result.err (String.concat "provider " (String.concat name " has no base_url")),
        Option.some base_url => ProviderFile.wire_step name base_url tbl,
    }

def ProviderFile.wire_step (name : String) (base_url : String)
    (tbl : BTreeMap String Toml.Value) : Result String ProviderSpec :=
    match ProviderFile.str_at "wire" tbl {
        Option.none => Result.ok (ProviderFile.spec_mk name base_url Wire.openai tbl),
        Option.some w => match ProviderFile.wire_of w {
            Option.none => Result.err (String.concat "provider " (String.concat name
                (String.concat " has an unknown wire: " (String.concat w " (openai | anthropic | mock)")))),
            Option.some wire => Result.ok (ProviderFile.spec_mk name base_url wire tbl),
        },
    }

def ProviderFile.spec_mk (name : String) (base_url : String) (wire : Wire)
    (tbl : BTreeMap String Toml.Value) : ProviderSpec :=
    let env : String := match ProviderFile.str_at "api_key_env" tbl { Option.some s => s, Option.none => "" } in
    let thinking : Bool := match ProviderFile.bool_at "thinking" tbl { Option.some b => b, Option.none => false } in
    let spec : ProviderSpec := {
        name := name,
        base_url := base_url,
        api_key_env := env,
        wire := wire,
        preferred_model := ProviderFile.str_at "preferred_model" tbl,
        model_hint := ProviderFile.str_at "model_hint" tbl,
        context_window := ProviderFile.int_at "context_window" tbl,
        max_tokens_cap := ProviderFile.int_at "max_tokens_cap" tbl,
        legacy_max_tokens_cap := ProviderFile.int_at "legacy_max_tokens_cap" tbl,
        thinking := thinking,
    } in
    spec

pub def ProviderFile.str_at (key : String) (tbl : BTreeMap String Toml.Value) : Option String :=
    match Toml.table_get key tbl {
        Option.none => Option.none,
        Option.some v => match Toml.get_string v {
            Result.ok s => if String.is_empty s then Option.none else Option.some s,
            Result.err _ => Option.none,
        },
    }

pub def ProviderFile.int_at (key : String) (tbl : BTreeMap String Toml.Value) : Option I64 :=
    match Toml.table_get key tbl {
        Option.none => Option.none,
        Option.some v => match Toml.get_integer v {
            Result.ok n => Option.some n,
            Result.err _ => Option.none,
        },
    }

pub def ProviderFile.bool_at (key : String) (tbl : BTreeMap String Toml.Value) : Option Bool :=
    match Toml.table_get key tbl {
        Option.none => Option.none,
        Option.some v => match Toml.get_boolean v {
            Result.ok b => Option.some b,
            Result.err _ => Option.none,
        },
    }

/// Every entry of the `[providers]` table, in key order, each one either
/// a spec or a warning naming what was wrong with it.
#[partial]
pub def ProviderFile.entries_of (items : List (Pair String Toml.Value))
    (specs : List ProviderSpec) (warnings : List WeaverError)
    (keys : BTreeMap String String) (backend : Option KeyBackend) : LoadedProviders :=
    match items {
        List.empty => ProviderFile.loaded_of specs warnings keys backend,
        List.cons kv rest =>
            match kv {
                Pair.pair name value => match ProviderFile.entry_of name value {
                    Pair.pair spec_opt warn_opt =>
                        ProviderFile.entries_of rest
                            (ProviderFile.add_spec spec_opt specs)
                            (ProviderFile.add_warning warn_opt warnings)
                            keys backend,
                },
            },
    }

def ProviderFile.loaded_of (specs : List ProviderSpec) (warnings : List WeaverError)
    (keys : BTreeMap String String) (backend : Option KeyBackend) : LoadedProviders :=
    let l : LoadedProviders := {
        specs := List.reverse specs,
        present := true,
        backend := backend,
        keys := keys,
        warnings := List.reverse warnings,
    } in
    l

def ProviderFile.add_spec (s : Option ProviderSpec) (acc : List ProviderSpec) : List ProviderSpec :=
    match s { Option.some spec => List.cons spec acc, Option.none => acc }

def ProviderFile.add_warning (w : Option WeaverError) (acc : List WeaverError) : List WeaverError :=
    match w { Option.some e => List.cons e acc, Option.none => acc }

/// One `[providers.<name>]` value: a table yields a spec, anything else
/// (or a malformed table) yields a warning.
def ProviderFile.entry_of (name : String) (v : Toml.Value) : Pair (Option ProviderSpec) (Option WeaverError) :=
    match Toml.get_table v {
        Result.err _ => Pair.pair Option.none (Option.some (ProviderFile.entry_warning name "is not a table")),
        Result.ok tbl => match ProviderFile.spec_of name tbl {
            Result.err e => Pair.pair Option.none (Option.some (ProviderFile.entry_warning name e)),
            Result.ok spec => Pair.pair (Option.some spec) Option.none,
        },
    }

/// A dropped entry's warning. `settings`-tagged so the existing startup
/// path renders it without a new variant -- a provider file IS a
/// settings file, and the variant's own classification (recoverable,
/// the run continues) is exactly right for it.
def ProviderFile.entry_warning (name : String) (why : String) : WeaverError :=
    WeaverError.settings (String.concat "providers.toml: " (String.concat name (String.concat ": " why)))

/// The pure half of loading one document: the specs it contributes and
/// the warnings for whatever it got wrong.
pub def ProviderFile.parse (text : String) : LoadedProviders :=
    match Toml.parse text {
        Result.err e => ProviderFile.parse_failed e,
        Result.ok root =>
            let keys : BTreeMap String String := ProviderFile.keys_of (ProviderFile.keys_table root) in
            let backend : Option KeyBackend := ProviderFile.backend_of root in
            match Toml.table_get ProviderFile.root_key root {
                Option.none => ProviderFile.keys_only keys backend,
                Option.some v => match Toml.get_table v {
                    Result.err _ => ProviderFile.keys_only keys backend,
                    Result.ok tbl => ProviderFile.entries_of (BTreeMap.to_list tbl) List.empty List.empty keys backend,
                },
            },
    }

/// `key_backend` / `key_command`: a malformed pair contributes a warning
/// naming the file, never a refused start.
def ProviderFile.backend_of (root : BTreeMap String Toml.Value) : Option KeyBackend :=
    match ProviderFile.str_at "key_backend" root {
        Option.none => Option.none,
        Option.some name => match KeyBackend.parse name (ProviderFile.str_at "key_command" root) {
            Result.err _ => Option.none,
            Result.ok b => Option.some b,
        },
    }

/// The `key_backend` error, when there is one, so a bad value is REPORTED
/// rather than silently ignored (which would look like "auto").
pub def ProviderFile.backend_warning (text : String) : Option WeaverError :=
    match Toml.parse text {
        Result.err _ => Option.none,
        Result.ok root => match ProviderFile.str_at "key_backend" root {
            Option.none => Option.none,
            Option.some name => match KeyBackend.parse name (ProviderFile.str_at "key_command" root) {
                Result.ok _ => Option.none,
                Result.err e => Option.some (WeaverError.settings (String.concat "providers.toml: " e)),
            },
        },
    }

def ProviderFile.keys_only (keys : BTreeMap String String) (backend : Option KeyBackend) : LoadedProviders :=
    let l : LoadedProviders := {
        specs := List.empty,
        present := true,
        backend := backend,
        keys := keys,
        warnings := List.empty,
    } in
    l

/// The `[api_keys]` table, when the document has one.
def ProviderFile.keys_table (root : BTreeMap String Toml.Value) : Option (BTreeMap String Toml.Value) :=
    match Toml.table_get ProviderFile.keys_key root {
        Option.none => Option.none,
        Option.some v => match Toml.get_table v { Result.ok t => Option.some t, Result.err _ => Option.none },
    }

/// `[api_keys]`: any non-empty string is a key. An empty value says
/// nothing and stays unsaid -- an empty bearer header is worse than no
/// key at all.
def ProviderFile.keys_of (t : Option (BTreeMap String Toml.Value)) : BTreeMap String String :=
    match t {
        Option.none => BTreeMap.empty,
        Option.some tbl => ProviderFile.add_keys (BTreeMap.to_list tbl) BTreeMap.empty,
    }

#[partial]
def ProviderFile.add_keys (items : List (Pair String Toml.Value))
    (acc : BTreeMap String String) : BTreeMap String String :=
    match items {
        List.empty => acc,
        List.cons kv rest =>
            match kv {
                Pair.pair name v => ProviderFile.add_keys rest (ProviderFile.add_key acc name v),
            },
    }

/// An empty value says nothing (an empty bearer header is worse than no
/// key at all), and a non-string is not a key.
def ProviderFile.add_key (acc : BTreeMap String String) (name : String) (v : Toml.Value) : BTreeMap String String :=
    match Toml.get_string v {
        Result.err _ => acc,
        Result.ok s => if String.is_empty s then acc else Map.insert name s acc,
    }

def ProviderFile.parse_failed (e : Toml.ParseError) : LoadedProviders :=
    let w : WeaverError := WeaverError.settings
        (String.concat "providers.toml: could not parse: " (ProviderFile.error_show e)) in
    let l : LoadedProviders := {
        specs := List.empty,
        present := false,
        backend := Option.none,
        keys := BTreeMap.empty,
        warnings := [w],
    } in
    l

def ProviderFile.error_show (e : Toml.ParseError) : String :=
    match e {
        Toml.ParseError.expected x f => String.concat "expected " (String.concat x (String.concat ", found " f)),
        Toml.ParseError.generic s => s,
    }

// ── loading ────────────────────────────────────────────────────────────

/// One file: an absent path contributes nothing and says nothing; an
/// unreadable one warns; a readable one contributes its entries.
pub def ProviderFile.load_at (path : Path) : IO LoadedProviders := do {
    let exists <- IO.file_exists path;
    if Bool.not exists
    then IO.pure LoadedProviders.empty
    else do {
        let r <- IO.read_file path;
        match r {
            Result.err e =>
                if StreamError.is_not_found e
                then IO.pure LoadedProviders.empty
                else IO.pure (ProviderFile.read_failed path e),
            Result.ok text => IO.pure (LoadedProviders.of_text text),
        }
    }
}

def ProviderFile.read_failed (path : Path) (e : StreamError) : LoadedProviders :=
    let w : WeaverError := WeaverError.settings (String.concat "could not read "
        (String.concat (Path.to_string path) (String.concat ": " e.message))) in
    let l : LoadedProviders := {
        specs := List.empty,
        present := false,
        backend := Option.none,
        keys := BTreeMap.empty,
        warnings := [w],
    } in
    l

/// The global file, seeded when absent. Seeding is best-effort: a
/// failure to write is a warning and the built-ins still serve the run,
/// because refusing to start over an unwritable `$HOME` would be worse
/// than a config file the user can create later by hand.
pub def ProviderFile.load_global : IO LoadedProviders := do {
    let path_opt <- ProviderFile.global_path;
    match path_opt {
        Option.none => IO.pure LoadedProviders.empty,
        Option.some path => ProviderFile.load_or_seed path,
    }
}

def ProviderFile.load_or_seed (path : Path) : IO LoadedProviders := do {
    let exists <- IO.file_exists path;
    if exists
    then ProviderFile.load_at path
    else do {
        let r <- IO.write_file path ProviderFile.render_defaults;
        match r {
            Result.err _ => IO.pure (ProviderFile.seed_failed path),
            Result.ok _ => IO.pure LoadedProviders.empty,
        }
    }
}

/// A failed seed warns once; it does NOT contribute the defaults as
/// specs, because a caller that then merged them would behave
/// differently from one that did not. The caller falls back to
/// `Providers.default_table` when the whole load yields nothing.
def ProviderFile.seed_failed (path : Path) : LoadedProviders :=
    let w : WeaverError := WeaverError.settings (String.concat "could not write "
        (String.concat (Path.to_string path)
            " (its directory may not exist); using weaver's built-in providers")) in
    let l : LoadedProviders := {
        specs := List.empty,
        present := false,
        backend := Option.none,
        keys := BTreeMap.empty,
        warnings := [w],
    } in
    l

/// The project file. Read by the caller only once the project is
/// trusted, exactly like `.weaver/config.toml`.
pub def ProviderFile.load_project : IO LoadedProviders :=
    match ProviderFile.path_of_option ProviderFile.project_path {
        Option.none => IO.pure LoadedProviders.empty,
        Option.some p => ProviderFile.load_at p,
    }

// ── resolution ─────────────────────────────────────────────────────────

/// The table a run uses: the global entries over the project's, keyed by
/// name. The project wins a shared name -- it is the narrower, more
/// deliberate scope, the same rule `Settings.merge` applies.
///
/// `base` is the fallback used only when NEITHER file existed (the
/// built-in table). A file that exists but is empty is a deliberate
/// "no providers", and is honoured as such.
pub def ProviderFile.resolve (base : BTreeMap String ProviderSpec) (global : LoadedProviders)
    (project : LoadedProviders) : BTreeMap String ProviderSpec :=
    if Bool.and (Bool.not global.present) (Bool.not project.present)
    then base
    else Providers.table_of (List.append global.specs project.specs) BTreeMap.empty

/// Both files' warnings, in load order (global then project).
pub def ProviderFile.warnings (global : LoadedProviders) (project : LoadedProviders) : List WeaverError :=
    List.append global.warnings project.warnings

/// The loaded table and its warnings, as one value -- what `main` threads
/// into the plan.
pub struct ProviderTable {
    table : BTreeMap String ProviderSpec,
    /// The resolved key backend (the project file wins).
    backend : KeyBackend,
    /// The merged `[api_keys]` table: the direct key a provider's config
    /// gets, which then beats its env var at send time. The project file
    /// wins a shared name, like every other settings value.
    keys : BTreeMap String String,
    warnings : List WeaverError,
}

/// The whole load with the project file gated on trust: the shape
/// `main` needs, since the trust decision precedes reading project input.
pub def ProviderFile.load_trusted (trusted : Bool) : IO ProviderTable := do {
    let global <- ProviderFile.load_global;
    let project <- if trusted then ProviderFile.load_project else IO.pure LoadedProviders.empty;
    IO.pure (ProviderTable.mk (ProviderFile.resolve Providers.default_table global project)
        (ProviderFile.pick_backend global project)
        (ProviderFile.merge_keys global project)
        (ProviderFile.warnings global project))
}

/// The backend: the project file's choice when it made one, else the
/// global file's, else `auto`.
pub def ProviderFile.pick_backend (global : LoadedProviders) (project : LoadedProviders) : KeyBackend :=
    match project.backend {
        Option.some b => b,
        Option.none => match global.backend {
            Option.some b => b,
            Option.none => KeyBackend.default,
        },
    }

/// The merged `[api_keys]` tables: the project wins a shared name.
pub def ProviderFile.merge_keys (global : LoadedProviders) (project : LoadedProviders) : BTreeMap String String :=
    ProviderFile.put_keys (BTreeMap.to_list project.keys) global.keys

#[partial]
def ProviderFile.put_keys (items : List (Pair String String)) (acc : BTreeMap String String) : BTreeMap String String :=
    match items {
        List.empty => acc,
        List.cons kv rest =>
            match kv {
                Pair.pair name v => ProviderFile.put_keys rest (Map.insert name v acc),
            },
    }

pub def ProviderFile.load : IO ProviderTable := do {
    let global <- ProviderFile.load_global;
    let project <- ProviderFile.load_project;
    // Built through the constructor, not a struct literal: an annotated
    // literal (`let t : T := { ... } in`) inside an IO do-block is a PARSE
    // error self-hosted -- `expected '(' at <the do>`. AGENTS.md's advice
    // ("bind to an annotated local first") is precisely the failing shape;
    // the constructor and a pure helper def both work.
    IO.pure (ProviderTable.mk (ProviderFile.resolve Providers.default_table global project)
        (ProviderFile.pick_backend global project)
        (ProviderFile.merge_keys global project)
        (ProviderFile.warnings global project))
}

// ── rendering the table for `/providers` ───────────────────────────────

/// The table's entries as `/providers` renders them: one line per
/// provider, naming the host, the wire and the key variable, but NEVER a
/// key value (there is none here to leak -- the table holds an env var
/// NAME, which is exactly the point).
pub def ProviderFile.render_table (table : BTreeMap String ProviderSpec) : String :=
    let lines : List String := List.map ProviderFile.render_spec (BTreeMap.to_list table) in
    String.concat "providers: " (String.concat (I64.to_string (List.length lines))
        (String.concat "\n" (List.intercalate "\n" lines)))

def ProviderFile.render_spec (kv : Pair String ProviderSpec) : String :=
    match kv {
        Pair.pair name spec =>
            let key_part : String :=
                if String.is_empty spec.api_key_env
                then "no key"
                else String.concat "key " spec.api_key_env in
            let model_part : String :=
                match spec.preferred_model {
                    Option.none => "model: ask the API",
                    Option.some m => String.concat "model " m,
                } in
            String.concat "  " (String.concat name (String.concat "  " (String.concat spec.base_url
                (String.concat "  " (String.concat (ProviderFile.wire_text spec.wire)
                    (String.concat "  " (String.concat key_part (String.concat "  " model_part))))))))
    }

/// The specs of a table, in key order -- what a re-render writes back,
/// and what a test walks when it wants every entry.
pub def ProviderFile.specs_of (table : BTreeMap String ProviderSpec) : List ProviderSpec :=
    List.map spec_value (BTreeMap.to_list table)

def spec_value (kv : Pair String ProviderSpec) : ProviderSpec :=
    match kv { Pair.pair _ s => s }
