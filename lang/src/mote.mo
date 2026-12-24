/// Mote manifests, read by the self-hosted compiler.
///
/// A mote is Monad's unit of distribution (`plans/packaging/
/// package-system.md`): a directory with a `mote.toml` and a `src/` tree.
/// This module answers the two questions module resolution asks -- which
/// mote does this file belong to, and which motes did that mote declare --
/// so that `use` can be checked against the manifest rather than against
/// whatever happens to exist on disk.
///
/// Built on `lang.toml`'s parser, following `lang/src/toml.mo`'s own
/// pattern: own types, own glue over `Toml.parse`, no shared
/// serialize/deserialize class machinery.

use std::list {List.contains_by, List.filter, List.filter_map, List.intercalate}
use lib::features {DepPolicy}
use toml::toml {
    Toml.Value, Toml.parse, Toml.table_get, Toml.array_at, array, integer, string, table,
}
use lang::types {AffineMode, AttrArg, Attribute, TerminationMode, id, show_identifier}
use lang::lock {Lock.read, LockRead, Lockfile, LockedMote}
use std::sha256 {Sha256.hash}
use std::io {}
use std::map {BTreeMap, BTreeMap.to_list}
use init::view {View, View.read}
use std::process {exec_cmd, process_id}
use std::stream {StreamError, StreamError.is_not_found}

/// What resolution needs from a `mote.toml`: who this mote is, where it
/// lives, and what it declared. `[dependencies]` and `[dev-dependencies]`
/// are merged here -- the distinction is about which TARGETS may use an
/// edge, and this corpus has no lib/test target split to enforce it
/// against yet (`init/src/tests.mo` is an ordinary module). Merging keeps
/// `init` pure in its manifest, which is the part that documents intent.
pub struct MoteManifest {
    name : String,
    /// `[mote] version`, or `""` when the manifest declares none. A git or
    /// registry dependency's `mote.lock` entry needs it (`package-system`
    /// §2b), and the lock is written from the DEPENDENCY's own manifest,
    /// so this has to be readable rather than assumed.
    version : String,
    /// The mote's directory as a `Path`. The working directory is spelled
    /// `.` -- an empty `Path` is never constructed -- and every join from it
    /// goes through `Path.child_under`, which keeps the spellings this walk
    /// has always produced (`src/lib.mo`, never `./src/lib.mo`).
    dir : Path,
    deps : List String,
    /// Where each declared dependency COMES FROM: the parsed source of
    /// every `[dependencies]`/`[dev-dependencies]` entry that names one
    /// (`path`, `git`, or a registry version). An entry naming none -- an
    /// empty table, or `workspace = true` before inheritance resolves it
    /// -- is declared but has no entry here; an entry that is malformed
    /// has its error in `dep_errors` instead.
    deps_full : List (Pair String Dependency),
    /// `(name, message)` for each dependency entry that cannot be read as
    /// a source: `path` and `git` together, more than one of `tag`/
    /// `branch`/`rev`, a git-only key without `git`, or a non-string value.
    /// The parse is pure and stays total, so the error is carried rather
    /// than failing the whole manifest; `validate_module_deps`
    /// (lang/module.mo) reports it when a `use` reaches that dependency.
    dep_errors : List (Pair String String),
    /// Where each declared dependency LIVES: `(name, dir)` pairs, computed
    /// from `deps_full`. A `path` dependency's `dir` is its `path` joined
    /// onto this mote's own `dir`, so it is usable as a path exactly as
    /// stored. Any other source is ABSENT from this list -- a git
    /// dependency until its checkout is resolved, a registry one until a
    /// registry exists -- which resolution reads as "declared, but not
    /// located": the name still satisfies `declares` (so a `use` on it is
    /// legal), it just has no directory to resolve into. There is no
    /// sentinel directory, because an empty `Path` is never constructed.
    ///
    /// Without this, a dependency resolved purely by the NAME convention
    /// (`mote_relative_file`: the mote's directory is its name, at the
    /// working directory), which is only true from a checkout root. This
    /// is what `resolve_module_file` consults on its miss path, and it is
    /// what makes resolution key off the mote root rather than the CWD.
    dep_dirs : List (Pair String Path),
    /// `[features]` entries, in manifest order.
    features : List (Pair String (List String)),
    /// Optional/feature policy for each `[dependencies]`, `[dev-dependencies]`
    /// and `[script-dependencies]` entry, keyed by dependency name.
    dep_policies : List (Pair String DepPolicy),
    /// C libraries this mote links against, from `[link] libs = [...]`.
    /// A LINK-time property of the package, not of any one declaration:
    /// which C functions a module calls is `#[extern "c"]`'s business,
    /// but what the linker is handed is the mote's, the same way Cargo
    /// keeps `-l` flags out of `extern "C"` blocks.
    link_libs : List String,
    /// pkg-config packages that say WHERE `link_libs` live, from
    /// `[link] pkg-config = [...]`. `llvm.link`'s `link_ir` asks
    /// `pkg-config --libs-only-L` for these and passes the `-L` flags
    /// itself, so a mote's link does not depend on the caller's
    /// environment happening to carry the right search path. The names in
    /// `link_libs` still supply the `-l` flags.
    link_pkgs : List String,
    /// Where this mote's library root would be: `[lib] path`, else the
    /// conventional `src/lib.mo`. `none` only for an inline mote, which has
    /// no `src/` tree at all.
    ///
    /// A PATH, not a promise that the file is there: `manifest_of_table` is
    /// pure and cannot probe the filesystem. Whether it exists is
    /// `gate_mote_targets`' question (lang/module.mo).
    lib_path : Option Path,
    /// This mote's runnable scripts, from `[[script]]`. A script is a
    /// single source file built with this mote's dependency closure and run
    /// by name (`monad script <name>` / `monad s <name>`). A virtual
    /// workspace root may declare them too; see `Mote.scripts_at_path`.
    scripts : List ScriptTarget,
    /// This mote's declared ASSETS, from `[[asset]]`. Content that is
    /// neither compiled nor authored here -- the web profile's generated
    /// JavaScript, a fetched font -- declared so the store can address it
    /// by its inputs instead of by its bytes.
    assets : List AssetTarget,
    /// This mote's binary targets, from `[[bin]]` (or the legacy singular
    /// `[bin]` spelling, which means the same thing here). Empty only for an
    /// inline mote, whose own file IS its binary.
    ///
    /// A manifest with no bin table at all still gets exactly ONE target --
    /// the conventional `src/main.mo`, named after the mote -- so
    /// `monad build <mote>` works without a manifest edit. Whether that file
    /// exists is what `build_target` checks before building it, which is what
    /// keeps a default from becoming an invention.
    bins : List BinTarget,
    /// `[mote] targets = [...]`: the build PROFILES this mote's side effects
    /// are implemented for (`"web"` for the browser boundary). Informational
    /// only -- availability is enforced per extern/native at codegen
    /// (`validate_native_target_availability`), not per mote, because a
    /// mote's pure parts (an ABI spec, a generator) must stay usable on
    /// every target. Do not confuse it with `Mote.target_roots`, which is
    /// about SOURCE files.
    targets : List String,
    /// Names whose dependency entry said `workspace = true`. Recorded even
    /// after resolution so a driver can explain where an inherited edge came
    /// from; empty for an ordinary manifest.
    inherited : List String,
    /// The workspace root whose `[workspace.dependencies]` resolved
    /// `inherited`, when one was used. `with_locked_dirs` reads that root's
    /// `mote.lock` rather than this mote's own.
    workspace_root : Option Path,
}

/// A workspace root found above a member: its directory (as spelled on the
/// walk) and its parsed `mote.toml`.
struct MoteWorkspaceRoot {
    dir : Path,
    table : BTreeMap String Toml.Value,
}

/// What `workspace_root_of` found: a usable root, no root at all, or a root
/// that exists but does not list this manifest as a member.
type MoteRootLookup {
    root_found (root : MoteWorkspaceRoot),
    root_none,
    root_rejected (dir : Path),
}

/// One binary target: what `monad build` selects between.
///
/// Both fields are already resolved -- a declared value or the conventional
/// default, joined onto the mote's own `dir` -- so a consumer needs no rule
/// of its own. `plans/packaging/package-system.md` §2a is the spec.
pub struct BinTarget {
    /// `[[bin]] path`, or `src/main.mo` when the entry names none, joined
    /// onto the mote's own `dir` the same way `dep_dirs` entries are.
    path : Path,
    /// `[[bin]] name`, or the mote's own name when the entry names none. Not
    /// optional: it is what `monad build <mote>` names the output after, so
    /// the fallback to a source file's own stem is the FILE compile's rule
    /// and no longer this one's.
    name : String,
    /// `[[bin]] features = [...]`: this target's feature selection.
    features : List String,
}

/// `BinTarget.path`, and its `name` sibling below. Accessors rather than
/// bare field reads because a `#[test] def ... : Bool` body reading a field
/// directly is the shape `test-def-struct-field-access-codegen` warns about
/// (the def can be emitted with the FIELD's LLVM type as its return type).
/// A one-line accessor whose return type IS the field's type costs nothing
/// and sidesteps it.
pub def BinTarget.target_path (b : BinTarget) : Path := b.path

pub def BinTarget.target_name (b : BinTarget) : String := b.name

pub def BinTarget.target_features (b : BinTarget) : List String := b.features

/// One `[[script]]` entry: a named single-file program built against the
/// manifest's dependency closure. `path` is joined onto the manifest's
/// directory; `mote` optionally names the member whose manifest and closure
/// the script uses (recommended at a virtual workspace root).
pub struct ScriptTarget {
    name : String,
    path : Path,
    mote : Option String,
    /// `[[script]] features = [...]`: this script's extra features.
    features : List String
}

pub def ScriptTarget.script_name (t : ScriptTarget) : String := t.name

pub def ScriptTarget.script_path (t : ScriptTarget) : Path := t.path

pub def ScriptTarget.script_mote (t : ScriptTarget) : Option String := t.mote

pub def ScriptTarget.script_features (t : ScriptTarget) : List String := t.features

/// What an `[[asset]]` produces and how. Two constructors because the two
/// produce entirely different KINDS of key, which is the whole point of the
/// feature:
///
///  * `generated` -- the bytes come from running a command, so the key must
///    hash the INPUTS (source, closure, compiler, command line). Hashing the
///    output would mean running the generator to learn its own address.
///  * `fetched` -- the bytes come from a URL, and `sha256` PINS them, so the
///    address is known without fetching anything at all. This is ordinary
///    content addressing, and it is also what makes a fetch safe: an
///    unpinned URL is not an input-addressable artifact, it is a mutable
///    remote that could serve different bytes tomorrow.
pub type AssetSource {
    generated (command : String) (args : List String),
    fetched (url : String) (sha256 : String),
}

/// One `[[asset]]` entry: content that is neither a compiled binary nor a
/// source file, declared so the store can address it.
///
/// The motivating case is the web profile's three JavaScript files: they are
/// generated from the toolchain (so nobody should hand-copy them), they are
/// inputs to a deploy (so a stale one is a broken page), and they are not
/// built by `[[script]]`'s compile-and-run path. An asset can also be
/// FETCHED -- a font, a vendor drop -- where the pinned `sha256` is the
/// address.
///
/// `name` is the verb (`monad asset build <name>`) and the `db/` slug;
/// `outputs` are where `monad asset build` materialises the bytes, joined
/// onto the manifest's directory like every other declared path. Several
/// outputs because one generator commonly emits a family (`web.js` +
/// `web_runtime.js` + `float_format.js`) that must stay in lockstep.
pub struct AssetTarget {
    name : String,
    source : AssetSource,
    /// Declared output paths, already joined onto the manifest's directory.
    /// Never empty: an `[[asset]]` that declares no output has nothing to
    /// materialise and is skipped (see `Mote.asset_target_of`).
    outputs : List Path,
    /// Extra source files whose contents are part of a `generated` asset's
    /// key, joined onto the manifest's directory. The compile closure is
    /// already in the key; this covers a generator's non-`.mo` input (a
    /// template, a stylesheet, a data file).
    inputs : List Path,
}

pub def AssetTarget.asset_name (t : AssetTarget) : String := t.name

pub def AssetTarget.asset_source (t : AssetTarget) : AssetSource := t.source

pub def AssetTarget.asset_outputs (t : AssetTarget) : List Path := t.outputs

pub def AssetTarget.asset_inputs (t : AssetTarget) : List Path := t.inputs

/// The shell command a `generated` asset runs, or `none` for a `fetched` one.
pub def AssetTarget.asset_command (t : AssetTarget) : Option String :=
    match t.source {
        AssetSource.generated command _args => Option.some command,
        AssetSource.fetched _url _sha => Option.none,
    }

/// The URL a `fetched` asset reads, or `none` for a `generated` one.
pub def AssetTarget.asset_url (t : AssetTarget) : Option String :=
    match t.source {
        AssetSource.generated _command _args => Option.none,
        AssetSource.fetched url _sha => Option.some url,
    }

/// Every `[[asset]]` name, for a listing or a "did you mean".
#[terminating]
pub def Mote.asset_names (assets : List AssetTarget) : List String :=
    match assets {
        List.empty => List.empty,
        List.cons a rest => List.cons (AssetTarget.asset_name a) (Mote.asset_names rest),
    }

#[terminating]
pub def Mote.asset_named (assets : List AssetTarget) (wanted : String) : Option AssetTarget :=
    match assets {
        List.empty => Option.none,
        List.cons a rest =>
            if String.beq (AssetTarget.asset_name a) wanted
            then Option.some a
            else Mote.asset_named rest wanted,
    }

/// Where a declared dependency comes from: the canonical model of
/// `plans/packaging/package-system.md` §2a, which `mote.lock` shares.
///
/// `path`'s `dir` is already joined onto the declaring mote's `dir`, the
/// way `dep_dirs` entries always were. `git`'s `tag`, `branch` and `rev`
/// are mutually exclusive, and none of them means the remote's `HEAD`;
/// `subdir` names the mote's directory inside a checkout that holds
/// several. `registry` carries its version requirement verbatim -- nothing
/// resolves one yet. `workspace = true` is never a constructor here:
/// inheritance is resolved before a `Dependency` exists.
pub type Dependency {
    path (dir : Path),
    git (url : String) (tag : Option String) (branch : Option String) (rev : Option String) (subdir : Option String),
    registry (req : String),
}

/// A one-line spelling of the source, in the lockfile's `source` style:
/// `path+<dir>`, `git+<url>?tag=v1&subdir=motes/x`, `registry+<req>`.
/// For display and diagnostics only; nothing parses it back.
pub def Dependency.to_source (d : Dependency) : String :=
    match d {
        Dependency.path dir => String.concat "path+" (Path.to_string dir),
        Dependency.git url tag branch rev subdir =>
            String.concat (String.concat "git+" url) (dep_query [
                dep_param "tag" tag, dep_param "branch" branch,
                dep_param "rev" rev, dep_param "subdir" subdir,
            ]),
        Dependency.registry req => String.concat "registry+" req,
    }

/// The directory a dependency's source puts it in, or `none` when that is
/// not known from the manifest alone (see `MoteManifest.dep_dirs`).
///
/// A declared `path = ""` in the working-directory mote joins to the empty
/// spelling, which is not a directory: that dependency stays DECLARED but
/// not LOCATED, exactly as it did when the sentinel was a string.
def Dependency.located_dir (d : Dependency) : Option Path :=
    match d {
        Dependency.path dir =>
            if String.is_empty (Path.to_string dir) then Option.none else Option.some dir,
        _ => Option.none,
    }

def dep_param (key : String) (value : Option String) : List String :=
    match value {
        Option.none => List.empty,
        Option.some v => [String.concat (String.concat key "=") v],
    }

def dep_query (params : List (List String)) : String :=
    match List.flatten params {
        List.empty => "",
        List.cons p rest => String.concat "?" (List.intercalate "&" (List.cons p rest)),
    }

/// The dependency named `name`'s parsed source, if its entry named one.
pub def MoteManifest.dependency_of (m : MoteManifest) (name : String) : Option Dependency :=
    dependency_in m.deps_full name

def dependency_in (entries : List (Pair String Dependency)) (name : String) : Option Dependency :=
    match entries {
        List.empty => Option.none,
        List.cons e rest => match e {
            Pair.pair k d => if String.beq k name then Option.some d else dependency_in rest name
        }
    }

/// The errors recorded against the dependency `name`; empty when its entry
/// is well-formed or absent.
pub def MoteManifest.dep_errors_for (m : MoteManifest) (name : String) : List String :=
    dep_errors_in m.dep_errors name

def dep_errors_in (entries : List (Pair String String)) (name : String) : List String :=
    match entries {
        List.empty => List.empty,
        List.cons e rest => match e {
            Pair.pair k msg =>
                if String.beq k name
                then List.cons msg (dep_errors_in rest name)
                else dep_errors_in rest name
        }
    }

/// The mote's source root -- `<dir>/src`, always.
///
/// `Path.child_under`, not `++`, and the difference is load-bearing exactly
/// when the mote's `dir` is the working directory (`.`), which is every mote
/// found by walking up from a relative path (`Mote.discover`'s own CWD
/// case). Concatenating gives
/// `/src`, an ABSOLUTE path, so `mote_path_within` would answer
/// `use <mote>::x` with `/src/x.mo` and miss every time. Same
/// empty-component rule the dependency paths already follow
/// (`test_manifest_reads_dependency_paths`).
def MoteManifest.src_root (m : MoteManifest) : Path :=
    Path.child_under m.dir "src"

/// The directory a declared dependency lives in, or `none` when the mote
/// does not declare `name` or its entry carries no `path`. A dependency
/// with no path is DECLARED but not LOCATED, which is not an error here:
/// the name-convention cascade above is still allowed to find it.
///
/// A mote's OWN name answers with its own `dir`, the same "a mote may
/// always refer to itself" rule `MoteManifest.declares` already states --
/// and here it is load-bearing rather than a convenience: `prelude`
/// belongs to `init` (`mote_dep_files` routes it there, since `prelude` is
/// the one module whose NAME is not its FILE name), and `init` is exactly
/// the mote that cannot declare itself as a dependency. Without this arm
/// the prelude of the mote `init` is unreachable from inside `init/`
/// itself, which is why `monad check src/list.mo` from `init/` reported
/// `unknown variable '==' in List.get`.
///
/// The self arm answers even for the mote whose `mote.toml` sits in the
/// working directory: that is precisely the case it exists for, and the
/// manifest's `dir` spells that directory `.`.
pub def MoteManifest.dep_dir_of (m : MoteManifest) (name : String) : Option Path :=
    if String.beq m.name name
    then Option.some m.dir
    else dep_dir_in m.dep_dirs name

def dep_dir_in (entries : List (Pair String Path)) (name : String) : Option Path :=
    match entries {
        List.empty => Option.none,
        List.cons e rest =>
            // A bare `Pair.pair` pattern, not `mk`: this file imports no
            // `mk` from `lib::types`, so the unqualified constructor name
            // would not resolve.
            match e {
                Pair.pair k v =>
                    if String.beq k name then Option.some v else dep_dir_in rest name
            }
    }

/// Does this mote declare `name` as a dependency (or is `name` the mote
/// itself)? A mote may always refer to itself.
def MoteManifest.declares (m : MoteManifest) (name : String) : Bool :=
    if String.beq m.name name
    then true
    else list_contains_string name m.deps

def list_contains_string (needle : String) (xs : List String) : Bool :=
    match xs {
        List.empty => false,
        List.cons x rest =>
            if String.beq x needle then true else list_contains_string needle rest
    }

/// Walk up from `dir` for the monad tool's own config, `.monad/config.toml`,
/// and answer the `[build] target-dir` it names, joined onto the config's
/// directory so the value is usable as stored.
///
/// A TOOL setting, not a mote's. Where output goes is a property of the tool
/// that writes it, so it is read from the tool's config rather than from the
/// `mote.toml` of whichever mote is being built -- which also means this walk
/// has no mote boundary to stop at. That is what makes it the right lookup
/// for a script-mode file: `monad build examples/hello.mo` must land where
/// the rest of the tree does, and `examples/` sits under no `[mote]` for
/// `Mote.discover` to find.
///
/// A config that names no target dir does not stop the walk, so a nested
/// `.monad/config.toml` inherits from the one above it -- the same rule a
/// manifest used to follow for its workspace.
#[partial]
pub def Mote.discover_config_target_dir (dir : Path) : IO (Option Path) :=
    Mote.discover_config_target_dir_go dir 32

#[partial]
def Mote.discover_config_target_dir_go (dir : Path) (depth : I64) : IO (Option Path) := do {
    if I64.lt depth 1
    then return Option.none
    else do {
        let text <- read_file_or_none (tool_config_in dir);
        match Mote.config_target_dir_of_found dir text {
            Option.some d => return (Option.some d),
            Option.none => Mote.discover_config_target_dir_above dir (depth - 1)
        }
    }
}

/// `config_target_dir_of_text` of a config file that may not exist.
def Mote.config_target_dir_of_found (dir : Path) (text : Option String) : Option Path :=
    match text {
        Option.none => Option.none,
        Option.some t => Mote.config_target_dir_of_text dir t
    }

#[partial]
def Mote.discover_config_target_dir_above (dir : Path) (depth : I64) : IO (Option Path) :=
    match Mote.dir_above dir {
        Option.none => return Option.none,
        Option.some p => Mote.discover_config_target_dir_go p depth,
    }

def Mote.config_target_dir_of_text (dir : Path) (text : String) : Option Path :=
    match Toml.parse text {
        err _ => Option.none,
        ok root => match Mote.joined_table_string dir (Toml.table_get "build" root) "target-dir" {
            Option.none => Option.none,
            Option.some s => if String.is_empty s then Option.none else Option.some (Path.unsafe s)
        }
    }

/// The `mote.toml` inside `dir`; `Path.child_under` keeps the working
/// directory spelled `mote.toml` and the root spelled `/mote.toml`.
def mote_toml_in (dir : Path) : Path :=
    Path.child_under dir "mote.toml"

/// The monad tool's config inside `dir` -- `.monad/config.toml`.
def tool_config_in (dir : Path) : Path :=
    Path.child_under dir ".monad/config.toml"

/// The directories a mote's own declared targets live in: the `[lib]`
/// root's, then each `[[bin]]`'s, deduplicated in that order.
///
/// This is what a bare `monad check`/`monad test` covers, and it covers it
/// because the alternative was the whole subtree. Walking the mote's
/// DIRECTORY swept every `*.mo` under it, and `.mo` is also GNU gettext's
/// extension -- so in any project that has run `devenv shell` (which
/// materializes `.devenv/bash-bash/share/locale/*/LC_MESSAGES/bash.mo`),
/// `monad test` reported 85 parse failures beside the 2 real files
/// (`plans/implementations/2026-10-04-monad-test-no-path-globs-unrelated-
/// dot-mo-files.md`). A declared target is the mote saying where its own
/// sources are; nothing else under the directory is its business.
///
/// `fallback` (the mote's own directory) is the answer for an inline mote,
/// which declares no targets at all. An explicit path argument never
/// reaches here -- `monad test .` still means that directory, literally.
pub def Mote.target_roots (m : MoteManifest) (fallback : Path) : List Path :=
    let from_lib : List Path := match m.lib_path {
        Option.some p => List.cons (Mote.target_root_of p) List.empty,
        Option.none => List.empty,
    } in
    let roots : List Path := Mote.push_unique_roots (Mote.bin_target_roots m.bins) from_lib in
    if List.is_empty roots then List.cons fallback List.empty else roots

/// The subset of `target_roots` a NATIVE driver may compile. The `[lib]`
/// root is always included (a web mote's pure test files still run
/// natively); a `[[bin]]` root is included only when the mote's
/// `[mote] targets` admit the native profile (absent, or containing
/// "native"). A `targets = ["web"]` bin is not native-testable -- that is
/// the anidoku gap where `monad test` compiled a web-only bin for the
/// native driver.
pub def Mote.native_test_roots (m : MoteManifest) (fallback : Path) : List Path :=
    let from_lib : List Path := match m.lib_path {
        Option.some p => List.cons (Mote.target_root_of p) List.empty,
        Option.none => List.empty,
    } in
    let native_capable : Bool :=
        List.is_empty m.targets || List.contains_by String.beq "native" m.targets in
    let bins : List Path :=
        if native_capable then Mote.bin_target_roots m.bins else List.empty in
    let roots : List Path := Mote.push_unique_roots bins from_lib in
    if List.is_empty roots then List.cons fallback List.empty else roots

/// Whether `file` is a declared `[[bin]]` target of a mote whose
/// `[mote] targets` exclude the native profile. The native test driver
/// must not compile such a file (a web-only bin reaches `web_*` externs);
/// the root-level filter in `native_test_roots` cannot exclude it when the
/// bin and the tests share `src/`, so the walk filters the FILE too.
pub def Mote.web_only_bin_file (m : MoteManifest) (file : String) : Bool :=
    let web_only : Bool :=
        Bool.not (List.is_empty m.targets)
            && Bool.not (List.contains_by String.beq "native" m.targets) in
    if Bool.not web_only
    then false
    else Mote.bin_matches_file m.bins file

/// A `BinTarget.path` is already joined onto the mote directory
/// (`bin_target_of`/`default_bin_target` store `raw_path_join dir path`),
/// so the walked file's spelling is compared against it as stored, rendered
/// once.
#[terminating]
def Mote.bin_matches_file (bs : List BinTarget) (file : String) : Bool :=
    match bs {
        List.empty => false,
        List.cons b rest =>
            if String.beq file (Path.to_string (BinTarget.target_path b))
            then true
            else Mote.bin_matches_file rest file,
    }

/// A target FILE's directory, with the mote root spelled the way a path
/// expander wants it: `src/lib.mo` -> `src`, but a target at the mote root
/// (`main.mo`) -> `.`, not `""`.
def Mote.target_root_of (path : Path) : Path :=
    match Path.parent path {
        Option.some d => d,
        Option.none => Path.unsafe ".",
    }

def Mote.bin_target_roots (bs : List BinTarget) : List Path :=
    match bs {
        List.empty => List.empty,
        List.cons b rest => List.cons (Mote.target_root_of (BinTarget.target_path b)) (Mote.bin_target_roots rest),
    }

/// Append each of `more` to `acc` unless it is already there -- declaration
/// order preserved, so the `[lib]` root stays first. Hand-rolled rather
/// than a generic fold: `acc` is the small list and the comparison is
/// `Path.beq`.
def Mote.push_unique_roots (more : List Path) (acc : List Path) : List Path :=
    match more {
        List.empty => acc,
        List.cons r rest =>
            let next : List Path := if Mote.roots_contain acc r then acc else List.append acc (List.cons r List.empty) in
            Mote.push_unique_roots rest next,
    }

def Mote.roots_contain (roots : List Path) (wanted : Path) : Bool :=
    match roots {
        List.empty => false,
        List.cons r rest => if Path.beq r wanted then true else Mote.roots_contain rest wanted,
    }

/// The parent of a directory SPELLING, keeping an absolute path absolute.
///
/// `raw_parent_dir "/home"` is `""` -- a root child's parent is the ROOT,
/// and an empty parent generally means the WORKING DIRECTORY (a bare name's
/// directory). Without this distinction the walk-up of an absolute path
/// outside any mote would end by probing `mote.toml` relative to the CWD and
/// adopt whatever mote happens to live there, rewriting that file's
/// `use lib::x` to an unrelated mote's name.
def parent_dir (s : String) : Path :=
    let parent := raw_parent_dir s in
    if String.is_empty parent
    then (if String.starts_with "/" s then Path.unsafe "/" else Path.unsafe ".")
    else Path.unsafe parent

/// The directory one step up in `Mote.discover`'s walk: `none` at the
/// working directory (`.`) and at the filesystem root, where the walk ends.
def Mote.discover_parent (dir : Path) : Option Path :=
    let s := Path.to_string dir in
    if String.beq s "." || String.beq s "/" then Option.none else Option.some (parent_dir s)

/// The directory one step up in the policy/config walks, which keep going
/// ABOVE the working directory: `.` ascends to `..` and a `..`-relative
/// directory keeps appending (`raw_parent_dir ".."` is `.`, which would
/// otherwise re-probe the cwd forever). `none` at the filesystem root.
pub def Mote.dir_above (dir : Path) : Option Path :=
    let s := Path.to_string dir in
    if String.beq s "/" then Option.none
    else if String.beq s "." then Option.some (Path.unsafe "..")
    else if String.starts_with ".." s then Option.some (Path.unsafe (String.concat s "/.."))
    else Option.some (parent_dir s)

#[partial]
/// `pub`: this is the reader's entry point and it already crosses a mote
/// boundary -- `cli/src/main.mo` calls it twice (`:156` for `monad build
/// <dir>`, `:668` for the bare-command mote lookup), and `build/src/
/// closure.mo` needs it to walk a dependency closure. The cross-mote
/// warning did not catch those because it only inspects names listed in a
/// `use` filter and `Mote.discover` is called qualified; that is a hole in
/// the warning, not permission.
///
/// Walks up from `dir` for the first `mote.toml` and parses it; `Option.none`
/// for a file outside any mote (script mode -- `examples/`, a one-off file)
/// or under a virtual workspace root, which declares `[workspace]` and no
/// `[mote]`. Bounded by `depth` as well as by the root, because the walk
/// is string surgery on a path: a relative path bottoms out at `.` (the
/// working directory), an absolute one at `"/"`, and `depth` is the
/// argument that holds for both.
pub def Mote.discover (dir : Path) : IO (Option MoteManifest) :=
    Mote.discover_go dir 32

#[partial]
def Mote.discover_go (dir : Path) (depth : I64) : IO (Option MoteManifest) := do {
    if I64.lt depth 1
    then return Option.none
    else do {
        let found <- read_file_or_none (mote_toml_in dir);
        match found {
            // A `mote.toml` with no `[mote]` is a virtual workspace
            // root: stop there rather than walking past it, since
            // nothing above a workspace root is part of this mote.
            Option.some text => do {
                let parsed <- Mote.load_manifest dir text;
                Mote.discover_parsed parsed
            },
            Option.none => Mote.discover_above dir depth
        }
    }
}

#[partial]
def Mote.discover_above (dir : Path) (depth : I64) : IO (Option MoteManifest) :=
    match Mote.discover_parent dir {
        Option.none => return Option.none,
        Option.some p => Mote.discover_go p (depth - 1),
    }

/// `discover_go`'s tail: a parsed manifest with its git dependencies
/// located from `mote.lock`. Split out so the walk-up path keeps its own
/// shape and this IO step has one spelling.
#[partial]
def Mote.discover_parsed (parsed : Option MoteManifest) : IO (Option MoteManifest) :=
    match parsed {
        Option.none => return Option.none,
        Option.some m => do {
            let filled <- Mote.with_locked_dirs m;
            return (Option.some filled)
        }
    }

/// The manifest AT `dir`, with no walk -- unlike `Mote.discover`, whose
/// walk is right for a file's own mote and wrong for a DECLARED dependency:
/// `[dependencies.x] path` names `x`'s directory, so a manifest further up
/// is somebody else's. Resolution needs the dependency's own `[lib] path`.
pub def Mote.manifest_at (dir : Path) : IO (Option MoteManifest) := do {
    let text <- read_file_or_none (mote_toml_in dir);
    match text {
        Option.none => return Option.none,
        Option.some t => Mote.load_manifest dir t,
    }
}

// ─── Workspace members ──────────────────────────────────────────────

/// Every mote directory belonging to the workspace rooted at `dir`.
///
/// Mirrors the Rust reference's `Workspace::resolve_members`
/// (`rust/core/src/term/mote.rs`): each `[workspace] members` entry is a
/// directory relative to the root, except a trailing `/*`, which
/// expands ONE level to those children that are themselves motes (a
/// directory containing a `mote.toml`). `IO.list_dir` already returns
/// entries sorted, so the expansion needs no sort of its own.
///
/// `List.empty` when `dir` holds no manifest, or one with no
/// `[workspace] members` -- a single-mote checkout is not an error,
/// just a workspace of one, and the caller decides what to do about
/// that.
///
/// A member that does not exist is DROPPED rather than reported: the
/// Rust reference errors, but this is the test runner's path
/// enumeration, where a stale entry should not stop the other members
/// from being tested. The caller sees a shorter list, and the manifest
/// is checked by the Rust host in CI anyway.
#[partial]
pub def Mote.workspace_members (dir : Path) : IO (List Path) := do {
    let found <- read_file_or_none (mote_toml_in dir);
    match found {
        Option.none => return List.empty,
        Option.some text => Mote.workspace_members_of_text dir text
    }
}

#[partial]
def Mote.workspace_members_of_text (dir : Path) (text : String) : IO (List Path) :=
    match Toml.parse text {
        err _ => IO.pure List.empty,
        ok root =>
            match Mote.workspace_member_patterns root {
                List.empty => IO.pure List.empty,
                List.cons p rest => Mote.expand_members dir (List.cons p rest),
            }
    }

/// The raw `[workspace] members` strings, before glob expansion.
def Mote.workspace_member_patterns (root : BTreeMap String Toml.Value) : List String :=
    match Toml.table_get "workspace" root {
        Option.none => List.empty,
        Option.some v => match v {
            Toml.Value.table sub => Mote.string_list (Toml.table_get "members" sub),
            _ => List.empty
        }
    }

def Mote.string_list (found : Option Toml.Value) : List String :=
    match found {
        Option.none => List.empty,
        Option.some v => match v {
            Toml.Value.array xs => Mote.strings_of_values xs,
            _ => List.empty
        }
    }

def Mote.strings_of_values (xs : List Toml.Value) : List String :=
    match xs {
        List.empty => List.empty,
        List.cons v rest =>
            match v {
                Toml.Value.string sv => List.cons sv (Mote.strings_of_values rest),
                _ => Mote.strings_of_values rest
            }
    }

#[partial]
def Mote.expand_members (root_dir : Path) (patterns : List String) : IO (List Path) :=
    match patterns {
        List.empty => do { return List.empty },
        List.cons pat rest => do {
            let here <- Mote.expand_one_member root_dir pat;
            let tail <- Mote.expand_members root_dir rest;
            return (List.append here tail)
        }
    }

/// One member pattern: a `/*` suffix expands one level, anything else
/// is a single directory, kept only if it really is a mote.
#[partial]
def Mote.expand_one_member (root_dir : Path) (pat : String) : IO (List Path) :=
    if String.ends_with pat "/*"
    then do {
        // `String.slice` takes a LENGTH, not an end index.
        let prefix := String.slice pat 0 (String.length pat - 2);
        let parent := Mote.member_path root_dir prefix;
        let is_there <- IO.is_dir parent;
        if Bool.not is_there then do { return List.empty }
        else do {
            let entries <- IO.list_dir parent;
            Mote.keep_mote_dirs entries
        }
    }
    else do {
        let d := Mote.member_path root_dir pat;
        let ok <- IO.file_exists (mote_toml_in d);
        if ok then do { return (List.cons d List.empty) } else do { return List.empty }
    }

/// A member directory, relative to the workspace root -- a root of `.`
/// (the working directory) leaves the member path as written, so a
/// workspace root discovered as `.` yields `init`, not `/init`.
def Mote.member_path (root_dir : Path) (name : String) : Path :=
    Path.child_under root_dir name

#[partial]
def Mote.keep_mote_dirs (entries : List Path) : IO (List Path) :=
    match entries {
        List.empty => do { return List.empty },
        List.cons entry rest => do {
            let is_mote <- IO.file_exists (mote_toml_in entry);
            let tail <- Mote.keep_mote_dirs rest;
            return (if is_mote then List.cons entry tail else tail)
        }
    }

/// Parse a manifest's text into the resolution-relevant fields.
def Mote.parse_manifest (dir : String) (text : String) : Option MoteManifest :=
    Mote.parse_manifest_at (Path.unsafe_dir dir) text

/// `parse_manifest` with the directory already a `Path` -- the form the
/// walks use, so the working directory keeps its `.` spelling.
def Mote.parse_manifest_at (dir : Path) (text : String) : Option MoteManifest :=
    match Toml.parse text {
        err _ => Option.none,
        ok root => Mote.manifest_of_table dir root
    }

// --- Affine enforcement policy -------------------------------------

/// How a mote enforces the affine-by-default usage rule, from
/// `[affine] mode` in its nearest `mote.toml`.
///
/// The default -- no manifest, no key, a parse error, or any value other
/// than `"warn"` -- is `affine_error`. A typo must never silently
/// weaken enforcement, so only one spelling opts out.
///
/// **This deliberately does not go through `Mote.discover`.** That walk
/// returns `none` at a virtual workspace root (a `mote.toml` with no
/// `[mote]`; see `Mote.discover_go`), which is exactly the manifest a
/// file outside every member resolves to -- this repository's
/// `examples/`, for one. The policy walk stops at the nearest
/// `mote.toml` whether or not it declares a `[mote]`, so a workspace
/// root can carry the fallback and a member can override it.
pub def Mote.affine_mode_of_path (file : Path) : IO AffineMode :=
    Mote.affine_mode_of_dir (Path.directory file) 32

/// How a mote enforces CHECKED termination, from `[termination] mode` in its
/// nearest `mote.toml`. The twin of `Mote.affine_mode_of_path`, and deliberately
/// the same walk for the same reason: `Mote.discover` answers `none` at a
/// virtual workspace root, which is exactly the manifest a file outside every
/// member resolves to (`examples/`), so the policy walk has to stop at the
/// nearest `mote.toml` whether or not it declares `[mote]`.
pub def Mote.termination_mode_of_path (file : Path) : IO TerminationMode :=
    Mote.termination_mode_of_dir (Path.directory file) 32

/// Both of a file's mote's enforcement policies, from ONE walk to its nearest
/// `mote.toml`.
///
/// Every caller that classifies a file needs BOTH -- they are threaded together
/// into `check_module_with_scope_classified` -- and taking them through the two
/// single-mode entry points walked the directory tree and read the same manifest
/// twice per file. The single-mode entry points stay for callers that want only
/// one (the `[affine]`-only ownership build check, the LSP pre-check).
///
/// The pair is a `Pair` rather than a struct so this needs no new type: two
/// values, no field names to get wrong.
pub def Mote.policy_of_path (file : Path) : IO (Pair AffineMode TerminationMode) :=
    Mote.policies_of_dir (Path.directory file) 32

/// The walk `affine_mode_of_path`/`termination_mode_of_path` share, answering
/// both modes. It stops at the nearest `mote.toml` for the reason
/// `Mote.affine_mode_of_path`'s doc gives: `Mote.discover` answers `none` at a
/// virtual workspace root, which is exactly the manifest a file outside every
/// member resolves to (`examples/`), so a workspace root may carry the fallback
/// and a member may override it.
#[partial]
def Mote.policies_of_dir (dir : Path) (depth : I64) : IO (Pair AffineMode TerminationMode) := do {
    if I64.lt depth 1 then return (Pair.pair AffineMode.affine_error TerminationMode.termination_error)
    else do {
        let found <- read_file_or_none (mote_toml_in dir);
        match found {
            Option.some text =>
                return (Pair.pair (Mote.affine_mode_of_text text) (Mote.termination_mode_of_text text)),
            Option.none => Mote.policies_above dir (depth - 1),
        }
    }
}

/// `Mote.dir_above`, NOT `Path.parent`: `Path.parent` answers `none` when the
/// path has no `/` left, so the walk would die one level above any RELATIVE
/// path -- from `fixtures/wasm/` it stops at `fixtures` and never reads the
/// repository root's `mote.toml`. That silently lost the workspace-level
/// `[affine]`/`[termination]` fallback for every file under a top-level
/// directory (`fixtures/`, `examples/`), which is the case `dir_above`'s own
/// doc calls out: when the walk starts at a bare name, step to `..`.
#[partial]
def Mote.policies_above (dir : Path) (depth : I64) : IO (Pair AffineMode TerminationMode) :=
    match Mote.dir_above dir {
        Option.some parent => Mote.policies_of_dir parent depth,
        Option.none => IO.pure (Pair.pair AffineMode.affine_error TerminationMode.termination_error),
    }

#[partial]
def Mote.termination_mode_of_dir (dir : Path) (depth : I64) : IO TerminationMode := do {
    if I64.lt depth 1 then return TerminationMode.termination_error
    else do {
        let found <- read_file_or_none (mote_toml_in dir);
        match found {
            Option.some text => return (Mote.termination_mode_of_text text),
            Option.none => Mote.termination_mode_above dir (depth - 1),
        }
    }
}

#[partial]
def Mote.termination_mode_above (dir : Path) (depth : I64) : IO TerminationMode :=
    match Mote.dir_above dir {
        Option.none => return TerminationMode.termination_error,
        Option.some p => Mote.termination_mode_of_dir p depth,
    }

#[partial]
def Mote.affine_mode_of_dir (dir : Path) (depth : I64) : IO AffineMode := do {
    if I64.lt depth 1 then return AffineMode.affine_error
    else do {
        let found <- read_file_or_none (mote_toml_in dir);
        match found {
            Option.some text => return (Mote.affine_mode_of_text text),
            // `dir_above`, not `discover_parent`: when the walk starts at
            // `.` (the working directory) `discover_parent` answers `none`,
            // so a member's own file checked from inside the member would
            // never reach `../mote.toml`. `dir_above` steps to `..` in that
            // case, the same walk `Mote.discover_config_target_dir_go` and
            // `Mote.workspace_root_above` already use.
            Option.none => Mote.affine_mode_above dir (depth - 1),
        }
    }
}

#[partial]
def Mote.affine_mode_above (dir : Path) (depth : I64) : IO AffineMode :=
    match Mote.dir_above dir {
        Option.none => return AffineMode.affine_error,
        Option.some p => Mote.affine_mode_of_dir p depth,
    }

/// The nearest manifest and its `[[script]]` entries, whether or not that
/// manifest declares `[mote]` (a virtual workspace root may own scripts).
/// `Mote.discover` cannot answer this: it returns `none` at a virtual root.
pub def Mote.scripts_at_path (file : Path) : IO (Option (Pair String (List ScriptTarget))) :=
    Mote.scripts_at_dir (Path.directory file) 32

/// The `[[asset]]`s declared by the nearest `mote.toml` at or above `file`,
/// with that manifest's directory -- the asset twin of `scripts_at_path`,
/// and the same rule: a virtual workspace root declares none.
pub def Mote.assets_at_path (file : Path) : IO (Option (Pair String (List AssetTarget))) :=
    Mote.assets_at_dir (Path.directory file) 32

/// The `[[asset]]`s of the manifest at or above `dir` -- the common entry
/// point for a caller that has no file in hand. It takes the directory the
/// caller already has rather than naming `.` itself, so the language layer
/// gains no path constructor to say "here".
pub def Mote.assets_at_dir_public (dir : Path) : IO (Option (Pair String (List AssetTarget))) :=
    Mote.assets_at_dir dir 32

#[partial]
def Mote.assets_at_dir (dir : Path) (depth : I64) : IO (Option (Pair String (List AssetTarget))) := do {
    if I64.lt depth 1 then return Option.none
    else do {
        let found <- read_file_or_none (mote_toml_in dir);
        match found {
            Option.some text =>
                return (Option.some (Pair.pair (Path.to_string dir)
                    (Mote.asset_targets_of_text dir text))),
            Option.none => Mote.assets_above dir (depth - 1),
        }
    }
}

#[partial]
def Mote.assets_above (dir : Path) (depth : I64) : IO (Option (Pair String (List AssetTarget))) :=
    match Mote.dir_above dir {
        Option.none => return Option.none,
        Option.some p => Mote.assets_at_dir p depth,
    }

/// Parse a manifest's text for `[[asset]]` entries. Used at a virtual
/// workspace root, where `Mote.discover` returns `none`, and by the two
/// `*_at_dir` walkers above.
pub def Mote.asset_targets_of_text (dir : Path) (text : String) : List AssetTarget :=
    match Toml.parse text {
        err _ => List.empty,
        ok root => Mote.asset_targets dir root,
    }

#[partial]
def Mote.scripts_at_dir (dir : Path) (depth : I64) : IO (Option (Pair String (List ScriptTarget))) := do {
    if I64.lt depth 1 then return Option.none
    else do {
        let found <- read_file_or_none (mote_toml_in dir);
        match found {
            Option.some text =>
                return (Option.some (Pair.pair (Path.to_string dir) (Mote.script_targets_of_text dir text))),
            Option.none => Mote.scripts_above dir (depth - 1),
        }
    }
}

#[partial]
def Mote.scripts_above (dir : Path) (depth : I64) : IO (Option (Pair String (List ScriptTarget))) :=
    match Mote.dir_above dir {
        Option.none => return Option.none,
        Option.some p => Mote.scripts_at_dir p depth,
    }

/// `[affine] mode` in a manifest's text. See `Mote.affine_mode_of_path`
/// for why every non-`"warn"` answer is the strict default.
pub def Mote.affine_mode_of_text (text : String) : AffineMode :=
    match Toml.parse text {
        err _ => AffineMode.affine_error,
        ok root =>
            match Mote.table_string (Toml.table_get "affine" root) "mode" {
                Option.some m =>
                    if String.beq m "warn" then AffineMode.affine_warn
                    else AffineMode.affine_error,
                Option.none => AffineMode.affine_error,
            },
    }

/// `[termination] mode` in a manifest's text. See `Mote.affine_mode_of_text`
/// for why every non-`"warn"` answer is the strict default, and
/// `TerminationMode` (`lang/types.mo`) for what `warn` demotes here (only the
/// unverified-assertion diagnostic, never a false measure).
pub def Mote.termination_mode_of_text (text : String) : TerminationMode :=
    match Toml.parse text {
        err _ => TerminationMode.termination_error,
        ok root =>
            match Mote.table_string (Toml.table_get "termination" root) "mode" {
                Option.some m =>
                    if String.beq m "warn" then TerminationMode.termination_warn
                    else TerminationMode.termination_error,
                Option.none => TerminationMode.termination_error,
            },
    }

/// `[mote] version`, or `""` when absent. Empty is the honest answer: a
/// manifest that declares no version is not given an invented one
/// (`package-system` §2a lists the key, and a `mote.lock` entry renders
/// whatever this is).
def Mote.manifest_version (root : BTreeMap String Toml.Value) : String :=
    match Mote.table_string (Toml.table_get "mote" root) "version" {
        Option.some v => v,
        Option.none => "",
    }

def Mote.lookup_dep_entry (entries : List (Pair String ManifestDepEntry)) (name : String) : Option ManifestDepEntry :=
    match entries {
        List.empty => Option.none,
        List.cons e rest => match e {
            Pair.pair k v => if String.beq k name then Option.some v else Mote.lookup_dep_entry rest name,
        },
    }

def Mote.inherited_names (entries : List (Pair String ManifestDepEntry)) : List String :=
    match entries {
        List.empty => List.empty,
        List.cons e rest => match e {
            Pair.pair k v => match v {
                ManifestDepEntry.inherited => List.cons k (Mote.inherited_names rest),
                _ => Mote.inherited_names rest,
            }
        },
    }

/// The root's `[workspace.dependencies]`, parsed with its own directory as
/// the path base -- an inherited `path` is ROOT-relative.
def Mote.root_dep_entries (w : MoteWorkspaceRoot) : List (Pair String ManifestDepEntry) :=
    match Toml.table_get "workspace" w.table {
        Option.none => List.empty,
        Option.some v => match v {
            Toml.Value.table ws => Mote.table_dep_entries w.dir (Toml.table_get "dependencies" ws),
            _ => List.empty,
        },
    }

def Mote.resolve_entries
    (lookup : MoteRootLookup)
    (root_entries : List (Pair String ManifestDepEntry))
    (entries : List (Pair String ManifestDepEntry))
    : List (Pair String ManifestDepEntry) :=
    match entries {
        List.empty => List.empty,
        List.cons e rest => match e {
            Pair.pair k v =>
                List.cons (Pair.pair k (Mote.resolve_entry lookup k root_entries v))
                    (Mote.resolve_entries lookup root_entries rest),
        },
    }

def Mote.resolve_entry
    (lookup : MoteRootLookup)
    (name : String)
    (root_entries : List (Pair String ManifestDepEntry))
    (entry : ManifestDepEntry)
    : ManifestDepEntry :=
    match entry {
        ManifestDepEntry.inherited => Mote.resolve_inherited lookup name root_entries,
        _ => entry,
    }

def Mote.inherit_missing_root_message (name : String) : String :=
    String.concat "sets `workspace = true`, but no workspace root above this manifest declares [workspace.dependencies."
        (String.concat name "]")

def Mote.inherit_not_member_message (root_dir : Path) : String :=
    String.concat "is not a member of the workspace at "
        (String.concat (Path.to_string root_dir) "; add it to [workspace] members or declare the dependency directly")

def Mote.inherit_missing_name_message (w : MoteWorkspaceRoot) (name : String) : String :=
    String.concat "sets `workspace = true`, but the workspace root "
        (String.concat (Path.to_string w.dir) (String.concat " does not declare [workspace.dependencies."
            (String.concat name "]")))

def Mote.inherit_root_invalid_message (w : MoteWorkspaceRoot) (name : String) (reason : String) : String :=
    String.concat "[workspace.dependencies."
        (String.concat name (String.concat "] in "
            (String.concat (Path.to_string w.dir) (String.concat ": " reason))))

def Mote.inherit_root_sourceless_message (w : MoteWorkspaceRoot) (name : String) : String :=
    String.concat "[workspace.dependencies."
        (String.concat name (String.concat "] in " (String.concat (Path.to_string w.dir) " names no source")))

def Mote.inherit_chained_message (name : String) : String :=
    String.concat "[workspace.dependencies."
        (String.concat name "] cannot itself set `workspace = true`")

def Mote.resolve_root_entry
    (w : MoteWorkspaceRoot) (name : String) (entry : ManifestDepEntry) : ManifestDepEntry :=
    match entry {
        ManifestDepEntry.found d => ManifestDepEntry.found d,
        ManifestDepEntry.invalid reason => ManifestDepEntry.invalid (Mote.inherit_root_invalid_message w name reason),
        ManifestDepEntry.sourceless => ManifestDepEntry.invalid (Mote.inherit_root_sourceless_message w name),
        ManifestDepEntry.inherited => ManifestDepEntry.invalid (Mote.inherit_chained_message name),
    }

def Mote.resolve_from_root
    (w : MoteWorkspaceRoot) (name : String)
    (root_entries : List (Pair String ManifestDepEntry)) : ManifestDepEntry :=
    match Mote.lookup_dep_entry root_entries name {
        Option.none => ManifestDepEntry.invalid (Mote.inherit_missing_name_message w name),
        Option.some entry => Mote.resolve_root_entry w name entry,
    }

def Mote.resolve_inherited
    (lookup : MoteRootLookup)
    (name : String)
    (root_entries : List (Pair String ManifestDepEntry))
    : ManifestDepEntry :=
    match lookup {
        MoteRootLookup.root_none => ManifestDepEntry.invalid (Mote.inherit_missing_root_message name),
        MoteRootLookup.root_rejected root_dir => ManifestDepEntry.invalid (Mote.inherit_not_member_message root_dir),
        MoteRootLookup.root_found w => Mote.resolve_from_root w name root_entries,
    }

def Mote.manifest_of_table (dir : Path) (root : BTreeMap String Toml.Value) : Option MoteManifest :=
    Mote.manifest_of_table_root dir MoteRootLookup.root_none root

/// `manifest_of_table` with a workspace root in hand: `workspace = true`
/// entries are replaced by the root's `[workspace.dependencies]` entry. Kept
/// as a separate entry point so callers with no workspace context keep the
/// pure signature.
pub def Mote.manifest_of_table_in_workspace
    (dir : Path) (root_dir : Path) (root_table : BTreeMap String Toml.Value)
    (table : BTreeMap String Toml.Value) : Option MoteManifest :=
    let w : MoteWorkspaceRoot := { dir := root_dir, table := root_table } in
    Mote.manifest_of_table_root dir (MoteRootLookup.root_found w) table

def Mote.manifest_of_table_root
    (dir : Path) (lookup : MoteRootLookup) (root : BTreeMap String Toml.Value)
    : Option MoteManifest :=
    match Mote.table_string (Toml.table_get "mote" root) "name" {
        Option.none => Option.none,
        Option.some name =>
            let base_entries := List.append
                (Mote.table_dep_entries dir (Toml.table_get "dependencies" root))
                (Mote.table_dep_entries dir (Toml.table_get "dev-dependencies" root)) in
            // Script-only dependencies join the same closure: the resolver
            // and the declared-deps gate key on a mote's manifest, so
            // keeping a second, per-script table out of it would make a
            // script's own `use` lines unloadable.
            let raw_entries := List.append base_entries (Mote.script_dep_entries dir root) in
            let root_entries := match lookup {
                MoteRootLookup.root_found w => Mote.root_dep_entries w,
                _ => List.empty,
            } in
            let entries := Mote.resolve_entries lookup root_entries raw_entries in
            let base_deps := List.append
                (Mote.table_keys (Toml.table_get "dependencies" root))
                (Mote.table_keys (Toml.table_get "dev-dependencies" root)) in
            let deps := List.append base_deps (Mote.script_dep_names root) in
            let deps_full := Mote.found_deps entries in
            let libs := Mote.table_string_array (Toml.table_get "link" root) "libs" in
            let pkgs := Mote.table_string_array (Toml.table_get "link" root) "pkg-config" in
            let lib_path := Mote.lib_target_path dir root in
            let bins := Mote.bin_targets dir name root in
            let targets := Mote.table_string_array (Toml.table_get "mote" root) "targets" in
            let m : MoteManifest := {
                name := name,
                version := Mote.manifest_version root,
                dir := dir,
                deps := deps,
                deps_full := deps_full,
                dep_errors := Mote.dep_entry_errors (Path.to_string (mote_toml_in dir)) entries,
                dep_dirs := Mote.dep_dirs_of deps_full,
                features := Mote.feature_entries root,
                dep_policies := List.append
                    (Mote.policies_of_table (Toml.table_get "dependencies" root))
                    (List.append
                        (Mote.policies_of_table (Toml.table_get "dev-dependencies" root))
                        (Mote.script_dep_policies root)),
                link_libs := libs,
                link_pkgs := pkgs,
                lib_path := lib_path,
                scripts := Mote.script_targets dir root,
                assets := Mote.asset_targets dir root,
                bins := bins,
                targets := targets,
                inherited := Mote.inherited_names raw_entries,
                workspace_root := match lookup {
                    MoteRootLookup.root_found w => Option.some w.dir,
                    _ => Option.none,
                },
            } in
            Option.some m
    }

// ─── Workspace root lookup ─────────────────────────────────────────

/// A directory spelling with the redundant `./` and trailing `/` removed.
/// Used only to compare two spellings of the same member; it does not try to
/// be a general path normalizer.
def Mote.norm_dir (d : Path) : String :=
    let s := Path.to_string d in
    let a := if String.starts_with "./" s then String.drop 2 s else s in
    let b := if String.ends_with "/" a then String.slice a 0 (String.length a - 1) else a in
    if String.is_empty b then "." else b

/// The `[mote] name` of the manifest at `dir`, if there is one.
#[partial]
def Mote.member_manifest_name (dir : Path) : IO (Option String) := do {
    let text <- read_file_or_none (mote_toml_in dir);
    match text {
        Option.none => return Option.none,
        Option.some t => match Mote.parse_manifest_at dir t {
            Option.none => return Option.none,
            Option.some m => return (Option.some m.name),
        },
    }
}

def Mote.dirs_contain (dirs : List Path) (want : Path) : Bool :=
    match dirs {
        List.empty => false,
        List.cons d rest =>
            if String.beq (Mote.norm_dir d) (Mote.norm_dir want) then true
            else Mote.dirs_contain rest want,
    }

def Mote.names_contain (names : List String) (want : String) : Bool :=
    match names {
        List.empty => false,
        List.cons n rest => if String.beq n want then true else Mote.names_contain rest want,
    }

/// The `[mote] name` of every directory in `dirs`, dropping the ones that
/// are not manifests. Membership is decided by NAME rather than by spelling
/// the member's directory relative to the root: a user may be standing
/// inside the member (`.`), name it `./cli`, or reach it through an
/// absolute git checkout, and all of those are the same member.
#[partial]
def Mote.member_names_of (dirs : List Path) : IO (List String) :=
    match dirs {
        List.empty => return List.empty,
        List.cons d rest => do {
            let n <- Mote.member_manifest_name d;
            let tail <- Mote.member_names_of rest;
            match n {
                Option.some x => return (List.cons x tail),
                Option.none => return tail,
            }
        },
    }

#[partial]
pub def Mote.workspace_member_names (root_dir : Path) : IO (List String) := do {
    let dirs <- Mote.workspace_members root_dir;
    Mote.member_names_of dirs
}

/// Walk up from `dir` for the first manifest with a `[workspace]` table and
/// decide whether `name` (the manifest being loaded) belongs to it.
/// `root_found` gives the root and its parsed table; `root_rejected` names a
/// root that exists but does not list this package; `root_none` means there
/// is no root above.
#[partial]
pub def Mote.workspace_root_of (dir : Path) (name : String) : IO MoteRootLookup :=
    Mote.workspace_root_go dir dir name 32

#[partial]
def Mote.workspace_root_go (member : Path) (dir : Path) (name : String) (depth : I64) : IO MoteRootLookup := do {
    if I64.lt depth 1 then return MoteRootLookup.root_none
    else do {
        let text <- read_file_or_none (mote_toml_in dir);
        match text {
            Option.none => Mote.workspace_root_above member dir name depth,
            Option.some t => match Toml.parse t {
                err _ => Mote.workspace_root_above member dir name depth,
                ok root => match Toml.table_get "workspace" root {
                    Option.none => Mote.workspace_root_above member dir name depth,
                    Option.some v => match v {
                        Toml.Value.table _ => Mote.workspace_root_found member dir name root,
                        _ => Mote.workspace_root_above member dir name depth,
                    }
                }
            }
        }
    }
}

#[partial]
def Mote.workspace_root_above (member : Path) (dir : Path) (name : String) (depth : I64) : IO MoteRootLookup :=
    match Mote.dir_above dir {
        Option.none => return MoteRootLookup.root_none,
        Option.some p => Mote.workspace_root_go member p name (depth - 1),
    }

/// A `[workspace]` manifest was found at `dir`. A root that also declares
/// its own `[mote]` name may inherit from its own table; otherwise the
/// member must be listed (by name) in `[workspace] members`.
#[partial]
def Mote.workspace_root_found
    (member : Path) (dir : Path) (name : String) (root : BTreeMap String Toml.Value) : IO MoteRootLookup := do {
    let own := Mote.table_string (Toml.table_get "mote" root) "name";
    let is_self := match own {
        Option.some n => String.beq n name,
        Option.none => false,
    };
    let w : MoteWorkspaceRoot := { dir := dir, table := root };
    if is_self then return (MoteRootLookup.root_found w)
    else do {
        let dirs <- Mote.workspace_members dir;
        // Compare the member's directory spelling first: every ordinary load
        // takes this path and reads no manifests. The name fallback covers
        // `.` (the user inside the member) and an absolute checkout, where
        // the same member has two spellings. `member` is the directory the
        // walk started from; `dir` is the root it found, which no member
        // list contains, so comparing that sent every load to the fallback.
        if Mote.dirs_contain dirs member then return (MoteRootLookup.root_found w)
        else do {
            let names <- Mote.member_names_of dirs;
            if Mote.names_contain names name
            then return (MoteRootLookup.root_found w)
            else return (MoteRootLookup.root_rejected dir)
        }
    }
}

/// `parse_manifest` with a root lookup already decided.
def Mote.parse_manifest_with_lookup
    (dir : Path) (lookup : MoteRootLookup) (text : String) : Option MoteManifest :=
    match Toml.parse text {
        err _ => Option.none,
        ok root => Mote.manifest_of_table_root dir lookup root,
    }

/// Read a manifest, resolving `workspace = true` entries against the
/// workspace root above it. The pure `parse_manifest` stays available for
/// callers with no filesystem; this is the loader's entry point.
#[partial]
pub def Mote.load_manifest (dir : Path) (text : String) : IO (Option MoteManifest) := do {
    match Mote.parse_manifest_at dir text {
        Option.none => return Option.none,
        Option.some m =>
            if List.is_empty m.inherited
            then return (Option.some m)
            else do {
                let lookup <- Mote.workspace_root_of dir m.name;
                match lookup {
                    // `m` already carries the "no root" errors.
                    MoteRootLookup.root_none => return (Option.some m),
                    MoteRootLookup.root_rejected _ =>
                        return (Mote.parse_manifest_with_lookup dir lookup text),
                    MoteRootLookup.root_found _ =>
                        return (Mote.parse_manifest_with_lookup dir lookup text),
                }
            }
    }
}

/// The member directories of the workspace rooted at `dir`, or `none` when
/// `dir` has no `[workspace]` table. Used by `monad fetch`, which is handed a
/// virtual root and must resolve every member's dependencies.
#[partial]
pub def Mote.workspace_member_dirs (dir : Path) : IO (Option (List Path)) := do {
    let text <- read_file_or_none (mote_toml_in dir);
    match text {
        Option.none => return Option.none,
        Option.some t => match Toml.parse t {
            err _ => return Option.none,
            ok root => match Toml.table_get "workspace" root {
                Option.none => return Option.none,
                Option.some v => match v {
                    Toml.Value.table _ => do {
                        let dirs <- Mote.workspace_members dir;
                        return (Option.some dirs)
                    },
                    _ => return Option.none,
                }
            }
        }
    }
}

/// The first unresolved-inheritance problem for the manifest at `dir`, as a
/// finished diagnostic. `none` means either there is no such problem or the
/// manifest uses no `workspace = true`.
#[partial]
pub def Mote.manifest_problem (dir : Path) : IO (Option String) := do {
    let text <- read_file_or_none (mote_toml_in dir);
    match text {
        Option.none => return Option.none,
        Option.some t => match Mote.parse_manifest_at dir t {
            Option.none => return Option.none,
            Option.some m =>
                if List.is_empty m.inherited then return Option.none
                else do {
                    let lookup <- Mote.workspace_root_of dir m.name;
                    let root_entries := match lookup {
                        MoteRootLookup.root_found w => Mote.root_dep_entries w,
                        _ => List.empty,
                    };
                    return (Mote.inherited_problem (Path.to_string (mote_toml_in dir)) lookup root_entries m.inherited)
                }
        }
    }
}

def Mote.inherited_problem
    (manifest : String) (lookup : MoteRootLookup)
    (root_entries : List (Pair String ManifestDepEntry)) (names : List String)
    : Option String :=
    match names {
        List.empty => Option.none,
        List.cons name rest => match Mote.resolve_entry lookup name root_entries ManifestDepEntry.inherited {
            ManifestDepEntry.invalid reason => Option.some (Mote.dep_error_message manifest name reason),
            _ => Mote.inherited_problem manifest lookup root_entries rest,
        },
    }

/// One `[dependencies]`/`[dev-dependencies]` entry, read: a source, an
/// error to report, an inheritance marker, or neither (an empty table).
type ManifestDepEntry {
    found (d : Dependency),
    invalid (reason : String),
    sourceless,
    /// `workspace = true`: the source comes from the workspace root's
    /// `[workspace.dependencies]` table and is resolved before a `Dependency`
    /// exists.
    inherited,
}

/// The string-valued keys a dependency table understands, read once so the
/// classification below works on plain `Option String`s.
struct DepKeys {
    path : Option String,
    git : Option String,
    tag : Option String,
    branch : Option String,
    rev : Option String,
    subdir : Option String,
    version : Option String,
}

/// `[dependencies]`/`[dev-dependencies]` as `(name, entry)` pairs: the KEY
/// is the mote name (exactly as `table_keys` reads it), the value its
/// classified source.
///
/// Both TOML spellings arrive here as the same table:
/// `[dependencies.std] path = "../std"` and `std = { path = "../std" }`.
/// A bare string (`json = ">=0.2.0"`) is a registry requirement.
def Mote.table_dep_entries (mote_dir : Path) (found : Option Toml.Value) : List (Pair String ManifestDepEntry) :=
    match found {
        Option.none => List.empty,
        Option.some v => match v {
            Toml.Value.table sub => Mote.dep_entries_go mote_dir (BTreeMap.to_list sub),
            _ => List.empty
        }
    }

def Mote.dep_entries_go (mote_dir : Path) (entries : List (Pair String Toml.Value)) : List (Pair String ManifestDepEntry) :=
    match entries {
        List.empty => List.empty,
        List.cons e rest => match e {
            Pair.pair k v => List.cons (Pair.pair k (Mote.dep_entry mote_dir v)) (Mote.dep_entries_go mote_dir rest)
        }
    }

def Mote.dep_entry (mote_dir : Path) (v : Toml.Value) : ManifestDepEntry :=
    match v {
        Toml.Value.string req => ManifestDepEntry.found (Dependency.registry req),
        Toml.Value.table sub => Mote.dep_entry_of_table mote_dir sub,
        _ => ManifestDepEntry.invalid "expected a version string or a table",
    }

/// A key that is present with a non-string value is an error, not an
/// absent key: `tag = 1` quietly meaning "no tag" would follow the
/// remote's `HEAD` instead of the pin the author wrote.
def Mote.dep_entry_of_table (mote_dir : Path) (sub : BTreeMap String Toml.Value) : ManifestDepEntry :=
    match Toml.table_get "workspace" sub {
        Option.some v => Mote.inherit_entry sub v,
        Option.none => Mote.dep_entry_of_plain_table mote_dir sub,
    }

/// `workspace = true` is a parse-time marker: the only key the entry may
/// name, and it must be the boolean `true`. Everything else is resolved from
/// the workspace root before a `Dependency` exists.
def Mote.inherit_entry (sub : BTreeMap String Toml.Value) (v : Toml.Value) : ManifestDepEntry :=
    if I64.lt 1 (List.length (BTreeMap.to_list sub))
    then ManifestDepEntry.invalid "`workspace = true` is the only key an inherited dependency may declare"
    else match v {
        Toml.Value.boolean b =>
            if b
            then ManifestDepEntry.inherited
            else ManifestDepEntry.invalid "`workspace` must be `true`, not `false`",
        _ => ManifestDepEntry.invalid "`workspace` must be the boolean `true`",
    }

def Mote.dep_entry_of_plain_table (mote_dir : Path) (sub : BTreeMap String Toml.Value) : ManifestDepEntry :=
    match List.filter (fn (key : String) => Mote.dep_key_not_string sub key) dep_string_keys {
        List.cons key _ => ManifestDepEntry.invalid (String.concat (String.concat "`" key) "` must be a string"),
        List.empty => Mote.dep_entry_of_keys mote_dir (Mote.dep_keys sub),
    }

def dep_string_keys : List String := ["path", "git", "tag", "branch", "rev", "subdir", "version"]

def Mote.dep_key_not_string (sub : BTreeMap String Toml.Value) (key : String) : Bool :=
    match Toml.table_get key sub {
        Option.none => false,
        Option.some v => match v {
            Toml.Value.string _ => false,
            _ => true,
        }
    }

def Mote.dep_keys (sub : BTreeMap String Toml.Value) : DepKeys :=
    let k : DepKeys := {
        path := Mote.string_value (Toml.table_get "path" sub),
        git := Mote.string_value (Toml.table_get "git" sub),
        tag := Mote.string_value (Toml.table_get "tag" sub),
        branch := Mote.string_value (Toml.table_get "branch" sub),
        rev := Mote.string_value (Toml.table_get "rev" sub),
        subdir := Mote.string_value (Toml.table_get "subdir" sub),
        version := Mote.string_value (Toml.table_get "version" sub),
    } in
    k

def Mote.dep_entry_of_keys (mote_dir : Path) (k : DepKeys) : ManifestDepEntry :=
    match k.git {
        Option.some url => Mote.git_dep_entry url k,
        Option.none => Mote.non_git_dep_entry mote_dir k,
    }

/// `version` beside `git` (or beside `path`) is allowed and unused, the way
/// Cargo reads it: it is what a later registry publish would require.
def Mote.git_dep_entry (url : String) (k : DepKeys) : ManifestDepEntry :=
    if option_present k.path
    then ManifestDepEntry.invalid "`path` and `git` are both set; a dependency has exactly one source"
    else if count_present [k.tag, k.branch, k.rev] > 1
    then ManifestDepEntry.invalid "`tag`, `branch` and `rev` are mutually exclusive; set at most one"
    else ManifestDepEntry.found (Dependency.git url k.tag k.branch k.rev k.subdir)

/// `raw_path_join`, not `++`: an empty `mote_dir` (the working directory
/// IS the mote root) must join to the bare `path` and not to `/path`, and
/// an ABSOLUTE `path` must replace `mote_dir` outright (an external mote
/// declaring `path = "/home/me/monad/std"`, or a bare `monad check` whose
/// `mote_dir` is `"."`). Both rules live in `raw_path_join`, used bare
/// and un-imported as `lang/module.mo`'s `path_join` does -- an explicit
/// `use std::path {...}` for it makes the checker warn that a
/// package-private name is crossing a mote boundary.
///
/// Only a `path` entry is joined. The join used to run for EVERY entry,
/// so one with no `path` got `raw_path_join mote_dir ""` -- the declaring
/// mote's OWN directory whenever that was non-empty -- and resolution
/// then looked for the dependency inside the mote that declared it.
def Mote.non_git_dep_entry (mote_dir : Path) (k : DepKeys) : ManifestDepEntry :=
    if count_present [k.tag, k.branch, k.rev, k.subdir] > 0
    then ManifestDepEntry.invalid "`tag`, `branch`, `rev` and `subdir` only apply to a `git` dependency"
    else match k.path {
        Option.some p => ManifestDepEntry.found (Dependency.path (Path.child_under mote_dir p)),
        Option.none => match k.version {
            Option.some req => ManifestDepEntry.found (Dependency.registry req),
            Option.none => ManifestDepEntry.sourceless,
        }
    }

def option_present (o : Option String) : Bool :=
    match o {
        Option.none => false,
        Option.some _ => true,
    }

def count_present (xs : List (Option String)) : I64 :=
    List.length (List.filter option_present xs)

def Mote.found_deps (entries : List (Pair String ManifestDepEntry)) : List (Pair String Dependency) :=
    match entries {
        List.empty => List.empty,
        List.cons e rest => match e {
            Pair.pair k entry => match entry {
                ManifestDepEntry.found d => List.cons (Pair.pair k d) (Mote.found_deps rest),
                _ => Mote.found_deps rest,
            }
        }
    }

def Mote.dep_entry_errors (manifest : String) (entries : List (Pair String ManifestDepEntry)) : List (Pair String String) :=
    match entries {
        List.empty => List.empty,
        List.cons e rest => match e {
            Pair.pair k entry => match entry {
                ManifestDepEntry.invalid reason =>
                    List.cons (Pair.pair k (Mote.dep_error_message manifest k reason))
                        (Mote.dep_entry_errors manifest rest),
                _ => Mote.dep_entry_errors manifest rest,
            }
        }
    }

def Mote.dep_error_message (manifest : String) (dep : String) (reason : String) : String :=
    String.concat (String.concat (String.concat (String.concat
        "error: invalid dependency `" dep) "` in ") manifest)
        (String.concat ": " reason)

def Mote.dep_dirs_of (deps : List (Pair String Dependency)) : List (Pair String Path) :=
    match deps {
        List.empty => List.empty,
        List.cons e rest => match e {
            Pair.pair k d => match Dependency.located_dir d {
                Option.some dir => List.cons (Pair.pair k dir) (Mote.dep_dirs_of rest),
                Option.none => Mote.dep_dirs_of rest,
            }
        }
    }

// ─── Git dependencies: where `mote.lock` says they are ──────────────
//
// A `path` dependency is located by the manifest alone. A GIT dependency
// is not: `monad fetch` clones it into a content cache and records the
// commit here, so resolution reads `mote.lock` and derives the checkout
// directory. That is the whole of 3e's reader half -- the loader learns
// where the tree is, and the rest of resolution is unchanged.

/// `<home>/cache/git/checkouts/<sha256 url>/<commit>` -- the one
/// definition of where a checkout lands, shared with `build::git`'s
/// writer so a fetch and a resolution cannot disagree.
pub def Mote.git_checkout_dir (home : String) (url : String) (commit : String) : String :=
    home ++ "/cache/git/checkouts/" ++ Sha256.hash url ++ "/" ++ commit

/// The cache root: `$MONAD_HOME`, else `$HOME/.monad`, else none. The same
/// rule monadup and `monad install` use, via the helper they share.
#[partial]
def Mote.cache_home : IO (Option String) := do {
    let monad_home <- IO.get_env "MONAD_HOME";
    let home <- IO.get_env "HOME";
    return (Mote.toolchain_home_of monad_home home)
}

/// `m`, with `dep_dirs` filled in for git dependencies from the
/// `mote.lock` beside it.
///
/// Only motes that DECLARE a git dependency pay for the lock read, and a
/// missing, unreadable or foreign-version lock leaves the manifest exactly
/// as parsed -- resolution then has nothing to load, which is the honest
/// answer. Saying so loudly is `monad fetch --locked`'s job, not the
/// loader's: a `check` must not fail on a lockfile the build layer is
/// responsible for.
#[partial]
def Mote.with_locked_dirs (m : MoteManifest) : IO MoteManifest := do {
    if Bool.not (Mote.any_git_dep m.deps_full)
    then return m
    else do {
        let home <- Mote.cache_home;
        match home {
            Option.none => return m,
            Option.some h => Mote.with_locked_dirs_at h m
        }
    }
}

/// `with_locked_dirs` with the cache root given. The test suite needs it:
/// a fixture fetches into its own directory, and nothing in a test may
/// depend on the process's `$MONAD_HOME`.
#[partial]
pub def Mote.with_locked_dirs_at (home : String) (m : MoteManifest) : IO MoteManifest := do {
    if Bool.not (Mote.any_git_dep m.deps_full)
    then return m
    else do {
        let read <- Mote.read_lock_for m;
        Mote.with_locked_lock home m read
    }
}

/// One `mote.lock` per workspace: an inherited edge's commit lives in the
/// root's lock, not the member's. A member with no root lock still falls
/// back to its own, so an existing single-mote lock keeps working.
#[partial]
def Mote.read_lock_for (m : MoteManifest) : IO (Option LockRead) :=
    match m.workspace_root {
        Option.none => Mote.read_lock_at m.dir,
        Option.some root => do {
            let root_read <- Mote.read_lock_at root;
            match root_read {
                Option.some r => return (Option.some r),
                Option.none =>
                    if Path.beq root m.dir
                    then return Option.none
                    else Mote.read_lock_at m.dir,
            }
        }
    }

#[partial]
def Mote.read_lock_at (dir : Path) : IO (Option LockRead) := do {
    let read <- Lock.read (Path.child_under dir "mote.lock");
    match read {
        Result.err _ => return Option.none,
        Result.ok found => return found,
    }
}

#[partial]
def Mote.with_locked_lock (home : String) (m : MoteManifest) (found : Option LockRead) : IO MoteManifest :=
    match found {
        Option.none => return m,
        Option.some r => match r {
            LockRead.unsupported _ => return m,
            LockRead.loaded lock => return (Mote.fill_dep_dirs m lock home)
        }
    }

def Mote.fill_dep_dirs (m : MoteManifest) (lock : Lockfile) (home : String) : MoteManifest :=
    { m with dep_dirs := Mote.locked_dirs m.deps_full lock home }

/// `dep_dirs` rebuilt with git sources located: a `path` keeps the
/// manifest's own answer, a git source reads the lock, and a registry
/// source is absent until a registry exists.
#[partial]
def Mote.locked_dirs (deps : List (Pair String Dependency)) (lock : Lockfile) (home : String) : List (Pair String Path) :=
    match deps {
        List.empty => List.empty,
        List.cons e rest => match e {
            Pair.pair k d => match Mote.locked_dir_of lock home k d {
                Option.some dir => List.cons (Pair.pair k dir) (Mote.locked_dirs rest lock home),
                Option.none => Mote.locked_dirs rest lock home,
            }
        }
    }

def Mote.locked_dir_of (lock : Lockfile) (home : String) (key : String) (d : Dependency) : Option Path :=
    match d {
        Dependency.path _ => Dependency.located_dir d,
        Dependency.git url _tag _branch _rev subdir =>
            Mote.locked_checkout lock home key url subdir,
        Dependency.registry _req => Option.none,
    }

/// The checkout directory of the lock entry named `key`, when that entry
/// is a git entry for THIS url. A mismatched url is not located at all:
/// resolving the wrong repository silently is the failure a lock exists to
/// prevent.
def Mote.locked_checkout (lock : Lockfile) (home : String) (key : String) (url : String) (subdir : Option String) : Option Path :=
    match Mote.locked_entry lock key {
        Option.none => Option.none,
        Option.some e => match e.git {
            Option.none => Option.none,
            Option.some g =>
                if String.beq g.url url
                then Option.some (Path.child_under
                    (Path.unsafe (Mote.git_checkout_dir home g.url g.commit))
                    (Mote.subdir_or g.subdir subdir))
                else Option.none
        }
    }

/// The lock's `subdir` wins; a manifest that declares one the lock omits
/// still gets it (the lock is stale, and `--locked` is what says so).
def Mote.subdir_or (locked : Option Path) (declared : Option String) : String :=
    match locked {
        Option.some s => Path.to_string s,
        Option.none => match declared {
            Option.some d => d,
            Option.none => "",
        }
    }

#[partial]
def Mote.locked_entry (lock : Lockfile) (name : String) : Option LockedMote :=
    Mote.locked_entry_in lock.motes name

#[partial]
def Mote.locked_entry_in (entries : List LockedMote) (name : String) : Option LockedMote :=
    match entries {
        List.empty => Option.none,
        List.cons e rest => if String.beq e.name name then Option.some e else Mote.locked_entry_in rest name
    }

/// Whether any declared dependency is a git source -- the gate that keeps
/// the lock read off every ordinary mote's resolution path.
#[partial]
pub def Mote.any_git_dep (deps : List (Pair String Dependency)) : Bool :=
    match deps {
        List.empty => false,
        List.cons e rest => match e {
            Pair.pair _k d => match d {
                Dependency.git _ _ _ _ _ => true,
                _ => Mote.any_git_dep rest,
            }
        }
    }

/// `[lib] path`, joined onto the mote's own directory, or the conventional
/// `src/lib.mo` when the table (or its `path`) is absent.
///
/// The default is the whole point of the field existing: an undeclared
/// `[lib]` already resolves to `src/lib.mo` (that filename is hardcoded in
/// resolution), so a manifest that restates it says nothing. Recording the
/// resolved path here is what lets the gate below ask the filesystem a
/// question the pure parser cannot.
///
/// `[[bin]]` is deliberately NOT the same shape: a bin table can name
/// several targets, so those default per ENTRY (see `Mote.bin_targets`),
/// and an absent table defaults to one target rather than to a filename.
def Mote.lib_target_path (dir : Path) (root : BTreeMap String Toml.Value) : Option Path :=
    match Mote.joined_table_path dir (Toml.table_get "lib" root) "path" {
        Option.some p => Option.some p,
        Option.none => Option.some (Mote.default_path dir "src/lib.mo"),
    }

/// The mote's binary targets, in declaration order.
///
/// Three cases, and the middle one is a spelling rather than a second
/// meaning: `[[bin]]` (the canonical form, an array of tables) wins; the
/// singular `[bin]` table is read as one target (`[bin]` and `[[bin]]` are
/// the same table read two ways, and `Toml.header_conflict` already refuses
/// to have both); and with neither, the conventional `src/main.mo` named
/// after the mote.
///
/// `Toml.array_at` is what separates the first two: an array of tables
/// parses to `Toml.Value.array`, so it answers with the elements, while the
/// singular table answers with nothing and falls through.
def Mote.bin_targets (dir : Path) (mote_name : String) (root : BTreeMap String Toml.Value) : List BinTarget :=
    match Toml.array_at "bin" root {
        List.empty => match Toml.table_get "bin" root {
            Option.some v => match v {
                Toml.Value.table sub => List.cons (Mote.bin_target_of dir mote_name sub) List.empty,
                _ => List.cons (Mote.default_bin_target dir mote_name) List.empty
            },
            Option.none => List.cons (Mote.default_bin_target dir mote_name) List.empty
        },
        List.cons _ _ => Mote.bin_targets_of_values dir mote_name (Toml.array_at "bin" root)
    }

def Mote.bin_targets_of_values (dir : Path) (mote_name : String) (entries : List Toml.Value) : List BinTarget :=
    match entries {
        List.empty => List.empty,
        List.cons v rest =>
            match v {
                Toml.Value.table sub =>
                    List.cons (Mote.bin_target_of dir mote_name sub)
                        (Mote.bin_targets_of_values dir mote_name rest),
                // A `[[bin]]` element that is not a table declares nothing to
                // build; skipped rather than failing the whole manifest, the
                // same rule `Mote.strings_of_values` applies to `[link] libs`.
                _ => Mote.bin_targets_of_values dir mote_name rest
            }
    }

/// The one implicit target: `src/main.mo`, named after the mote.
///
/// Not a check that the file is there -- this is pure.
/// `choose_bin_target` (cli/src/main.mo) refuses when it is not
/// (`error: mote \`lang\` has no [bin] target to build`), which is how a
/// library mote keeps needing no `[[bin]]` while a binary mote keeps building
/// without declaring one.
def Mote.default_bin_target (dir : Path) (mote_name : String) : BinTarget :=
    let t : BinTarget := {
        path := Mote.default_path dir "src/main.mo",
        name := mote_name,
        features := List.empty,
    } in
    t

/// One `[[bin]]` entry: its own `path` and `name`, each falling back to the
/// conventional value when the entry names none.
def Mote.bin_target_of (dir : Path) (mote_name : String) (sub : BTreeMap String Toml.Value) : BinTarget :=
    let declared := Mote.joined_table_path dir (Option.some (Toml.Value.table sub)) "path" in
    let path : Path := match declared {
        Option.some p => p,
        Option.none => Mote.default_path dir "src/main.mo",
    } in
    let named := Mote.string_value (Toml.table_get "name" sub) in
    let name : String := match named {
        Option.some n => n,
        Option.none => mote_name,
    } in
    let features := Mote.string_list (Toml.table_get "features" sub) in
    let t : BinTarget := { path := path, name := name, features := features } in
    t

// ─── Features and dependency policy ────────────────────────────────────

def Mote.feature_entries_go (entries : List (Pair String Toml.Value)) :
    List (Pair String (List String)) :=
    Mote.feature_entries_go_list entries List.empty

def Mote.feature_entries_go_list (entries : List (Pair String Toml.Value))
    (acc : List (Pair String (List String))) : List (Pair String (List String)) :=
    match entries {
        List.empty => List.reverse acc,
        List.cons p rest =>
            match p.second {
                Toml.Value.array _ =>
                    Mote.feature_entries_go_list rest
                        (List.cons (Pair.pair p.first (Mote.string_list (Option.some p.second))) acc),
                _ => Mote.feature_entries_go_list rest acc
            }
    }

def Mote.feature_entries (root : BTreeMap String Toml.Value) :
    List (Pair String (List String)) :=
    match Toml.table_get "features" root {
        Option.some v => match v {
            Toml.Value.table sub => Mote.feature_entries_go (BTreeMap.to_list sub),
            _ => List.empty
        },
        Option.none => List.empty
    }

def Mote.optional_flag (sub : BTreeMap String Toml.Value) : Bool :=
    match Toml.table_get "optional" sub {
        Option.some v => match v {
            Toml.Value.boolean b => b,
            _ => false
        },
        Option.none => false
    }

def Mote.default_features_flag (sub : BTreeMap String Toml.Value) : Bool :=
    match Toml.table_get "default-features" sub {
        Option.some v => match v {
            Toml.Value.boolean b => b,
            _ => true
        },
        Option.none => true
    }

def Mote.dep_policy_of_table (sub : BTreeMap String Toml.Value) : DepPolicy :=
    let optional := Mote.optional_flag sub in
    let features := Mote.string_list (Toml.table_get "features" sub) in
    let default_features := Mote.default_features_flag sub in
    let p : DepPolicy :=
        { optional := optional, features := features,
            default_features := default_features } in
    p

def Mote.policies_of_entries (entries : List (Pair String Toml.Value)) :
    List (Pair String DepPolicy) :=
    Mote.policies_of_entries_go entries List.empty

def Mote.policies_of_entries_go (entries : List (Pair String Toml.Value))
    (acc : List (Pair String DepPolicy)) : List (Pair String DepPolicy) :=
    match entries {
        List.empty => List.reverse acc,
        List.cons p rest =>
            match p.second {
                Toml.Value.table dep =>
                    Mote.policies_of_entries_go rest
                        (List.cons (Pair.pair p.first (Mote.dep_policy_of_table dep)) acc),
                _ => Mote.policies_of_entries_go rest acc
            }
    }

def Mote.policies_of_table (found : Option Toml.Value) :
    List (Pair String DepPolicy) :=
    match found {
        Option.some v => match v {
            Toml.Value.table sub => Mote.policies_of_entries (BTreeMap.to_list sub),
            _ => List.empty
        },
        Option.none => List.empty
    }

def Mote.policies_of_dep_tables (tables : List (BTreeMap String Toml.Value)) :
    List (Pair String DepPolicy) :=
    Mote.policies_of_dep_tables_go tables List.empty

def Mote.policies_of_dep_tables_go (tables : List (BTreeMap String Toml.Value))
    (acc : List (Pair String DepPolicy)) : List (Pair String DepPolicy) :=
    match tables {
        List.empty => List.reverse acc,
        List.cons t rest =>
            Mote.policies_of_dep_tables_go rest
                (List.append acc (Mote.policies_of_entries (BTreeMap.to_list t)))
    }

def Mote.script_dep_policies (root : BTreeMap String Toml.Value) :
    List (Pair String DepPolicy) :=
    Mote.policies_of_dep_tables (Mote.script_dep_tables root)

// ─── Scripts ───────────────────────────────────────────────────────────

def Mote.script_targets (dir : Path) (root : BTreeMap String Toml.Value) : List ScriptTarget :=
    Mote.script_targets_of_values dir (Toml.array_at "script" root)

def Mote.script_targets_of_values (dir : Path) (entries : List Toml.Value) : List ScriptTarget :=
    match entries {
        List.empty => List.empty,
        List.cons v rest =>
            match v {
                Toml.Value.table sub =>
                    match Mote.script_target_of dir sub {
                        Option.some t => List.cons t (Mote.script_targets_of_values dir rest),
                        Option.none => Mote.script_targets_of_values dir rest
                    },
                _ => Mote.script_targets_of_values dir rest
            }
    }

/// One `[[script]]`: `name` required, `path` defaulting to
/// `scripts/<name>.mo`, `mote` optional.
def Mote.script_target_of (dir : Path) (sub : BTreeMap String Toml.Value) : Option ScriptTarget :=
    match Mote.string_value (Toml.table_get "name" sub) {
        Option.none => Option.none,
        Option.some name =>
            let declared := Mote.joined_table_path dir (Option.some (Toml.Value.table sub)) "path" in
            let path : Path := match declared {
                Option.some p => p,
                Option.none => Mote.default_path dir (String.concat "scripts/" (String.concat name ".mo")),
            } in
            let t : ScriptTarget := {
                name := name,
                path := path,
                mote := Mote.string_value (Toml.table_get "mote" sub),
                features := Mote.string_list (Toml.table_get "features" sub),
            } in
            Option.some t
    }

// ─── Assets ─────────────────────────────────────────────────────────
//
// An `[[asset]]` declares content the toolchain produces or fetches rather
// than compiles. Two spellings, discriminated by what the entry declares:
//
//   [[asset]]
//   name    = "web"                     # the verb name and the db/ slug
//   script  = "build"                   # a `[[script]]` name ...
//   outputs = ["dist/web.js", "dist/web_runtime.js"]
//
//   [[asset]]
//   name   = "fonts"
//   url    = "https://example.test/x.woff2"
//   sha256 = "..."                      # REQUIRED: an unpinned URL is not
//   output = "dist/x.woff2"             # input-addressable
//
// A `generated` asset may also name `command`/`args` instead of `script`
// (a shipped generator that is not a `[[script]]` of this mote), and
// `inputs` for a generator's non-`.mo` input files. The two spellings are
// mutually exclusive; an entry that declares both a `script` and a `url`
// is refused rather than silently preferring one.

/// `[[asset]]` entries, in declaration order.
def Mote.asset_targets (dir : Path) (root : BTreeMap String Toml.Value) : List AssetTarget :=
    Mote.asset_targets_of_values dir (Toml.array_at "asset" root)

def Mote.asset_targets_of_values (dir : Path) (entries : List Toml.Value) : List AssetTarget :=
    match entries {
        List.empty => List.empty,
        List.cons v rest =>
            match v {
                Toml.Value.table sub =>
                    match Mote.asset_target_of dir sub {
                        Option.some t => List.cons t (Mote.asset_targets_of_values dir rest),
                        Option.none => Mote.asset_targets_of_values dir rest
                    },
                _ => Mote.asset_targets_of_values dir rest
            }
    }

/// One `[[asset]]`: `name` and at least one output are required; `script`
/// or `url` + `sha256` decides the kind, and `command` is the escape hatch
/// for a generator that is not a `[[script]]`. `none` for an entry that
/// declares nothing materialisable, which `asset_targets_of_values` skips --
/// the same "skip one bad entry, do not fail the manifest" rule
/// `Mote.bin_targets_of_values` applies.
def Mote.asset_target_of (dir : Path) (sub : BTreeMap String Toml.Value) : Option AssetTarget :=
    let owned : BTreeMap String Toml.Value := sub in
    match Mote.string_value (Toml.table_get "name" owned) {
        Option.none => Option.none,
        Option.some name => Mote.asset_target_named dir name sub
    }

/// Read a `Shared`'s payload WITHOUT a `Copy`: destructure the handle to get its
/// view, then hand the payload to `f`. The wrapper may be matched any number of
/// times (its `Copy` is unconditional) and the view is never extracted, so no
/// clone of the payload is made and the affine budget is untouched.
///
/// This is the shape a non-`Copy` payload needs. `View.clone` is `[Copy A]`-gated
/// and a `BTreeMap` has no `Copy`, so a manifest table read three or four times
/// per def has no other route: pass the handle, read through it.
#[terminating]
def Mote.with_shared (s : Shared A) (f : View A -> B) : B :=
    match s {
        Shared.of_view view => f view,
    }

def Mote.asset_target_named (dir : Path) (name : String)
    (sub : BTreeMap String Toml.Value) : Option AssetTarget :=
    // The table is read SEVERAL times below, and a `BTreeMap` has no `Copy`.
    // `Shared` gives the repetition a `Copy` handle and `View.read` is what
    // reads through it, so the map is never cloned and the second read is
    // not a second owner.
    let shared : Shared (BTreeMap String Toml.Value) := Shared.of sub in
    let outputs := Mote.with_shared shared (fn v => View.read v (fn t => Mote.asset_output_paths dir t)) in
    if List.is_empty outputs
    then Option.none
    else Mote.with_shared shared (fn v =>
        View.read v (fn t => Mote.asset_target_sourced dir name outputs t))

def Mote.asset_target_sourced (dir : Path) (name : String) (outputs : List Path)
    (sub : BTreeMap String Toml.Value) : Option AssetTarget :=
    let shared : Shared (BTreeMap String Toml.Value) := Shared.of sub in
    let inputs := Mote.with_shared shared (fn v => View.read v (fn t => Mote.asset_input_paths dir t)) in
    let url := Mote.with_shared shared (fn v => View.read v (fn t => Mote.string_value (Toml.table_get "url" t))) in
    let pinned := Mote.with_shared shared (fn v => View.read v (fn t => Mote.string_value (Toml.table_get "sha256" t))) in
    let script := Mote.with_shared shared (fn v => View.read v (fn t => Mote.string_value (Toml.table_get "script" t))) in
    let command := Mote.with_shared shared (fn v => View.read v (fn t => Mote.string_value (Toml.table_get "command" t))) in
    let args := Mote.with_shared shared (fn v => View.read v (fn t => Mote.string_array_value (Toml.table_get "args" t))) in
    let generator := Mote.with_shared shared (fn v => View.read v (fn t => Mote.string_value (Toml.table_get "generator" t))) in
    match url {
        // A URL makes it a FETCH, and a fetch without a pin is refused: the
        // store would otherwise hold bytes under an address that does not
        // determine them.
        Option.some u =>
            match pinned {
                Option.some sum =>
                    let t : AssetTarget := {
                        name := name,
                        source := AssetSource.fetched u sum,
                        outputs := outputs,
                        inputs := inputs,
                    } in
                    Option.some t,
                // An unpinned fetch is a mistake, not an asset: skipping it
                // keeps the manifest usable while making `monad asset --list`
                // the place a user notices the entry is not there.
                Option.none => Option.none,
            },
        Option.none => Mote.asset_generated dir name outputs inputs script command args generator
    }

/// The `generated` half of `asset_target_sourced`: a `[[script]]` name (run
/// through this mote's closure) or a `command`/`args` pair.
def Mote.asset_generated (dir : Path) (name : String) (outputs : List Path)
    (inputs : List Path) (script : Option String) (command : Option String)
    (args : List String) (generator : Option String) : Option AssetTarget :=
    match script {
        Option.some s =>
            // A `[[script]]` name is run as `script <name>`, which keeps that
            // script's own closure, feature selection and working directory:
            // an asset never re-implements how a script is built.
            Option.some (Mote.asset_made name
                (AssetSource.generated "script" (List.cons s args)) outputs inputs),
        Option.none => match command {
            Option.some c =>
                Option.some (Mote.asset_made name (AssetSource.generated c args) outputs inputs),
            Option.none =>
                Mote.asset_generator_entry dir name outputs inputs generator
        }
    }

/// A generator declared inline as `generator = "scripts/gen.mo"`: the
/// command is this toolchain's compiler, run over that file. This is the
/// spelling the web templates use, because their generator IS a `.mo` file
/// in the project rather than a `[[script]]`.
def Mote.asset_generator_entry (dir : Path) (name : String) (outputs : List Path)
    (inputs : List Path) (generator : Option String) : Option AssetTarget :=
    match generator {
        Option.none => Option.none,
        Option.some g =>
            let path := Path.to_string (Path.child_under dir g) in
            Option.some (Mote.asset_made name
                (AssetSource.generated "monad" (List.cons "run" (List.cons path List.empty)))
                outputs inputs)
    }

def Mote.asset_made (name : String) (source : AssetSource) (outputs : List Path)
    (inputs : List Path) : AssetTarget :=
    { name := name, source := source, outputs := outputs, inputs := inputs }

/// `outputs` (a list) with `output` (a single string) as the older, simpler
/// spelling. Either may be absent; an entry with neither is skipped.
def Mote.asset_output_paths (dir : Path) (sub : BTreeMap String Toml.Value) : List Path :=
    let shared : Shared (BTreeMap String Toml.Value) := Shared.of sub in
    let many := Mote.with_shared shared (fn v => View.read v (fn t =>
        Mote.asset_join_paths dir (Mote.string_array_value (Toml.table_get "outputs" t)))) in
    match many {
        List.cons _ _ => many,
        List.empty => Mote.with_shared shared (fn v => View.read v (fn t =>
            match Mote.string_value (Toml.table_get "output" t) {
                Option.none => List.empty,
                Option.some one => List.cons (Path.child_under dir one) List.empty,
            })),
    }

def Mote.asset_input_paths (dir : Path) (sub : BTreeMap String Toml.Value) : List Path :=
    Mote.asset_join_paths dir (Mote.string_array_value (Toml.table_get "inputs" sub))

#[terminating]
def Mote.asset_join_paths (dir : Path) (rels : List String) : List Path :=
    match rels {
        List.empty => List.empty,
        List.cons r rest => List.cons (Path.child_under dir r) (Mote.asset_join_paths dir rest)
    }

/// Parse a manifest's text for `[[script]]` entries. Used at a virtual
/// workspace root, where `Mote.discover` returns `none`.
pub def Mote.script_targets_of_text (dir : Path) (text : String) : List ScriptTarget :=
    match Toml.parse text {
        err _ => List.empty,
        ok root => Mote.script_targets dir root
    }

#[terminating]
def Mote.script_dep_tables_go (entries : List (Pair String Toml.Value)) : List (BTreeMap String Toml.Value) :=
    match entries {
        List.empty => List.empty,
        List.cons p rest =>
            match p.second {
                Toml.Value.table sub => List.cons sub (Mote.script_dep_tables_go rest),
                _ => Mote.script_dep_tables_go rest
            }
    }

def Mote.script_dep_tables (root : BTreeMap String Toml.Value) : List (BTreeMap String Toml.Value) :=
    match Toml.table_get "script-dependencies" root {
        Option.some v => match v {
            Toml.Value.table sub => Mote.script_dep_tables_go (BTreeMap.to_list sub),
            _ => List.empty
        },
        Option.none => List.empty
    }

#[terminating]
def Mote.script_dep_names_go (tables : List (BTreeMap String Toml.Value)) : List String :=
    match tables {
        List.empty => List.empty,
        List.cons t rest =>
            List.append (Mote.table_keys (Option.some (Toml.Value.table t)))
                (Mote.script_dep_names_go rest)
    }

/// The dependency names declared by `[script-dependencies.<script>]`.
/// They are merged into the owning manifest's closure for resolution, so a
/// script can `use` them like any declared dependency.
pub def Mote.script_dep_names (root : BTreeMap String Toml.Value) : List String :=
    Mote.script_dep_names_go (Mote.script_dep_tables root)

#[terminating]
def Mote.script_dep_entries_go (dir : Path) (tables : List (BTreeMap String Toml.Value)) :
    List (Pair String ManifestDepEntry) :=
    match tables {
        List.empty => List.empty,
        List.cons t rest =>
            List.append (Mote.table_dep_entries dir (Option.some (Toml.Value.table t)))
                (Mote.script_dep_entries_go dir rest)
    }

pub def Mote.script_dep_entries (dir : Path) (root : BTreeMap String Toml.Value) :
    List (Pair String ManifestDepEntry) :=
    Mote.script_dep_entries_go dir (Mote.script_dep_tables root)

/// A table's string field, joined onto the mote's own directory so the
/// value is a path usable exactly as stored -- `raw_path_join`'s rules
/// for an empty `dir` and an absolute value included. Shared by the
/// manifest's `[lib] path` and `[[bin]] path` and the tool config's
/// `[build] target-dir`, which want it identically.
def Mote.joined_table_string (dir : Path) (table : Option Toml.Value) (key : String) : Option String :=
    match Mote.table_string table key {
        Option.none => Option.none,
        Option.some p => Option.some (Path.to_string (Path.child_under dir p))
    }

/// `[lib] path` / `[[bin]] path` / `[[script]] path`: the one place a
/// manifest-declared FILE path crosses into `Path`. The joined spelling is
/// preserved verbatim -- a declared `lib/../lib/main.mo` stays exactly that,
/// because resolution compares this spelling and only the loader's final
/// winner is normalized. (A declared `path = ""` still joins to the mote's
/// own directory, including the empty spelling when the mote IS the working
/// directory; that is the existing meaning, not a new sentinel.)
def Mote.joined_table_path (dir : Path) (table : Option Toml.Value) (key : String) : Option Path :=
    match Mote.joined_table_string dir table key {
        Option.none => Option.none,
        Option.some p => Option.some (Path.unsafe p)
    }

/// A compiler-known default under the mote's directory, as a `Path`.
def Mote.default_path (dir : Path) (rel : String) : Path :=
    Path.child_under dir rel

/// A string-array field of a sub-table (`[link] libs = ["m", "pthread"]`),
/// empty when the table, the key, or the array is absent. Non-string
/// entries are skipped rather than failing the whole manifest: a bad
/// `libs` entry should not stop the mote from resolving.
def Mote.table_string_array (found : Option Toml.Value) (key : String) : List String :=
    match found {
        Option.none => List.empty,
        Option.some v => match v {
            Toml.Value.table sub => Mote.string_array_value (Toml.table_get key sub),
            _ => List.empty
        }
    }

def Mote.string_array_value (found : Option Toml.Value) : List String :=
    match found {
        Option.none => List.empty,
        Option.some v => match v {
            Toml.Value.array items =>
                // The local annotation is load-bearing: `List.filter_map`
                // is polymorphic in its result, and nothing else in this
                // position pins `B` to `String`.
                let as_string : Toml.Value -> Option String :=
                    fn item => match item {
                        Toml.Value.string str => Option.some str,
                        _ => Option.none,
                    } in
                List.filter_map as_string items,
            _ => List.empty
        }
    }

/// A string field of a sub-table, if both the table and the field are there.
def Mote.table_string (found : Option Toml.Value) (key : String) : Option String :=
    match found {
        Option.none => Option.none,
        Option.some v => match v {
            Toml.Value.table sub => Mote.string_value (Toml.table_get key sub),
            _ => Option.none
        }
    }

def Mote.string_value (found : Option Toml.Value) : Option String :=
    match found {
        Option.none => Option.none,
        Option.some v => match v {
            Toml.Value.string s => Option.some s,
            _ => Option.none
        }
    }

/// The keys of a dependency table. Each dependency is its own sub-table
/// (`[dependencies.std]`), so the KEY is the mote name and the value is
/// where it came from -- which resolution does not need, only the name.
def Mote.table_keys (found : Option Toml.Value) : List String :=
    match found {
        Option.none => List.empty,
        Option.some v => match v {
            // The lambda's parameter type is written; the field read needs
            // it, because `p.first` desugars to a bare `{ .. }` field-pattern
            // match. This replaced a monomorphic `def Pair.first` helper
            // (`mote.mo`'s own un-workaround, after the field-pattern fix),
            // and two spellings of that removal were tried and both fail --
            // worth recording, because this is the corpus's only site with
            // the shape. An UNANNOTATED lambda (`fn p => p.first`) leaves the
            // parameter a hole: `List.map`'s type variable is solved from its
            // SECOND argument, so the check of the first reports
            // `cannot resolve `{ .. }`: the matched value's type isn't known
            // here`. A GENERIC accessor passed as a value (`List.map
            // Pair.first`) keeps its own type variables unsolved at the call
            // and reports `type mismatch: expected (List ((Pair A) B)),
            // found (List String)`. Neither is the field-pattern bug.
            Toml.Value.table sub => List.map (fn (p : Pair String Toml.Value) => p.first) (BTreeMap.to_list sub),
            _ => List.empty
        }
    }

// ─── The installed toolchain root ────────────────────────────────────
//
// A mote in its own repository has no compiler checkout to resolve
// `init`/`std`/`runtime` from, so resolution needs one more anchor: the
// directory of an INSTALLED toolchain -- what `scripts/monadup` unpacks
// into `~/.monad/downloads/<tag>/` and marks active with `~/.monad/
// active`. This section discovers that directory.
//
// What consumes it is `module.mo` (module resolution), `lang/src/
// codegen/test/*` and `cli/src/main.mo` (the C runtime), so nothing here
// knows about modules or files beyond joining segments: `module.mo`
// imports THIS file, so the dependency cannot run the other way.
//
// Every function that touches the environment or the filesystem has its
// DECISION factored out into a pure one beside it. That is not style:
// there is no `set_env` native in this corpus and the test runner is one
// process, so a branch that reads an environment variable can only be
// exercised from outside it. The pure half is what a row can assert.

/// An environment variable's value, or the contents of a file that
/// carries one, reduced to `none` when there is nothing usable in it.
///
/// Two callers, one rule, and both halves of it are load-bearing.
/// `monadup` writes the active version with `echo "$tag" > "$active_file"`,
/// so those CONTENTS carry a trailing newline which must not survive into
/// a path: `downloads/nightly-1\n` is a directory that never exists, and
/// the failure mode of keeping it is a silent "no toolchain installed".
/// As an environment reader the same rule covers the other shape --
/// `MONAD_HOME=` in a shell that inherited the variable unset is the same
/// situation as not setting it, where a home named `""` would build every
/// candidate path one level off the working directory.
def non_empty_env (v : Option String) : Option String :=
    match v {
        Option.none => Option.none,
        Option.some s =>
            let t := String.trim s in
            if String.is_empty t then Option.none else Option.some t
    }

/// `<home>/downloads/<tag>` -- the version directory `monadup` installs a
/// tag into, and the only shape of a toolchain home this module assumes.
def Mote.version_dir (home : String) (tag : String) : String :=
    raw_path_join (raw_path_join home "downloads") tag

/// `<home>/.monad` -- the install root `scripts/monadup` uses when
/// `MONAD_HOME` says nothing (`${MONAD_HOME:-$HOME/.monad}`), and therefore
/// what an unset variable has to mean here too. Reading `$HOME` as the home
/// itself would look one level too high for `active` and one too high for
/// `downloads/`, i.e. find nothing on exactly the machines that installed a
/// nightly the ordinary way.
def Mote.monad_default_home (home : String) : String :=
    raw_path_join home ".monad"

/// Which home an installed toolchain lives under: `$MONAD_HOME` when it
/// is set -- monadup's own variable, and the one that makes the layout
/// testable against a fixture -- else `$HOME/.monad`. `none` when neither
/// is set: a process with no home has nowhere to look, and that is not an
/// error.
def Mote.toolchain_home_of (monad_home : Option String) (home : Option String) : Option String :=
    match non_empty_env monad_home {
        Option.some h => Option.some h,
        Option.none =>
            match non_empty_env home {
                Option.none => Option.none,
                Option.some h => Option.some (Mote.monad_default_home h)
            }
    }

/// The version directory an `active` file's contents name, or `none` when
/// they name no tag. Split out from the decision below so that the IO side
/// can probe exactly this ONE directory before committing to it.
def Mote.active_version_dir (home : String) (active : Option String) : Option String :=
    match non_empty_env active {
        Option.none => Option.none,
        Option.some tag => Option.some (Mote.version_dir home tag)
    }

/// The toolchain root under `home`, given the `active` file's raw contents
/// and whether the version directory they name exists.
///
/// Pure by construction -- both reads are arguments -- which is the whole
/// reason the layout is assertable from a unit row (see this section's
/// header on the missing `set_env` native).
///
/// `version_dir_exists` is worth checking: an `active` file naming a
/// version that has since been deleted (a hand `rm -rf`, `monadup clean`)
/// must resolve to NO toolchain rather than to a directory that is not
/// there, because a wrong root is worse than no root -- it produces
/// candidate paths that look plausible in a resolution error and open
/// nothing.
def Mote.toolchain_root_in_home (home : String) (active : Option String) (version_dir_exists : Bool) : Option String :=
    match Mote.active_version_dir home active {
        Option.none => Option.none,
        Option.some dir =>
            if version_dir_exists then Option.some dir else Option.none
    }

/// A file's contents, or `none` when it is not there at all (`not_found`)
/// -- "no `~/.monad/active`", "no `mote.toml` in this directory" are the
/// ordinary states every caller here probes for.
///
/// Any OTHER read failure is reported on stderr before it reads as
/// absent: the callers' own types (`Option MoteManifest`, a member list)
/// have no error channel, and an unreadable manifest must not pass
/// silently for a missing one.
pub def read_file_or_none (path : Path) : IO (Option String) := do {
    let r <- IO.read_file path;
    read_result_or_none path r
}

def read_result_or_none (path : Path) (r : Result StreamError String) : IO (Option String) :=
    match r {
        Result.ok text => IO.pure (Option.some text),
        Result.err e =>
            if StreamError.is_not_found e
            then IO.pure Option.none
            else do {
                IO.write_stderr ("error: reading " ++ Path.to_string path ++ ": " ++ e.message ++ "\n");
                return Option.none
            }
    }

/// `IO.is_dir` of a directory that may not have been named at all --
/// `false` when nothing named one, so a caller probes unconditionally.
/// `Path.path ""` would answer `false` too (`is_dir` on an empty path),
/// but only by accident of the native, which is not something to rely on.
def path_option_is_dir (p : Option String) : IO Bool := do {
    match p {
        Option.none => return false,
        Option.some dir => IO.is_dir (Path.path dir)
    }
}

/// Where an installed toolchain's mote sources live, if there is one.
///
/// `$MONAD_ROOT` first, honoured VERBATIM and deliberately neither
/// existence- nor shape-checked: an explicit variable is an instruction,
/// and a user who points it somewhere useless should get an ordinary
/// "unknown module" listing the candidate paths rather than a silent
/// fallback to a `~/.monad` they may not even have. It is also the one
/// root a test can install with nothing but a shell variable.
///
/// Otherwise monadup's install: `$MONAD_HOME` (default `$HOME/.monad`),
/// the tag its `active` file names, and `<home>/downloads/<tag>` -- which
/// IS existence-checked, because that one is a guess rather than an
/// instruction.
///
/// `none`, never an error: a development checkout has no `~/.monad`, and
/// resolution reads "no root" as "no candidates from this tier".
pub def Mote.toolchain_root : IO (Option String) := do {
    let root <- IO.get_env "MONAD_ROOT";
    match non_empty_env root {
        Option.some r => return (Option.some r),
        Option.none => Mote.toolchain_root_from_home
    }
}

/// The monadup half of `Mote.toolchain_root`, split out so that the
/// `$MONAD_ROOT` branch above reads as the one-line precedence rule it is.
def Mote.toolchain_root_from_home : IO (Option String) := do {
    let monad_home <- IO.get_env "MONAD_HOME";
    let home <- IO.get_env "HOME";
    match Mote.toolchain_home_of monad_home home {
        Option.none => return Option.none,
        Option.some h => do {
            let contents <- read_file_or_none (Path.path (raw_path_join h "active"));
            let dir_exists <- path_option_is_dir (Mote.active_version_dir h contents);
            return (Mote.toolchain_root_in_home h contents dir_exists)
        }
    }
}

/// The paths a toolchain root offers for one file, given as segments:
/// `Mote.toolchain_candidates root ["std", "src", "map.mo"]` is
/// `["<root>/std/src/map.mo"]`, and the same call with
/// `["runtime", "src", "runtime.c"]` is the C runtime.
///
/// A LIST of one rather than a bare `String`, because both callers splice
/// it into a candidate cascade they already have (`resolve_module_file`'s
/// miss tier, `resolve_runtime_src`'s list), and because segments keep the
/// `prelude` alias at the CALL SITE: `prelude` lives in `init`, so its
/// segments are `["init", "src", "prelude.mo"]`, and that special case
/// already belongs to `module.mo`'s `ambient_file`.
///
/// `raw_path_join` fold, not `++`, for the same reason
/// `MoteManifest.src_root` uses it: a relative root (`.`, which is what a
/// bare `monad check` produces) must still yield a path resolution can
/// open, and an absolute root must not acquire a prefix.
def Mote.toolchain_candidates (root : String) (segs : List String) : List String :=
    [join_segments root segs]

#[terminating segs]
def join_segments (base : String) (segs : List String) : String :=
    match segs {
        List.empty => base,
        List.cons s rest => join_segments (raw_path_join base s) rest
    }

/// The line to print when an AMBIENT module (`prelude`/`init`/`std`) misses
/// because this machine has no usable toolchain root, or `none` when there
/// is nothing to say.
///
/// This is the out-of-the-box failure an external mote hits: with no
/// checkout above the working directory and no install, resolution has no
/// anchor for `init`/`std` at all, and what the user sees is one
/// `unresolved module:` line per module followed by a wall of `unknown
/// variable` for every name those modules would have provided -- none of
/// which names `monadup`, `MONAD_ROOT` or `MONAD_HOME`. Naming the three
/// ways out is the whole function.
///
/// Pure -- the root and whether that root carries the ambient motes are
/// both ARGUMENTS -- so the wording is assertable from a row and the IO
/// half is one caller (`lang/src/module.mo`'s `report_missing_toolchain`).
///
/// It takes both facts rather than the root alone because the two failure
/// shapes need different sentences: "no toolchain on this machine" is
/// answered by installing one, while "the root you pointed at has no
/// `init/src`" is answered by correcting it. Advice to install a toolchain
/// the user already has is worse than no advice, which is exactly what a
/// `root`-only signature could not avoid saying.
///
/// `root_has_sources` is not consulted for the `none` arm: a machine with
/// no root has nothing for it to describe.
def Mote.toolchain_missing_hint (root : Option String) (root_has_sources : Bool) : Option String :=
    match root {
        Option.none => Option.some (String.concat_all [
            "hint: this machine has no monad toolchain, and `init`/`std` come from one -- ",
            "`monadup install` (latest nightly), or point MONAD_ROOT at a monad checkout ",
            "(MONAD_HOME at an install home), or declare them as [dependencies.<name>] ",
            "path entries in mote.toml",
        ]),
        Option.some r =>
            if root_has_sources then Option.none
            else Option.some (String.concat "hint: MONAD_ROOT=" (String.concat r
                (String.concat_all [
                    " has no init/src -- point it at a monad checkout or an unpacked toolchain ",
                    "root (what `monadup` installs), or declare the motes as ",
                    "[dependencies.<name>] path entries in mote.toml",
                ])))
    }

// ─── The inline `#![mote { ... }]` annotation ────────────────────────
//
// A file outside any mote can declare its own inline instead of shipping a
// `mote.toml`. The spelling mirrors the manifest's own fields so a reader
// who knows one knows the other:
//
//     #![mote { name := "structs", deps := [init, std], libs := [m] }]
//
// Only `name`, `deps` and `libs` are accepted, and an unknown key is a
// DIAGNOSTIC rather than a silent drop (`mote_attr_unknown_keys`): the
// whole point of moving `examples/` off the resolution cascade is that the
// annotation is load-bearing, and a key no reader consumes would look
// load-bearing while doing nothing.

/// Flatten an attribute's arg list into a plain list of entries.
///
/// This is the load-bearing part of reading the attribute at all, because
/// the two parsers spell a `{ ... }` block differently and NEITHER spelling
/// is wrong: `lang/src/parser.mo`'s `attr_arg_named_close` wraps the
/// block's entries in ONE `AttrArg.group`, while `rust/core/src/parser.rs`'s
/// `attr_arg_parser` returns a `Vec` per call and so flattens the very same
/// entries straight onto `attr.args`. A reader that assumed either shape
/// would silently find nothing under the other compiler — the same class of
/// divergence that let the A2/A3 registry causes go stale for two commits.
def mote_attr_flatten (args : List AttrArg) : List AttrArg :=
    match args {
        List.empty => List.empty,
        List.cons a rest =>
            match a {
                AttrArg.group items => List.append items (mote_attr_flatten rest),
                _ => List.cons a (mote_attr_flatten rest)
            }
    }

/// The value bound to `key` in the annotation's `{ ... }` block, or `none`.
def Mote.mote_attr_named (attr : Attribute) (key : String) : Option AttrArg :=
    mote_attr_named_in (mote_attr_flatten attr.args) key

def mote_attr_named_in (entries : List AttrArg) (key : String) : Option AttrArg :=
    match entries {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                AttrArg.named name value =>
                    if String.beq (show_identifier name) key
                    then Option.some value
                    else mote_attr_named_in rest key,
                _ => mote_attr_named_in rest key
            }
    }

/// One entry rendered as a plain string: `init` and `"init"` name the same
/// mote, so both spellings are accepted. `none` for a number or a nested
/// block, which name nothing.
def attr_arg_as_string (a : AttrArg) : Option String :=
    match a {
        AttrArg.ident i => Option.some (show_identifier i),
        AttrArg.str s => Option.some s,
        AttrArg.num _ => Option.none,
        AttrArg.named _ _ => Option.none,
        AttrArg.group _ => Option.none
    }

/// A `[a, b]` / `[a]` / `a` entry rendered as a list of names.
///
/// The single-element case is not politeness: the two parsers disagree
/// about it. `deps := [init, std]` is an `AttrArg.group` under both, but
/// `deps := [init]` is a group of one self-hosted and a BARE
/// `AttrArg.ident` under the Rust reference, whose `wrap_args` collapses a
/// one-element vector. (`deps := []` is empty self-hosted and a parse error
/// in Rust, whose block grammar is `many1`; no real annotation writes one,
/// and "absent" and "empty" mean the same thing here either way.)
def attr_arg_as_string_list (a : AttrArg) : List String :=
    match a {
        AttrArg.group items =>
            let as_string : AttrArg -> Option String := fn item => attr_arg_as_string item in
            List.filter_map as_string items,
        _ => match attr_arg_as_string a {
            Option.none => List.empty,
            Option.some s => List.cons s List.empty
        }
    }

/// The `deps`/`libs` list field of the annotation, empty when absent.
def Mote.mote_attr_list (attr : Attribute) (key : String) : List String :=
    match Mote.mote_attr_named attr key {
        Option.none => List.empty,
        Option.some v => attr_arg_as_string_list v
    }

/// The single string field of the annotation, if it is a string and not a
/// number or a block.
def Mote.mote_attr_string (attr : Attribute) (key : String) : Option String :=
    match Mote.mote_attr_named attr key {
        Option.none => Option.none,
        Option.some v => attr_arg_as_string v
    }

/// `mote_attr_string`, with `""` for absent -- the same "declares none"
/// reading `Mote.manifest_version` gives the table spelling.
def Mote.mote_attr_string_or_empty (attr : Attribute) (key : String) : String :=
    match Mote.mote_attr_string attr key {
        Option.some v => v,
        Option.none => "",
    }

/// Every key the annotation's block sets, in source order.
def Mote.mote_attr_keys (attr : Attribute) : List String :=
    mote_attr_keys_of (mote_attr_flatten attr.args) List.empty

def mote_attr_keys_of (entries : List AttrArg) (acc : List String) : List String :=
    match entries {
        List.empty => List.reverse acc,
        List.cons e rest =>
            match e {
                AttrArg.named name _ => mote_attr_keys_of rest (List.cons (show_identifier name) acc),
                _ => mote_attr_keys_of rest acc
            }
    }

/// The keys the inline annotation understands.
def mote_attr_known_keys : List String :=
    List.cons "name" (List.cons "version" (List.cons "deps"
        (List.cons "libs" (List.cons "pkg_config" List.empty))))

/// Keys the annotation sets that no reader consumes — one error per key,
/// each naming the accepted set.
def Mote.mote_attr_unknown_keys (attr : Attribute) : List String :=
    mote_attr_unknown_keys_of (Mote.mote_attr_keys attr) List.empty

def mote_attr_unknown_keys_of (keys : List String) (acc : List String) : List String :=
    match keys {
        List.empty => List.reverse acc,
        List.cons k rest =>
            if list_contains_string k mote_attr_known_keys
            then mote_attr_unknown_keys_of rest acc
            else mote_attr_unknown_keys_of rest (List.cons (unknown_mote_key_error k) acc)
    }

def unknown_mote_key_error (key : String) : String :=
    String.concat "error: unknown `#![mote { ... }]` key `" (String.concat key
        (String.concat "`\n  accepted keys: " (join_with_commas mote_attr_known_keys)))

def join_with_commas (xs : List String) : String :=
    match xs {
        List.empty => "",
        List.cons x rest => match rest {
            List.empty => x,
            List.cons _ _ => String.concat x (String.concat ", " (join_with_commas rest))
        }
    }

/// The inline manifest an `#![mote { ... }]` declares, or `none` when it
/// does not name itself — a nameless mote has no identity for `declares`
/// to match a `use` head against, so it cannot be one.
///
/// `dir` is the FILE's own directory. An inline mote has no `src/` tree, so
/// `MoteManifest.src_root` is `<dir>/src` and means nothing for it; its
/// siblings resolve relative to the file itself, which is why
/// `resolve_module_file` (lang/module.mo) must not route an inline mote
/// through the manifest's `src_root`.
def Mote.manifest_of_attr (dir : Path) (attr : Attribute) : Option MoteManifest :=
    match Mote.mote_attr_string attr "name" {
        Option.none => Option.none,
        Option.some name =>
            let m : MoteManifest := {
                name := name,
                version := Mote.mote_attr_string_or_empty attr "version",
                dir := dir,
                deps := Mote.mote_attr_list attr "deps",
                // No `[dependencies.<name>] path` spelling exists in the
                // inline form: an inline mote's siblings sit beside it, so
                // the only directory it could name is the one it already
                // is in, and `dep_dir_of`'s empty case is exactly that
                // ("declared, resolved by convention").
                deps_full := List.empty,
                dep_errors := List.empty,
                dep_dirs := List.empty,
                features := List.empty,
                dep_policies := List.empty,
                link_libs := Mote.mote_attr_list attr "libs",
                link_pkgs := Mote.mote_attr_list attr "pkg_config",
                // An inline mote declares no targets: the annotation's own
                // file IS the binary, and `build` already takes a file.
                // `none`/empty rather than the conventional defaults, for
                // that reason -- `src/main.mo` would name a path it has no
                // `src/` tree to hold.
                lib_path := Option.none,
                scripts := List.empty,
                assets := List.empty,
                bins := List.empty,
                // The inline annotation carries no `targets` key; it is a
                // target FILE, and profile availability is per declaration.
                targets := List.empty,
                // An inline mote belongs to no workspace manifest.
                inherited := List.empty,
                workspace_root := Option.none,
            } in
            Option.some m
    }

// ─── Tests ───

def mote_manifest_fixture : String :=
    "# a comment\n[mote]\nname = \"lang\"\nversion = \"0.1.2\"\n\n[lib]\npath = \"src/lib.mo\"\n\n[dependencies.init]\npath = \"../init\"\n\n[dependencies.std]\npath = \"../std\"\n"

// --- What a bare `monad check`/`monad test` covers ------------------
//
// `Mote.target_roots` answers it from the manifest's own declared targets.
// The rows below are the three manifest shapes that exist: a declared
// `[lib]`, a declared `[[bin]]` somewhere other than `src/`, and a
// manifest that declares neither and takes the conventional defaults. The
// fourth shape -- an inline mote, which declares no targets at all -- is
// the fallback row.
//
// A list of one string per row, compared by joining: `List.length` plus a
// `String.beq` per element reads worse than one comparison of the rendered
// list, and the rendering is what a reader can check against a manifest.

def web_only_manifest_fixture : String :=
    "[mote]\nname = \"webapp\"\nversion = \"0.1.0\"\ntargets = [\"web\"]\n\n[lib]\npath = \"src/lib.mo\"\n\n[[bin]]\nname = \"app\"\npath = \"src/main.mo\"\n"

def roots_joined (roots : List String) : String :=
    match roots {
        List.empty => "",
        List.cons r rest =>
            if List.is_empty rest then r else String.concat r (String.concat "," (roots_joined rest)),
    }

def path_roots_joined (roots : List Path) : String :=
    match roots {
        List.empty => "",
        List.cons r rest =>
            if List.is_empty rest
            then Path.to_string r
            else String.concat (Path.to_string r) (String.concat "," (path_roots_joined rest)),
    }

/// A manifest that declares no targets at all, so the conventional
/// defaults are what `Mote.target_roots` has to work from.
def no_target_manifest_fixture : String :=
    "[mote]\nname = \"plain\"\nversion = \"0.1.0\"\n"

/// `[mote] targets` is parsed so the declaration is real data. Availability
/// itself is enforced per extern/native at codegen, not per mote.
#[test]
def test_parse_manifest_targets : Bool :=
    match Mote.parse_manifest "web_wasm" "[mote]\nname = \"web_wasm\"\nversion = \"0.1.0\"\ntargets = [\"web\"]\n" {
        Option.none => false,
        Option.some m => String.beq (roots_joined m.targets) "web",
    }

/// A declared `[lib] path = "src/lib.mo"` means the mote's sources are
/// under `src`, not under the whole mote directory.
#[test]
def test_target_roots_of_a_lib_manifest : Bool :=
    match Mote.parse_manifest "lang" mote_manifest_fixture {
        Option.none => false,
        Option.some m => String.beq (path_roots_joined (Mote.target_roots m (Path.unsafe "lang"))) "lang/src",
    }

/// A `[[bin]]` outside `src/` is covered where it actually lives -- the
/// row that fails if the roots are hardcoded to `src`.
/// `two_bin_manifest_fixture` declares `src/main.mo` and
/// `src/bin/tool.mo`, so both roots appear and neither is invented.
#[test]
def test_target_roots_of_a_bin_outside_src : Bool :=
    match Mote.parse_manifest "cli" two_bin_manifest_fixture {
        Option.none => false,
        Option.some m => String.beq (path_roots_joined (Mote.target_roots m (Path.unsafe "cli"))) "cli/src,cli/src/bin",
    }

/// A `[lib]` and a `[[bin]]` in the same directory (this repository's own
/// `cli/mote.toml`) is ONE root: the dedup is what keeps the same
/// directory from being walked twice.
#[test]
def test_target_roots_dedup_a_shared_directory : Bool :=
    match Mote.parse_manifest "cli" bin_manifest_fixture {
        Option.none => false,
        Option.some m => String.beq (path_roots_joined (Mote.target_roots m (Path.unsafe "cli"))) "cli/src",
    }

/// A manifest that declares no targets still gets the conventional ones
/// (`src/lib.mo` and `src/main.mo`), which share that one root.
#[test]
def test_target_roots_of_the_conventional_defaults : Bool :=
    match Mote.parse_manifest "plain" no_target_manifest_fixture {
        Option.none => false,
        Option.some m => String.beq (path_roots_joined (Mote.target_roots m (Path.unsafe "plain"))) "plain/src",
    }

/// A target at the mote root has no directory component, and `""` is not a
/// path a walk can be given -- `.` is.
#[test]
def test_target_roots_of_a_root_level_target : Bool :=
    String.beq (Path.to_string (Mote.target_root_of (Path.unsafe "main.mo"))) "."

/// An inline mote declares no targets at all, so the fallback (the mote's
/// own directory) is the answer rather than an empty list -- an empty one
/// would make a bare command cover nothing and report success.
#[test]
def test_target_roots_falls_back_for_an_inline_mote : Bool :=
    match Mote.manifest_of_attr (Path.unsafe "examples") attr_mote_self_hosted {
        Option.none => false,
        Option.some m => String.beq (path_roots_joined (Mote.target_roots m (Path.unsafe "examples"))) "examples",
    }

/// A `targets = ["web"]` mote: the lib root is still native-testable
/// (its pure tests run), but its `[[bin]]` is not, and `web_only_bin_file`
/// names the exact file the driver must drop.
#[test]
def test_native_test_roots_skip_a_web_bin : Bool :=
    match Mote.parse_manifest "webapp" web_only_manifest_fixture {
        Option.none => false,
        Option.some m =>
            String.beq (path_roots_joined (Mote.native_test_roots m (Path.unsafe "webapp"))) "webapp/src"
                && Mote.web_only_bin_file m "webapp/src/main.mo"
                && Bool.not (Mote.web_only_bin_file m "webapp/src/lib.mo"),
    }

#[test]
def test_parse_manifest_reads_name_and_deps : Bool :=
    match Mote.parse_manifest "lang" mote_manifest_fixture {
        Option.none => false,
        Option.some m =>
            if String.beq m.name "lang"
            then if String.beq (Path.to_string (MoteManifest.src_root m)) "lang/src"
                then if MoteManifest.declares m "init"
                    then MoteManifest.declares m "std"
                    else false
                else false
            else false
    }

#[test]
def test_manifest_declares_itself : Bool :=
    match Mote.parse_manifest "lang" mote_manifest_fixture {
        Option.none => false,
        Option.some m => MoteManifest.declares m "lang"
    }

#[test]
def test_manifest_rejects_undeclared_mote : Bool :=
    match Mote.parse_manifest "lang" mote_manifest_fixture {
        Option.none => false,
        Option.some m => not (MoteManifest.declares m "llvm")
    }

/// `[link] libs` is what hands the linker `-lm`. Declared by the MOTE
/// rather than by the `#[extern "c"]` def, because it is a property of
/// the package's build, not of the function being declared.
def link_manifest_fixture : String :=
    "[mote]\nname = \"ffi\"\nversion = \"0.1.0\"\n\n[link]\nlibs = [\"m\", \"pthread\"]\n"

#[test]
def test_manifest_reads_link_libs : Bool :=
    match Mote.parse_manifest "ffi" link_manifest_fixture {
        Option.none => false,
        Option.some m =>
            match m.link_libs {
                List.empty => false,
                List.cons a rest => match rest {
                    List.empty => false,
                    List.cons b _ => String.beq a "m" && String.beq b "pthread",
                },
            }
    }

/// A mote with no `[link]` table links nothing extra -- the overwhelmingly
/// common case, and the one that must not regress the argv.
#[test]
def test_manifest_without_link_table_has_no_libs : Bool :=
    match Mote.parse_manifest "lang" mote_manifest_fixture {
        Option.none => false,
        Option.some m => match m.link_libs { List.empty => true, List.cons _ _ => false }
    }

/// `[link] pkg-config` names where the libs live, beside the `libs` that
/// name what to link -- the shape `motes/tls` declares.
def link_pkg_config_manifest_fixture : String :=
    "[mote]\nname = \"tls\"\nversion = \"0.1.0\"\n\n[link]\nlibs = [\"ssl\", \"crypto\"]\npkg-config = [\"openssl\"]\n"

#[test]
def test_manifest_reads_link_pkg_config : Bool :=
    match Mote.parse_manifest "tls" link_pkg_config_manifest_fixture {
        Option.none => false,
        Option.some m =>
            match m.link_pkgs {
                List.empty => false,
                List.cons a rest => String.beq a "openssl" && List.is_empty rest,
            }
    }

/// `libs` without `pkg-config` resolves no packages: the link stays on the
/// toolchain's own search path, exactly as before the key existed.
#[test]
def test_manifest_link_libs_alone_has_no_pkg_config : Bool :=
    match Mote.parse_manifest "ffi" link_manifest_fixture {
        Option.none => false,
        Option.some m => match m.link_pkgs { List.empty => true, List.cons _ _ => false }
    }

/// A dev-dependency counts as declared -- this is how `init` stays free of
/// production dependencies while its own test files use `std.test`.
def init_manifest_fixture : String :=
    "[mote]\nname = \"init\"\nversion = \"0.1.2\"\n\n[dev-dependencies.std]\npath = \"../std\"\n"

#[test]
def test_dev_dependencies_count_as_declared : Bool :=
    match Mote.parse_manifest "init" init_manifest_fixture {
        Option.none => false,
        Option.some m => MoteManifest.declares m "std"
    }

/// A declared dependency's `path` is READ, not dropped: this is the whole
/// difference between "the mote's directory is its name" (a convention
/// that only holds at a checkout root) and "the manifest says where it
/// is" (which holds anywhere).
///
/// Parsed with `dir = ""` on purpose: the joined form is then the
/// manifest's own spelling, so the assertion says what the manifest says
/// rather than re-deriving the join.
#[test]
def test_manifest_reads_dependency_paths : Bool :=
    match Mote.parse_manifest "" mote_manifest_fixture {
        Option.none => false,
        Option.some m =>
            match MoteManifest.dep_dir_of m "init" {
                Option.none => false,
                Option.some p => String.beq (Path.to_string p) "../init"
            }
    }

/// The join is onto the MOTE's directory, so the stored value is a path
/// from the working directory, not from the mote. (`raw_path_join`'s
/// empty-component rule is why the `dir = ""` case above is not `/../init`.)
#[test]
def test_dependency_path_is_joined_onto_the_mote_dir : Bool :=
    match Mote.parse_manifest "lang" mote_manifest_fixture {
        Option.none => false,
        Option.some m =>
            match MoteManifest.dep_dir_of m "std" {
                Option.none => false,
                Option.some p => String.beq (Path.to_string p) "lang/../std"
            }
    }

/// `[dependencies.foo]` with no `path` is DECLARED but not LOCATED. The
/// two are deliberately different answers: `declares` still says yes (so
/// a `use foo::x` is legal), while resolution has no directory to try and
/// falls through to the name convention.
def no_path_manifest_fixture : String :=
    "[mote]\nname = \"here\"\nversion = \"0.1.0\"\n\n[dependencies.there]\nversion = \"0.1.0\"\n"

#[test]
def test_dependency_without_a_path_is_declared_but_not_located : Bool :=
    match Mote.parse_manifest "" no_path_manifest_fixture {
        Option.none => false,
        Option.some m =>
            if MoteManifest.declares m "there"
            then match MoteManifest.dep_dir_of m "there" {
                Option.none => true,
                Option.some _ => false
            }
            else false
    }

#[test]
def test_manifest_without_dependencies_has_no_dep_dir : Bool :=
    match Mote.parse_manifest "" init_manifest_fixture {
        Option.none => false,
        Option.some m => match MoteManifest.dep_dir_of m "llvm" {
            Option.none => true,
            Option.some _ => false
        }
    }

// --- Dependency sources (D8 of plans/packaging/mote-build-deps-artifacts-targets.md)

def dep_source_is (m : MoteManifest) (name : String) (want : String) : Bool :=
    match MoteManifest.dependency_of m name {
        Option.none => false,
        Option.some d => String.beq (Dependency.to_source d) want
    }

def dep_has_no_source (m : MoteManifest) (name : String) : Bool :=
    match MoteManifest.dependency_of m name {
        Option.none => true,
        Option.some _ => false
    }

def dep_dir_absent (m : MoteManifest) (name : String) : Bool :=
    match MoteManifest.dep_dir_of m name {
        Option.none => true,
        Option.some _ => false
    }

def dep_dir_is (m : MoteManifest) (name : String) (want : String) : Bool :=
    match MoteManifest.dep_dir_of m name {
        Option.none => false,
        Option.some d => String.beq (Path.to_string d) want
    }

/// Exactly one error is recorded against `name`, and it opens with the
/// dependency and the manifest it is in.
def dep_error_is_reported (m : MoteManifest) (name : String) (manifest : String) : Bool :=
    match MoteManifest.dep_errors_for m name {
        List.empty => false,
        List.cons msg rest => match rest {
            List.empty => String.starts_with (String.concat (String.concat (String.concat
                "error: invalid dependency `" name) "` in ") manifest) msg,
            List.cons _ _ => false
        }
    }

// ─── [[asset]] ──────────────────────────────────────────────────────

def asset_manifest_fixture : String :=
    String.concat_list [
        "[mote]\nname = \"app\"\n",
        "\n[[asset]]\nname = \"web\"\nscript = \"build\"\n",
        "outputs = [\"dist/web.js\", \"dist/web_runtime.js\"]\n",
        "inputs = [\"templates/page.html\"]\n",
        "\n[[asset]]\nname = \"fonts\"\n",
        "url = \"https://example.test/x.woff2\"\n",
        "sha256 = \"abc123\"\noutput = \"dist/x.woff2\"\n",
    ]

/// The two spellings read into the two constructors, and every declared
/// path is joined onto the manifest's directory like `[[bin]]`'s and
/// `[[script]]`'s are.
#[test]
def test_manifest_reads_assets : Bool :=
    match Mote.parse_manifest "app" asset_manifest_fixture {
        Option.none => false,
        Option.some m =>
            // `assets` is read twice (the lookup, then the predicate), and a
            // `List AssetTarget` is affine -- a field access is not a binder
            // use, so bind it ONCE and let each read take its own owner from
            // the same `m`.
            match Mote.asset_named m.assets "web" {
                Option.none => false,
                Option.some web =>
                    generated_asset_ok web && fetch_asset_ok m.assets
            }
    }

def generated_asset_ok (t : AssetTarget) : Bool :=
    // `AssetTarget` is a struct, so a field read needs no `Shared`: the old
    // wrapper existed only to make a repeated read lawful, and `t.outputs`
    // is not a binder use at all.
    match t.source {
        AssetSource.generated command args =>
            String.beq command "script"
            && I64.beq (List.length args) 1
            // Both declared outputs, joined onto the manifest directory:
            // the fixture names two, so the assertion has to as well.
            && String.beq (List.intercalate " " (path_strings t.outputs))
                "app/dist/web.js app/dist/web_runtime.js"
            && String.beq (List.intercalate " " (path_strings t.inputs))
                "app/templates/page.html",
        AssetSource.fetched _url _sha => false,
    }

def fetch_asset_ok (assets : List AssetTarget) : Bool :=
    match Mote.asset_named assets "fonts" {
        Option.none => false,
        Option.some f =>
            match f.source {
                AssetSource.fetched url sum =>
                    String.beq url "https://example.test/x.woff2"
                    && String.beq sum "abc123"
                    && String.beq (List.intercalate " " (path_strings f.outputs))
                        "app/dist/x.woff2",
                AssetSource.generated _ _ => false,
            }
    }

/// A declared path list as strings, so an assertion can compare the manifest
/// spelling (`app/dist/web.js`) instead of constructing a `Path` to compare
/// against -- the paths were joined onto the manifest's directory by the
/// parser, and that join is what these tests are about.
#[terminating]
def path_strings (ps : List Path) : List String :=
    match ps {
        List.empty => List.empty,
        List.cons p rest => List.cons (Path.to_string p) (path_strings rest)
    }

/// An entry with neither `script`/`command`/`generator` nor `url` declares
/// nothing to produce, and one with no output declares nowhere to put it.
/// Both are SKIPPED, not fatal: the same rule `[[bin]]` follows, so one bad
/// entry cannot stop a workspace from resolving.
#[test]
def test_manifest_skips_an_asset_that_declares_nothing : Bool :=
    let text := String.concat_list [
        "[mote]\nname = \"app\"\n",
        "\n[[asset]]\nname = \"empty\"\n",
        "\n[[asset]]\nname = \"nowhere\"\nscript = \"build\"\n",
    ] in
    match Mote.parse_manifest "app" text {
        Option.none => false,
        Option.some m => List.length m.assets == 0,
    }

/// A URL without a `sha256` is refused rather than stored: the bytes would
/// otherwise sit under an address that does not determine them, which is the
/// one property the store must not give up.
#[test]
def test_manifest_refuses_an_unpinned_fetch : Bool :=
    let text := String.concat_list [
        "[mote]\nname = \"app\"\n",
        "\n[[asset]]\nname = \"loose\"\n",
        "url = \"https://example.test/x\"\noutput = \"dist/x\"\n",
    ] in
    match Mote.parse_manifest "app" text {
        Option.none => false,
        Option.some m => List.length m.assets == 0,
    }

/// `generator = "scripts/gen.mo"` is the spelling a project uses when its
/// generator is a `.mo` file rather than a `[[script]]`: the command is this
/// toolchain's `monad run` over that file, and the path is joined onto the
/// manifest.
#[test]
def test_manifest_reads_a_generator_asset : Bool :=
    let text := String.concat_list [
        "[mote]\nname = \"app\"\n",
        "\n[[asset]]\nname = \"web\"\ngenerator = \"scripts/gen.mo\"\n",
        "outputs = [\"dist/web.js\"]\n",
    ] in
    match Mote.parse_manifest "app" text {
        Option.none => false,
        Option.some m =>
            match Mote.asset_named m.assets "web" {
                Option.none => false,
                Option.some a =>
                    match a.source {
                        AssetSource.generated command args =>
                            String.beq command "monad"
                            && String.beq (List.length args |> i64_string) "2",
                        AssetSource.fetched _ _ => false,
                    }
            }
    }

def i64_string (n : I64) : String := I64.to_string n

def git_tag_manifest_fixture : String :=
    "[mote]\nname = \"app\"\n\n[dependencies.http]\ngit = \"https://example.org/http\"\ntag = \"v0.1.0\"\n"

/// A git dependency is declared and keeps its source, but is NOT located:
/// its directory is the checkout `monad fetch` resolves, which the manifest
/// alone cannot know.
#[test]
def test_git_dependency_is_declared_with_its_source : Bool :=
    match Mote.parse_manifest "app" git_tag_manifest_fixture {
        Option.none => false,
        Option.some m =>
            MoteManifest.declares m "http"
            && dep_source_is m "http" "git+https://example.org/http?tag=v0.1.0"
            && dep_dir_absent m "http"
            && List.length m.dep_errors == 0
    }

def inline_sources_manifest_fixture : String :=
    "[mote]\nname = \"app\"\n\n[dependencies]\njson = \">=0.2.0\"\nmono = { git = \"https://example.org/mono\", branch = \"main\", subdir = \"motes/foo\" }\nmylib = { path = \"../mylib\" }\n"

/// The inline-table and bare-string spellings of §2a read the same as the
/// sub-table form: a registry requirement, a git branch with a `subdir`,
/// and a path that is joined and located.
#[test]
def test_inline_dependency_spellings_read_their_sources : Bool :=
    match Mote.parse_manifest "app" inline_sources_manifest_fixture {
        Option.none => false,
        Option.some m =>
            dep_source_is m "json" "registry+>=0.2.0"
            && dep_dir_absent m "json"
            && dep_source_is m "mono" "git+https://example.org/mono?branch=main&subdir=motes/foo"
            && dep_source_is m "mylib" "path+app/../mylib"
            && dep_dir_is m "mylib" "app/../mylib"
    }

/// A `version`-only entry is a registry requirement and has no directory --
/// in a mote whose `dir` is NOT empty. The join used to run for every
/// entry, so this one was "located" at `app` itself, the declaring mote's
/// own directory; the `dir = ""` test above could not see that.
#[test]
def test_version_only_dependency_is_not_located_at_the_declaring_mote : Bool :=
    match Mote.parse_manifest "app" no_path_manifest_fixture {
        Option.none => false,
        Option.some m =>
            MoteManifest.declares m "there"
            && dep_source_is m "there" "registry+0.1.0"
            && dep_dir_absent m "there"
    }

def sourceless_manifest_fixture : String :=
    "[mote]\nname = \"app\"\n\n[dependencies.shared]\nworkspace = true\n"

/// `workspace = true` is declared by name, but with no workspace root above
/// it there is nothing to inherit: that is an error naming the dependency,
/// not a silent "declared, no source".
#[test]
def test_workspace_marker_without_a_root_is_an_error : Bool :=
    match Mote.parse_manifest "app" sourceless_manifest_fixture {
        Option.none => false,
        Option.some m =>
            MoteManifest.declares m "shared"
            && dep_has_no_source m "shared"
            && Bool.not (List.is_empty (MoteManifest.dep_errors_for m "shared"))
    }

def bad_deps_manifest_fixture : String :=
    "[mote]\nname = \"app\"\n\n[dependencies]\nboth = { path = \"../x\", git = \"https://example.org/x\" }\npins = { git = \"https://example.org/y\", tag = \"v1\", rev = \"abc\" }\nstray = { path = \"../z\", tag = \"v1\" }\ntyped = { git = \"https://example.org/w\", tag = 1 }\nscalar = 3\nfine = { path = \"../ok\" }\n"

/// Each malformed entry records one error naming it and the manifest, has
/// no source (nothing is guessed), and stays DECLARED -- the error, not an
/// undeclared-mote message, is what a `use` of it should surface. A
/// well-formed sibling is unaffected.
#[test]
def test_malformed_dependencies_are_reported_not_guessed : Bool :=
    match Mote.parse_manifest "app" bad_deps_manifest_fixture {
        Option.none => false,
        Option.some m =>
            dep_error_is_reported m "both" "app/mote.toml"
            && dep_error_is_reported m "pins" "app/mote.toml"
            && dep_error_is_reported m "stray" "app/mote.toml"
            && dep_error_is_reported m "typed" "app/mote.toml"
            && dep_error_is_reported m "scalar" "app/mote.toml"
            && dep_has_no_source m "both"
            && dep_has_no_source m "typed"
            && MoteManifest.declares m "pins"
            && List.length (MoteManifest.dep_errors_for m "fine") == 0
            && dep_dir_is m "fine" "app/../ok"
    }

/// The `[[bin]]` target, which is what `monad build <mote dir>` builds.
/// Same shape as `cli/mote.toml` (spelled out as an array of tables).
def bin_manifest_fixture : String :=
    "[mote]\nname = \"cli\"\nversion = \"0.1.0\"\n\n[lib]\npath = \"src/lib.mo\"\n\n[[bin]]\nname = \"monad\"\npath = \"src/main.mo\"\n"

/// Two targets, which is what the singular `[bin]` spelling could not say.
def two_bin_manifest_fixture : String :=
    "[mote]\nname = \"cli\"\nversion = \"0.1.0\"\n\n[[bin]]\nname = \"app\"\npath = \"src/main.mo\"\n\n[[bin]]\nname = \"tool\"\npath = \"src/bin/tool.mo\"\n"

/// The `n`th bin target, or `none` past the end. Recursive rather than
/// `List.get` so the tests need no import this module does not already
/// carry.
def bin_target_at (bs : List BinTarget) (n : I64) : Option BinTarget :=
    match bs {
        List.empty => Option.none,
        List.cons b rest =>
            if I64.beq n 0 then Option.some b
            else bin_target_at rest (n - 1)
    }

#[test]
def test_manifest_reads_the_bin_target : Bool :=
    match Mote.parse_manifest "" bin_manifest_fixture {
        Option.none => false,
        Option.some m =>
            match m.bins {
                List.empty => false,
                List.cons b rest =>
                    if Bool.not (List.is_empty rest) then false
                    else if String.beq (Path.to_string (BinTarget.target_path b)) "src/main.mo"
                        then String.beq (BinTarget.target_name b) "monad"
                        else false
            }
    }

/// `[[bin]]` is an ARRAY: several targets, each with its own name and
/// path. The old singular model could not express this at all.
#[test]
def test_manifest_reads_several_bin_targets : Bool :=
    match Mote.parse_manifest "" two_bin_manifest_fixture {
        Option.none => false,
        Option.some m =>
            match bin_target_at m.bins 1 {
                Option.none => false,
                Option.some second =>
                    if Bool.not (String.beq (BinTarget.target_name second) "tool") then false
                    else match bin_target_at m.bins 2 {
                        Option.some _ => false,
                        Option.none => String.beq (Path.to_string (BinTarget.target_path second)) "src/bin/tool.mo"
                    }
            }
    }

// ─── Scripts ───────────────────────────────────────────────────────────

def script_manifest_fixture : String :=
    "[mote]\nname = \"app\"\n\n[[script]]\nname = \"dev\"\npath = \"scripts/dev.mo\"\nmote = \"app\"\n\n[[script]]\nname = \"seed\"\n\n[script-dependencies.dev.tool]\npath = \"../tool\"\n"

def script_at (xs : List ScriptTarget) (n : I64) : Option ScriptTarget :=
    match xs {
        List.empty => Option.none,
        List.cons x rest =>
            if I64.beq n 0 then Option.some x else script_at rest (I64.sub n 1)
    }

def second_script_ok (scripts : List ScriptTarget) : Bool :=
    match script_at scripts 1 {
        Option.none => false,
        Option.some seed =>
            if Bool.not (String.beq (ScriptTarget.script_name seed) "seed") then false
            else if Bool.not (String.beq (Path.to_string (ScriptTarget.script_path seed)) "scripts/seed.mo") then false
            else match ScriptTarget.script_mote seed {
                Option.none => match script_at scripts 2 {
                    Option.none => true,
                    Option.some _ => false
                },
                Option.some _ => false
            }
    }

#[test]
def test_manifest_reads_scripts : Bool :=
    match Mote.parse_manifest "" script_manifest_fixture {
        Option.none => false,
        Option.some m =>
            match script_at m.scripts 0 {
                Option.none => false,
                Option.some dev =>
                    if Bool.not (String.beq (ScriptTarget.script_name dev) "dev") then false
                    else if Bool.not (String.beq (Path.to_string (ScriptTarget.script_path dev)) "scripts/dev.mo") then false
                    else match ScriptTarget.script_mote dev {
                        Option.some n =>
                            if String.beq n "app" then second_script_ok m.scripts else false,
                        Option.none => false
                    }
            }
    }

#[test]
def test_script_dependencies_join_the_closure : Bool :=
    match Mote.parse_manifest "" script_manifest_fixture {
        Option.none => false,
        Option.some m => list_contains_string "tool" m.deps
    }

def virtual_script_fixture : String :=
    "[workspace]\nmembers = []\n\n[[script]]\nname = \"serve\"\npath = \"scripts/serve.mo\"\n"

#[test]
def test_script_targets_of_text_at_virtual_root : Bool :=
    match Mote.script_targets_of_text (Path.unsafe_dir "") virtual_script_fixture {
        List.cons s rest =>
            Bool.and (List.is_empty rest)
                (String.beq (ScriptTarget.script_name s) "serve"),
        List.empty => false
    }

#[test]
def test_inline_annotation_accepts_version : Bool :=
    list_contains_string "version" mote_attr_known_keys

/// A manifest with NO bin table still gets exactly one target -- the
/// conventional `src/main.mo`, named after the mote. That default is what
/// makes `monad build <mote>` work without a manifest edit; whether the
/// file is actually there is `build_target`'s check, not this one's.
#[test]
def test_manifest_without_a_bin_table_has_the_default_bin_target : Bool :=
    match Mote.parse_manifest "lang" mote_manifest_fixture {
        Option.none => false,
        Option.some m =>
            match m.bins {
                List.empty => false,
                List.cons b rest =>
                    if Bool.not (List.is_empty rest) then false
                    else if String.beq (Path.to_string (BinTarget.target_path b)) "lang/src/main.mo"
                        then String.beq (BinTarget.target_name b) "lang"
                        else false
            }
    }

/// A `[[bin]]` entry that names only a target still gets a PATH: the
/// conventional `src/main.mo`. The name and the path default
/// independently, which is what `package-system.md` §2a's sketch says.
#[test]
def test_bin_entry_without_a_path_defaults_to_main : Bool :=
    match Mote.parse_manifest "cli" "[mote]\nname = \"cli\"\n\n[[bin]]\nname = \"tool\"\n" {
        Option.none => false,
        Option.some m =>
            match bin_target_at m.bins 0 {
                Option.none => false,
                Option.some b =>
                    if String.beq (BinTarget.target_name b) "tool"
                    then String.beq (Path.to_string (BinTarget.target_path b)) "cli/src/main.mo"
                    else false
            }
    }

/// The library root is a PATH like the bin ones, defaulting to the
/// conventional `src/lib.mo` when `[lib]` is absent -- which is why the 12
/// motes this change adds a hub to need no manifest edit.
#[test]
def test_lib_path_defaults_to_src_lib : Bool :=
    match Mote.parse_manifest "lang" "[mote]\nname = \"lang\"\n" {
        Option.none => false,
        Option.some m => match m.lib_path {
            Option.none => false,
            Option.some p => String.beq (Path.to_string p) "lang/src/lib.mo"
        }
    }

/// A manifest declaring a library root that is NOT the default -- a different
/// directory and a different stem, so neither half of the convention can
/// answer by accident. No manifest in this repo has one, which is why the
/// fixture is written here rather than borrowed.
def declared_lib_manifest_fixture : String :=
    "[mote]\nname = \"lang\"\nversion = \"0.1.0\"\n\n[lib]\npath = \"lib/main.mo\"\n"

/// ...and a declared `[lib] path` wins over that default.
///
/// Against a NON-default path, necessarily: `mote_manifest_fixture` declares
/// `src/lib.mo`, which is what an absent `[lib]` already yields, so this test
/// read the same string whether the declaration was honoured or ignored.
#[test]
def test_lib_path_reads_the_declaration : Bool :=
    match Mote.parse_manifest "lang" declared_lib_manifest_fixture {
        Option.none => false,
        Option.some m => match m.lib_path {
            Option.none => false,
            Option.some p => String.beq (Path.to_string p) "lang/lib/main.mo"
        }
    }

/// `[[bin]] path` is joined like a dependency path, so `build` needs no
/// join of its own.
#[test]
def test_bin_target_path_is_joined_onto_the_mote_dir : Bool :=
    match Mote.parse_manifest "cli" bin_manifest_fixture {
        Option.none => false,
        Option.some m =>
            match m.bins {
                List.empty => false,
                List.cons b _ => String.beq (Path.to_string (BinTarget.target_path b)) "cli/src/main.mo"
            }
    }

/// The join is verbatim: `..` stays part of the spelling the resolver
/// compares. Normalizing here would retarget a declared path silently --
/// the mutation this pin exists for (`Path.normalize` in
/// `joined_table_path` must make it fail).
#[test]
def test_a_declared_target_path_keeps_its_dot_dot_spelling : Bool :=
    match Mote.parse_manifest "m" "[mote]\nname = \"m\"\n\n[lib]\npath = \"lib/../lib/main.mo\"\n" {
        Option.none => false,
        Option.some man => match man.lib_path {
            Option.none => false,
            Option.some p => String.beq (Path.to_string p) "m/lib/../lib/main.mo"
        }
    }

/// The legacy singular `[bin]` spelling still means one target -- the
/// reader accepts both, so an external mote written against the old
/// spelling keeps resolving.
#[test]
def test_singular_bin_table_is_read_as_one_target : Bool :=
    match Mote.parse_manifest "cli" "[mote]\nname = \"cli\"\n\n[bin]\nname = \"monad\"\npath = \"src/main.mo\"\n" {
        Option.none => false,
        Option.some m =>
            match bin_target_at m.bins 0 {
                Option.none => false,
                Option.some b =>
                    if String.beq (BinTarget.target_name b) "monad"
                    then String.beq (Path.to_string (BinTarget.target_path b)) "cli/src/main.mo"
                    else false
            }
    }

/// The ascent must keep an absolute path absolute. `raw_parent_dir` of a
/// root child is `""`, which means the WORKING DIRECTORY -- so without
/// `parent_dir`'s absolute rule a file outside any mote would end up
/// adopting whatever mote happens to sit in the CWD.
#[test]
def test_parent_dir_of_a_root_child_is_the_root : Bool :=
    String.beq (Path.to_string (parent_dir "/home")) "/"

/// A bare name's directory is the working directory, spelled `.` -- the
/// spelling change from `""` that makes the ascent total.
#[test]
def test_parent_dir_of_a_relative_name_is_the_cwd : Bool :=
    String.beq (Path.to_string (parent_dir "init")) "."

#[test]
def test_parent_dir_keeps_walking_an_absolute_path : Bool :=
    String.beq (Path.to_string (parent_dir "/home/u/proj")) "/home/u"

#[test]
def test_mote_toml_in_names_the_root_and_the_cwd : Bool :=
    if String.beq (Path.to_string (mote_toml_in (Path.unsafe_dir ""))) "mote.toml"
    then if String.beq (Path.to_string (mote_toml_in (Path.unsafe "/"))) "/mote.toml"
        then String.beq (Path.to_string (mote_toml_in (Path.unsafe "lang"))) "lang/mote.toml"
        else false
    else false

/// The walk had no test of its own, and this is the step the bug was in:
/// a bare name's directory used to be spelled `""`, the same spelling as
/// "no directory component", so a walk that ascended with the plain parent
/// rule stopped where it started. Same tree, two answers -- a bare filename
/// in a subdirectory found no config above it, while the same file spelled
/// `<sub>/file.mo` did.
///
/// The empty branch is pinned HERE, on the pure helper, rather than in the
/// IO row below, because reaching it needs the process's working directory
/// to be a directory that has no config of its own with one above it -- and
/// the test runner's is this checkout's root, which has one. There is no
/// `chdir` native to arrange otherwise, and a row that started anywhere
/// else would pass on the old code too.
#[test]
def test_dir_above_leaves_the_working_directory : Bool :=
    dir_above_is "." ".."

/// ...and keeps going once it is out, rather than bouncing back to the
/// working directory: `raw_parent_dir ".."` is `"."`, which would re-probe
/// the cwd forever, bounded only by the depth argument.
#[test]
def test_dir_above_keeps_going_above_the_working_directory : Bool :=
    dir_above_is ".." "../.." && dir_above_is "../.." "../../.."

/// The ordinary case is undisturbed: a named directory still ascends by
/// `parent_of`, absolute paths included.
#[test]
def test_dir_above_still_steps_one_directory : Bool :=
    dir_above_is "examples" "." && dir_above_is "lang/src" "lang"
        && dir_above_is "/home" "/"
        && (match Mote.dir_above (Path.unsafe "/") { Option.none => true, Option.some _ => false })

/// `Mote.dir_above` of a directory spelling, compared as text.
def dir_above_is (d : String) (want : String) : Bool :=
    match Mote.dir_above (Path.unsafe_dir d) {
        Option.some p => String.beq (Path.to_string p) want,
        Option.none => false,
    }

/// What the ascent is FOR, read through the probe it feeds: the second
/// thing the walk looks at when it starts in the working directory is the
/// working directory's parent -- not the working directory again.
#[test]
def test_the_walk_probes_above_the_working_directory : Bool :=
    match Mote.dir_above (Path.unsafe_dir "") {
        Option.some p => String.beq (Path.to_string (tool_config_in p)) "../.monad/config.toml",
        Option.none => false,
    }

/// The walk itself, over a tree this row writes: a file in a subdirectory
/// finds the config in the tree's root, and the answer is joined onto the
/// directory the config was FOUND in rather than onto the file's.
///
/// The tree's name carries the pid, like every other file a test writes
/// here: a fixed `/tmp/monad_cfgwalk` is one name shared by every
/// concurrent `monad test` on the machine, so a sibling run's leftover
/// config would satisfy this row even if its own write never happened -- and
/// the row would pass without having walked anything. The `rm` is the other
/// half of that: the tree is built from scratch, not merged into whatever a
/// previous run left at this pid.
///
/// `IO.write_file` does NOT create the directory it writes into (it fails
/// `not_found`), so `.monad/` is made explicitly beside `sub/deeper`. The
/// first version of this row made only `sub/deeper`, the write failed
/// unseen, and the walk was left with no config to find -- which reads
/// exactly like the walk being broken. The write's result is checked now.
#[test]
def test_discover_config_target_dir_walks_up_a_real_tree : IO Bool := do {
    let root := "/tmp/monad_cfgwalk_" ++ I64.to_string process_id;
    exec_cmd "rm" ["-rf", root];
    exec_cmd "mkdir" ["-p", root ++ "/sub/deeper", root ++ "/.monad"];
    let w <- IO.write_file (Path.path (root ++ "/.monad/config.toml")) "[build]\ntarget-dir = \"out\"\n";
    let found <- Mote.discover_config_target_dir (Path.unsafe (root ++ "/sub/deeper"));
    return (Result.is_ok w && (match found {
        Option.none => false,
        Option.some d => String.beq (Path.to_string d) (root ++ "/out")
    }))
}

#[test]
def test_tool_config_in_names_the_root_and_the_cwd : Bool :=
    if String.beq (Path.to_string (tool_config_in (Path.unsafe_dir ""))) ".monad/config.toml"
    then if String.beq (Path.to_string (tool_config_in (Path.unsafe "/"))) "/.monad/config.toml"
        then String.beq (Path.to_string (tool_config_in (Path.unsafe "lang"))) "lang/.monad/config.toml"
        else false
    else false

/// The config's one setting, joined onto the config's own directory so the
/// answer is usable as stored -- the `raw_path_join` rule the manifest's
/// `[[bin]] path` follows. A relative value is relative to the `.monad/`
/// directory the config was found in, not to the CWD, which is what makes an
/// absolute invocation of a file inside the tree give an absolute directory.
#[test]
def test_config_target_dir_is_joined_onto_the_configs_directory : Bool :=
    match Mote.config_target_dir_of_text (Path.unsafe "lang") "[build]\ntarget-dir = \"target-monad\"\n" {
        Option.none => false,
        Option.some d => String.beq (Path.to_string d) "lang/target-monad"
    }

/// The empty-directory case: the config found in the working directory
/// itself, where the join must drop the empty component rather than produce
/// the ABSOLUTE `/target-monad`.
#[test]
def test_config_target_dir_of_the_working_directory_is_relative : Bool :=
    match Mote.config_target_dir_of_text (Path.unsafe_dir "") "[build]\ntarget-dir = \"target-monad\"\n" {
        Option.none => false,
        Option.some d => String.beq (Path.to_string d) "target-monad"
    }

/// A config that names no directory answers `none`, which is what lets the
/// walk continue to the config above it rather than stopping at this one.
#[test]
def test_config_without_a_build_table_names_nothing : Bool :=
    match Mote.config_target_dir_of_text (Path.unsafe_dir "") "# nothing but a comment\n" {
        Option.none => true,
        Option.some _ => false
    }

/// An empty value under a working-directory config joins to the empty
/// spelling, which is "not set" -- the only case with no `Path` answer.
/// Dropping the empty filter in `config_target_dir_of_text` is the mutation
/// this pins: it would answer `some ""`.
#[test]
def test_config_with_an_empty_target_dir_names_nothing : Bool :=
    match Mote.config_target_dir_of_text (Path.unsafe_dir "") "[build]\ntarget-dir = \"\"\n" {
        Option.none => true,
        Option.some _ => false
    }

/// The same empty value under a NAMED config directory keeps its old
/// meaning: the join is that directory, which is a real target dir.
#[test]
def test_config_with_an_empty_target_dir_under_a_named_dir_is_that_dir : Bool :=
    match Mote.config_target_dir_of_text (Path.unsafe "lang") "[build]\ntarget-dir = \"\"\n" {
        Option.none => false,
        Option.some d => String.beq (Path.to_string d) "lang"
    }

/// A virtual workspace root has `[workspace]` and no `[mote]` -- it is not
/// itself a mote, and nothing belongs to it.
#[test]
def test_virtual_workspace_root_is_not_a_mote : Bool :=
    match Mote.parse_manifest "" "[workspace]\nmembers = [\"init\", \"std\"]\n" {
        Option.none => true,
        Option.some _ => false
    }

// ─── Workspace member expansion ─────────────────────────────────────
//
// `Mote.workspace_members` itself is IO (it reads a manifest and lists
// directories), so these cover the pure half: pulling the patterns out
// of a parsed manifest, and the glob/plain distinction.
//
// Nested constructor patterns do not parse in this grammar, hence the
// `two_strings_are` helper rather than a `List.cons a (List.cons b ...)`
// pattern.

def two_strings_are (xs : List String) (a : String) (b : String) : Bool :=
    match xs {
        List.cons x rest =>
            match rest {
                List.cons y tail =>
                    match tail {
                        List.empty => String.beq x a && String.beq y b,
                        List.cons _ _ => false,
                    },
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_workspace_member_patterns_reads_members : Bool :=
    match Toml.parse "[workspace]\nmembers = [\"init\", \"std\"]\n" {
        ok root => two_strings_are (Mote.workspace_member_patterns root) "init" "std",
        err _ => false
    }

// The shape this repo's own root manifest actually uses: multi-line,
// trailing comma, and a `motes/*` glob among plain entries.
#[test]
def test_workspace_member_patterns_multiline_with_glob : Bool :=
    match Toml.parse "[workspace]\nmembers = [\n  \"init\",\n  \"motes/*\",\n]\n" {
        ok root => two_strings_are (Mote.workspace_member_patterns root) "init" "motes/*",
        err _ => false
    }

#[test]
def test_workspace_member_patterns_empty_without_workspace_table : Bool :=
    match Toml.parse "[mote]\nname = \"solo\"\n" {
        ok root => List.is_empty (Mote.workspace_member_patterns root),
        err _ => false
    }

#[test]
def test_member_path_leaves_root_relative_names_alone : Bool :=
    String.beq (Path.to_string (Mote.member_path (Path.unsafe_dir "") "init")) "init"
    && String.beq (Path.to_string (Mote.member_path (Path.unsafe "/repo") "init")) "/repo/init"

#[test]
def test_strings_of_values_drops_non_strings : Bool :=
    two_strings_are (Mote.strings_of_values [Toml.Value.string "a", Toml.Value.integer 1, Toml.Value.string "b"]) "a" "b"

// ─── The inline annotation, both parser shapes ───────────────────────
//
// These pin the one thing that can silently break: `lang/src/parser.mo`
// and `rust/core/src/parser.rs` produce DIFFERENT `Attribute.args` shapes for
// the same source. A reader that handles one shape reports "no deps" under
// the other compiler, which looks exactly like a file that declared
// nothing -- so both shapes are built by hand here rather than only the one
// this compiler's own parser happens to produce.

def attr_named (key : String) (v : AttrArg) : AttrArg :=
    AttrArg.named (Identifier.id key) v

/// What `#![mote { name := "structs", deps := [init, std] }]` lowers to
/// under `lang/src/parser.mo`: ONE `AttrArg.group` wrapping the entries.
def attr_mote_self_hosted : Attribute :=
    Attribute.mk (Identifier.id "mote")
        [AttrArg.group [
            attr_named "name" (AttrArg.str "structs"),
            attr_named "deps" (AttrArg.group [
                AttrArg.ident (Identifier.id "init"),
                AttrArg.ident (Identifier.id "std")]),
        ]]

/// The same source under `rust/core/src/parser.rs`: the entries FLATTENED onto
/// `args` directly, because its `attr_arg_parser` returns a `Vec` per call.
def attr_mote_rust : Attribute :=
    Attribute.mk (Identifier.id "mote")
        [attr_named "name" (AttrArg.str "structs"),
            attr_named "deps" (AttrArg.group [
                AttrArg.ident (Identifier.id "init"),
                AttrArg.ident (Identifier.id "std")])]

#[test]
def test_manifest_of_attr_reads_both_parser_shapes : Bool :=
    match Mote.manifest_of_attr (Path.unsafe "examples") attr_mote_self_hosted {
        Option.none => false,
        Option.some ma =>
            match Mote.manifest_of_attr (Path.unsafe "examples") attr_mote_rust {
                Option.none => false,
                Option.some mb =>
                    String.beq ma.name "structs" &&
                    MoteManifest.declares ma "init" &&
                    MoteManifest.declares ma "std" &&
                    MoteManifest.declares mb "init" &&
                    MoteManifest.declares mb "std" &&
                    MoteManifest.declares mb "structs"
            }
    }

/// The single-element case, where the two parsers diverge in SHAPE rather
/// than only in nesting: self-hosted keeps `[init]` a group of one, and the
/// Rust reference's `wrap_args` collapses it to a bare `ident`.
def attr_one_dep_self_hosted : Attribute :=
    Attribute.mk (Identifier.id "mote")
        [AttrArg.group [
            attr_named "name" (AttrArg.str "solo"),
            attr_named "deps" (AttrArg.group [AttrArg.ident (Identifier.id "init")]),
        ]]

def attr_one_dep_rust : Attribute :=
    Attribute.mk (Identifier.id "mote")
        [attr_named "name" (AttrArg.str "solo"),
            attr_named "deps" (AttrArg.ident (Identifier.id "init"))]

#[test]
def test_manifest_of_attr_reads_one_element_deps_both_shapes : Bool :=
    match Mote.manifest_of_attr (Path.unsafe "examples") attr_one_dep_self_hosted {
        Option.none => false,
        Option.some a =>
            match Mote.manifest_of_attr (Path.unsafe "examples") attr_one_dep_rust {
                Option.none => false,
                Option.some b =>
                    MoteManifest.declares a "init" &&
                    MoteManifest.declares b "init" &&
                    not (MoteManifest.declares b "std")
            }
    }

#[test]
def test_mote_attr_quoted_names_are_accepted : Bool :=
    // `deps := ["init"]` names the same mote as `deps := [init]` -- the
    // attribute is a manifest, and a manifest's names are strings.
    let a := Attribute.mk (Identifier.id "mote")
        [attr_named "name" (AttrArg.str "solo"),
            attr_named "deps" (AttrArg.str "init")] in
    match Mote.manifest_of_attr (Path.unsafe "examples") a {
        Option.none => false,
        Option.some m => MoteManifest.declares m "init"
    }

#[test]
def test_mote_attr_without_a_name_is_not_a_manifest : Bool :=
    let a := Attribute.mk (Identifier.id "mote")
        [attr_named "deps" (AttrArg.group [AttrArg.ident (Identifier.id "init")])] in
    match Mote.manifest_of_attr (Path.unsafe "examples") a {
        Option.none => true,
        Option.some _ => false
    }

#[test]
def test_mote_attr_known_keys_are_not_reported : Bool :=
    match Mote.mote_attr_unknown_keys attr_mote_self_hosted {
        List.empty => true,
        List.cons _ _ => false
    }

/// An unsupported key is REPORTED, not dropped -- the whole reason the
/// annotation exists is to be load-bearing. `bin` is the concrete case:
/// the plan's own example writes `bin := true`, and nothing in this
/// compiler consumes a `bin` flag yet, so accepting it silently would be
/// exactly the "looks load-bearing, does nothing" failure this plan keeps
/// finding in the gap registries.
#[test]
def test_mote_attr_unsupported_key_is_reported : Bool :=
    let a := Attribute.mk (Identifier.id "mote")
        [attr_named "name" (AttrArg.str "solo"),
            attr_named "bin" (AttrArg.ident (Identifier.id "true"))] in
    match Mote.mote_attr_unknown_keys a {
        List.empty => false,
        List.cons _ rest => match rest { List.empty => true, List.cons _ _ => false }
    }

#[test]
def test_mote_attr_unknown_key_error_names_the_key : Bool :=
    let a := Attribute.mk (Identifier.id "mote")
        [attr_named "name" (AttrArg.str "solo"),
            attr_named "bin" (AttrArg.ident (Identifier.id "true"))] in
    match Mote.mote_attr_unknown_keys a {
        List.empty => false,
        List.cons e _ => String.beq e (unknown_mote_key_error "bin")
    }

// ─── The installed toolchain root (tests) ────────────────────────────
//
// The IO half (`Mote.toolchain_root`) reads the process environment and
// cannot be driven from a row: there is no `set_env` native and the test
// runner is one process. Its DECISION is pure and is what these rows
// cover; the discovery half is covered from outside, by
// `scripts/check-external-mote.sh`'s `MONAD_ROOT=<tmp>` configuration and
// `scripts/monadup`'s fixture install.

/// The candidate list has exactly one element, and it is this -- asserts
/// the count as well as the path, since a second, wrong candidate is
/// exactly the kind of thing a "first existing wins" cascade must not
/// grow by accident.
def candidate_is (root : String) (segs : List String) (expected : String) : Bool :=
    match Mote.toolchain_candidates root segs {
        List.empty => false,
        List.cons p rest => match rest {
            List.empty => String.beq p expected,
            List.cons _ _ => false
        }
    }

/// The one shape of a `~/.monad` this module assumes, spelled out.
#[test]
def test_version_dir_is_the_monadup_layout : Bool :=
    String.beq (Mote.version_dir "/home/u/.monad" "nightly-2026-09-21")
        "/home/u/.monad/downloads/nightly-2026-09-21"

/// `monadup` writes the active tag with `echo`, so the file's contents end
/// in a newline. Keeping it names a directory that never exists, and the
/// failure mode is a silent "no toolchain" -- which is the kind of bug
/// this row exists to fail loudly instead.
#[test]
def test_active_tag_survives_the_trailing_newline : Bool :=
    match non_empty_env (Option.some "nightly-1\n") {
        Option.none => false,
        Option.some tag => String.beq tag "nightly-1"
    }

#[test]
def test_active_tag_rejects_whitespace_only : Bool :=
    match non_empty_env (Option.some "  \n\t") { Option.none => true, Option.some _ => false }

#[test]
def test_active_tag_of_no_file_is_none : Bool :=
    match non_empty_env Option.none { Option.none => true, Option.some _ => false }

/// `$MONAD_HOME` is monadup's own variable, so it wins over `$HOME`.
#[test]
def test_toolchain_home_prefers_monad_home : Bool :=
    match Mote.toolchain_home_of (Option.some "/mh") (Option.some "/home/u") {
        Option.none => false,
        Option.some h => String.beq h "/mh"
    }

/// The fallback is `$HOME/.monad`, NOT `$HOME`: that is monadup's own
/// default (`${MONAD_HOME:-$HOME/.monad}`), and it is the difference between
/// finding an ordinarily-installed nightly and looking one directory above
/// both `active` and `downloads/`. Getting this wrong fails silently -- an
/// installed toolchain simply never resolves.
#[test]
def test_toolchain_home_falls_back_to_dot_monad_under_home : Bool :=
    match Mote.toolchain_home_of Option.none (Option.some "/home/u") {
        Option.none => false,
        Option.some h => String.beq h "/home/u/.monad"
    }

/// `$HOME` with a trailing separator joins to the same place -- the join
/// owns the separator rule, so this row pins that the fallback composes it
/// rather than pasting `/`.monad` onto whatever it was handed.
#[test]
def test_toolchain_home_of_a_home_with_a_trailing_slash : Bool :=
    match Mote.toolchain_home_of Option.none (Option.some "/home/u/") {
        Option.none => false,
        Option.some h => String.beq h "/home/u/.monad"
    }

#[test]
def test_toolchain_home_of_neither_is_none : Bool :=
    match Mote.toolchain_home_of Option.none Option.none { Option.none => true, Option.some _ => false }

/// `MONAD_HOME=` -- set-but-empty is unset, or a home named `""` would put
/// every candidate path one level off.
#[test]
def test_toolchain_home_ignores_an_empty_monad_home : Bool :=
    match Mote.toolchain_home_of (Option.some "") (Option.some "/home/u") {
        Option.none => false,
        Option.some h => String.beq h "/home/u/.monad"
    }

/// The acceptance shape: `~/.monad/active` says `nightly-1` and
/// `~/.monad/downloads/nightly-1/` is there, so that directory is the root.
#[test]
def test_toolchain_root_of_an_active_version : Bool :=
    match Mote.toolchain_root_in_home "/home/u/.monad" (Option.some "nightly-1\n") true {
        Option.none => false,
        Option.some root => String.beq root "/home/u/.monad/downloads/nightly-1"
    }

/// A stale `active` naming a deleted download resolves to NOTHING rather
/// than to a path that is not there -- a wrong root is worse than no root,
/// because it makes a resolution error look plausible.
#[test]
def test_toolchain_root_requires_the_version_dir : Bool :=
    match Mote.toolchain_root_in_home "/home/u/.monad" (Option.some "nightly-1") false {
        Option.none => true,
        Option.some _ => false
    }

#[test]
def test_toolchain_root_without_an_active_file : Bool :=
    match Mote.toolchain_root_in_home "/home/u/.monad" Option.none true {
        Option.none => true,
        Option.some _ => false
    }

/// An `active` file that exists but names nothing is the same state as no
/// file at all.
#[test]
def test_toolchain_root_with_a_blank_active_file : Bool :=
    match Mote.toolchain_root_in_home "/home/u/.monad" (Option.some "\n") true {
        Option.none => true,
        Option.some _ => false
    }

/// `use std::map` from an installed toolchain -- the segment list
/// `resolve_module_file` actually builds.
#[test]
def test_toolchain_candidates_for_a_module : Bool :=
    candidate_is "/tc" ["std", "src", "map.mo"] "/tc/std/src/map.mo"

/// `prelude` is the one ambient module whose MOTE is not its name: it
/// lives in `init`, which the segments have to say.
#[test]
def test_toolchain_candidates_for_the_prelude_alias : Bool :=
    candidate_is "/tc" ["init", "src", "prelude.mo"] "/tc/init/src/prelude.mo"

#[test]
def test_toolchain_candidates_for_the_c_runtime : Bool :=
    candidate_is "/tc" ["runtime", "src", "runtime.c"] "/tc/runtime/src/runtime.c"

/// A bare invocation resolves the mote's directory as `"."`, and the
/// candidates built from it must still be openable paths -- which is
/// `raw_path_join`'s job, not `++`'s.
#[test]
def test_toolchain_candidates_from_a_relative_root : Bool :=
    candidate_is "." ["std", "src", "map.mo"] "./std/src/map.mo"

/// No segments is the fold's base case: the root itself, no trailing
/// separator. Keeps the caller from special-casing an empty head.
#[test]
def test_toolchain_candidates_with_no_segments : Bool :=
    candidate_is "/tc" [] "/tc"

/// The out-of-the-box failure, as a row: no root anywhere, so the hint has
/// to name all three ways out. Asserted on the three NAMES rather than the
/// sentence, because the point is that a user who has never installed a
/// toolchain learns what to type -- a rewording that keeps naming them is
/// still a pass.
#[test]
def test_missing_toolchain_hint_names_the_ways_out : Bool :=
    match Mote.toolchain_missing_hint Option.none false {
        Option.none => false,
        Option.some line =>
            if String.contains line "monadup"
            then (if String.contains line "MONAD_ROOT" then String.contains line "MONAD_HOME"
                else false)
            else false
    }

/// A root that is there but has no `init/src` is a DIFFERENT sentence: the
/// name the user typed is what is wrong, so the hint repeats it back rather
/// than telling them to install what they already have.
#[test]
def test_missing_toolchain_hint_names_a_root_without_sources : Bool :=
    match Mote.toolchain_missing_hint (Option.some "/opt/monad") false {
        Option.none => false,
        Option.some line =>
            if String.contains line "/opt/monad"
            then Bool.not (String.contains line "monadup install")
            else false
    }

/// A root that carries the ambient motes is the working case: nothing to
/// say. (The caller reaches this arm only when a module resolved as ambient
/// failed, so a silent hint here means the failure had another cause and is
/// named by its own `unresolved module:` line.)
#[test]
def test_missing_toolchain_hint_is_silent_for_a_usable_root : Bool :=
    match Mote.toolchain_missing_hint (Option.some "/opt/monad") true {
        Option.none => true,
        Option.some _ => false
    }

// --- Affine policy tests -------------------------------------------

#[test]
def test_affine_mode_defaults_to_error_without_a_table : Bool :=
    match Mote.affine_mode_of_text "[mote]\nname = \"x\"\n" {
        AffineMode.affine_error => true,
        AffineMode.affine_warn => false,
    }

#[test]
def test_affine_mode_reads_warn : Bool :=
    match Mote.affine_mode_of_text "[affine]\nmode = \"warn\"\n" {
        AffineMode.affine_warn => true,
        AffineMode.affine_error => false,
    }

/// Only one spelling opts out. A typo must never silently weaken the
/// rule, so anything else -- including a word that looks like an off
/// switch -- is the strict default.
#[test]
def test_affine_mode_treats_unknown_values_as_error : Bool :=
    match Mote.affine_mode_of_text "[affine]\nmode = \"off\"\n" {
        AffineMode.affine_error => true,
        AffineMode.affine_warn => false,
    }

// ─── Workspace dependency inheritance ───────────────────────────────

def test_dep_in (deps : List (Pair String Dependency)) (name : String) : Option Dependency :=
    match deps {
        List.empty => Option.none,
        List.cons p rest => match p {
            Pair.pair k v => if String.beq k name then Option.some v else test_dep_in rest name,
        },
    }

def inherited_root_fixture (text : String) : MoteRootLookup :=
    match Toml.parse text {
        err _ => MoteRootLookup.root_none,
        ok root =>
            let w : MoteWorkspaceRoot := { dir := Path.unsafe_dir "", table := root } in
            MoteRootLookup.root_found w,
    }

def inherited_member_fixture (dep_table : String) : String :=
    String.concat "[mote]\nname = \"lang\"\nversion = \"0.1.0\"\n\n" dep_table

def inherited_root_text : String :=
    "[workspace]\nmembers = [\"lang\"]\n\n[workspace.dependencies.std]\npath = \"std\"\n"

/// The one semantic that differs from a direct dependency: the path is
/// ROOT-relative, so a member at `lang` still resolves to `std`, not
/// `lang/std`.
#[test]
def test_inherited_path_resolves_against_the_root : Bool :=
    match Mote.parse_manifest_with_lookup (Path.unsafe "lang")
        (inherited_root_fixture inherited_root_text)
        (inherited_member_fixture "[dependencies.std]\nworkspace = true\n") {
        Option.none => false,
        Option.some m => match MoteManifest.dep_dir_of m "std" {
            Option.some d => String.beq (Path.to_string d) "std" && match m.workspace_root {
                Option.some r => String.beq (Path.to_string r) ".",
                Option.none => false,
            },
            Option.none => false,
        },
    }

/// A git source is inherited the same way; it is located only after the
/// root lock supplies a checkout.
#[test]
def test_inherited_git_source_keeps_its_pin : Bool :=
    let root_text : String := "[workspace]\nmembers = [\"lang\"]\n\n[workspace.dependencies.json]\ngit = \"https://example.invalid/json\"\ntag = \"v1\"\n" in
    match Mote.parse_manifest_with_lookup (Path.unsafe "lang")
        (inherited_root_fixture root_text)
        (inherited_member_fixture "[dependencies.json]\nworkspace = true\n") {
        Option.none => false,
        Option.some m => match test_dep_in m.deps_full "json" {
            Option.none => false,
            Option.some d => match d {
                Dependency.git url tag _branch _rev _subdir =>
                    String.beq url "https://example.invalid/json"
                        && match tag { Option.some t => String.beq t "v1", Option.none => false },
                _ => false,
            },
        },
    }

#[test]
def test_inherited_dev_dependency : Bool :=
    let member : String := inherited_member_fixture "[dev-dependencies.std]\nworkspace = true\n" in
    match Mote.parse_manifest_with_lookup (Path.unsafe "lang") (inherited_root_fixture inherited_root_text) member {
        Option.none => false,
        Option.some m => match MoteManifest.dep_dir_of m "std" {
            Option.some d => String.beq (Path.to_string d) "std",
            Option.none => false,
        },
    }

#[test]
def test_inherited_name_missing_from_the_root_is_an_error : Bool :=
    let root_text : String := "[workspace]\nmembers = [\"lang\"]\n" in
    match Mote.parse_manifest_with_lookup (Path.unsafe "lang")
        (inherited_root_fixture root_text)
        (inherited_member_fixture "[dependencies.std]\nworkspace = true\n") {
        Option.none => false,
        Option.some m => Bool.not (List.is_empty (MoteManifest.dep_errors_for m "std")),
    }

#[test]
def test_workspace_marker_with_a_sibling_key_is_an_error : Bool :=
    match Mote.parse_manifest "lang"
        (inherited_member_fixture "[dependencies.std]\nworkspace = true\npath = \"../std\"\n") {
        Option.none => false,
        Option.some m => Bool.not (List.is_empty (MoteManifest.dep_errors_for m "std")),
    }

#[test]
def test_workspace_marker_must_be_true : Bool :=
    match Mote.parse_manifest "lang"
        (inherited_member_fixture "[dependencies.std]\nworkspace = false\n") {
        Option.none => false,
        Option.some m => Bool.not (List.is_empty (MoteManifest.dep_errors_for m "std")),
    }

#[test]
def test_chained_workspace_marker_is_an_error : Bool :=
    let root_text : String := "[workspace]\nmembers = [\"lang\"]\n\n[workspace.dependencies.std]\nworkspace = true\n" in
    match Mote.parse_manifest_with_lookup (Path.unsafe "lang")
        (inherited_root_fixture root_text)
        (inherited_member_fixture "[dependencies.std]\nworkspace = true\n") {
        Option.none => false,
        Option.some m => Bool.not (List.is_empty (MoteManifest.dep_errors_for m "std")),
    }

/// No root at all is an error, not a silent "declared but unlocated".
#[test]
def test_marker_with_no_workspace_root_is_an_error : Bool :=
    match Mote.parse_manifest "lang"
        (inherited_member_fixture "[dependencies.std]\nworkspace = true\n") {
        Option.none => false,
        Option.some m => Bool.not (List.is_empty (MoteManifest.dep_errors_for m "std")),
    }

/// A root that is also the package may inherit from its own table.
#[test]
def test_package_root_inherits_from_its_own_table : Bool :=
    let text : String := "[mote]\nname = \"root\"\n\n[workspace]\nmembers = [\"root\"]\n\n[workspace.dependencies.std]\npath = \"std\"\n\n[dependencies.std]\nworkspace = true\n" in
    match Mote.parse_manifest_with_lookup (Path.unsafe "root")
        (inherited_root_fixture text) text {
        Option.none => false,
        Option.some m => match MoteManifest.dep_dir_of m "std" {
            Option.some d => String.beq (Path.to_string d) "std",
            Option.none => false,
        },
    }

/// An ordinary manifest is untouched by the new path.
#[test]
def test_plain_path_dependency_is_unchanged : Bool :=
    match Mote.parse_manifest "lang" (inherited_member_fixture "[dependencies.std]\npath = \"../std\"\n") {
        Option.none => false,
        Option.some m => match MoteManifest.dep_dir_of m "std" {
            Option.some d => String.beq (Path.to_string d) "lang/../std",
            Option.none => false,
        },
    }

// ─── Optional dependencies and features (schema) ────────────────────────

def features_fixture : String :=
    "[mote]\nname = \"m\"\n\n[features]\ndefault = [\"crypto-sessions\"]\ncrypto-sessions = [\"dep:crypto\"]\n\n[dependencies.crypto]\npath = \"../crypto\"\noptional = true\nfeatures = [\"f1\"]\ndefault-features = false\n\n[[bin]]\nname = \"tool\"\npath = \"src/tool.mo\"\nfeatures = [\"extra\"]\n\n[[script]]\nname = \"dev\"\npath = \"scripts/dev.mo\"\nfeatures = [\"crypto-sessions\"]\n"

#[terminating]
def feature_items (name : String) (features : List (Pair String (List String))) : Option (List String) :=
    match features {
        List.empty => Option.none,
        List.cons p rest =>
            match p {
                Pair.pair k v => if String.beq k name then Option.some v else feature_items name rest,
            },
    }

#[terminating]
def policy_at (name : String) (policies : List (Pair String DepPolicy)) : Option DepPolicy :=
    match policies {
        List.empty => Option.none,
        List.cons p rest =>
            match p {
                Pair.pair k v => if String.beq k name then Option.some v else policy_at name rest,
            },
    }

#[test]
def test_manifest_reads_features : Bool :=
    match Mote.parse_manifest "" features_fixture {
        Option.none => false,
        Option.some m =>
            match feature_items "default" m.features {
                Option.none => false,
                Option.some items => list_contains_string "crypto-sessions" items,
            },
    }

#[test]
def test_manifest_reads_optional_dependency_policy : Bool :=
    match Mote.parse_manifest "" features_fixture {
        Option.none => false,
        Option.some m =>
            match policy_at "crypto" m.dep_policies {
                Option.none => false,
                Option.some p =>
                    match p {
                        { optional, features, default_features } =>
                            Bool.and optional
                                (Bool.and (Bool.not default_features)
                                    (list_contains_string "f1" features)),
                    },
            },
    }

#[test]
def test_bin_target_reads_features : Bool :=
    match Mote.parse_manifest "" features_fixture {
        Option.none => false,
        Option.some m =>
            match bin_target_at m.bins 0 {
                Option.none => false,
                Option.some b =>
                    list_contains_string "extra" (BinTarget.target_features b),
            },
    }

#[test]
def test_script_target_reads_features : Bool :=
    match Mote.parse_manifest "" features_fixture {
        Option.none => false,
        Option.some m =>
            match script_at m.scripts 0 {
                Option.none => false,
                Option.some s =>
                    list_contains_string "crypto-sessions" (ScriptTarget.script_features s),
            },
    }

#[test]
def test_default_bin_target_has_no_features : Bool :=
    let b : BinTarget := Mote.default_bin_target (Path.unsafe "m") "m" in
    List.is_empty (BinTarget.target_features b)
