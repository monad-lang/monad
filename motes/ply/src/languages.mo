// `languages.toml`: WHAT a language is, as data instead of as code.
//
// Ply's highlighting table was two constants (`LanguageConfig.monad`,
// `LanguageConfig.text`) chosen by an `if` on the buffer's language name, and its
// language servers came from one `[lsp]` table. That means adding a language was a
// source edit, and the answer to "which server runs for a `.rs` buffer" was "the
// one server, if any". This module is the data half: a file lists languages, each
// with its file extensions, its comment tokens, its keywords, its tree-sitter
// grammar and its language server, and both the highlighter and the LSP client read
// the answer from here.
//
// SHAPE, AND WHY IT IS NOT HELIX'S. A Helix `languages.toml` is a TOML array of
// tables with a `[[language]]` header per language and nested sub-tables for
// `language-server` and `grammar`. `ply`'s TOML reader handles scalar values,
// sub-tables and arrays of tables (`motes/toml`), but the `[language-server.X]`
// table-of-tables form is a deeper nesting than any existing ply config uses, so
// this file takes the SIMPLER shape and documents it: one `[[language]]` header per
// language, with the server's four fields spelled `server_command`,
// `server_args`, `server_language_id` and `server_root_markers` beside them. A file
// written for Helix does not load here, and that is stated rather than half-honored.
//
// NO IO HERE. Reading the files is `main.mo`'s job; this module is pure, so a test
// drives the whole parse, the layer merge and the lookups with string fixtures --
// the same split `config.mo` states, and for the same reason.
//
// NO `#[derive]` HERE: this file holds function bodies, and a derive-bearing file
// must hold none (`motes/tui/src/types.mo`'s rule).

use init::shared {Shared}
use init::copy {Copy}
use std::map {BTreeMap}

use toml::toml {
    Toml.Value, Toml.parse, Toml.table_get, Toml.ParseError,
    Toml.get_string, Toml.get_table, Toml.get_array, Toml.get_boolean, Toml.array_at,
}

// ── The shape ─────────────────────────────────────────────────────────────

/// One language, as the editor needs it.
///
/// EVERY FIELD IS A VALUE THE TWO CONSUMERS ALREADY HAD: the highlighting half wants
/// keywords, quote characters, a comment token and a number flag (exactly
/// `highlight.mo`'s `LanguageConfig`), and the LSP half wants a command, arguments,
/// the wire `languageId` and the files whose presence marks a workspace root. The
/// registry is the join of the two, not a third vocabulary.
pub struct LanguageSpec {
    /// The name a buffer's `Document.language` holds and a config row is looked up
    /// by. Always lower case: `languages.toml` folds it, so `Monad` and `monad` are
    /// one language rather than two half-configured ones.
    name : String,
    /// File extensions WITHOUT the dot (`.mo` is written `mo`). Matched
    /// case-insensitively, so `Makefile`-style names go in `filenames` instead.
    extensions : List String,
    /// Whole file names that name this language: `Makefile`, `Dockerfile`. The
    /// second half of "what language is this file", because `Makefile` has no
    /// extension at all.
    filenames : List String,
    /// The line-comment token, `""` for a language with no comments.
    line_comment : String,
    /// The keywords, in the spelling the language uses (the case sensitivity below
    /// decides whether a lower-case file matches an upper-case keyword).
    keywords : List String,
    /// Whether keyword matching honors case. Monad, Rust and most languages say
    /// true; SQL says false, which is the one reason this is a field.
    case_sensitive : Bool,
    /// The quote characters that open a string literal. A list because a language
    /// may have several (`'`, `"`, `` ` ``).
    quotes : List String,
    /// Whether a digit starts a number token.
    numbers : Bool,
    /// THE TREE-SITTER GRAMMAR: the shared object to open and the symbol to resolve.
    /// `grammar_path` empty means "lex with the table above", which is the default
    /// and the fallback.
    grammar_path : String,
    /// The grammar's exported language function, by default
    /// `tree_sitter_<name>`. Spelled out because a grammar whose symbol disagrees
    /// with its file name is otherwise unresolvable.
    grammar_symbol : String,
    /// THE LANGUAGE SERVER: the program to spawn. Empty means "no server for this
    /// language", which is not an error -- an editor highlights a language it cannot
    /// ask about.
    server_command : String,
    server_args : List String,
    /// The `languageId` the server is told in `initialize`/`didOpen`. Some servers
    /// want `typescriptreact` where the file says `tsx`, so this is explicit rather
    /// than derived from `name`.
    server_language_id : String,
    /// Files whose presence marks a workspace root for this server, searched upward
    /// from the buffer. Empty means "use the working directory", the single-root
    /// behaviour the editor had before.
    server_root_markers : List String
}

/// The registry: the languages the editor knows, in load order.
///
/// A `List`, not a map: the lookup is by name and there are tens of languages, so a
/// linear scan is a handful of string comparisons per buffer switch -- and a `List`
/// keeps the "last row for a name wins" merge rule a simple rightmost-match walk,
/// which is exactly `Keymap.resolve`'s rule and needs no map update semantics.
pub struct Languages {
    specs : List LanguageSpec
}

/// The specs, read once (the accessor rule: a def that reads a `Languages` twice
/// would use its binder twice).
pub def Languages.specs_of (l : Languages) : List LanguageSpec :=
    match l { { specs, .. } => specs }

/// An empty registry: every language falls back to `text`.
pub def Languages.empty : Languages := { specs := List.empty }

/// A registry is a `List` of immutable specs, so a duplicate SHARES the list
/// rather than copying it -- the record is never mutated in place, so aliasing
/// cannot be observed (`model.mo`'s argument for sharing `docs`).
///
/// IT EXISTS BECAUSE A REGISTRY IS READ SEVERAL TIMES per frame in the tests and
/// in `apply_config`'s chain, and the affine rule otherwise forces an awkward
/// `let one := l` alias at every site. A `Copy` instance states the fact once.
pub instance Copy Languages {
    def copy (l : Languages) : Pair Languages Languages :=
        let one : Languages := { specs := l.specs } in
        let two : Languages := { specs := l.specs } in
        Pair.pair one two
}

/// The name of a spec, read once.
pub def LanguageSpec.name_of (s : LanguageSpec) : String :=
    match s { { name, .. } => name }

/// The extensions, read once.
pub def LanguageSpec.extensions_of (s : LanguageSpec) : List String :=
    match s { { extensions, .. } => extensions }

/// The filenames, read once.
pub def LanguageSpec.filenames_of (s : LanguageSpec) : List String :=
    match s { { filenames, .. } => filenames }

/// The server command, read once.
pub def LanguageSpec.server_command_of (s : LanguageSpec) : String :=
    match s { { server_command, .. } => server_command }

/// The grammar path, read once.
pub def LanguageSpec.grammar_path_of (s : LanguageSpec) : String :=
    match s { { grammar_path, .. } => grammar_path }

/// The grammar symbol, read once.
pub def LanguageSpec.grammar_symbol_of (s : LanguageSpec) : String :=
    match s { { grammar_symbol, .. } => grammar_symbol }

/// The keywords, read once.
pub def LanguageSpec.keywords_of (s : LanguageSpec) : List String :=
    match s { { keywords, .. } => keywords }

/// The case-sensitivity flag, read once.
pub def LanguageSpec.case_sensitive_of (s : LanguageSpec) : Bool :=
    match s { { case_sensitive, .. } => case_sensitive }

/// The line-comment token, read once.
pub def LanguageSpec.line_comment_of (s : LanguageSpec) : String :=
    match s { { line_comment, .. } => line_comment }

/// The quote characters, read once.
pub def LanguageSpec.quotes_of (s : LanguageSpec) : List String :=
    match s { { quotes, .. } => quotes }

/// The number flag, read once.
pub def LanguageSpec.numbers_of (s : LanguageSpec) : Bool :=
    match s { { numbers, .. } => numbers }

/// The server arguments, read once.
pub def LanguageSpec.server_args_of (s : LanguageSpec) : List String :=
    match s { { server_args, .. } => server_args }

/// The wire `languageId`, read once.
pub def LanguageSpec.server_language_id_of (s : LanguageSpec) : String :=
    match s { { server_language_id, .. } => server_language_id }

/// The root markers, read once.
pub def LanguageSpec.server_root_markers_of (s : LanguageSpec) : List String :=
    match s { { server_root_markers, .. } => server_root_markers }

/// `LanguageSpec` is a value the registry hands out and a caller reads several
/// times (the highlighter wants four fields of it, the LSP client three).
///
/// IT LIVES HERE, NOT IN `instances.mo`, BECAUSE OF A CYCLE: `instances.mo` would
/// have to import this module for the type, and this module's own accessors need the
/// instance -- so the instance is beside the type it belongs to, the same reason
/// `config.mo` holds `Copy Options` and `model.mo` holds `Copy EditorState`. The
/// rule `instances.mo`'s header states ("a derive-bearing file holds no bodies") is
/// about `types.mo`, and `languages.mo` derives nothing.
///
/// The scalars are `String` (itself `Copy`) and `Bool`; the LISTS are shared rather
/// than copied, because the record is never mutated -- the argument `model.mo` makes
/// for sharing the docs list. Copying each list would allocate on every field read.
pub instance Copy LanguageSpec {
    def copy (s : LanguageSpec) : Pair LanguageSpec LanguageSpec :=
        let one : LanguageSpec :=
            { name := s.name, extensions := s.extensions, filenames := s.filenames,
                line_comment := s.line_comment, keywords := s.keywords,
                case_sensitive := s.case_sensitive, quotes := s.quotes,
                numbers := s.numbers, grammar_path := s.grammar_path,
                grammar_symbol := s.grammar_symbol, server_command := s.server_command,
                server_args := s.server_args, server_language_id := s.server_language_id,
                server_root_markers := s.server_root_markers } in
        let two : LanguageSpec :=
            { name := s.name, extensions := s.extensions, filenames := s.filenames,
                line_comment := s.line_comment, keywords := s.keywords,
                case_sensitive := s.case_sensitive, quotes := s.quotes,
                numbers := s.numbers, grammar_path := s.grammar_path,
                grammar_symbol := s.grammar_symbol, server_command := s.server_command,
                server_args := s.server_args, server_language_id := s.server_language_id,
                server_root_markers := s.server_root_markers } in
        Pair.pair one two
}

// ── Lookups ───────────────────────────────────────────────────────────────

/// The spec named `name`, or the LAST one that is -- the merge rule: a later layer
/// (the project file) appends its rows, so the rightmost match is the more specific
/// answer. That is `Keymap.resolve`'s rule applied to languages instead of keys.
#[terminating]
pub def Languages.spec_for (l : Languages) (name : String) : Option LanguageSpec :=
    Languages.spec_for_go (Languages.specs_of l) name Option.none

/// The walk. `best` carries the rightmost match found so far, so the answer is the
/// last row rather than the first.
#[terminating]
def Languages.spec_for_go (specs : List LanguageSpec) (name : String)
    (best : Option LanguageSpec) : Option LanguageSpec :=
    match specs {
        List.empty => best,
        List.cons one rest =>
            if String.beq (LanguageSpec.name_of one) name
            then Languages.spec_for_go rest name (Option.some one)
            else Languages.spec_for_go rest name best
    }

/// The language a PATH names, or `""` when nothing claims it.
///
/// EXTENSION FIRST, THEN WHOLE NAME. `foo.mo` is claimed by `mo`; `Makefile` has no
/// extension to match, so a `filenames` row is the only way to claim it. The answer
/// is the language NAME (not the spec), because that is what a `Document` stores.
pub def Languages.language_for_path (l : Languages) (path : String) : String :=
    let specs : List LanguageSpec := Languages.specs_of l in
    let all := specs in
    let base : String := ply_basename path in
    let ext : String := ply_extension base in
    Languages.claim (Languages.name_by_extension all ext) (Languages.name_by_filename all base)

/// The name the two matchers produced: the extension's answer when it had one, else
/// the whole-name answer, else `""`.
///
/// A FLAT def rather than a `match ... in` chain: two `let`s and two `match`es inside
/// one arm is the shape this codebase's checker mis-infers (`AGENTS.md`'s "let x <-
/// inside a do-block inside a match arm"), and the whole point of the matchers
/// answering `List String` was to keep this seam trivial.
def Languages.claim (by_ext : List String) (by_name : List String) : String :=
    match by_ext {
        List.cons one _ => one,
        List.empty => match by_name { List.cons one _ => one, List.empty => "" }
    }

/// The first spec claiming `ext`, as a one-element list (or the empty list).
///
/// A LIST RATHER THAN AN `Option` because the two matchers below are chained with
/// `match ... in`, and an `Option String` would need a second `match` to unwrap --
/// the nested-match shape this codebase's `AGENTS.md` warns about. `[]` and `[name]`
/// make the chain a flat fallthrough.
#[terminating]
def Languages.name_by_extension (specs : List LanguageSpec) (ext : String) : List String :=
    if String.is_empty ext
    then List.empty
    else
        match specs {
            List.empty => List.empty,
            List.cons one rest =>
                if ply_strings_have (LanguageSpec.extensions_of one) ext
                then List.cons (LanguageSpec.name_of one) List.empty
                else Languages.name_by_extension rest ext
        }

/// The first spec claiming the whole base name (`Makefile`), same shape.
#[terminating]
def Languages.name_by_filename (specs : List LanguageSpec) (base : String) : List String :=
    match specs {
        List.empty => List.empty,
        List.cons one rest =>
            if ply_strings_have (LanguageSpec.filenames_of one) base
            then List.cons (LanguageSpec.name_of one) List.empty
            else Languages.name_by_filename rest base
    }

/// Is `want` in `xs`? Exact comparison: an extension list is written the way the
/// language spells it, and `ply_extension` has already folded the file's own.
#[terminating]
def ply_strings_have (xs : List String) (want : String) : Bool :=
    match xs {
        List.empty => false,
        List.cons one rest =>
            if String.beq one want then true else ply_strings_have rest want
    }

// ── Path helpers ──────────────────────────────────────────────────────────

/// The last path segment: everything after the last `/`.
///
/// A BACKWARD BYTE SCAN, which is what `String.slice`/`String.drop` are cheap at: the
/// walk finds the last separator's index and then slices ONCE. (An earlier version
/// accumulated a "current segment" by dropping the head at every byte, which is O(n)
/// slices and O(n^2) bytes -- and, worse, it read a variable it never set.)
pub def ply_basename (path : String) : String :=
    ply_basename_go path (String.length path)

/// `i` counts DOWN from the path's length. The first `/` found from the right ends the
/// walk, and the answer is everything after it.
#[terminating]
def ply_basename_go (path : String) (i : I64) : String :=
    if Bool.not (0 < i)
    then path
    else
        if I64.beq (String.byte_at path (i - 1)) 47
        then String.drop i path
        else ply_basename_go path (i - 1)

/// The extension of a BASE NAME, lower-cased and without the dot: `foo.MO` answers
/// `mo`, `foo` answers `""`, and `a.tar.gz` answers `gz` (the LAST dot wins, which is
/// the rule every editor uses).
///
/// A LEADING DOT IS NOT AN EXTENSION: `.gitignore` is a name, not an extension
/// `gitignore`, so a dot at index 0 does not count.
pub def ply_extension (base : String) : String :=
    ply_extension_go base (String.length base)

/// `i` counts down; the first `.` found from the right (at index >= 1) ends the walk.
#[terminating]
def ply_extension_go (base : String) (i : I64) : String :=
    if Bool.not (1 < i)
    then ""
    else
        if I64.beq (String.byte_at base (i - 1)) 46
        then String.slice base i (String.length base - i)
        else ply_extension_go base (i - 1)

// ── Parsing ───────────────────────────────────────────────────────────────

/// Parse one `languages.toml` text into its rows.
///
/// A BAD ROW IS SKIPPED, NOT FATAL. The editor must open a file even when a
/// hand-edited config has one broken language in it, so a row with no readable
/// `name` is dropped and the rest of the file is used. A parse error in the TOML
/// itself IS fatal for that file -- there is nothing to recover -- and the caller
/// reports the sentence.
///
/// LAYERING IS THE CALLER'S `List.append`, exactly `config.mo`'s rule: two files are
/// two `parse` calls and one append, and `Languages.spec_for`'s rightmost-match then
/// makes the later file win.
pub def Languages.parse (text : String) : Result ParseProblems Languages :=
    match Toml.parse text {
        Result.err e =>
            Result.err (ParseProblems.invalid_toml (Toml.ParseError.to_string e)),
        Result.ok root => Result.ok (Languages.mk (Languages.specs_from (Toml.array_at "language" root)))
    }

/// `Languages.mk`, so the constructor is named once.
pub def Languages.mk (specs : List LanguageSpec) : Languages := { specs := specs }

/// Two registries in load order: the second's rows after the first's, so
/// `Languages.spec_for`'s rightmost match makes `later` the more specific file.
pub def Languages.merge (earlier : Languages) (later : Languages) : Languages :=
    Languages.mk (List.append (Languages.specs_of earlier) (Languages.specs_of later))

/// Every row a spec, dropping the rows that cannot be one.
///
/// THE DROP IS A `match ... in` CHAIN over a one-element list, the shape the matchers
/// above use: an `Option LanguageSpec` would need a nested `match` to unwrap, which is
/// exactly the pattern the checker mis-infers.
#[terminating]
def Languages.specs_from (rows : List Toml.Value) : List LanguageSpec :=
    match rows {
        List.empty => List.empty,
        List.cons one rest =>
            Languages.specs_from rest |> Languages.prepend_spec (Languages.spec_of_row one)
    }

/// `acc` with `spec` in front when there is one, else `acc` unchanged.
#[terminating]
def Languages.prepend_spec (spec : Option LanguageSpec) (acc : List LanguageSpec)
    : List LanguageSpec :=
    match spec {
        Option.none => acc,
        Option.some one => List.cons one acc
    }

/// One row as a spec, or `none` when it has no readable `name`.
///
/// TWO MATCHES, EACH BINDING ONCE: the table, then the name. A row that is not a
/// table, or whose `name` is missing or not a string, is the `none` case -- there is
/// no sensible default for the one field the lookup keys on.
def Languages.spec_of_row (row : Toml.Value) : Option LanguageSpec :=
    match Toml.get_table row {
        Result.err _ => Option.none,
        Result.ok t => Languages.spec_of_table t
    }

/// The row's fields, once its name is known to be readable.
///
/// THE TABLE RIDES A `Shared` HANDLE: it is read for its `name` and then thirteen
/// more times by `spec_of_named`, and a `BTreeMap` is affine with no `Copy`
/// (`std::map` has no list-style instance and should not grow one -- the map is a
/// tree, and copying one per field read would be the wrong bargain). A `Shared` is
/// one cell for the whole row.
def Languages.spec_of_table (t : BTreeMap String Toml.Value) : Option LanguageSpec :=
    let shared := Shared.of t in
    match row_name_opt shared {
        Option.none => Option.none,
        Option.some name => Option.some (Languages.spec_of_named shared name)
    }

/// The required `name`, folded to lower case, or `none`.
def row_name_opt (t : Shared (BTreeMap String Toml.Value)) : Option String :=
    match Shared.read_with (fn m => row_name_of m) t {
        Option.none => Option.none,
        Option.some name => Option.some name
    }

/// The `name` field of one row, folded and validated. Split out so the
/// `Shared.read_with` lambda can answer a `Copy` payload: `Shared.read_with` is
/// `[Copy B]`-gated, and `Option Toml.Value` is not `Copy` (a `Value` may hold
/// a `List` or a `BTreeMap`). Answering the finished `Option String` keeps the
/// gate honest instead of dodging it -- an unannotated binder would have let the
/// obligation be skipped, which is exactly the hole `Shared.read` was deleted for.
def row_name_of (m : BTreeMap String Toml.Value) : Option String :=
    match Toml.table_get "name" m {
        Option.none => Option.none,
        Option.some v =>
            match Toml.get_string v {
                Result.err _ => Option.none,
                Result.ok found => row_name_checked found
            }
    }

/// The name, when it is worth keeping: an empty one cannot be looked up, so it is
/// the `none` case rather than a language named `""`.
def row_name_checked (found : String) : Option String :=
    if String.is_empty found
    then Option.none
    else Option.some (lower found)

/// The spec, from a shared table and its already-validated name. Every other field
/// has a default, so a minimal row is `name = "foo"` plus `extensions`.
def Languages.spec_of_named (t : Shared (BTreeMap String Toml.Value)) (name : String)
    : LanguageSpec :=
    let grammar : String := field_string t "grammar" "" in
    { name := name,
        extensions := field_strings t "extensions",
        filenames := field_strings t "filenames",
        line_comment := field_string t "line_comment" "",
        keywords := field_strings t "keywords",
        case_sensitive := field_bool t "case_sensitive" true,
        quotes := field_strings t "quotes",
        numbers := field_bool t "numbers" true,
        grammar_path := grammar,
        grammar_symbol :=
            field_string t "grammar_symbol"
                (if String.is_empty grammar then "" else String.concat "tree_sitter_" name),
        server_command := field_string t "server_command" "",
        server_args := field_strings t "server_args",
        server_language_id := field_string t "server_language_id" name,
        server_root_markers := field_strings t "root_markers" }

// ── Field readers ─────────────────────────────────────────────────────────

/// `key` as a string, or `fallback` -- and `""` when the key is absent.
def field_string (t : Shared (BTreeMap String Toml.Value)) (key : String) (fallback : String)
    : String :=
    Shared.read_with (fn m => field_string_of m key fallback) t

/// The body of `field_string`, as a `Copy`-returning function for the same
/// reason `row_name_of` is one.
def field_string_of (m : BTreeMap String Toml.Value) (key : String) (fallback : String)
    : String :=
    match Toml.table_get key m {
        Option.none => fallback,
        Option.some v =>
            match Toml.get_string v {
                Result.err _ => fallback,
                Result.ok s => s
            }
    }

/// `key` as a string list (`[]` when absent, and a non-list answer is `[]`).
def field_strings (t : Shared (BTreeMap String Toml.Value)) (key : String) : List String :=
    // The read answers `Option String`, not the list: `List String` has no
    // `Copy` instance (and must not grow one), while the list is affine here --
    // built once from the row, handed straight to the caller. A missing key and
    // an empty list are the same thing to every caller, so `none` covers both.
    match Shared.read_with (fn m => field_strings_of m key) t {
        Option.none => List.empty,
        Option.some joined => field_strings_back joined
    }

/// The body of `field_strings`: the concatenated entries, or `none` for an
/// absent or non-list key. `Option String` is `Copy` -- `List String` is not --
/// so the read answers a `Copy` payload and `field_strings_back` re-splits it.
/// The entries are NUL-terminated by `field_strings_go`, and no language name or
/// root marker contains a NUL, so the split is exact.
def field_strings_of (m : BTreeMap String Toml.Value) (key : String) : Option String :=
    match Toml.table_get key m {
        Option.none => Option.none,
        Option.some v =>
            match Toml.get_array v {
                Result.err _ => Option.none,
                Result.ok items => Option.some (String.concat_all (field_strings_go items))
            }
    }

/// The inverse of `field_strings_of`'s concatenation: one entry per NUL.
def field_strings_back (joined : String) : List String :=
    String.split joined "\u{0}"

/// A `Toml.Value` expected to be an array of strings.
#[terminating]
def field_strings_of_value (v : Toml.Value) : List String :=
    match Toml.get_array v {
        Result.err _ => List.empty,
        Result.ok items => field_strings_go items
    }

#[terminating]
def field_strings_go (items : List Toml.Value) : List String :=
    match items {
        List.empty => List.empty,
        List.cons one rest =>
            match Toml.get_string one {
                Result.err _ => field_strings_go rest,
                Result.ok s => List.cons (String.concat s "\u{0}") (field_strings_go rest)
            }
    }

/// `key` as a bool, or `fallback`.
def field_bool (t : Shared (BTreeMap String Toml.Value)) (key : String) (fallback : Bool)
    : Bool :=
    Shared.read_with (fn m => field_bool_of m key fallback) t

/// The body of `field_bool`, as a `Copy`-returning function.
def field_bool_of (m : BTreeMap String Toml.Value) (key : String) (fallback : Bool)
    : Bool :=
    match Toml.table_get key m {
        Option.none => fallback,
        Option.some v =>
            match Toml.get_boolean v {
                Result.err _ => fallback,
                Result.ok b => b
            }
    }

/// Lower-case `s` by ASCII, for a language name. `String.to_lowercase` folds
/// Unicode too, which for a name is more than is wanted and slower; a language name
/// is ASCII by convention.
pub def lower (s : String) : String := String.to_lowercase s

/// The loaded languages registry and whatever went wrong reading it.
///
/// NOT A `Result`, because a missing file is not an error (most users have none)
/// and a file with one bad row is still mostly useful -- so the shape is "what
/// loaded" plus "what to say", which is exactly what the status line wants.
pub struct LoadedLanguages {
    registry : Languages,
    problems : List String
}

/// The registry, read once.
pub def LoadedLanguages.registry_of (l : LoadedLanguages) : Languages :=
    match l { { registry, .. } => registry }

/// The problem lines, read once.
pub def LoadedLanguages.problems_of (l : LoadedLanguages) : List String :=
    match l { { problems, .. } => problems }

/// Two loads in precedence order: the registries merged (`Languages.merge`), the
/// problems appended. This is the whole of "the project file wins", in one def, so
/// `main.mo` does not have to know the rule.
///
/// `LoadedLanguages` is `Copy` for the reason `Languages` is: both fields are
/// immutable data a caller reads twice, and the affine rule would otherwise demand
/// an alias at every site.
pub instance Copy LoadedLanguages {
    def copy (l : LoadedLanguages) : Pair LoadedLanguages LoadedLanguages :=
        let one : LoadedLanguages := { registry := l.registry, problems := l.problems } in
        let two : LoadedLanguages := { registry := l.registry, problems := l.problems } in
        Pair.pair one two
}

pub def LoadedLanguages.merge (earlier : LoadedLanguages) (later : LoadedLanguages)
    : LoadedLanguages :=
    let a := earlier in
    let b := later in
    { registry := Languages.merge (LoadedLanguages.registry_of a) (LoadedLanguages.registry_of b),
        problems := List.append (LoadedLanguages.problems_of a) (LoadedLanguages.problems_of b) }

// ── Problems ──────────────────────────────────────────────────────────────

/// What went wrong loading the file, as a sentence a user can act on.
pub type ParseProblems {
    /// The TOML itself would not parse. Nothing in the file was used.
    invalid_toml (why : String),
    /// The file parsed, but a row was unreadable and got skipped.
    bad_row (index : I64) (why : String)
}

pub def ParseProblems.show (p : ParseProblems) : String :=
    match p {
        ParseProblems.invalid_toml why => String.concat "languages.toml: " why,
        ParseProblems.bad_row i why =>
            String.concat "languages.toml: row "
                (String.concat (I64.to_string i) (String.concat ": " why))
    }
