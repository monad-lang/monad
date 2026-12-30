// `languages.toml`: the parse, the merge and the lookups.
//
// EVERY CASE HERE IS A PURE STRING FIXTURE, which is the point of keeping
// `languages.mo` IO-free: the whole registry can be driven from a test without a
// filesystem, and the file's own problems are reported as data rather than logged.
//
// Field reads inside `#[test]` defs go through `lg_*` accessors, never inline, per
// the recorded `#[test]` + struct-field codegen hazard.

use lib::languages {
    Languages, LanguageSpec, LanguageServer, LoadedLanguages, Languages.empty, Languages.mk,
    Languages.merge, Languages.parse, Languages.spec_for, Languages.spec_for_go,
    Languages.language_for_path, Languages.server_for, Languages.server_for_spec,
    Languages.languages_for_server, Languages.specs_of, Languages.servers_of,
    Languages.builtin, LanguageSpec.name_of, LanguageSpec.extensions_of,
    LanguageSpec.line_comment_of, LanguageSpec.keywords_of, LanguageSpec.server_of,
    LanguageSpec.case_sensitive_of,
    LanguageSpec.grammar_path_of, LanguageSpec.grammar_symbol_of, LanguageSpec.numbers_of,
    LanguageSpec.quotes_of, LanguageServer.name_of, LanguageServer.command_of,
    LanguageServer.args_of, LanguageServer.language_id_of, LanguageServer.root_markers_of,
    ParseProblems, ParseProblems.show, ply_basename, ply_extension, LoadedLanguages.registry_of,
    LoadedLanguages.problems_of,
}
use lib::highlight {Highlight.config_from, Highlight.lex, LanguageConfig}
use lib::highlight {Token, TokenKind}
use lib::instances {}

// ── Fixtures ──────────────────────────────────────────────────────────────

/// A two-language file in the HELIX shape: the server defined once under
/// `[language-server.<name>]` and named from the language row.
def lg_fixture : String :=
    String.concat_all [
        "[language-server.rust-analyzer]\n",
        "command = \"rust-analyzer\"\n",
        "args = [\"--no-log\"]\n",
        "root_markers = [\"Cargo.toml\"]\n",
        "\n[[language]]\n",
        "name = \"monad\"\n",
        "extensions = [\"mo\"]\n",
        "line_comment = \"//\"\n",
        "keywords = [\"def\", \"let\"]\n",
        "quotes = [\"\\\"\"]\n",
        "numbers = true\n",
        "\n[[language]]\n",
        "name = \"rust\"\n",
        "extensions = [\"rs\"]\n",
        "line_comment = \"//\"\n",
        "server = \"rust-analyzer\"\n",
    ]

/// The registry the fixture produces, or the empty one when it did not parse.
def lg_registry (text : String) : Languages :=
    match Languages.parse text {
        Result.err _ => Languages.empty,
        Result.ok l => l
    }

/// The spec named `name`, as a name-or-`<none>` string, so a failure says which.
def lg_spec_name (l : Languages) (name : String) : String :=
    match Languages.spec_for l name {
        Option.none => "<none>",
        Option.some s => LanguageSpec.name_of s
    }

/// One field of a named spec, or `"<none>"`.
def lg_field (l : Languages) (name : String) (which : String) : String :=
    match Languages.spec_for l name {
        Option.none => "<none>",
        Option.some s => lg_field_of s which
    }

/// The field selector.
def lg_field_of (s : LanguageSpec) (which : String) : String :=
    if String.beq which "comment"
    then LanguageSpec.line_comment_of s
    else if String.beq which "server"
    then LanguageSpec.server_of s
    else if String.beq which "grammar"
    then LanguageSpec.grammar_path_of s
    else if String.beq which "symbol"
    then LanguageSpec.grammar_symbol_of s
    else "?"

/// One field of a named SERVER, or `"<none>"`.
def lg_server_field (l : Languages) (name : String) (which : String) : String :=
    match Languages.server_for l name {
        Option.none => "<none>",
        Option.some s => lg_server_field_of s which
    }

def lg_server_field_of (s : LanguageServer) (which : String) : String :=
    if String.beq which "command"
    then LanguageServer.command_of s
    else if String.beq which "language_id"
    then LanguageServer.language_id_of s
    else "?"

/// Is `want` in `xs` (a plain membership test, since `List` has no `beq` for `String`)?
#[terminating]
def lg_list_has (xs : List String) (want : String) : Bool :=
    match xs {
        List.empty => false,
        List.cons one rest => if String.beq one want then true else lg_list_has rest want
    }

// ── Parsing ───────────────────────────────────────────────────────────────

/// The fixture parses, and both rows are found by name.
#[test]
def test_parse_finds_both_languages : Bool :=
    let l : Languages := lg_registry lg_fixture in
    Bool.and (String.beq (lg_spec_name l "monad") "monad")
        (String.beq (lg_spec_name l "rust") "rust")

/// The extensions came through as written, without the dot.
#[test]
def test_extensions_are_parsed : Bool :=
    let l : Languages := lg_registry lg_fixture in
    match Languages.spec_for l "monad" {
        Option.none => false,
        Option.some s => lg_list_has (LanguageSpec.extensions_of s) "mo"
    }

/// The keywords came through in order.
#[test]
def test_keywords_are_parsed : Bool :=
    let l : Languages := lg_registry lg_fixture in
    match Languages.spec_for l "monad" {
        Option.none => false,
        Option.some s =>
            let one := s in
            Bool.and (lg_list_has (LanguageSpec.keywords_of one) "def")
                (lg_list_has (LanguageSpec.keywords_of one) "let")
    }

/// A row with no `server` answers `""` -- "no server", not an error.
#[test]
def test_a_row_without_a_server_is_fine : Bool :=
    String.beq (lg_field (lg_registry lg_fixture) "monad" "server") ""

/// THE SERVER IS DEFINED ONCE, UNDER `[language-server.<name>]`, and the language
/// row only NAMES it. That is the shape this module used to refuse; the fields come
/// through the separate table now.
#[test]
def test_a_server_is_read_from_its_own_table : Bool :=
    let l : Languages := lg_registry lg_fixture in
    Bool.and
        (String.beq (lg_server_field l "rust-analyzer" "command") "rust-analyzer")
        (String.beq (lg_field l "rust" "server") "rust-analyzer")

/// The server's `args` and `root_markers` come through the same table.
#[test]
def test_server_arguments_and_root_markers_are_parsed : Bool :=
    let l : Languages := lg_registry lg_fixture in
    match Languages.server_for l "rust-analyzer" {
        Option.none => false,
        Option.some s =>
            let one := s in
            Bool.and
                (lg_list_has (LanguageServer.args_of one) "--no-log")
                (lg_list_has (LanguageServer.root_markers_of one) "Cargo.toml")
    }

/// THE NAMED SERVER RESOLVES FROM THE LANGUAGE, which is the lookup the attach pass
/// needs: a language row says `server = "x"`, and `Languages.server_for_spec` answers
/// the command to spawn.
#[test]
def test_a_language_resolves_to_its_server : Bool :=
    let l : Languages := lg_registry lg_fixture in
    match Languages.spec_for l "rust" {
        Option.none => false,
        Option.some s =>
            let one := s in
            match Languages.server_for_spec l one {
                Option.none => false,
                Option.some srv => String.beq (LanguageServer.command_of srv) "rust-analyzer"
            }
    }

/// A language naming a server no row defines ANSWERS `none` rather than failing: a
/// hand-edited file with one stale name must not stop the editor opening a file.
#[test]
def test_a_dangling_server_name_is_no_server : Bool :=
    let text : String :=
        String.concat "[[language]]\n"
            (String.concat "name = \"orphan\"\n"
                (String.concat "extensions = [\"o\"]\n" "server = \"nowhere\"\n")) in
    let l : Languages := lg_registry text in
    match Languages.spec_for l "orphan" {
        Option.none => false,
        Option.some s =>
            let one := s in
            match Languages.server_for_spec l one {
                Option.none => true,
                Option.some _ => false
            }
    }

/// TWO LANGUAGES SHARING ONE SERVER is what the shared-table shape makes visible:
/// `Languages.languages_for_server` answers both names, so the attach pass can spawn
/// one process for the pair.
#[test]
def test_two_languages_can_name_one_server : Bool :=
    let text : String :=
        String.concat_all [
            "[language-server.shared]\ncommand = \"shared-ls\"\n\n",
            "[[language]]\nname = \"alpha\"\nextensions = [\"a\"]\nserver = \"shared\"\n\n",
            "[[language]]\nname = \"beta\"\nextensions = [\"b\"]\nserver = \"shared\"\n",
        ] in
    let l : Languages := lg_registry text in
    let names : List String := Languages.languages_for_server l "shared" in
    lg_both names "alpha" "beta"

/// Both names present, consuming the list once for `a` and passing the rest on.
#[terminating]
def lg_both (names : List String) (a : String) (b : String) : Bool :=
    match names {
        List.empty => false,
        List.cons one rest =>
            if String.beq one a then lg_list_has rest b else lg_both rest a b
    }

/// A `[language-server.x]` row with NO `command` is dropped: a server that cannot be
/// spawned is not a server, and keeping it would make `server_for` answer a row whose
/// command is `""`.
#[test]
def test_a_server_without_a_command_is_dropped : Bool :=
    // `String.concat` takes TWO arguments, so a one-argument call here is a partial
    // application: `String -> String`, which does not match `String`. The self-hosted
    // checker accepts the shape and the Rust host rejects it, so this is written with an
    // explicit literal rather than relying on either.
    let text : String := "[language-server.empty]\nargs = [\"--x\"]\n" in
    let l : Languages := lg_registry text in
    match Languages.server_for l "empty" {
        Option.none => true,
        Option.some _ => false
    }

/// THE BUILT-IN REGISTRY serves `monad` with `monad lsp`, so a `.mo` file has a
/// language server with no config file at all -- and it has exactly ONE language, so
/// installing ply never claims a language the user did not ask for.
#[test]
def test_the_builtin_registry_serves_monad : Bool :=
    Bool.and
        (String.beq (lg_server_field Languages.builtin "monad" "command") "monad")
        (Bool.and
            (String.beq (lg_server_field Languages.builtin "monad" "language_id") "monad")
            (I64.beq (List.length (Languages.specs_of Languages.builtin)) 1))

/// An EMPTY file is a valid, empty registry: a user who creates `languages.toml`
/// and has not filled it in has not made an error.
#[test]
def test_empty_file_is_an_empty_registry : Bool :=
    let l : Languages := lg_registry "" in
    Bool.and (String.beq (lg_spec_name l "monad") "<none>")
        (String.beq (lg_spec_name l "text") "<none>")

/// A row with NO NAME is dropped, and the other rows survive -- a broken row must
/// not take the file down.
#[test]
def test_a_nameless_row_is_dropped : Bool :=
    let text : String :=
        String.concat "[[language]]\n"
            (String.concat "extensions = [\"x\"]\n"
                (String.concat "\n[[language]]\n"
                    (String.concat "name = \"good\"\n" "extensions = [\"g\"]\n"))) in
    let l : Languages := lg_registry text in
    Bool.and (String.beq (lg_spec_name l "good") "good")
        (String.beq (lg_spec_name l "") "<none>")

/// Broken TOML is reported, and the registry is empty rather than half-built.
#[test]
def test_broken_toml_is_reported : Bool :=
    match Languages.parse "[[language]\nname = \"x\"" {
        Result.ok _ => false,
        Result.err why => Bool.not (String.is_empty (ParseProblems.show why))
    }

/// The name is folded to lower case, so `Monad` and `monad` are one language
/// rather than two half-configured ones.
#[test]
def test_the_name_is_lower_cased : Bool :=
    let text : String := "[[language]]\nname = \"Rust\"\nextensions = [\"rs\"]\n" in
    String.beq (lg_spec_name (lg_registry text) "rust") "rust"

/// A minimal row (`name` and `extensions` only) gets the documented defaults:
/// case-sensitive keywords, numbers on, no comment token, no quotes.
#[test]
def test_a_minimal_row_gets_defaults : Bool :=
    let text : String := "[[language]]\nname = \"tiny\"\nextensions = [\"t\"]\n" in
    match Languages.spec_for (lg_registry text) "tiny" {
        Option.none => false,
        Option.some s =>
            let one := s in
            Bool.and
                (Bool.and (LanguageSpec.case_sensitive_of one) (LanguageSpec.numbers_of one))
                (Bool.and (String.is_empty (LanguageSpec.line_comment_of one))
                    (List.is_empty (LanguageSpec.quotes_of one)))
    }

/// `case_sensitive = false` is honored (SQL's case-folded keywords).
#[test]
def test_case_sensitivity_can_be_turned_off : Bool :=
    let text : String :=
        "[[language]]\nname = \"sql\"\nextensions = [\"sql\"]\ncase_sensitive = false\n" in
    match Languages.spec_for (lg_registry text) "sql" {
        Option.none => false,
        Option.some s => Bool.not (LanguageSpec.case_sensitive_of s)
    }

// ── The grammar fields ────────────────────────────────────────────────────

/// A row naming a grammar gets the DEFAULT symbol `tree_sitter_<name>`, which is
/// what every published grammar exports.
#[test]
def test_grammar_symbol_defaults_from_the_name : Bool :=
    let text : String :=
        "[[language]]\nname = \"rust\"\nextensions = [\"rs\"]\ngrammar = \"librust.so\"\n" in
    Bool.and
        (String.beq (lg_field (lg_registry text) "rust" "grammar") "librust.so")
        (String.beq (lg_field (lg_registry text) "rust" "symbol") "tree_sitter_rust")

/// An explicit symbol wins over the default -- a grammar whose export disagrees
/// with its file name is otherwise unresolvable.
#[test]
def test_grammar_symbol_can_be_overridden : Bool :=
    let text : String :=
        String.concat "[[language]]\nname = \"c\"\nextensions = [\"c\"]\n"
            (String.concat "grammar = \"libc.so\"\n" "grammar_symbol = \"tree_sitter_cpp\"\n") in
    String.beq (lg_field (lg_registry text) "c" "symbol") "tree_sitter_cpp"

/// A row with NO grammar has no symbol: the lexical table is the answer, and a
/// symbol pointing at nothing would be a load attempt that must not happen.
#[test]
def test_no_grammar_means_no_symbol : Bool :=
    Bool.and
        (String.beq (lg_field (lg_registry lg_fixture) "monad" "grammar") "")
        (String.beq (lg_field (lg_registry lg_fixture) "monad" "symbol") "")

// ── Path resolution ───────────────────────────────────────────────────────

/// The extension is taken from the base name, folded to lower case, without a dot.
#[test]
def test_extension_of_a_path : Bool :=
    Bool.and (String.beq (ply_extension "main.mo") "mo")
        (Bool.and (String.beq (ply_extension "MAIN.MO") "MO") (String.beq (ply_extension "Makefile") ""))

/// A LEADING DOT IS NOT AN EXTENSION: `.gitignore` is a name.
#[test]
def test_a_dotfile_has_no_extension : Bool :=
    Bool.and (String.beq (ply_extension ".gitignore") "")
        (Bool.not (String.beq (ply_extension "a.tar.gz") "tar.gz"))

/// The base name is the last segment.
#[test]
def test_basename_of_a_path : Bool :=
    Bool.and (String.beq (ply_basename "a/b/main.mo") "main.mo")
        (String.beq (ply_basename "main.mo") "main.mo")

/// A path resolves to the language that claims its extension.
#[test]
def test_language_for_path_by_extension : Bool :=
    let l : Languages := lg_registry lg_fixture in
    Bool.and (String.beq (Languages.language_for_path l "src/main.mo") "monad")
        (String.beq (Languages.language_for_path l "src/lib.rs") "rust")

/// An unclaimed path answers `""` -- which `ply`'s fallback turns into `text`.
#[test]
def test_language_for_an_unknown_path : Bool :=
    String.beq (Languages.language_for_path (lg_registry lg_fixture) "notes.txt") ""

/// A WHOLE FILE NAME claims a language too, which is the only way `Makefile` can
/// be claimed at all.
#[test]
def test_language_for_path_by_filename : Bool :=
    let text : String :=
        "[[language]]\nname = \"make\"\nfilenames = [\"Makefile\"]\n" in
    String.beq (Languages.language_for_path (lg_registry text) "build/Makefile") "make"

// ── Merging ───────────────────────────────────────────────────────────────

/// The second registry's row for a name WINS -- `Languages.spec_for`'s rightmost
/// match, which is how a project file overrides the global one.
#[test]
def test_the_later_layer_wins : Bool :=
    let base : Languages := lg_registry "[[language]]\nname = \"x\"\nline_comment = \"#\"\n" in
    let over : Languages := lg_registry "[[language]]\nname = \"x\"\nline_comment = \";;\"\n" in
    String.beq (lg_field (Languages.merge base over) "x" "comment") ";;"

/// A language only the EARLIER layer names is still found.
#[test]
def test_the_earlier_layer_is_kept : Bool :=
    let base : Languages := lg_registry "[[language]]\nname = \"a\"\nextensions = [\"a\"]\n" in
    let over : Languages := lg_registry "[[language]]\nname = \"b\"\nextensions = [\"b\"]\n" in
    let both : Languages := Languages.merge base over in
    Bool.and (String.beq (lg_spec_name both "a") "a") (String.beq (lg_spec_name both "b") "b")

/// Two `LoadedLanguages` merge the same way, problems included.
#[test]
def test_loaded_languages_merge : Bool :=
    let a : LoadedLanguages := LoadedLanguages.mk (lg_registry lg_fixture) ["one"] in
    let b : LoadedLanguages := LoadedLanguages.mk Languages.empty ["two"] in
    let both : LoadedLanguages := LoadedLanguages.merge a b in
    Bool.and
        (String.beq (lg_spec_name (LoadedLanguages.registry_of both) "rust") "rust")
        (I64.beq (List.length (LoadedLanguages.problems_of both)) 2)

// ── The highlighter bridge ────────────────────────────────────────────────

/// A spec becomes a `LanguageConfig` with every field mapped across, which is what
/// makes a `languages.toml` row actually color a buffer.
#[test]
def test_config_from_spec_maps_every_field : Bool :=
    let l : Languages := lg_registry lg_fixture in
    match Languages.spec_for l "monad" {
        Option.none => false,
        Option.some s =>
            let cfg : LanguageConfig := Highlight.config_from s in
            Bool.and
                (String.beq (lg_cfg_name cfg) "monad")
                (Bool.and (String.beq (lg_cfg_comment cfg) "//")
                    (Bool.and (lg_list_has (lg_cfg_keywords cfg) "def")
                        (bool_and (lg_cfg_numbers cfg) (lg_cfg_case cfg))))
    }

/// The `LanguageConfig` name, read once.
def lg_cfg_name (cfg : LanguageConfig) : String := match cfg { { name, .. } => name }

/// Its comment token, read once.
def lg_cfg_comment (cfg : LanguageConfig) : String :=
    match cfg { { line_comment, .. } => line_comment }

/// Its keywords, read once.
def lg_cfg_keywords (cfg : LanguageConfig) : List String :=
    match cfg { { keywords, .. } => keywords }

/// Its number flag, read once.
def lg_cfg_numbers (cfg : LanguageConfig) : Bool := match cfg { { numbers, .. } => numbers }

/// Its case-sensitivity flag, read once.
def lg_cfg_case (cfg : LanguageConfig) : Bool :=
    match cfg { { keywords_case_sensitive, .. } => keywords_case_sensitive }

/// `&&` is not a def-level operator here; the prelude has `Bool.and`.
def bool_and (a : Bool) (b : Bool) : Bool := Bool.and a b

/// THE END-TO-END POINT: a configured language LEXES through its own row. The
/// fixture's comment token is `;;`, so a `;; note` line is one comment token --
/// where the built-in `text` table would paint it plain.
#[test]
def test_a_configured_language_lexes_with_its_own_table : Bool :=
    let text : String :=
        "[[language]]\nname = \"lisp\"\nextensions = [\"lisp\"]\nline_comment = \";;\"\n" in
    match Languages.spec_for (lg_registry text) "lisp" {
        Option.none => false,
        Option.some s =>
            let toks := Highlight.lex (Highlight.config_from s) ";; note" in
            match toks {
                List.cons first _ => String.beq (lg_kind first) "comment",
                List.empty => false
            }
    }

/// A token's kind, as the test's own words.
def lg_kind (t : Token) : String :=
    match Token.kind_of t {
        TokenKind.comment => "comment",
        TokenKind.keyword => "keyword",
        TokenKind.string_lit => "string",
        TokenKind.number => "number",
        TokenKind.plain => "plain"
    }
