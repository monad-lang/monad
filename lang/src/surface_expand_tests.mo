/// The corpus differential for S4's macro-expansion boundary: parse a real
/// source BOTH ways (the legacy `List Decl` path and the `Surface`/`DeclS`
/// twin), run each side's own per-file expansion, and require the embedded
/// surface result to be the SAME declarations in the same order, with the
/// same count.
///
/// The hand-built constructor and rule pins live beside the code they
/// exercise (`lang/src/tests/surface_tests.mo`, and the `#[test]`s in
/// `lang/src/typecheck/*.mo`); this file is the real-source half -- the
/// macro-heavy files whose expansion exercises the registry, decl-gen
/// templates, `quote`/`unquote` bodies and the field walk together.
/// `show_decls` is the comparison rather than `Similar`: it prints
/// attributes and multiplicities, which `Similar` deliberately ignores.
///
/// The list is fixed on purpose. A directory walk would make this test's
/// cost depend on the corpus size, and the golden-IR/diagnostic gates
/// already cover every other file end to end.
use std::path {Path}
use std::stream {StreamError}
use parsec::core {ParseResult.fail, ParseResult.success, Text}
open IO {println}
use lib::cfg {CfgEnv, CfgEnv.empty}
use lib::parser {decls_parser_located_cfg, decls_parser_located_cfg_s}
use lib::pretty {show_decls}
use lib::surface {surface_decls_to_legacy}
use lib::typecheck::macro_queue {expand_decls, expand_decls_s}
use lib::types {Decl}

def differential_files : List String := [
    "std/src/derive.mo",
    "init/src/format.mo",
    "init/src/meta.mo",
    "examples/derive.mo",
    "motes/log/src/macros.mo",
    "motes/clap/src/args.mo",
    "motes/trellis/src/extract.mo",
    "eval/src/session.mo",
    "lang/src/module.mo"
]

/// The legacy side's expansion of `src`, or none on a parse failure.
def legacy_expansion (src : String) : Option (List Decl) :=
    match decls_parser_located_cfg CfgEnv.empty (Text.of_string src) {
        ParseResult.success _ decls => Option.some (expand_decls decls),
        ParseResult.fail _ => Option.none,
    }

/// The surface side's expansion, embedded back for comparison.
def surface_expansion (src : String) : Option (List Decl) :=
    match decls_parser_located_cfg_s CfgEnv.empty (Text.of_string src) {
        ParseResult.success _ decls_s => Option.some (surface_decls_to_legacy (expand_decls_s decls_s)),
        ParseResult.fail _ => Option.none,
    }

/// `Option.some` with a reason when `path`'s two expansions differ.
def one_file_difference (path : String) (src : String) : Option String :=
    match legacy_expansion src {
        Option.none => Option.some (String.concat path ": the legacy side did not parse"),
        Option.some legacy =>
            match surface_expansion src {
                Option.none => Option.some (String.concat path ": the surface side did not parse"),
                Option.some surfaced =>
                    // `show_decls` prints one block per declaration, so a
                    // count difference shows up as a text difference; the
                    // explicit count pin lives beside `expand_decls_s`
                    // (`macro_queue.mo`), where the lists are hand built.
                    if String.beq (show_decls legacy) (show_decls surfaced)
                    then Option.none
                    else Option.some (String.concat path ": expansions differ"),
            },
    }

def all_files_match (files : List String) : IO Bool := do {
    match files {
        List.empty => do { return true },
        List.cons path rest => do {
            let read : Result StreamError String <- IO.read_file (Path.path path);
            match read {
                Result.err _ => do {
                    println (String.concat path ": unreadable");
                    return false
                },
                Result.ok src => do {
                    match one_file_difference path src {
                        Option.some why => do { println why; return false },
                        Option.none => all_files_match rest,
                    }
                },
            }
        },
    }
}

#[test]
def test_surface_expansion_matches_the_legacy_path_on_the_corpus : IO Bool :=
    all_files_match differential_files
