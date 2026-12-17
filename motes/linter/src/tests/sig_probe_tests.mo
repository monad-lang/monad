use lang::surface {DeclS}
use lang::types {Identifier, show_name_path}
use lib::driver {LintParse, lint_parse, lint_file_surface_decls}
use lib::refs {index_of_file, name_used_structurally, segments_of}

def src : String := "use lang::option {Option}\n\npriv def mk : Option I64 := Option.some 1\n"

/// Does the index see `Option` from the return-type annotation alone?
def report : String :=
    match lint_parse "t.mo" src {
        LintParse.lint_failed _ => "PARSEFAIL",
        LintParse.lint_ok f =>
            let idx := index_of_file (lint_file_surface_decls f) in
            let id := Identifier.id "Option" in
            if name_used_structurally idx (segments_of id) then "USED" else "UNUSED",
    }

#[test]
def test_print : IO Bool := do {
    IO.println report;
    IO.pure true
}
