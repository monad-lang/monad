/// Pins for the `no_main` gate (`validate_has_main`,
/// `codegen/src/validate.mo`), and the documented reproduction of the
/// path-elaboration load-order bug that gate work found.
///
/// WHY THIS IS e2e: both shapes here are about the BUILD pipeline, not the
/// front end. `monad check` was green on every one of them.
use codegen::test::e2e_harness {build_source_binary}
use std::process {exec_cmd}
open IO {println}

/// Clean up after a successful build (the harness removes its own
/// `.ll`/`.o`, not the linked binary).
def drop_bin (path : String) : IO Unit := do {
    let _ <- exec_cmd "rm" ["-f", path];
    return unit
}

// ── the `no_main` gate ──────────────────────────────────────────────────

/// A file that declares no `main` must be REPORTED, not left to the linker.
///
/// Before `validate_has_main`, this compiled to a perfectly good `.ll` and
/// then died in `ld` with
///
///     undefined reference to `main_monad'
///
/// -- a C symbol the user never wrote, from the linker, at the end of a
/// full build. A proof-only module is the natural shape: `#[proof]` decls
/// have no runtime representation, so emitting no functions is CORRECT, and
/// the module is meant to be imported rather than built alone.
/// The import is load-bearing and is NOT part of what this test is about:
/// without it the file would be rejected earlier, by the `Path` load-order
/// bug documented at the bottom of this file, and the `no_main` gate would
/// never be reached.
pub def no_main_source : String := r#"use init::equiv {Path}

// Nothing here has a runtime representation, and nothing is an entry point.
#[proof]
pub def a_theorem (n : I64) : Path I64 n n :=
    fn (i : Cubical.I) => n
"#

#[test]
def test_a_file_without_main_is_reported_not_linked : IO Bool := do {
    let built <- build_source_binary no_main_source "no_main_gate";
    match built {
        Result.ok bin => do {
            // The gate regressed: a binary exists that no `main` backs.
            drop_bin bin;
            println "no_main gate: REGRESSED (built a binary with no entry point)";
            return false
        },
        Result.err e => do {
            // The message must be the gate's own, not a linker symbol. Note
            // the wrapping: `build_source_binary` prefixes every codegen
            // failure with "failed to resolve class-method calls" (the stage
            // label of the call it makes), so only the tail is the gate's.
            let names_it : Bool := String.contains e "no `main` def";
            let not_a_linker_smell : Bool := Bool.not (String.contains e "main_monad");
            println ("no_main gate: " ++ e);
            return (Bool.and names_it not_a_linker_smell)
        },
    }
}

/// The control: a file WITH a `main` still builds, so the gate is not just
/// rejecting everything.
#[test]
def test_a_file_with_main_still_builds : IO Bool := do {
    let source := r#"use std::io {IO.println}

def main : IO Unit := do {
    IO.println "ok"
}
"#;
    let built <- build_source_binary source "with_main_control";
    match built {
        Result.err e => do {
            println ("with-main control: " ++ e);
            return false
        },
        Result.ok bin => do {
            drop_bin bin;
            println "with-main control: built";
            return true
        },
    }
}

// ── the documented reproduction: Path's load-order dependence ───────────
//
// NOT asserted here, because it is not fixed. `Path A a b` is an ordinary
// `def` in `init/src/equiv.mo` whose body is `Cubical.PathP (fn _ => A) a b`;
// every path rule recognizes only a `Term.cubical`, so each reduces the
// expected type first, and delta unfolds a named def only if the module
// holding its BODY was loaded. `init/src/lib.mo` deliberately does not
// re-export `init::equiv` (`std::path`'s `Path` is what most files mean), so
// a file that names `Path` without importing it is rejected:
//
//     pub def my_refl {A : Type} (a : A) : Path A a a :=
//         fn (i : Cubical.I) => a
//     error: type mismatch: expected (Path A a a), found (Cubical.I -> A)
//
// while the SAME declaration under `proofs/` checks, because
// `proofs/src/lib.mo` re-exports `lib::paths`, which imports `init::equiv`.
//
// Two fixes were tried and both REGRESSED the corpus:
//   * `use lib::equiv {Path}` in `init/src/lib.mo` -- made bare `Path`
//     ambiguous in 12 files (`llvm::link`, `build::*`, `lsp::navigation`,
//     `lang::lock`, `lang::mote`), which is exactly the collision the old
//     comment predicted.
//   * `use lib::equiv {}` in the same place -- the empty brace list avoids
//     the re-export but merely LOADING the module still contributes `Path`
//     to ambient name resolution, so the same 12 files broke.
// The real fix has to be in the path rules (recognize `Path` by its resolved
// name rather than by a body that may not be loaded), not in an import.
// See plans/implementations/2026-11-27-path-elaboration-and-loom-reconcile.md.
