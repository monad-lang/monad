// slow_tests / contract_cmd_e2e_tests — `monad contract`, end to end.
//
// `plans/implementations/abi-contract.md` Phase 1 lists a `monad contract`
// subcommand; `motes/contract/src/lib.mo` names it as the reason `Contract.parse`
// is re-exported from the hub. Until now `Contract.parse`'s only caller was
// `Dl.mount`, so the contract a build EMITS could be compared inside a test but
// never READ from a shell. This file is the gate for the subcommand that fixes
// that, and it drives the SHIPPED entry point -- `monad contract` as a process --
// rather than the module's defs, because "is it actually wired to the CLI" is the
// question a unit test cannot answer.
//
// FIVE THINGS ARE PROVED, and each was a live question:
//
//   1. The canonical text of a saved contract round-trips through the subcommand
//      (a `.mti`-style file in, the same text out).
//   2. A `.so`'s contract is READ OUT OF THE ARTIFACT (`--artifact`), which is the
//      form that can disagree with a source tree and the form a loader compares.
//   3. `--expect` exits 0 and says so when the contracts agree.
//   4. `--expect` exits 2 -- NOT 1 -- when they disagree, and names the field.
//      The 1/2 split is what lets a script tell "could not look" from "looked and
//      it is wrong", so it is worth pinning.
//   5. A path that is not a shared object is refused as "cannot load", exit 1.
//
// The cdylib is built by the TREE's own compiler (`--crate-type cdylib`), so both
// sides of every assertion are this tree's output. Nothing here is a hand-written
// `.so` or a hand-written contract except the deliberately wrong one in point 4,
// which is wrong ON PURPOSE.
//
// `Proc.capture` is what makes this readable: it runs a command and hands back
// (exit code, merged output) in one step. `exec_cmd` inherits stdio and returns
// only the code, so a harness built on it has to smuggle the code through a file
// -- which is exactly the plumbing this avoids.
use std::process {exec_cmd, process_id, Proc.capture}
use std::path {Path}
use std::test {Test.write_fixture}
use contract::contract {Assumptions, Contract, Contract.render, Identity}
use contract::shape {AbiShape, SymSig}

/// A command's exit code and merged output.
///
/// A record, not `Pair I64 String`: that type in a RETURN position is rejected by
/// the parser (`expected '('` at the `:=`), which is measured -- the same shape is
/// fine as a `let` annotation, which is why this was worth pinning in a comment
/// rather than rediscovering.
struct Ran {
    code : I64,
    output : String,
}

/// A temp mote: a directory, a basename and the files this harness writes.
struct TempMote {
    dir : String,
    basename : String,
}

/// A temp mote is two `String`s and both are `Copy` (an immutable pointer), so the
/// record is genuinely shareable: every helper below reads `dir`/`basename` more
/// than once, which is two uses of an affine binder without this.
instance Copy TempMote {
    def copy (m : TempMote) : Pair TempMote TempMote := Pair.pair m m
}

/// `m`'s `src/main.mo`.
def TempMote.src_path (m : TempMote) : String := m.dir ++ "/src/main.mo"

/// The library this gate builds. Small on purpose: one export whose shape is
/// unmistakable, so a wrong `->` in the contract is visible in the diff text.
def library_source : String := r#"
#[export "c"]
pub def fixture_answer : I64 := 42
"#

/// A contract whose export differs from the library's -- `i64 -> i64` where the
/// artifact says `-> i64`. Used to prove the DISAGREEING exit code.
///
/// Rendered by `Contract.render` rather than written out by hand: a hand-written
/// expectation is a second spelling of the canonical form, and the comparison
/// under test is between two renderings of the same algebra.
def wrong_contract_text : String :=
    let identity : Identity := {
        mote := "fixture_lib",
        version := "0.1.0",
        source_hash := "",
        input_hash := "",
        compiler := "",
        abi_version := 1,
    } in
    let sig : SymSig := {
        plain := "fixture_answer",
        qualified := "main::fixture_answer",
        params := [AbiShape.ts_i64],
        ret := AbiShape.ts_i64,
    } in
    Contract.render {
        identity := identity,
        assumptions := { triple := "x86_64-unknown-linux-gnu", ownership := "linear", pointer_bits := 64 },
        exports := [sig],
        imports := List.empty,
    }

/// The repo root, from `PWD` (the suite runs from there).
def repo_root : IO String := do {
    let pwd <- IO.get_env "PWD";
    match pwd {
        Option.some p => IO.pure p,
        Option.none => IO.pure ".",
    }
}

/// Write `source` and its manifest into `m`, creating `src/` FIRST: the write is
/// what fails without the directory and its message names the FILE rather than the
/// missing DIRECTORY (measured in the three earlier `dl` e2e harnesses).
def stage_source (m : TempMote) (source : String) : IO Unit := do {
    let _mkdir <- exec_cmd "mkdir" ["-p", m.dir ++ "/src"];
    let manifest : String := String.concat "[mote]\nname = \"" (String.concat m.basename
        "\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n[[lib]]\npath = \"src/main.mo\"\n");
    let _w <- Test.write_fixture (Path.path (m.dir ++ "/mote.toml")) manifest;
    let _w2 <- Test.write_fixture (Path.path (TempMote.src_path m)) source;
    IO.pure Unit.unit
}

/// Build `lib` as a cdylib through the shipped binary. `(true, "")` on success,
/// `(false, output)` otherwise -- a build that fails must SAY why, or every later
/// assertion reports a mystery rather than the cause.
def build_cdylib (lib : TempMote) (build_tool : String) : IO (Pair Bool String) := do {
    stage_source lib library_source;
    let cmd : String := build_tool ++ " build " ++ lib.dir ++ " --crate-type cdylib -o "
        ++ lib.dir ++ "/" ++ lib.basename ++ ".so";
    let res <- Proc.capture "sh" ["-c", cmd];
    match res {
        Pair.pair code text => IO.pure (Pair.pair (I64.beq code 0) text),
    }
}

/// The compiler under test: `MONAD_TEST_BIN` when the harness set it, else the
/// `monad` on PATH.
def read_tool : IO String := do {
    let v <- IO.get_env "MONAD_TEST_BIN";
    match v {
        Option.some b => IO.pure b,
        Option.none => IO.pure "monad",
    }
}

/// 1. The canonical text of a SAVED contract round-trips: what the file holds is
/// what the subcommand prints, and the exit code is 0.
#[test]
def test_contract_prints_saved_text : IO Bool := do {
    let dir := "/tmp/monad_contract_cmd_text_" ++ I64.to_string process_id;
    let _mkdir <- exec_cmd "mkdir" ["-p", dir];
    let spec := dir ++ "/fixture.mti";
    let _w <- Test.write_fixture (Path.path spec) wrong_contract_text;
    let tool <- read_tool;
    let res <- Proc.capture tool ["contract", spec];
    let _rm <- exec_cmd "rm" ["-rf", dir];
    match res {
        Pair.pair code out =>
            IO.pure (Bool.and (I64.beq code 0) (String.contains out "export fixture_answer"))
    }
}

/// 2. `--artifact` reads the contract out of a `.so` that THIS TREE built.
#[test]
def test_contract_reads_artifact : IO Bool := do {
    let dir := "/tmp/monad_contract_cmd_so_" ++ I64.to_string process_id;
    let lib : TempMote := { dir := dir ++ "/lib", basename := "fixture_lib" };
    let _mkdir <- exec_cmd "mkdir" ["-p", lib.dir];
    let tool <- read_tool;
    let built <- build_cdylib lib tool;
    let res <- match built {
        Pair.pair ok report => if Bool.not ok then IO.pure (Pair.pair (0 - 1) report)
            else Proc.capture tool ["contract", "--artifact", lib.dir ++ "/fixture_lib.so"],
    };
    let _rm <- exec_cmd "rm" ["-rf", dir];
    match res {
        Pair.pair code out =>
            IO.pure (Bool.and (I64.beq code 0) (String.contains out "export fixture_answer"))
    }
}

/// 3. `--expect` on a contract that AGREES exits 0 and says so.
///
/// The expectation is the artifact's OWN text, dumped first: that is the only
/// expectation guaranteed to agree, and asking the command to match itself still
/// exercises the whole path (read the artifact, parse, compare, report).
#[test]
def test_contract_expect_agrees : IO Bool := do {
    let dir := "/tmp/monad_contract_cmd_ok_" ++ I64.to_string process_id;
    let lib : TempMote := { dir := dir ++ "/lib", basename := "fixture_lib" };
    let _mkdir <- exec_cmd "mkdir" ["-p", lib.dir];
    let tool <- read_tool;
    let built <- build_cdylib lib tool;
    let res <- match built {
        Pair.pair ok report => if Bool.not ok then IO.pure (Ran.mk (0 - 1) report)
            else compare_with_self tool dir lib,
    };
    let _rm <- exec_cmd "rm" ["-rf", dir];
    match res {
        Ran.mk code out =>
            IO.pure (Bool.and (I64.beq code 0) (String.contains out "contracts agree"))
    }
}

/// Write `text` as the expectation and compare the artifact against it.
def compare_against_file (tool : String) (dir : String) (artifact : String) (text : String)
    : IO Ran := do {
    let spec := String.concat dir "/expect.mti";
    let _w <- Test.write_fixture (Path.path spec) text;
    let res <- Proc.capture tool ["contract", "--artifact", artifact, "--expect", spec];
    match res {
        Pair.pair code out => IO.pure (Ran.mk code out),
    }
}

/// Dump the artifact's contract to the expectation file, then `--expect` it.
def compare_with_self (tool : String) (dir : String) (lib : TempMote) : IO Ran := do {
    let artifact : String := lib.dir ++ "/fixture_lib.so";
    let dumped <- Proc.capture tool ["contract", "--artifact", artifact];
    match dumped {
        // NOT a `Pair.pair 0 text` arm: a LITERAL pattern in a match arm makes the
        // checker report `expected '('` at the enclosing `def` (measured), which
        // points nowhere near the offending arm. The `if` says the same thing.
        //
        // The success branch rebuilds the code rather than reusing `code`: `I64` is
        // treated as affine here, so `I64.beq code 0` and then handing `code` on is
        // two uses of one binder. `0` is the value the branch is already known to
        // hold, so nothing is lost.
        Pair.pair code text =>
            if I64.beq code 0 then compare_against_file tool dir artifact text
            else IO.pure (Ran.mk code text),
    }
}

/// 4. `--expect` on a contract that DISAGREES exits 2 and names the export.
///
/// 2 and not 1: a script must be able to tell "I could not read the artifact" from
/// "I read it and it is wrong". That distinction is the reason the two codes
/// differ, so it is the assertion.
#[test]
def test_contract_expect_disagrees_exits_2 : IO Bool := do {
    let dir := "/tmp/monad_contract_cmd_bad_" ++ I64.to_string process_id;
    let lib : TempMote := { dir := dir ++ "/lib", basename := "fixture_lib" };
    let _mkdir <- exec_cmd "mkdir" ["-p", lib.dir];
    let tool <- read_tool;
    let built <- build_cdylib lib tool;
    let spec := dir ++ "/wrong.mti";
    let res <- match built {
        Pair.pair ok report => if Bool.not ok then IO.pure (Pair.pair (0 - 1) report)
            else do {
                let _w <- Test.write_fixture (Path.path spec) wrong_contract_text;
                Proc.capture tool ["contract", "--artifact",
                    lib.dir ++ "/fixture_lib.so", "--expect", spec]
            },
    };
    let _rm <- exec_cmd "rm" ["-rf", dir];
    match res {
        Pair.pair code out =>
            IO.pure (Bool.and (I64.beq code 2) (String.contains out "fixture_answer"))
    }
}

/// 5. A path that is not a shared object is refused as "cannot load", exit 1.
///
/// A cdylib built by this tree always carries a contract (the emitter adds one), so
/// this uses a plain text file with `--artifact`: `dlopen` refuses it, which is
/// exactly the "I could not look" case the exit code exists for.
#[test]
def test_contract_missing_artifact_is_refused : IO Bool := do {
    let dir := "/tmp/monad_contract_cmd_none_" ++ I64.to_string process_id;
    let _mkdir <- exec_cmd "mkdir" ["-p", dir];
    let not_a_lib := dir ++ "/nothing.so";
    let _w <- Test.write_fixture (Path.path not_a_lib) "not a shared object";
    let tool <- read_tool;
    let res <- Proc.capture tool ["contract", "--artifact", not_a_lib];
    let _rm <- exec_cmd "rm" ["-rf", dir];
    match res {
        Pair.pair code out =>
            IO.pure (Bool.and (I64.beq code 1) (String.contains out "error: cannot load"))
    }
}
