/// `motes/dl` end to end: the CONTRACT GATE and the TYPED symbol surface,
/// against a real shared object.
///
/// This is `plans/implementations/pure-libdl.md` Phases 1-2's gate, and it is a
/// separate file from `codegen_dl_e2e_tests.mo` because it proves a different
/// thing. That one proves `std::dl` can open a library, find a symbol and call
/// it. THIS one proves the layer above: that `Dl.mount` reads
/// `monad_contract_v1` before anything else, agrees or refuses, and that a symbol
/// reached through `Dl.lookup` carries a shape the type checker enforces.
///
/// FOUR stages, each a distinct exit code so a failure names where it broke:
///
///   42  typed lookup + call round-tripped (`fixture_double 21 = 42`)
///   78  a DELIBERATELY WRONG contract was accepted -- the gate is not working
///   79  a CORRECT contract was refused -- the gate is over-strict
///   80  the contract symbol itself was refused
///
/// Stage 78 is the one that matters most: a gate that accepts everything passes
/// every other assertion in this file, and would be indistinguishable from no
/// gate at all until an incompatible plugin corrupted the heap.
///
/// The fixture is built by the test with `clang -shared -fPIC`, so the `.so`
/// cannot drift from the C beside it. Its contract text is produced by the
/// HOST's own `Contract.render`, passed in as `argv[1]`, and compared by the
/// library against a literal in the C -- so the two sides agree by construction
/// and a mismatch means the plumbing, not the fixture.
use std::test {Test.write_fixture}
use std::stream {StreamError}
open IO {println}
use std::process {exec_cmd, process_id}
use lang::module {collect_link_libs, get_loaded_all, load_file_modules}
use llvm::ir {emit_module}
use codegen::emit {compile_loaded_modules_to_ir}
use codegen::errors {CodegenError}
use llvm::link {compile_ir_to_obj, compile_runtime_obj, link_objects, map_dash_l}
use runtime {Runtime.c_path}
use contract::contract {Contract, Assumptions, Identity, Contract.render}
use contract::shape {SymSig, AbiShape}

/// The C fixture: two symbols and the contract entry point.
///
/// `fixture_double` is the one the typed layer calls, and it is a ONE-ARGUMENT
/// `int64_t -> int64_t` on purpose: that is `Marshal.ss1_i_i`, so the call goes
/// through `Dl.call1_i` and the argument marshal is exercised rather than
/// assumed.
#[partial]
def contract_fixture_c : String := r#"
#include <stdint.h>
#include <string.h>

/* The one-argument work symbol: `i64 -> i64`, so the call goes through
   `Dl.call1_i` and the ARGUMENT marshal is exercised rather than assumed. */
int64_t fixture_double(int64_t x) { return x * 2; }

/* A zero-argument word symbol, so `Dl.call0_i` is covered too -- and because a
   returning-a-word symbol is exactly the case that CRASHED when the call bridges
   were declared `IO` over a `raw_io_passthrough` wiring: the raw `int64_t` 77
   was read as a heap pointer (`monad_get_field(i64 77, ...)`). */
int64_t fixture_zero(void) { return 77; }

/* The contract entry point. `plans/implementations/abi-contract.md` Phase 4:
   a DSO's FIRST required export, read before any other symbol is resolved. */
const char *monad_contract_v1(void);
"#

/// The fixture's contract TEXT, as a C function returning a literal.
///
/// Generated into the same `.c` as the work symbol, below the declaration above,
/// so the two cannot be separated by an edit. The text is written by the test
/// from `Contract.render`, which is the only renderer the digest is allowed to
/// use -- so if this test's host and library disagree it is about the PLUMBING,
/// never about two spellings of one contract.
#[partial]
def contract_fixture_body (text : String) : String :=
    "const char *monad_contract_v1(void) { return \"" ++ c_escape text ++ "\"; }\n"

/// A newline INSIDE a C string literal is a compile error ("missing terminating
/// '"'), and the canonical contract text is newline-terminated by design -- the
/// two facts meet here. There is no `String.replace` in the prelude, so the walk
/// is explicit over the UTF-8 bytes; the contract format is ASCII by
/// construction (type shapes and symbol names), so a byte walk is exact here.
#[partial]
def c_escape (text : String) : String :=
    c_escape_bytes (String.to_list text)

#[partial]
def c_escape_bytes (bs : List U8) : String := match bs {
    List.empty => "",
    List.cons b rest =>
        if U8.beq b 10u8 then "\\n" ++ c_escape_bytes rest
        else if U8.beq b 13u8 then "\\r" ++ c_escape_bytes rest
        else if U8.beq b 34u8 then "\\\"" ++ c_escape_bytes rest
        else if U8.beq b 92u8 then "\\\\" ++ c_escape_bytes rest
        else String.from_list [b] ++ c_escape_bytes rest,
}

/// The program under test.
///
/// `expect` is built in Monad so the test exercises the real
/// `Contract`/`Dl.mount` surface rather than a string it made up.
#[partial]
def contract_program : String := r#"
use dl::load {Contracted, Dl.mount, Dl.shutdown, Dl.lookup, MountError, MountError.show}
// `Signature.i64_to_i64` is named DOTTED at the use site: that is how this
// checker resolves a `Type.member` declaration, and a bare `i64_to_i64` is an
// `unknown variable`.
use dl::sym {Sym, Signature.i64_to_i64, LookupError, LookupError.show}
use dl::call {Sym.call1_i}
use contract::contract {Contract, Assumptions, Identity, Contract.render, Contract.digest}
use contract::shape {SymSig, AbiShape}
open IO {println}

/// The export this library promises: `fixture_double : I64 -> I64`, recorded
/// with the QUALIFIED name the linker gives it in a `-shared -fPIC` object.
def fixture_sig : SymSig :=
    let s : SymSig := {
        plain := "fixture_double",
        qualified := "fixture_double",
        params := [AbiShape.ts_i64],
        ret := AbiShape.ts_i64,
    } in s

def zero_sig : SymSig :=
    let s : SymSig := {
        plain := "fixture_zero",
        qualified := "fixture_zero",
        params := List.empty,
        ret := AbiShape.ts_i64,
    } in s

def expect_sig : SymSig :=
    let s : SymSig := {
        plain := "monad_contract_v1",
        qualified := "monad_contract_v1",
        params := List.empty,
        ret := AbiShape.ts_ptr,
    } in s

def assumptions : Assumptions :=
    let a : Assumptions := {
        triple := "x86_64-unknown-linux-gnu",
        ownership := "0",
        pointer_bits := 64,
    } in a

def identity : Identity :=
    let i : Identity := {
        mote := "fixture",
        version := "0.1.0",
        source_hash := "",
        input_hash := "",
        compiler := "",
        abi_version := 1,
    } in i

def expect : Contract :=
    let c : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [expect_sig, fixture_sig, zero_sig],
        imports := List.empty,
    } in c

/// The same contract with the OTHER shape for the work symbol. A library
/// reporting this one is describing a different interface, and `Dl.mount` must
/// refuse it.
def wrong_export : SymSig :=
    let s : SymSig := {
        plain := "fixture_double",
        qualified := "fixture_double",
        params := List.empty,
        ret := AbiShape.ts_i64,
    } in s

def wrong : Contract :=
    let c : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [expect_sig, zero_sig, wrong_export],
        imports := List.empty,
    } in c

/// DECLARED BEFORE `main`, and that is not style: this checker resolves names in
/// declaration order, and a forward reference reads as a parse error at the NEXT
/// declaration ("expected '('"), naming neither the symbol nor the caller.
///
/// `Contracted` is `Copy`, so the two reads of `c` (a `lookup` and a `shutdown`)
/// are fine -- which is what makes this a realistic probe rather than a minimal
/// one.
def run_checks (c : Contracted) : IO I64 := do {
    let found <- Dl.lookup c "fixture_double" Signature.i64_to_i64;
    match found {
        Result.err e => do {
            println (LookupError.show e);
            let _ <- Dl.shutdown c;
            return 80
        },
        Result.ok sym => call_and_close c sym,
    }
}

def call_and_close (c : Contracted) (sym : Sym (I64 -> I64)) : IO I64 := do {
    let r <- Sym.call1_i sym 21;
    let _ <- Dl.shutdown c;
    match r {
        Pair.pair v _ => return v,
    }
}

def main (args : List String) : IO I64 :=
    match args {
        List.empty => do { println "dl_typed: expected the fixture path"; return 89 },
        List.cons path _ => do {
            let mounted <- Dl.mount path expect;
            match mounted {
                Result.err e => do {
                    println (MountError.show e);
                    return 80
                },
                Result.ok c => run_checks c,
            }
        },
    }
"#

/// The WRONG-CONTRACT probe: mount against an expectation the library does not
/// satisfy, and confirm it is refused (exit 79 if it was accepted).
///
/// This is the assertion that gives the gate meaning. Everything else here
/// passes for a mount that accepts unconditionally.
#[partial]
def wrong_contract_program : String := r#"
use dl::load {Contracted, Dl.mount, MountError, MountError.show}
use contract::contract {Contract, Assumptions, Identity, Contract.render}
use contract::shape {SymSig, AbiShape}
open IO {println}

def fixture_sig : SymSig :=
    let s : SymSig := {
        plain := "fixture_double",
        qualified := "fixture_double",
        params := List.empty,
        ret := AbiShape.ts_i64,
    } in s

def assumptions : Assumptions :=
    let a : Assumptions := {
        triple := "x86_64-unknown-linux-gnu",
        ownership := "0",
        pointer_bits := 64,
    } in a

def identity : Identity :=
    let i : Identity := {
        mote := "fixture",
        version := "0.1.0",
        source_hash := "",
        input_hash := "",
        compiler := "",
        abi_version := 1,
    } in i

/// Deliberately wrong: the library records `I64 -> I64`, this asks for
/// `() -> I64`. A mount that succeeds anyway proves the gate checks nothing.
def wrong : Contract :=
    let c : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [fixture_sig],
        imports := List.empty,
    } in c

def main (args : List String) : IO I64 :=
    match args {
        List.empty => return 89,
        List.cons path _ => do {
            let mounted <- Dl.mount path wrong;
            match mounted {
                Result.err e => do {
                    // The refusal must SAY something: a silent err is a gate
                    // nobody can debug.
                    println (MountError.show e);
                    return 79
                },
                Result.ok _ => return 78,
            }
        },
    }
"#

/// The temp mote's manifest.
///
/// THREE things it has to carry, each for a reason a missing entry reports as
/// something else entirely:
///
///   * `[dependencies.dl]` / `[dependencies.contract]` -- the gate enforces
///     DECLARED dependencies, and a `use dl::...` without one is "mote `dl` is not
///     a declared dependency", which reads like a resolution failure.
///   * `[link] libs = ["dl"]` -- `dlopen` lives in libdl on glibc < 2.34. A
///     library is a build fact about the PACKAGE (`motes/ffi_example`'s rule), and
///     `link_objects` does not add it.
///
/// The paths are ABSOLUTE (the workspace root, spliced in at test time) because
/// the temp mote does not live under the checkout: a relative `../motes/dl` from
/// `/tmp/...` names nothing.
#[partial]
def contract_fixture_manifest (root : String) : String :=
    "[mote]\nname = \"dl_typed_probe\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n"
        ++ "[dependencies.dl]\npath = \"" ++ root ++ "/motes/dl\"\n\n"
        ++ "[dependencies.contract]\npath = \"" ++ root ++ "/motes/contract\"\n\n"
        ++ "[link]\nlibs = [\"dl\"]\n"

/// Build the C fixture into `dir/contract_fixture.so`, with `text` as the
/// contract it reports. Returns 0 on success.
#[partial]
def build_contract_fixture (dir : String) (text : String) : IO I64 := do {
    let c_path := dir ++ "/contract_fixture.c";
    let so_path := dir ++ "/contract_fixture.so";
    let source : String :=
        String.concat contract_fixture_c (contract_fixture_body text);
    // `mkdir` FIRST: the write is what fails without it, and its message
    // ("No such file or directory") names the file rather than the missing
    // directory.
    let _mkdir <- exec_cmd "mkdir" ["-p", dir];
    let _w <- Test.write_fixture (Path.path c_path) source;
    exec_cmd "clang" ["-shared", "-fPIC", "-o", so_path, c_path]
}

/// Compile and run `source` from `dir`, returning its exit code (or a negative
/// marker naming the stage that failed).
#[partial]
def run_dl_source (dir : String) (root : String) (basename : String) (source : String)
    (args : List String) : IO I64 := do {
    let src_path := dir ++ "/src/" ++ basename ++ ".mo";
    let ir_path := dir ++ "/" ++ basename ++ ".ll";
    let obj_path := dir ++ "/" ++ basename ++ ".o";
    let runtime_obj := dir ++ "/" ++ basename ++ "_runtime.o";
    let output_path := dir ++ "/" ++ basename;
    let _mkdir <- exec_cmd "mkdir" ["-p", dir ++ "/src"];
    let _w <- Test.write_fixture (Path.path (dir ++ "/mote.toml")) (contract_fixture_manifest root);
    let _w <- Test.write_fixture (Path.path src_path) source;

    let loaded_result <- load_file_modules src_path false;
    match loaded_result {
        Result.err e => do {
            // A FILE, not stdout/stderr: `monad test` captures both, so a
            // diagnostic printed there is invisible exactly when it matters.
            let _d <- Test.write_fixture (Path.path (dir ++ "/load_error.txt")) e;
            return (0 - 1)
        },
        Result.ok loaded => do {
            let mod_result <- compile_loaded_modules_to_ir loaded false;
            match mod_result {
                Result.err e => do {
                    let _d <- Test.write_fixture (Path.path (dir ++ "/codegen_error.txt")) (CodegenError.render e);
                    return (0 - 2)
                },
                Result.ok mod_ => do {
                    let link_libs : List String <- collect_link_libs (get_loaded_all loaded);
                    let ir_text := emit_module mod_;
                    let _w <- Test.write_fixture (Path.path ir_path) ir_text;
                    let llc_result <- compile_ir_to_obj (Path.unsafe ir_path) (Path.unsafe obj_path);
                    let rt_result <- compile_runtime_obj (Path.unsafe Runtime.c_path)
                        List.empty (Path.unsafe runtime_obj);
                    let flags : List String := List.append (map_dash_l link_libs) ["-Wl,--export-dynamic"];
                    let link_result <- link_objects
                        [Path.unsafe obj_path, Path.unsafe runtime_obj]
                        (Path.unsafe output_path) flags;
                    if Bool.not (llc_result == 0) then do {
                        println "dl typed: llc failed";
                        return (0 - 3)
                    } else if Bool.not (rt_result == 0) then do {
                        println "dl typed: compiling runtime.c failed";
                        return (0 - 4)
                    } else if Bool.not (link_result == 0) then do {
                        println "dl typed: clang link failed";
                        return (0 - 5)
                    } else do {
                        // The linked binary, reported through a FILE for the same
                        // reason the earlier stages are.
                        let rc <- exec_cmd output_path args;
                        let _d <- Test.write_fixture (Path.path (dir ++ "/run_rc.txt")) (I64.to_string rc);
                        IO.pure rc
                    }
                },
            }
        },
    }
}

/// Whatever the child wrote to its diagnostic files, joined. Read BEFORE the
/// temp directory is removed, and reported by the caller so a failing run says
/// WHY rather than only which exit code it got.
def read_diagnostics (dir : String) : IO String := do {
    let a <- read_if_present (dir ++ "/load_error.txt");
    let b <- read_if_present (dir ++ "/codegen_error.txt");
    let c <- read_if_present (dir ++ "/run_rc.txt");
    IO.pure (String.concat a (String.concat b c))
}

/// `path`'s text, or "" when it does not exist.
///
/// No `Path.exists` probe first: `IO.read_file` already reports a missing file as
/// an error, and asking twice would be a race for no benefit. The result is
/// annotated because an unannotated `Result.ok` pattern is ambiguous between this
/// tree's several `Result`-shaped types (`CallArgOutcome`, `CompileResult`, ...).
def read_if_present (path : String) : IO String := do {
    let text : Result StreamError String <- IO.read_file (Path.path path);
    match text {
        Result.ok t => IO.pure t,
        Result.err _ => IO.pure "",
    }
}

/// The workspace root, for the temp mote's ABSOLUTE dependency paths.
///
/// `$PWD` rather than a compile-time path: there is no `__file__` native, and
/// `monad test` runs from the checkout root by the documented convention every
/// other slow test relies on. An unset `PWD` falls back to `.`, which resolves
/// correctly in exactly that case.
def repo_root : IO String := do {
    let pwd <- IO.get_env "PWD";
    match pwd {
        Option.some p => IO.pure p,
        Option.none => IO.pure ".",
    }
}

/// The contract TEXT this test's fixture must report, rendered by the HOST's own
/// `Contract.render`.
///
/// Built here rather than written as a literal so the two sides agree BY
/// CONSTRUCTION: the fixture returns exactly what this def produces, and
/// `Dl.mount` compares against exactly what this def produces. A literal would be
/// a second spelling of one contract, which is the defect `contract`'s structural
/// design exists to avoid.
#[partial]
def expected_contract_text : String :=
    let sig_work : SymSig := {
        plain := "fixture_double",
        qualified := "fixture_double",
        params := [AbiShape.ts_i64],
        ret := AbiShape.ts_i64,
    } in
    let sig_zero : SymSig := {
        plain := "fixture_zero",
        qualified := "fixture_zero",
        params := List.empty,
        ret := AbiShape.ts_i64,
    } in
    let sig_ctr : SymSig := {
        plain := "monad_contract_v1",
        qualified := "monad_contract_v1",
        params := List.empty,
        ret := AbiShape.ts_ptr,
    } in
    let a : Assumptions := {
        triple := "x86_64-unknown-linux-gnu",
        ownership := "0",
        pointer_bits := 64,
    } in
    let i : Identity := {
        mote := "fixture",
        version := "0.1.0",
        source_hash := "",
        input_hash := "",
        compiler := "",
        abi_version := 1,
    } in
    let c : Contract := {
        identity := i,
        assumptions := a,
        exports := [sig_ctr, sig_work, sig_zero],
        imports := List.empty,
    } in
    Contract.render c

/// The gate, POSITIVE side: a correct contract mounts, `Dl.lookup` hands back a
/// `Sym (I64 -> I64)`, and calling it returns 42 (`fixture_double 21`).
#[test]
def test_typed_lookup_and_call_round_trip : IO Bool := do {
    let dir := "/tmp/monad_dl_typed_" ++ I64.to_string process_id;
    let root <- repo_root;
    let built <- build_contract_fixture dir expected_contract_text;
    if Bool.not (built == 0) then do {
        println "dl typed: building the C fixture failed (is clang on PATH?)";
        exec_cmd "rm" ["-rf", dir];
        return false
    } else do {
        let code <- run_dl_source dir root "typed_ok" contract_program [dir ++ "/contract_fixture.so"];
        let diag <- read_diagnostics dir;
        let _rm <- exec_cmd "rm" ["-rf", dir];
        if I64.beq code 42 then return true
        else do {
            println ("test_typed_lookup_and_call_round_trip: expected 42, got "
                ++ I64.to_string code ++ " :: " ++ diag);
            return false
        }
    }
}

/// The gate, NEGATIVE side -- THE ASSERTION THAT GIVES IT MEANING: a mount whose
/// expectation the library does not satisfy is REFUSED (exit 79), and a mount
/// that accepted it returns 78.
///
/// Without this, every other test in this file passes for a `Dl.mount` that
/// checks nothing at all.
#[test]
def test_a_wrong_contract_is_refused : IO Bool := do {
    let dir := "/tmp/monad_dl_wrong_" ++ I64.to_string process_id;
    let root <- repo_root;
    let built <- build_contract_fixture dir expected_contract_text;
    if Bool.not (built == 0) then do {
        println "dl typed: building the C fixture failed (is clang on PATH?)";
        exec_cmd "rm" ["-rf", dir];
        return false
    } else do {
        let code <- run_dl_source dir root "typed_wrong" wrong_contract_program
            [dir ++ "/contract_fixture.so"];
        let diag <- read_diagnostics dir;
        let _rm <- exec_cmd "rm" ["-rf", dir];
        if I64.beq code 79 then return true
        else do {
            println ("test_a_wrong_contract_is_refused: expected 79 (refused), got "
                ++ I64.to_string code ++ " :: " ++ diag);
            return false
        }
    }
}
