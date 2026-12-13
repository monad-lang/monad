// slow_tests / codegen_dl_producer_e2e_tests — a MONAD cdylib, loaded by a
// MONAD host, through the contract gate.
//
// This is `plans/implementations/pure-libdl.md` Phase 4's gate and
// `plans/implementations/abi-contract.md` Phase 4's. It closes an asymmetry the
// earlier work left open and that was invisible to `monad check`: `motes/dl`'s
// `Dl.mount` resolved `monad_contract_v1`, compared it, and refused a library that
// reported none -- but NO MONAD BUILD WROTE THAT ENTRY POINT, so every earlier
// loader test loaded a hand-written C fixture. Here BOTH sides are compiled by
// this tree: the library by `--crate-type cdylib`, the host by a normal build.
//
// FOUR THINGS ARE PROVED, and each was a live question before it was measured:
//
//   1. A cdylib EXPORTS PLAIN-NAME SYMBOLS. Measured first with `nm -D` against a
//      real build: `fixture_double` lands beside its qualified
//      `main::fixture_double`, because `emit.mo` makes an `#[export "c"]` def a
//      reachability root AND adds a plain-name thunk for a non-`bin` crate.
//      Without both, a def `main` never calls is filtered out before codegen and
//      `dlsym` finds nothing.
//
//   2. A cdylib STATES ITS CONTRACT. `codegen/src/contract_emit.mo` emits
//      `monad_contract_v1` returning the canonical text, rendered by the SAME
//      `Contract.render` the host compares against -- so the producer and the
//      consumer cannot disagree about a spelling.
//
//   3. ONE HEAP. A cdylib links NO runtime: `llvm/src/link.mo` omits
//      `runtime.o` for a non-`bin` crate, so the DSO's `alloc_closure` /
//      `monad_string_concat` resolve against the HOST's dynamic symbols. That is
//      `dynamic-loading.md`'s disqualifying Open question 1 answered by
//      construction, and `nm -D` shows it directly: the DSO defines no `GC_*` and
//      no `alloc_*`, and imports both.
//
//   4. THE GATE REFUSES A MISMATCH. The second test mounts the same library
//      against an expectation that differs in ONE export's shape and requires the
//      refusal.
//
// An exit code names the stage that failed, in a FILE rather than on stdout:
// `monad test` captures the child's output, so a printed diagnostic is invisible
// exactly when it matters.
use std::test {Test.write_fixture}
open IO {println}
use std::process {exec_cmd, process_id}
use std::stream {StreamError}
use lang::module {collect_link_libs, get_loaded_all, load_file_modules}
use llvm::ir {LLVMModule, emit_module}
use llvm::target {CrateType, TargetPlan, TargetSpec}
use codegen::emit {compile_loaded_modules_to_ir_for_crate}
use codegen::errors {CodegenError}
use llvm::link {
    compile_ir_to_obj, compile_ir_to_obj_at, compile_runtime_obj, link_objects_for, map_dash_l,
}
use runtime {Runtime.c_path}

/// The library's source.
///
/// Three shapes on purpose: `fixture_answer` takes NO argument, `fixture_double`
/// takes one, and `fixture_len_of_concat` takes two `String`s -- so the parameter
/// walk in `contract_emit.mo` is exercised for the zero-argument case, the
/// one-argument case, and `ts_bytes` (what `motes/dl`'s `ss1_s_i` describes).
///
/// Deliberately NO `main`: a cdylib is loaded, not run, and `validate_has_main`'s
/// `any_def_is_export` arm is what lets an exports-only module through.
#[partial]
def library_source : String := r#"
// A loadable Monad library. Every export is a reachability ROOT even though
// nothing here calls it -- that is what `#[export "c"]` means for a non-`bin`
// crate, and without it these defs are filtered out before codegen.

#[export "c"]
pub def fixture_answer : I64 := 42

#[export "c"]
pub def fixture_double (x : I64) : I64 := x * 2

#[export "c"]
pub def fixture_len_of_concat (a : String) (b : String) : I64 :=
    String.length (String.concat a b)
"#

/// The host's source: mount the library against an expectation the HOST states,
/// then call one symbol through the typed surface.
///
/// 42 on success (the doubled 21), 79 if the mount is refused, 80 if the lookup
/// is refused, 81 if the call returns something else.
///
/// `expect` is written out here rather than read from the `.so`, and that is the
/// point: a mount only means something if the host states what it wants. The
/// `qualified` spellings are `<mote>::<name>` because codegen qualifies every def
/// with its MODULE path, and an artifact's contract records what codegen emitted.
/// Measured: a temp mote named `fixture_lib` produces
/// `fixture_lib::fixture_double`, not `main::fixture_double` -- the source file is
/// `src/main.mo` but the module's path comes from the mote name.
#[partial]
def host_source : String := r#"
use dl::load {Contracted, Dl.mount, Dl.shutdown, MountError, MountError.show}
use dl::sym {Sym, Signature.i64_to_i64, LookupError, LookupError.show}
use dl::call {Sym.call1_i}
use contract::contract {Contract, Assumptions, Identity}
use contract::shape {SymSig, AbiShape}
open IO {println}

/// The contract entry point, as an artifact really exports it.
def ctr_sig : SymSig :=
    let s : SymSig := {
        plain := "monad_contract_v1",
        qualified := "monad_contract_v1",
        params := List.empty,
        ret := AbiShape.ts_ptr,
    } in s

def answer_sig : SymSig :=
    let s : SymSig := {
        plain := "fixture_answer",
        qualified := "fixture_lib::fixture_answer",
        params := List.empty,
        ret := AbiShape.ts_i64,
    } in s

def double_sig : SymSig :=
    let s : SymSig := {
        plain := "fixture_double",
        qualified := "fixture_lib::fixture_double",
        params := [AbiShape.ts_i64],
        ret := AbiShape.ts_i64,
    } in s

def concat_sig : SymSig :=
    let s : SymSig := {
        plain := "fixture_len_of_concat",
        qualified := "fixture_lib::fixture_len_of_concat",
        params := [AbiShape.ts_bytes, AbiShape.ts_bytes],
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
        mote := "main",
        version := "",
        source_hash := "",
        input_hash := "",
        compiler := "",
        abi_version := 1,
    } in i

def expect : Contract :=
    let c : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [ctr_sig, answer_sig, double_sig, concat_sig],
        imports := List.empty,
    } in c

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
        Pair.pair v _ => if I64.beq v 42 then IO.pure 42 else do {
            println ("fixture_double 21 returned " ++ I64.to_string v);
            IO.pure 81
        },
    }
}

def main (args : List String) : IO I64 := do {
    match args {
        List.empty => do {
            println "no library path handed to the host";
            return 82
        },
        List.cons path _ => do {
            let mounted <- Dl.mount path expect;
            match mounted {
                Result.err e => do {
                    println (MountError.show e);
                    return 79
                },
                Result.ok c => run_checks c,
            }
        },
    }
}
"#

/// The host's source with `fixture_double` declared as a ZERO-argument symbol, so
/// the mount must refuse it. Identical to `host_source` except for that one line,
/// which is what makes the mismatch the ONLY difference.
#[partial]
def wrong_host_source : String :=
    replace_first host_source
        "params := [AbiShape.ts_i64],\n        ret := AbiShape.ts_i64,"
        "params := List.empty,\n        ret := AbiShape.ts_i64,"

/// `text` with its first occurrence of `from` replaced by `to`, or `text`
/// unchanged when there is none.
///
/// There is no `String.replace` in the prelude, and the two candidates here are
/// both single-line facts inside a template this file owns -- so an explicit
/// split-and-rejoin is exact rather than a byte walk.
#[partial]
def replace_first (text : String) (from : String) (to : String) : String :=
    match String.index_of text from {
        Option.none => text,
        Option.some at => splice_at text from to at,
    }

/// `text` with the `String.length from` bytes at `at` replaced by `to`.
///
/// Split out so `at` crosses a def boundary and is read ONCE as a parameter: the
/// prelude's `I64` is primitive and Copy, but the affine rule counts a
/// pattern-bound binder per mention, so `at` used as a slice start, an offset and
/// a length term inside one arm reads as three uses of one binder.
#[partial]
def splice_at (text : String) (from : String) (to : String) (at : I64) : String :=
    let tail : I64 := String.length text - at - String.length from in
    String.slice text 0 at ++ to ++ String.slice text (at + String.length from) tail

/// A temp mote: its directory and its single source file's basename.
///
/// `Copy` because every accessor below reads it and the drivers read several
/// accessors in one body: it holds two `String`s (which are `Copy` -- an immutable
/// pointer), so duplicating it copies two words and owns nothing.
pub struct TempMote {
    dir : String,
    basename : String,
}

pub instance Copy TempMote {
    def copy (m : TempMote) : Pair TempMote TempMote := Pair.pair m m
}

#[partial]
def TempMote.src_path (m : TempMote) : String := m.dir ++ "/src/" ++ m.basename ++ ".mo"
#[partial]
def TempMote.ir_path (m : TempMote) : String := m.dir ++ "/" ++ m.basename ++ ".ll"
#[partial]
def TempMote.obj_path (m : TempMote) : String := m.dir ++ "/" ++ m.basename ++ ".o"
#[partial]
def TempMote.rt_path (m : TempMote) : String := m.dir ++ "/" ++ m.basename ++ "_runtime.o"
#[partial]
def TempMote.out_path (m : TempMote) : String := m.dir ++ "/" ++ m.basename

/// The temp mote's manifest: a name, then one `[dependencies.<name>]` table per
/// dependency with its ABSOLUTE path, then `[link]`.
///
/// Absolute because the temp mote does not live under the checkout, so a relative
/// `../motes/dl` names nothing -- the same reason `codegen_dl_typed_e2e_tests.mo`
/// splices the workspace root in.
#[partial]
def temp_manifest (name : String) (deps : List (Pair String String)) : String :=
    "[mote]\nname = \"" ++ name ++ "\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n"
        ++ dep_tables deps
        ++ "[link]\nlibs = [\"dl\"]\n"

#[partial]
def dep_tables (deps : List (Pair String String)) : String := match deps {
    List.empty => "",
    List.cons p rest =>
        match p {
            Pair.pair n path =>
                "[dependencies." ++ n ++ "]\npath = \"" ++ path ++ "\"\n\n" ++ dep_tables rest,
        },
}

/// The two dependencies both temp motes need, and nothing else: `dl` for the
/// loader, `contract` for the algebra its public types name.
#[partial]
def dl_deps (root : String) : List (Pair String String) :=
    [
        Pair.pair "dl" (root ++ "/motes/dl"),
        Pair.pair "contract" (root ++ "/motes/contract"),
    ]

/// Write `source` and its manifest into `mote`, creating `src/` FIRST.
///
/// Not for a race: the write is what fails without the directory, and its message
/// names the FILE rather than the missing DIRECTORY. Both earlier `dl` e2e tests
/// needed this fix, measured.
#[partial]
def stage_source (m : TempMote) (manifest : String) (source : String) : IO Unit := do {
    let _mkdir <- exec_cmd "mkdir" ["-p", m.dir ++ "/src"];
    let _w <- Test.write_fixture (Path.path (m.dir ++ "/mote.toml")) manifest;
    let _w2 <- Test.write_fixture (Path.path (TempMote.src_path m)) source;
    IO.pure Unit.unit
}

/// Build `m` as a cdylib: IR, then `llc` with the PIC relocation model, then
/// `clang -shared` with NO runtime object. 0 on success, a negative marker naming
/// the stage otherwise.
///
/// The three decisions are the three `link_ir` makes for a non-`bin` crate,
/// restated because this harness drives the pieces directly:
/// `TargetSpec.pic` for the object (without it `dlopen` fails with
/// `relocation R_X86_64_32 ... can not be used when making a shared object`),
/// `-shared` for the link, and `runtime_obj` OMITTED -- which is what gives the
/// process ONE heap (see the file header's point 3).
#[partial]
def build_cdylib (m : TempMote) (root : String) : IO I64 := do {
    stage_source m (temp_manifest m.basename (dl_deps root)) library_source;
    let loaded_result <- load_file_modules (TempMote.src_path m) false;
    match loaded_result {
        Result.err e => do {
            let _d <- Test.write_fixture (Path.path (m.dir ++ "/load_error.txt")) e;
            return (0 - 1)
        },
        Result.ok loaded => do {
            let mod_result <- compile_loaded_modules_to_ir_for_crate loaded false Option.none
                native_triple CrateType.cdylib;
            match mod_result {
                Result.err e => do {
                    let _d <- Test.write_fixture (Path.path (m.dir ++ "/codegen_error.txt")) (CodegenError.render e);
                    return (0 - 2)
                },
                Result.ok prog => do {
                    let _w <- Test.write_fixture (Path.path (TempMote.ir_path m))
                        (emit_module prog);
                    let spec <- TargetSpec.native;
                    let pic_spec : TargetSpec := TargetSpec.pic spec;
                    let llc_result <- compile_ir_to_obj_at "2" pic_spec
                        (Path.unsafe (TempMote.ir_path m)) (Path.unsafe (TempMote.obj_path m));
                    let link_result <- link_objects_for native_plan
                        [Path.unsafe (TempMote.obj_path m)]
                        (Path.unsafe (TempMote.out_path m)) ["-shared"];
                    if Bool.not (llc_result == 0) then do {
                        println "dl producer: llc of the cdylib failed";
                        return (0 - 3)
                    } else if Bool.not (link_result == 0) then do {
                        println "dl producer: clang -shared failed";
                        return (0 - 5)
                    } else IO.pure 0
                },
            }
        },
    }
}

/// Build `m` as an ordinary BINARY, then run it with `args`; returns its exit
/// code, or a negative marker naming the stage.
#[partial]
def run_host (m : TempMote) (root : String) (source : String) (args : List String)
    : IO I64 := do {
    stage_source m (temp_manifest m.basename (dl_deps root)) source;
    let loaded_result <- load_file_modules (TempMote.src_path m) false;
    match loaded_result {
        Result.err e => do {
            let _d <- Test.write_fixture (Path.path (m.dir ++ "/load_error.txt")) e;
            return (0 - 1)
        },
        Result.ok loaded => do {
            let mod_result <- compile_loaded_modules_to_ir_for_crate loaded false Option.none
                native_triple CrateType.bin;
            match mod_result {
                Result.err e => do {
                    let _d <- Test.write_fixture (Path.path (m.dir ++ "/codegen_error.txt")) (CodegenError.render e);
                    return (0 - 2)
                },
                Result.ok prog => do {
                    let link_libs : List String <- collect_link_libs (get_loaded_all loaded);
                    let _w <- Test.write_fixture (Path.path (TempMote.ir_path m))
                        (emit_module prog);
                    let llc_result <- compile_ir_to_obj (Path.unsafe (TempMote.ir_path m))
                        (Path.unsafe (TempMote.obj_path m));
                    let rt_result <- compile_runtime_obj (Path.unsafe Runtime.c_path) List.empty
                        (Path.unsafe (TempMote.rt_path m));
                    // `--export-dynamic` is what lets the cdylib bind the HOST's
                    // `monad_*`/`alloc_*` symbols (`llvm/src/link.mo`'s
                    // `dynamic_export_flags`); without it `dlopen` fails with
                    // `undefined symbol: monad_...`.
                    let flags : List String :=
                        List.append (map_dash_l link_libs) ["-Wl,--export-dynamic"];
                    let link_result <- link_objects_for native_plan
                        [Path.unsafe (TempMote.obj_path m), Path.unsafe (TempMote.rt_path m)]
                        (Path.unsafe (TempMote.out_path m)) flags;
                    if Bool.not (llc_result == 0) then do {
                        println "dl producer: llc of the host failed";
                        return (0 - 3)
                    } else if Bool.not (rt_result == 0) then do {
                        println "dl producer: compiling runtime.c failed";
                        return (0 - 4)
                    } else if Bool.not (link_result == 0) then do {
                        println "dl producer: host clang link failed";
                        return (0 - 5)
                    } else do {
                        let rc <- exec_cmd (TempMote.out_path m) args;
                        let _d <- Test.write_fixture (Path.path (m.dir ++ "/run_rc.txt"))
                            (I64.to_string rc);
                        IO.pure rc
                    }
                },
            }
        },
    }
}

/// The target this harness builds for. Hard-coded rather than probed, and safe to
/// hard-code: this file needs `dlopen` and `clang -shared`, so it is a native-Linux
/// test by construction, and the host's expectation has to name the SAME triple the
/// emitter records.
#[partial]
def native_triple : String := "x86_64-unknown-linux-gnu"

#[partial]
def native_plan : TargetPlan := TargetPlan.native_plan native_triple

/// `prog`'s module.
///
/// A named def rather than `CompiledProgram.module_ prog` at the use site: a
/// `Type.member` in FIELD position on a call result lowers only for a dotted
/// name the checker can resolve, and the accessor spelled that way reads as an
/// unknown variable.
/// Whatever the children wrote to their diagnostic files, joined. Read BEFORE the
/// temp directory is removed so a failing run says WHY.
def read_diagnostics (dir : String) : IO String := do {
    let a <- read_if_present (dir ++ "/lib/load_error.txt");
    let b <- read_if_present (dir ++ "/lib/codegen_error.txt");
    let c <- read_if_present (dir ++ "/host/load_error.txt");
    let d <- read_if_present (dir ++ "/host/codegen_error.txt");
    let e <- read_if_present (dir ++ "/host/run_rc.txt");
    IO.pure (String.concat a (String.concat b (String.concat c (String.concat d e))))
}

def read_if_present (path : String) : IO String := do {
    let text : Result StreamError String <- IO.read_file (Path.path path);
    match text {
        Result.ok t => IO.pure t,
        Result.err _ => IO.pure "",
    }
}

/// `$PWD`: the checkout root `monad test` runs from, for the temp motes' absolute
/// dependency paths.
def repo_root : IO String := do {
    let pwd <- IO.get_env "PWD";
    match pwd {
        Option.some p => IO.pure p,
        Option.none => IO.pure ".",
    }
}

/// The positive gate: a Monad-built library states a contract, a Monad host agrees
/// with it, and one of its symbols is called for 42 (`fixture_double 21`).
#[test]
def test_monad_cdylib_round_trips_through_the_contract_gate : IO Bool := do {
    let dir := "/tmp/monad_dl_producer_" ++ I64.to_string process_id;
    let root <- repo_root;
    let lib : TempMote := { dir := dir ++ "/lib", basename := "fixture_lib" };
    let host : TempMote := { dir := dir ++ "/host", basename := "fixture_host" };
    let built <- build_cdylib lib root;
    let code <- if Bool.not (built == 0) then IO.pure built
        else run_host host root host_source [dir ++ "/lib/fixture_lib"];
    let diag <- read_diagnostics dir;
    let _rm <- exec_cmd "rm" ["-rf", dir];
    if I64.beq code 42 then return true
    else do {
        println ("test_monad_cdylib_round_trips_through_the_contract_gate: expected 42, got "
            ++ I64.to_string code ++ " :: " ++ diag);
        return false
    }
}

/// The NEGATIVE gate, and the assertion that gives the positive one meaning: a
/// host whose expectation differs in ONE export's shape is REFUSED at mount (79),
/// rather than accepted (78). Without this, every other assertion in this file
/// passes for a `Dl.mount` that compares nothing.
#[test]
def test_a_mismatched_monad_cdylib_is_refused : IO Bool := do {
    let dir := "/tmp/monad_dl_producer_wrong_" ++ I64.to_string process_id;
    let root <- repo_root;
    let lib : TempMote := { dir := dir ++ "/lib", basename := "fixture_lib" };
    let host : TempMote := { dir := dir ++ "/host", basename := "fixture_host" };
    let built <- build_cdylib lib root;
    let code <- if Bool.not (built == 0) then IO.pure built
        else run_host host root wrong_host_source [dir ++ "/lib/fixture_lib"];
    let diag <- read_diagnostics dir;
    let _rm <- exec_cmd "rm" ["-rf", dir];
    if I64.beq code 79 then return true
    else do {
        println ("test_a_mismatched_monad_cdylib_is_refused: expected 79, got "
            ++ I64.to_string code ++ " :: " ++ diag);
        return false
    }
}
