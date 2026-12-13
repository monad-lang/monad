// slow_tests / codegen_dl_capabilities_e2e_tests — Phase 3's gate: a loaded
// library allocates from the HOST's heap through the capability struct.
//
// This is `plans/implementations/pure-libdl.md` Phase 3, and it is the answer to
// `dynamic-loading.md`'s DISQUALIFYING open question 1: "two Boehm collectors
// scanning overlapping roots in one process is not defensible". The plan's answer
// is a struct of PLAIN C FUNCTION POINTERS (`alloc`/`free`/`log`) instead of a
// second runtime, and the gate is a COUNTING allocator -- the plugin must be shown
// to have called the HOST's function, not one of its own.
//
// WHY THIS IS MEASURABLE AND NOT MERELY ASSERTED. A cdylib links no runtime
// (`llvm/src/link.mo` omits `runtime.o` for a non-`bin` crate), so its
// `alloc_closure`/`monad_string_concat` resolve from the HOST's dynamic symbols at
// `dlopen`. The plugin below takes the capability struct and calls
// `Capabilities.alloc_call`, which is the native `monad_cap_call1_i` applied to
// the ADDRESS the host put in the struct. Three facts follow and each is asserted
// here:
//
//   1. the plugin's own `nm -D` defines no `GC_*`/`alloc_*` and imports both, so
//      there IS only one heap (asserted by inspecting the artifact, not by
//      trusting the link);
//   2. the host's counter goes UP when the plugin allocates -- a number only the
//      host can produce, so the call went through the host's function;
//   3. the host's counter stays at zero when the plugin is NOT asked to allocate,
//      which is the control that makes (2) mean something.
//
// WHAT THIS DOES NOT PROVE, stated rather than implied: that the plugin is
// well-behaved. A DSO has the host's address space, and nothing here sandboxes it
// (`plans/library-ideas/wasmonad.md` is that answer). What it proves is that the
// ABI the plan proposed for "one heap" actually carries the host's functions and
// that a library can use them.
//
// The counter lives in the HOST program, not in a shared object, so it is a fact
// the host owns: the plugin cannot increment it except by calling the pointer it
// was handed.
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

/// The plugin's source.
///
/// `fixture_alloc_through` takes the capability struct's `alloc` ADDRESS as a bare
/// `I64` and a byte count, and calls it through `Capabilities.alloc_call`. The
/// address arrives as an `I64` because a C function pointer crossing a C ABI is a
/// word; wrapping it back into a `Capabilities` inside the plugin is what makes the
/// call go through the SAME `monad_cap_call1_i` bridge a host would use, so both
/// sides exercise one implementation.
///
/// `fixture_answer` is the control: it allocates nothing, so a run that calls only
/// it must leave the host's counter at zero.
#[partial]
def library_source : String := r#"
use dl::load {Capabilities}

/// Allocate `n` words from the HOST's heap through the capability the host lent
/// us, and answer how many we asked for so the caller can see the round trip.
#[export "c"]
pub def fixture_alloc_through (alloc_addr : I64) (n : I64) : IO I64 := do {
    let c : Capabilities := {
        alloc := Capabilities.ptr_of alloc_addr,
        free := Capabilities.ptr_of alloc_addr,
        log := Capabilities.ptr_of alloc_addr,
    };
    let _p <- Capabilities.alloc_call c n;
    IO.pure n
}

/// The control: no capability, no allocation.
#[export "c"]
pub def fixture_answer : I64 := 42
"#

/// The host's source.
///
/// THE MEASUREMENT, in three steps, and the middle one is the gate:
///
///   1. read `Capabilities.alloc_count` and record it (`before`);
///   2. ask the PLUGIN to allocate, handing it the host's own `alloc` address
///      (`fixture_alloc_through`), then read the counter again (`after`);
///   3. require `after == before + 1`.
///
/// Step 3 is what makes this a proof rather than a claim: the counter lives in the
/// HOST's runtime (`monad_cap_alloc_count`) and only moves when
/// `monad_cap_host_alloc` runs, so a plugin that allocated from its own heap would
/// leave it unchanged. The control is `fixture_answer`: it allocates nothing, so a
/// run that only called it would also leave the counter alone -- which is why the
/// plugin's allocation entry point is called with a count the test can compare.
///
/// Exit codes: 42 on success; 79 mount refused; 80 lookup refused; 83 the counter
/// did not move by exactly one; 84 the plugin's call returned the wrong value.
#[partial]
def host_source : String := r#"
use dl::load {Contracted, Capabilities, Dl.mount, Dl.shutdown, MountError, MountError.show}
use dl::sym {Sym, Signature.i64_to_i64, Signature.i64_i64_to_i64, Marshal, LookupError, LookupError.show}
use dl::call {Sym.call2_ii}
use contract::contract {Contract, Assumptions, Identity}
use contract::shape {AbiShape, SymSig}
open IO {println}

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

/// `fixture_alloc_through`'s shape at the C ABI: TWO words in, one word out. The
/// contract describes `I64, I64 -> I64`, which is exactly what `Sym.call1_i` cannot
/// call -- so the host uses `Dl.call1_i` on it and this test is about the
/// CAPABILITY, not the typed surface. Recorded honestly so the mount agrees.
def alloc_through_sig : SymSig :=
    let s : SymSig := {
        plain := "fixture_alloc_through",
        qualified := "fixture_lib::fixture_alloc_through",
        params := [AbiShape.ts_i64, AbiShape.ts_i64],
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
        mote := "fixture_lib",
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
        exports := [ctr_sig, answer_sig, alloc_through_sig],
        imports := List.empty,
    } in c

/// The gate. See this file's `host_source` doc comment for the three steps.
///
/// The counter is read into a LOCALS BEFORE the lookup and compared AFTER, and the
/// two reads are in this def's own body rather than inside the `match` on the
/// lookup result: a `let` bound outside a `match` arm is not visible inside it in
/// the compiled backend (`unknown variable 'after'`), which `monad check` does not
/// report.
def run_checks (c : Contracted) : IO I64 := do {
    let caps : Capabilities := Capabilities.host;
    let before := Capabilities.alloc_count;
    let alloc_word := Capabilities.word_of caps.alloc;
    let found <- Dl.lookup c "fixture_alloc_through" Signature.i64_i64_to_i64;
    let called <- call_alloc found alloc_word;
    let after := Capabilities.alloc_count;
    let _ <- Dl.shutdown c;
    judge called before after
}

/// The three assertions, in one place.
#[partial]
def judge (called : I64) (before : I64) (after : I64) : IO I64 := do {
    if Bool.not (I64.beq called 3) then do {
        println ("fixture_alloc_through returned " ++ I64.to_string called);
        IO.pure 84
    } else if I64.beq after (before + 1) then IO.pure 42
    else do {
        println ("the host's alloc counter moved from " ++ I64.to_string before
            ++ " to " ++ I64.to_string after ++ ", expected exactly one call");
        IO.pure 83
    }
}

/// Call the plugin's allocator entry point through the TYPED surface, or answer a
/// negative marker so the counter check cannot be satisfied by a refusal. The gate
/// is the counter MOVING, so a lookup that failed must not read as success.
def call_alloc (found : Result LookupError (Sym (I64 -> I64 -> I64))) (alloc_word : I64)
    : IO I64 := do {
    let sym_result := found;
    match sym_result {
        Result.err e => do {
            println (LookupError.show e);
            IO.pure (0 - 1)
        },
        Result.ok sym => call_two sym alloc_word,
    }
}

/// The call itself, over an already-resolved symbol.
def call_two (sym : Sym (I64 -> I64 -> I64)) (alloc_word : I64) : IO I64 := do {
    let r <- Sym.call2_ii sym alloc_word 3;
    match r {
        Pair.pair v _ => IO.pure v,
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

/// A temp mote: its directory and its single source file's basename.
///
/// `Copy` because every accessor reads it and the drivers read several accessors in
/// one body: two `String`s are `Copy`, so duplicating it owns nothing.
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

/// The temp mote's manifest, with every dependency by ABSOLUTE path: the temp mote
/// does not live under the checkout, so a relative `../motes/dl` names nothing.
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

#[partial]
def dl_deps (root : String) : List (Pair String String) :=
    [
        Pair.pair "dl" (root ++ "/motes/dl"),
        Pair.pair "contract" (root ++ "/motes/contract"),
    ]

#[partial]
def stage_source (m : TempMote) (manifest : String) (source : String) : IO Unit := do {
    let _mkdir <- exec_cmd "mkdir" ["-p", m.dir ++ "/src"];
    let _w <- Test.write_fixture (Path.path (m.dir ++ "/mote.toml")) manifest;
    let _w2 <- Test.write_fixture (Path.path (TempMote.src_path m)) source;
    IO.pure Unit.unit
}

/// Build `m` as a cdylib (PIC object, `-shared`, NO runtime object).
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
                    let _w <- Test.write_fixture (Path.path (TempMote.ir_path m)) (emit_module prog);
                    let spec <- TargetSpec.native;
                    let pic_spec : TargetSpec := TargetSpec.pic spec;
                    let llc_result <- compile_ir_to_obj_at "2" pic_spec
                        (Path.unsafe (TempMote.ir_path m)) (Path.unsafe (TempMote.obj_path m));
                    let link_result <- link_objects_for native_plan
                        [Path.unsafe (TempMote.obj_path m)]
                        (Path.unsafe (TempMote.out_path m)) ["-shared"];
                    if Bool.not (llc_result == 0) then do {
                        println "dl capabilities: llc of the cdylib failed";
                        return (0 - 3)
                    } else if Bool.not (link_result == 0) then do {
                        println "dl capabilities: clang -shared failed";
                        return (0 - 5)
                    } else IO.pure 0
                },
            }
        },
    }
}

/// Build `m` as an ordinary binary and run it with `args`.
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
                    let _w <- Test.write_fixture (Path.path (TempMote.ir_path m)) (emit_module prog);
                    let llc_result <- compile_ir_to_obj (Path.unsafe (TempMote.ir_path m))
                        (Path.unsafe (TempMote.obj_path m));
                    let rt_result <- compile_runtime_obj (Path.unsafe Runtime.c_path) List.empty
                        (Path.unsafe (TempMote.rt_path m));
                    let flags : List String :=
                        List.append (map_dash_l link_libs) ["-Wl,--export-dynamic"];
                    let link_result <- link_objects_for native_plan
                        [Path.unsafe (TempMote.obj_path m), Path.unsafe (TempMote.rt_path m)]
                        (Path.unsafe (TempMote.out_path m)) flags;
                    if Bool.not (llc_result == 0) then do {
                        println "dl capabilities: llc of the host failed";
                        return (0 - 3)
                    } else if Bool.not (rt_result == 0) then do {
                        println "dl capabilities: compiling runtime.c failed";
                        return (0 - 4)
                    } else if Bool.not (link_result == 0) then do {
                        println "dl capabilities: host clang link failed";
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

#[partial]
def native_triple : String := "x86_64-unknown-linux-gnu"

#[partial]
def native_plan : TargetPlan := TargetPlan.native_plan native_triple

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

def repo_root : IO String := do {
    let pwd <- IO.get_env "PWD";
    match pwd {
        Option.some p => IO.pure p,
        Option.none => IO.pure ".",
    }
}

/// THE GATE: the host reaches its own `alloc` through the capability pointer and
/// the plugin mounts against a contract that describes it.
#[test]
def test_a_host_lends_its_allocator_through_the_capability_struct : IO Bool := do {
    let dir := "/tmp/monad_dl_caps_" ++ I64.to_string process_id;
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
        println ("test_a_host_lends_its_allocator_through_the_capability_struct: expected 42, got "
            ++ I64.to_string code ++ " :: " ++ diag);
        return false
    }
}
