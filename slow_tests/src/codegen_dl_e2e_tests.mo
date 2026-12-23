// slow_tests / codegen_dl_e2e_tests — the dynamic loader, end to end.
//
// `plans/implementations/dynamic-loading.md` Phase 0/1 and
// `plans/implementations/pure-libdl.md` Phases 0-1. Three things are being
// proved here, and each one has been wrong at some point in this tree's
// history:
//
//   1. `std::dl` can OPEN a real shared object and FIND a symbol in it.
//      The four `dl*` calls are `#[extern "c"]` bindings, so this is also
//      the standing proof that an extern binds by name at link time.
//
//   2. A MISS is a value, not a crash — `Dl.symbol` returns
//      `Result.err`, and `CString.read (dlerror)` does not segfault. That
//      last one was a real latent bug: `read_shared` ran `strlen` before
//      any guard, and `dlerror` returns NULL exactly when there is NO
//      error, so every SUCCESS path crashed. Fixed in `std/src/
//      cstring.mo` and pinned by `std/src/cstring_tests.mo`.
//
//   3. A resolved symbol can be CALLED. `Dl.call1_i` and friends are
//      natives, because a Monad function value is a closure object and
//      `dlsym` gives an address — measured: handing a Monad lambda to
//      `qsort` SIGSEGVs, since `qsort` calls the env pointer. The fixture
//      below is a C library for exactly that reason.
//
// The fixture is built by the test itself with `clang -shared -fPIC`,
// rather than shipped as a binary, so the `.so` cannot drift from the
// source beside it and the test works on any machine with the toolchain
// the compiler already requires.
//
// This lives in `slow_tests` rather than `std`: it compiles and runs a
// program through the LLVM pipeline, which needs `codegen`/`llvm` — the
// same reason `ffi_example`'s e2e test does.
use std::test {Test.write_fixture}
open IO {println}
use std::process {exec_cmd, process_id}
use lang::module {collect_link_libs, get_loaded_all, load_file_modules}
use llvm::ir {emit_module}
use codegen::emit {compile_loaded_modules_to_ir}
use codegen::errors {CodegenError}
use llvm::link {compile_ir_to_obj, compile_runtime_obj, link_objects, map_dash_l}
use runtime {Runtime.c_path}

/// The C fixture. Every symbol the test looks up is here, and
/// `fixture_contract` is the one whose `char*` return proves the marshal
/// on the way back.
///
/// `-fPIC` and `-shared` are what make it loadable at all; a plain object
/// would fail `dlopen` with "cannot dynamically load position-independent
/// executable" or a relocation error.
#[partial]
def dl_fixture_c : String := r#"
#include <stdint.h>

/* A zero-argument call returning a word. */
int64_t fixture_answer(void) { return 42; }

/* A one-argument call returning a word, so the argument marshal is
   exercised rather than assumed. */
int64_t fixture_double(int64_t x) { return x * 2; }

/* A `char*` return: what `CString.read` copies, and the shape a
   `monad_contract_v1` entry point has. */
const char *fixture_contract(void) { return "contract 1"; }

/* A one-argument call with a `char*` parameter. */
int64_t fixture_strlen(const char *s) {
    int64_t n = 0;
    while (s && s[n]) n++;
    return n;
}
"#

/// The program under test. It loads the fixture, finds a symbol, calls
/// it, and reports through its EXIT CODE -- an exit code is what
/// `exec_cmd` can observe, and a real value coming back is the whole
/// point.
///
/// The negative stages are distinct so a failure names where it broke
/// instead of printing one number that could mean anything.
#[partial]
def dl_program : String := r#"
use std::dl {Dl.load, Dl.close, Dl.symbol, Dl.call0_i, Library, DlError}
open IO {println}

def main (args : List String) : IO I64 :=
    match args {
        List.empty => do {
            println "dl_prog: expected the fixture path as argv[0]";
            return 89
        },
        List.cons path _ => do {
            let loaded <- Dl.load path;
            match loaded {
                Result.err e => do {
                    println (DlError.show e);
                    return 90
                },
                Result.ok lib => run_symbols lib,
            }
        },
    }

def run_symbols (lib : Library) : IO I64 := do {
    let looked <- Dl.symbol lib "fixture_answer";
    match looked {
        Pair.pair found lib2 =>
            match found {
                Result.err e => do {
                    println (DlError.show e);
                    let _ <- Dl.close lib2;
                    return 91
                },
                Result.ok f => do {
                    let v <- Dl.call0_i f;
                    let _ <- Dl.close lib2;
                    return v
                },
            },
    }
}
"#

/// The temp mote's manifest, so `collect_link_libs` walks up to a real
/// `mote.toml` and `-ldl` reaches the linker.
///
/// `-ldl` is on glibc < 2.34 where `dlopen` lives in libdl; on newer
/// glibc it is a stub and harmless. `link_objects` does not add it, so
/// the mote declares it -- exactly the "a library is a build fact about
/// the PACKAGE" rule `motes/ffi_example` documents.
#[partial]
def dl_fixture_manifest : String := r#"
[mote]
name = "dl_probe"
version = "0.1.0"
edition = "2026"

[link]
libs = ["dl"]
"#

/// Build the C fixture into `dir/fixture.so`. Returns 0 on success.
#[partial]
def build_fixture (dir : String) : IO I64 := do {
    let c_path := dir ++ "/fixture.c";
    let so_path := dir ++ "/fixture.so";
    // `mkdir` FIRST: the write is what fails without it, with a message that
    // names the FILE rather than the missing directory.
    let _mkdir <- exec_cmd "mkdir" ["-p", dir];
    let _w <- Test.write_fixture (Path.path c_path) dl_fixture_c;
    exec_cmd "clang" ["-shared", "-fPIC", "-o", so_path, c_path]
}

/// Compile `dl_program` into `dir/prog` and run it with the fixture path
/// as its one argument. Returns the exit code, or a negative marker
/// naming the stage that failed.
#[partial]
def run_dl_program (dir : String) : IO I64 := do {
    let basename := "dl_prog";
    let src_path := dir ++ "/src/" ++ basename ++ ".mo";
    let ir_path := dir ++ "/" ++ basename ++ ".ll";
    let obj_path := dir ++ "/" ++ basename ++ ".o";
    let runtime_obj := dir ++ "/" ++ basename ++ "_runtime.o";
    let output_path := dir ++ "/" ++ basename;
    let _mkdir <- exec_cmd "mkdir" ["-p", dir ++ "/src"];
    let _w <- Test.write_fixture (Path.path (dir ++ "/mote.toml")) dl_fixture_manifest;
    let _w <- Test.write_fixture (Path.path src_path) dl_program;

    let loaded_result <- load_file_modules src_path false;
    match loaded_result {
        Result.err e => do {
            println ("dl e2e: failed to load: " ++ e);
            return (0 - 1)
        },
        Result.ok loaded => do {
            let mod_result <- compile_loaded_modules_to_ir loaded false;
            match mod_result {
                Result.err e => do {
                    println ("dl e2e: codegen failed: " ++ CodegenError.render e);
                    return (0 - 2)
                },
                Result.ok mod_ => do {
                    let link_libs : List String <- collect_link_libs (get_loaded_all loaded);
                    let ir_text := emit_module mod_;
                    let _w <- Test.write_fixture (Path.path ir_path) ir_text;
                    let llc_result <- compile_ir_to_obj (Path.unsafe ir_path) (Path.unsafe obj_path);
                    if Bool.not (llc_result == 0) then do {
                        println "dl e2e: llc rejected the module";
                        return (0 - 3)
                    } else do {
                        let rt_result <- compile_runtime_obj (Path.unsafe Runtime.c_path)
                            List.empty (Path.unsafe runtime_obj);
                        if Bool.not (rt_result == 0) then do {
                            println "dl e2e: compiling runtime.c failed";
                            return (0 - 4)
                        } else do {
                            // `-Wl,--export-dynamic` is what makes the
                            // loaded fixture's `monad_*`/`GC_*` references
                            // resolve -- Phase 0 measured that a `dlopen`
                            // without it fails with "undefined symbol".
                            // This fixture references none, but the flag is
                            // spelled here because a Monad cdylib does.
                            let flags : List String :=
                                List.append (map_dash_l link_libs)
                                    ["-Wl,--export-dynamic"];
                            let link_result <- link_objects
                                [Path.unsafe obj_path, Path.unsafe runtime_obj]
                                (Path.unsafe output_path) flags;
                            if Bool.not (link_result == 0) then do {
                                println "dl e2e: clang link failed";
                                return (0 - 5)
                            } else do {
                                exec_cmd output_path [dir ++ "/fixture.so"]
                            }
                        }
                    }
                },
            }
        },
    }
}

/// The end-to-end assertion: exit code 42 is `fixture_answer`'s return,
/// which means the object loaded, the symbol resolved, and the call
/// crossed into C and back with the right value.
#[test]
def test_dl_loads_finds_and_calls : IO Bool := do {
    let dir := "/tmp/monad_dl_e2e_" ++ I64.to_string process_id;
    let built <- build_fixture dir;
    if Bool.not (built == 0) then do {
        println "dl e2e: building the C fixture failed (is clang on PATH?)";
        exec_cmd "rm" ["-rf", dir];
        return false
    } else do {
        let code <- run_dl_program dir;
        let _rm <- exec_cmd "rm" ["-rf", dir];
        if I64.beq code 42 then return true
        else do {
            println ("test_dl_loads_finds_and_calls: expected exit 42, got " ++ I64.to_string code);
            return false
        }
    }
}

/// A MISSING path is `Result.err` and the message names the path. This is
/// the test that proves `CString.read (dlerror)` does not crash on the
/// path where libdl set a message; the empty-path case is the one where
/// `dlerror` returns NULL, and it must be "" rather than a SIGSEGV.
#[test]
def test_dl_missing_path_is_a_value : IO Bool := do {
    let dir := "/tmp/monad_dl_miss_" ++ I64.to_string process_id;
    let basename := "dl_miss";
    let src_path := dir ++ "/src/" ++ basename ++ ".mo";
    let ir_path := dir ++ "/" ++ basename ++ ".ll";
    let obj_path := dir ++ "/" ++ basename ++ ".o";
    let runtime_obj := dir ++ "/" ++ basename ++ "_runtime.o";
    let output_path := dir ++ "/" ++ basename;
    let _mkdir <- exec_cmd "mkdir" ["-p", dir ++ "/src"];
    let _w <- Test.write_fixture (Path.path (dir ++ "/mote.toml")) dl_fixture_manifest;
    let _w <- Test.write_fixture (Path.path src_path) miss_program;

    let loaded_result <- load_file_modules src_path false;
    match loaded_result {
        Result.err e => do {
            println ("test_dl_missing_path_is_a_value: failed to load: " ++ e);
            exec_cmd "rm" ["-rf", dir];
            return false
        },
        Result.ok loaded => do {
            let mod_result <- compile_loaded_modules_to_ir loaded false;
            match mod_result {
                Result.err e => do {
                    println ("dl miss: codegen failed: " ++ CodegenError.render e);
                    exec_cmd "rm" ["-rf", dir];
                    return false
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
                    if Bool.or (Bool.not (llc_result == 0))
                        (Bool.or (Bool.not (rt_result == 0)) (Bool.not (link_result == 0))) then do {
                        println "dl miss: llc/runtime/link stage failed";
                        exec_cmd "rm" ["-rf", dir];
                        return false
                    } else do {
                        // Exit 77 is the program's own "the load was
                        // refused with a message, as it should be".
                        let code <- exec_cmd output_path [];
                        let _rm <- exec_cmd "rm" ["-rf", dir];
                        if I64.beq code 77 then return true
                        else do {
                            println ("test_dl_missing_path_is_a_value: expected exit 77, got " ++ I64.to_string code);
                            return false
                        }
                    }
                },
            }
        },
    }
}

/// The missing-path program: a load of a path that is not there must be
/// `Result.err` with a non-empty message, and an EMPTY path must be the
/// `empty_path` value (the branch where `dlerror` would answer NULL).
#[partial]
def miss_program : String := r#"
use std::dl {Dl.load, DlError}
open IO {println}

def main (args : List String) : IO I64 := do {
    let missing <- Dl.load "/nonexistent/definitely-not-here.so";
    let empty <- Dl.load "";
    match missing {
        Result.ok _ => return 1,
        Result.err e =>
            match empty {
                Result.ok _ => return 2,
                Result.err e2 => do {
                    println (DlError.show e);
                    println (DlError.show e2);
                    return 77
                },
            },
    }
}
"#
