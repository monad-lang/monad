/// Two modules that declare the SAME bare type name, both reached by their
/// qualified spelling -- and destructured by a qualified constructor
/// pattern.
///
/// Every declaration has a unique qualified name, so two modules may each
/// declare `AType` and a consumer may name either one. Three separate
/// defects used to block it, each found by measuring rather than reading:
///
///   1. A qualified constructor PATTERN (`a::AType.mk x`) did not parse on
///      EITHER compiler. The self-hosted `match_case_name_parts` read a
///      dotted chain greedily and stopped at the first `::` that followed
///      it; the host's `constructor_name` did the same and then DISCARDED
///      the qualifier it had read.
///   2. A qualified TYPE in annotation position (`mote::a::AType`) resolved
///      only when the module half was the FULL registered path. The source
///      writes the short form, so `find_inductive_by_owner` and
///      `resolve_def_in_scope_by_module` now accept a module-path SUFFIX --
///      unique-only, so two motes both exporting `a` is an error rather
///      than a silent wrong pick.
///   3. A qualified constructor VALUE's resolved name (`mote.a::AType`) did
///      not match the declared return type's own spelling (`AType`), so one
///      type failed to match itself.
///
/// Runs the real pipeline end to end (write two modules plus a main,
/// compile, link, execute) rather than inspecting diagnostics: defect 3 is
/// a spelling comparison that type-checks in isolation, so only a RUNNING
/// binary proves the fields landed where they were written.
open IO {println}
use std::test {Test.write_fixture}
use std::process {exec_cmd, process_id}
use std::path {Path}
use lang::module {extract_directory, load_file_modules, resolve_runtime_src}
use codegen::emit {compile_loaded_modules_to_ir}
use llvm::ir {emit_module}
use llvm::link {compile_ir_to_obj, compile_runtime_obj, link_objects}
use codegen::errors {CodegenError}

/// The mote the fixture's modules are qualified under. `build_file_binary`
/// writes the tree into a scratch directory with no `mote.toml`, so the
/// mote is the DIRECTORY name and `use lib::` rewrites to it.
def probe_dir : String := "/tmp/monad_two_module_" ++ I64.to_string process_id

/// One module's source. `AType` is deliberately the same name in both, at
/// DIFFERENT arity and with different field types, so a wrong-owner
/// resolution reads the wrong field and the exit code is wrong rather than
/// accidentally right.
def module_a_source : String := "pub type AType { mk (x : I64) }\n"

def module_b_source : String := "pub type AType { mk (s : String) (n : I64) }\n"

/// The consumer: each function names ONE module's type in its annotation
/// and destructures it with the matching qualified pattern.
def main_source : String :=
    String.concat "use lib::a {}\nuse lib::b {}\n"
        (String.concat "def from_a (v : q2probe::a::AType) : I64 := match v { a::AType.mk x => x }\n"
            (String.concat "def from_b (v : q2probe::b::AType) : I64 := match v { b::AType.mk _ n => n }\n"
                (String.concat "def main (args : List String) : IO I64 := do {\n"
                    (String.concat "    return (I64.add (from_a (q2probe::a::AType.mk 5))"
                        " (from_b (q2probe::b::AType.mk \"x\" 7)))\n"
                        "}\n"))))

/// The fixture lives at `<root>/q2probe/src/`, which is the `<mote>/src`
/// layout `use lib::` resolves against, with `main.mo` as the target. The
/// manifest is what makes `lib::a` rewrite to `q2probe.a` -- without it the
/// loader takes the mote name from the DIRECTORY (`src`) and every `lib::`
/// module is "unresolved: its declarations are missing from this run".
def fixture_dir : String := probe_dir ++ "/q2probe"

def fixture_main_path : String := fixture_dir ++ "/src/main.mo"

def fixture_manifest : String :=
    "[mote]\nname = \"q2probe\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"

/// Compile the fixture to a native binary and run it: `Result.ok <exit
/// code>`, or `Result.err <which stage failed>`.
///
/// Spelled out here rather than reusing `codegen::test::e2e_harness`, which
/// is a TEST helper in another mote: a slow-test that depends on a sibling
/// test module's in-flight helper is a dependency the test does not declare
/// and cannot see, and this file needs only the ordinary pipeline.
def compile_and_run_fixture : IO (Result String I64) := do {
    let loaded_result <- load_file_modules fixture_main_path false;
    match loaded_result {
        Result.err e => return (Result.err ("failed to load: " ++ e)),
        Result.ok loaded => do {
            let mod_result <- compile_loaded_modules_to_ir loaded false;
            match mod_result {
                Result.err e => return (Result.err ("failed to resolve class-method calls: " ++ CodegenError.render e)),
                Result.ok mod_ => do {
                    let ir_path := fixture_dir ++ "/probe.ll";
                    let obj_path := fixture_dir ++ "/probe.o";
                    let rt_path := fixture_dir ++ "/probe_rt.o";
                    let bin_path := fixture_dir ++ "/probe";
                    let _w <- Test.write_fixture (Path.path ir_path) (emit_module mod_);
                    let llc <- compile_ir_to_obj (Path.unsafe ir_path) (Path.unsafe obj_path);
                    if not (llc == 0) then do {
                        return (Result.err "llc failed")
                    } else do {
                        let rt_src <- resolve_runtime_src (extract_directory fixture_main_path);
                        let rt <- compile_runtime_obj (Path.unsafe rt_src) [] (Path.unsafe rt_path);
                        if not (rt == 0) then do {
                            return (Result.err "compiling the runtime failed")
                        } else do {
                            let lk <- link_objects
                                [Path.unsafe obj_path, Path.unsafe rt_path]
                                (Path.unsafe bin_path) [];
                            if not (lk == 0) then do {
                                return (Result.err "link failed")
                            } else do {
                                let code <- exec_cmd bin_path [];
                                return (Result.ok code)
                            }
                        }
                    }
                },
            }
        },
    }
}

#[test]
def test_two_modules_sharing_a_type_name_both_resolve : IO Bool := do {
    let src_dir := fixture_dir ++ "/src";
    let _mk <- exec_cmd "mkdir" ["-p", src_dir];
    let _w0 <- Test.write_fixture (Path.path (fixture_dir ++ "/mote.toml")) fixture_manifest;
    let _w1 <- Test.write_fixture (Path.path (src_dir ++ "/a.mo")) module_a_source;
    let _w2 <- Test.write_fixture (Path.path (src_dir ++ "/b.mo")) module_b_source;
    let _w3 <- Test.write_fixture (Path.path fixture_main_path) main_source;

    let ran <- compile_and_run_fixture;
    exec_cmd "rm" ["-rf", probe_dir];
    match ran {
        Result.err e => do {
            println ("two_module probe: " ++ e);
            return false
        },
        Result.ok code => do {
            println ("two_module probe: expected 12, got " ++ I64.to_string code);
            return (code == 12)
        },
    }
}
