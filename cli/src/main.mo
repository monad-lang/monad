use std::path {Path}
use std::list {List.intercalate, List.sort_by}
use std::sha256 {Sha256.hash}
open IO {
    println, read_file, file_exists,
    write_file, read_stdin_exact, write_stdout, flush_stdout, write_stderr,
}
use std::process {
    Child, Proc.kill, Proc.read_line, Proc.read_stderr_line, Proc.spawn, Proc.wait,
    exec_cmd, process_id,
}
use std::watch {Watch, Watch.drain, Watch.close, Watch.default_ignored, Watch.recursive, WatchBatch}
use std::stream {StreamError}
// The `--jobs` test runner's concurrency: `forkIO` starts a file's
// compile-link-run tail on its own thread (a real OS thread on the
// compiled runtime; deferred to the await under the Rust host), and the
// loop awaits the fibers FIFO. Same-mote `combine.mo` builds `Scope` on
// the same primitives.
use std::concurrent::fiber {Fiber, FiberError, FiberError.message, await_fiber, forkIO}
use std::bench {Bench.now, Bench.report_since}
use lang::types {
    Decl, LocalScope, ModulePath, NamePath, id, module_path_to_string_colon, show_identifier, show_module_path,
}
use llvm::ir {LLVMModule, emit_module}
use llvm::link {link_ir, mkdir_parent}
use llvm::target {TargetSpec, TargetPlan, CrateType, TargetKind}
use runtime {}
use codegen::emit {CompiledProgram, compile_db_module_with_debug, compile_loaded_program, plan_loaded_kernels}
use codegen::kernel::symbol {file_stem}
use codegen::kernel::gpu {GpuKernel, render_gpu_kernel}
use codegen::kernel::probe {ProbeModule, probe_module}
use codegen::kernel::detect {KernelDiagnostic}
use codegen::kernel::plan {KernelPlan}
use codegen::decls {collect_all_decls_from_modules, export_names}
use lang::checked {Checked.decls_of_decls, Checked.decls_to_decls}
use lang::module {BatchCheckResult, CheckDiagnostics, ElaboratedAndCache, collect_link_libs, collect_link_pkgs, get_loaded_all, ElaboratedModules, FileCheckAndCache, FileCheckResult, LoadedModules, ModuleInfo, ModuleInfoCache, base_dir_path, bench_step, check_file_cached, check_files_cached, check_module_with_scope_path, elaborate_loaded_modules, elaborate_loaded_modules_cached, elaborate_module_decls_best_effort, expand_check_paths, extract_directory, load_file_modules, load_module_with_info, module_name_from_path, module_decls_of, module_info_cache_empty, ownership_refusal_of_loaded, resolve_runtime_src, try_parse_decls, try_parse_decls_str, try_parse_decls_strict}
use lang::mote {
    Mote.dir_above, Mote.discover, Mote.discover_config_target_dir, Mote.target_roots,
    Mote.native_test_roots, Mote.web_only_bin_file,
    Mote.workspace_members, Mote.manifest_at,
    Mote.scripts_at_path, Mote.assets_at_path, Mote.assets_at_dir_public, MoteManifest, BinTarget, ScriptTarget,
    AssetTarget, AssetSource, Mote.asset_named, Mote.asset_names,
    AssetTarget.asset_name, AssetTarget.asset_outputs, AssetTarget.asset_inputs,
    AssetTarget.asset_source,
    ScriptTarget.script_name, ScriptTarget.script_path, ScriptTarget.script_mote,
}
use build::closure {Build.input_hash}
use build::store {
    Build.artifact_ir_path, Build.ensure_dir, Build.ensure_entry_dir, Build.monad_home,
    Build.store_kernel_dir, Build.store_path, Build.target_dir_at, Build.target_dir_for,
    Build.target_dir_of, artifact,
}
use build::check {
    Build.check_block, Build.check_entry_read, Build.check_entry_read_opt, Build.check_maybe_write,
    Build.check_plan, Build.cache_plan_active, Build.cache_plan_key,
    Build.cache_plan_reason, Build.cache_plan_root, Build.mote_root_of, CachePlan,
}
use build::manage {
    Build.clean_run, Build.gc_run, Build.store_ls, Build.store_verify,
    Build.dir_names, Build.dir_tree_size, Build.asset_state,
}
use build::closure {Build.closure_digest_with}
use build::identity {Build.compiler_key_with, Build.gpu_stamp}
use build::hash {Build.file_digest_with, Build.probe_digest_tool, DigestTool, DigestTool.sha256sum}
use build::asset {
    AssetKind, AssetPlan, AssetPlan.plan_key, AssetPlan.plan_kind, AssetPlan.plan_meta_path,
    AssetPlan.plan_name, AssetPlan.plan_outputs, AssetPlan.plan_store_dir,
    AssetKind.generated, AssetKind.fetched,
    Build.asset_fetch_key, Build.asset_generate_key, Build.asset_meta_dir,
    Build.asset_meta_json,
    Build.asset_plan, Build.asset_short_outputs, Build.asset_source_line,
}
use build::fetch {
    Build.fetch_run, Build.verify_manifest, Build.toolchain_skew_of_manifest, FetchMode,
}
use build::test_cache {
    Build.test_cached_ready, Build.test_entry_bin, Build.test_entry_dir,
    Build.test_entry_count_read, Build.test_entry_count_write, Build.test_entry_prepare,
    Build.test_entry_report, Build.test_plan,
}
use std::list {List.contains_by}
use std::map {}
use lang::pretty {show_decls, show_term}
use fmt::fmt {Fmt.default_config, Fmt.format_source}
use fmt::diff {Diff.unified}
use codegen::errors {CodegenError}
use codegen::test_driver {compile_loaded_modules_to_test_ir, is_no_tests_error, driver_report_note, driver_report_parsed}
// The command line is declared and parsed in `cli.mo`/`cli_spec.mo`; the
// wildcard is required because the derive's defs (`decode_command`) are
// macro-generated and a named import of one does not resolve self-hosted
// (motes/weaver/src/main.mo records the same constraint).
// `monad contract`'s implementation, gated on the `contract` feature. The gate is
// not about binary size here -- it is about the BOOTSTRAP LADDER: this module
// reaches `std::dl`, whose natives are in this tree but not yet in a published
// nightly, and rung 1 compiles the tree with the PINNED nightly. Without the gate
// rung 1 fails on the natives it cannot wire (`cli/mote.toml` records the same
// fact beside the dependency, and `bootstrap/next-features.txt` carries
// `cli/contract` until a nightly lands with them).
#[cfg {feature := "contract"}]
use lib::contract_cmd {Source, run}
use lib::cli {*}
use lib::cli_spec {*}
// `--verbose` stage/module trace and the colored finish/failure lines
// (`std/src/log.mo` -- its own header documents the gating rules).
use std::log {fail_line, ok_line, stage}
// The plan evaluator (`monad eval`'s filesystem entry). The recipe itself
// lives in `eval::run`, used by the /try engine and `monad repl` too.
use eval::file {Eval.run_file}
// The REPL's session core: classification, persistent declarations and
// `use`, and the value/type step. The terminal loop below is the only I/O.
use eval::session {
    EvalInput, EvalResponse, EvalSession, Eval.new_session, Eval.classify, Eval.step,
}
use std::io {IO.read_line, IO.write_stderr, IO.flush_stdout}
// The language server. It is a dependency of the BINARY and not of the
// library: `lsp_serve` is a whole program that talks on stdin/stdout, so
// nothing outside `main`'s `lsp` arm may reach it -- an editor's protocol
// stream and a compiler's diagnostic stream are the same two file
// descriptors, and `lsp_serve` returning means the session is over.
// `#[cfg {feature := "lsp"}]`: with the feature off this `use` is dropped
// before lowering, so `lsp` never enters the load closure and never reaches
// the linker. The `Command.lsp` arm below is gated the same way. See
// `cli/mote.toml`'s `[features]` for what the switch is worth -- load time
// and link surface, not a smaller dependency graph.
#[cfg {feature := "lsp"}]
use lsp::server {lsp_serve}
// `monad doc`'s generator, gated the same way and for the same reason. This
// is the gate that actually shrinks the build: `acorn`, `markdown` and
// `xml_html` ride in with docgen.
#[cfg {feature := "doc"}]
use docgen::gen {DocGen.build}
// `monad lint`'s engine, gated the same way. `motes/linter` is the library
// `monad-lint` also wraps, so the subcommand and the standalone binary cannot
// disagree about what a rule finds.
//
// EVERY linter import carries the gate, and that is load-bearing rather than
// tidy. Gating only the root `use linter` is a BUILD failure with the feature
// off: the three submodule `use linter::...` lines still name paths through a
// mote the gate dropped, and the self-hosted compiler reports it as
// `unknown variable 'spec_command'` inside `cli_spec.mo`'s derive expansion
// -- a diagnostic a long way from the actual cause. Measured:
// `MONAD_FEATURES="not cli/linter" monad check cli` passes while
// `monad build cli` fails, which is exactly the pair that hides this.
// Names come from the module that DECLARES them, not from the mote root's
// re-export of them. `use linter { LintConfig, ... }` reads better and the
// self-hosted compiler resolves it, but the PINNED nightly -- the host of
// rung 1 -- does not: it looks a name up in the mote's `lib.mo` alone and
// answers `` `linter` declares no `LintConfig` `` for anything `lib.mo`
// re-exported from a submodule. That is the shape the NIGHTLY COMPILES NEXT
// gate exercises, so a mote-root import here fails the release's rung 1
// while every local check is green.
//
// The split below is exactly that rule: the names `lib.mo` itself declares
// (`LintResult`, `lint_source`, `rule_level`, ...) ride the mote root, and
// everything `lib.mo` re-exports is named through its own module.
#[cfg {feature := "linter"}]
use linter::config {LintConfig, LintLevel}
#[cfg {feature := "linter"}]
use linter::diagnostic {LintDiagnostic, render_lint}
#[cfg {feature := "linter"}]
use linter::driver {rule_lines}
#[cfg {feature := "linter"}]
use linter {
    LintResult, exit_code_of, lint_result_diagnostics, lint_result_parse_error, lint_source,
    rule_level,
}

#[native "build_commit"]
def build_commit : String
/// The default output directory for `compile`/`test` when no `--output`/
/// positional name supplies an absolute one. Includes the process ID so
/// parallel invocations (e.g. two `bootstrap test` runs, or `cargo test`
/// threads) don't collide on the same `/tmp/monad_test_bin_<N>` or output
/// binary paths.
def default_output_dir : Path := Path.path ("/tmp/monad_out_" ++ I64.to_string process_id)

/// `compile_loaded_modules_to_ir` can now fail cleanly -- either
/// `resolve_class_calls_decls` found a `ClassName.method` call with no
/// available instance, or `validate_no_unwired_natives` found a reachable
/// bodyless `#[native X]` def wired nowhere (both: see their own doc
/// comments in `lang.codegen.emit`) -- instead of only ever succeeding.
/// Report that failure the same way a typecheck failure already is
/// (`FAILED at stage: ...`) rather than proceeding to
/// `emit_module`/`link_ir` with no module to link. The error message
/// itself already names the exact def at fault, so a generic stage label
/// is enough here (the `--verbose` compile pipeline prints the precise
/// stage names too).
#[partial]
def link_compiled_module (mod_result : Result CodegenError CompiledProgram)
    (link_libs : List String) (link_pkgs : List String) (export_syms : List String)
    (base_dir : String) (output_dir : Path) (output_name : Path) (ir : Option Path)
    (verbose : Bool) (target : TargetSpec) (crate : CrateType) : IO I64 :=
    match mod_result {
        Result.err e => do {
            println ("FAILED at stage: compile_loaded_modules_to_ir (" ++ CodegenError.render e ++ ")");
            return 1
        },
        Result.ok prog => do {
            let mod_ : LLVMModule := prog.module_;
            // `emit_module` -- rendering the whole `LLVMModule` to `.ll` text --
            // was the largest untimed span in the pipeline: it sits between
            // `compile_loaded_modules_to_ir`'s own total and `link_ir`'s first
            // span, so a `--verbose` self-compile reported 52189ms of its
            // 275424ms nowhere at all (19%). `String.length` forces the
            // rendered text inside the span, the same `forced`-argument trick
            // `bench_step`'s own doc comment describes.
            let t_emit : I64 <- Bench.now;
            let ir_text : String := emit_module mod_;
            let _t_emit : I64 <- bench_step verbose "emit_module (render .ll)" t_emit (String.length ir_text);
            let runtime_src : String <- resolve_runtime_src base_dir;
            link_ir { crate := crate, runtime_c := runtime_src, ir_text := ir_text,
                ir_path := resolve_ir_path ir output_dir output_name,
                output_dir := output_dir, output_name := output_name,
                link_libs := link_libs, link_pkgs := link_pkgs,
                export_syms := export_syms,
                extra_objects := prog.kernel_objects,
                cuda := prog.cuda,
                amd := prog.amd,
                compiler_commit := build_commit,
                verbose := verbose, spec := target }
        },
    }

/// Parse a source file and compile + run it via LLVM. `source_path` is
/// the DWARF debug-info input (the `.mo` file debug info is being
/// generated for, from the `Term.ctx` wrappers on each def's body) --
/// pass `Option.none` to disable, same as
/// `compile_db_module_with_debug` itself. `link_ir` needs no
/// separate `--debug` flag of its own: `llc`/`clang` pick up whatever
/// debug metadata `emit_module` already wrote into `ir_text` with no
/// extra flag required (confirmed directly -- a `-g`-style flag doesn't
/// exist on `llc`, unlike `clang`'s own C-source `-g`).
#[partial]
def compile_parsed_decls (decl_list : List Decl) (base_dir : String)
    (output_dir : Path) (output_name : Path) (ir : Option Path) (verbose : Bool)
    (source_path : Option String) (target : TargetSpec) (crate : CrateType) : IO I64 {
    // This is the module-loading-failure fallback, which still holds the
    // parser's legacy decl list; convert at the one boundary.
    let mod_ : LLVMModule :=
        compile_db_module_with_debug (Checked.decls_of_decls decl_list) source_path List.empty target.triple;
    let ir_text := emit_module mod_;
    let ir_path : Path := resolve_ir_path ir output_dir output_name;
    // This is the module-loading-FAILURE fallback: there is no
    // `LoadedModules`, so no manifest closure to read `[link] libs`
    // from. A program that needs `-l` flags cannot reach here anyway --
    // its `use` lines are what failed to load.
    println <| "Writing LLVM IR to: " ++ Path.to_string ir_path;
    let runtime_src : String <- resolve_runtime_src base_dir;
    link_ir { crate := crate, runtime_c := runtime_src, ir_text := ir_text, ir_path := ir_path,
        output_dir := output_dir, output_name := output_name,
        link_libs := List.empty, link_pkgs := List.empty,
        export_syms := List.empty,
        extra_objects := List.empty,
        cuda := false, amd := false,
        compiler_commit := build_commit,
        verbose := verbose, spec := target }
}

// (The v1 per-def location table this section used to build --
// `no_debug_info`/`debug_info_for_source`, fed by a second read of the
// target file -- is gone: since stage 6 a function's own location is the
// `Term.ctx` wrapper on its body.
//
// `with_located_decls`/`locate_module_info`/`locate_module_infos` are gone
// too, along with `mk_loaded_modules`/`mk_module_info`, which existed only
// to rebuild what they replaced. `parse_all_decls` (`lang/module.mo`) now
// locates on EVERY path, so the wrappers are already there by the time any
// command has a `LoadedModules` -- there is nothing left to swap in, and
// `--debug` no longer re-reads and re-parses the whole dependency graph to
// get them. That second parse was 76029ms of a 172143ms debug self-compile;
// it is now simply absent.)

/// The output name a mote's `[[bin]]` target is built as, given what the
/// caller asked for. Split out of `build_target` because a `let … in`
/// inside a do-block does not parse (see that def), and this is the
/// value it needs there.
///
/// `"source"` is the literal `Command.dispatch` substitutes when
/// neither `-o`/`--output` nor a positional name was given; anything
/// else is the caller's own choice, which always wins.
///
/// `BinTarget.name` is always there -- an entry that declares no name
/// defaults to the mote's own -- so `module_name_from_path`'s
/// source-stem rule (`cli/src/main.mo` -> `main`) is now reached only by
/// a FILE compile, which has no manifest to ask. A mote whose single
/// target declares no name therefore produces the MOTE's name rather than
/// the source stem, which is the point of §2a's "defaults to the mote
/// name".
def compile_out_name (requested : String) (target : BinTarget) : String :=
    if Bool.not (String.beq requested "source") then requested
    else BinTarget.target_name target

/// `monad build [<path>]` with a mote-aware path. The one build verb --
/// `monad compile` was removed rather than kept as an alias, because two
/// verbs that both produce a binary differ only in which one you
/// remember.
///
/// Three input forms, one mechanism. A FILE compiles directly. A
/// DIRECTORY is read as a mote and one of its `[[bin]]` targets decides
/// what is built -- `monad build cli` from the workspace root, or
/// `monad build .` from inside `cli/`, builds `cli/src/main.mo` as
/// `monad`, which is what `cli/mote.toml`'s `[[bin]] path`/`[[bin]] name`
/// declare that binary to be. `--bin <name>` picks between several.
/// NO path is the third, and it is just `.`: `Command.dispatch` supplies
/// it, so the mote containing the working directory gets built, matching
/// `check`/`test`'s own "with no paths" default instead of printing usage.
///
/// A target's `path` arrives already joined onto the mote's own `dir`
/// (`Mote.bin_target_of`), so it is a path relative to the working
/// directory exactly as stored -- which is what `compile_file` wants,
/// and what makes `monad build cli` work from the workspace root.
///
/// A directory that is not a mote, or one whose targets do not
/// distinguish themselves, is an error rather than a guess -- and the
/// guess this rules out is subtler than it used to be. `MoteManifest.bins`
/// supplies a CONVENTIONAL target (`src/main.mo`, named after the mote)
/// for a manifest that declares no bin table, so "declares no `[[bin]]`" is
/// no longer the same question as "has nothing to build". Both are
/// answered by the same test: a target is built only if its file exists.
/// A library mote -- `lang`, `std`, `llvm`, `init`, `runtime` -- declares
/// no `[[bin]]` and has no `src/main.mo`, so `monad build lang` still
/// refuses, and it refuses for the reason that is actually true.
#[partial]
/// `debug` or `release`, the two artifacts of one source tree that must
/// never share a cache entry.
def profile_name (debug : Bool) : String := if debug then "debug" else "release"

/// The cache key's profile component, made crate-aware.
///
/// A `bin` returns `profile` UNCHANGED, so every key a build wrote before
/// crate types existed is unchanged and nothing in a store is invalidated.
/// A `cdylib` gets a distinct spelling, because a shared object and a
/// program built from one source must never be served each other's
/// artifact.
def crate_profile (crate : CrateType) (profile : String) : String :=
    if CrateType.is_bin crate then profile
    else String.concat "cdylib-" profile

/// Build `src`, consulting the artifact store first.
///
/// A hit copies the stored binary to the destination and skips the
/// compile entirely. A miss builds and then stores, so the next identical
/// build is a hit.
///
/// When no SAFE key can be computed -- no digest tool, or no readable
/// `/proc/<pid>/exe` to identify this compiler -- the cache turns itself
/// OFF and the build proceeds normally. That is the rule the whole design
/// hangs on: a weaker key would serve a stale binary, and a stale binary
/// is worse than a slow build.
///
/// The caller's escape hatch (`--no-cache`, `MONAD_NO_CACHE`) means the
/// store is neither read nor written: a caller reaching for it is settling
/// a suspicion about a stored entry, so recording a new one from the run
/// it asked to be clean is the one thing it did not ask for. It is NOT,
/// however, checked before the key: the key is what names the intermediate
/// `.ll`, and the IR name is recorded inside the artifact, so a hatch build
/// that skipped the key would produce a byte-different binary from the
/// cached build it is supposed to be checking. See `resolve_ir_path`. (It
/// did use to come first, to spare a caller who declined the cache the cost
/// of a digest. One `sha256sum` fork against a compile of tens of seconds
/// is the cheaper side of that trade, and byte-comparability is the whole
/// value of the hatch.)
///
/// A platform with no procfs has no key to compute at all; the hatch still
/// works there, because "cannot name the IR by a key" is `Option.none` and
/// not a refusal to build.
///
/// Both of the things it needs -- which mote owns `src`, and which
/// directory that mote's store is under -- are `build`'s to answer
/// (`Build.mote_root_of`, `Build.target_dir_for`), because the `check`
/// and `test` caches need the identical answers and a second copy of
/// either rule is a second place for it to drift.
/// The store/output root for a build of `src`: `--target-dir` wins, and
/// otherwise the config and default are resolved from the SOURCE's own
/// directory -- so building a file inside a workspace uses that
/// workspace's store, which `monad build` has always done and a flag must
/// not quietly change.
#[partial]
def build_target_dir (target_dir_flag : String) (src : String) : IO Path := do {
    if String.is_empty target_dir_flag then Build.target_dir_for src else target_dir_flagged target_dir_flag
}

def build_cached (src : String) (dest_name : Path) (target_dir_flag : String)
    (verbose : Bool) (debug : Bool) (no_cache : Bool) (no_kernel_cache : Bool)
    (target : TargetSpec) (gpu_chip : Option String) (crate : CrateType) : IO I64 := do {
    let root <- Build.mote_root_of src;
    build_cached_at src root dest_name target_dir_flag verbose debug no_cache no_kernel_cache target gpu_chip crate
}

/// `build_cached` with an explicit closure root. A script declared at a
/// virtual workspace root lives outside the member it names in `mote = ...`;
/// deriving the root from the source path would key the cache on the wrong
/// closure (a false hit when the member changes).
def build_cached_at (src : String) (root : Path) (dest_name : Path)
    (target_dir_flag : String) (verbose : Bool) (debug : Bool) (no_cache : Bool)
    (no_kernel_cache : Bool) (target : TargetSpec) (gpu_chip : Option String)
    (crate : CrateType) : IO I64 := do {
    // Resolved either way: it is where the binary lands, not a cache
    // decision.
    let target_dir <- build_target_dir target_dir_flag src;
    let dest_dir : Path := build_dest_dir target_dir debug;
    // The target is in the key, so a native aarch64 or darwin build cannot be
    // served an x86_64 artifact. `target.triple` is a `clang -dumpmachine`
    // probe, not the constant it replaced, so the key moves with PATH.
    // The crate type is folded into the PROFILE component of the key: a
    // `bin` and a `cdylib` build of one source are different artifacts and
    // must never share a store entry, and the profile string is the
    // existing "which product is this" field `artifact_key` already
    // hashes. A `bin` keeps every existing key byte-identical (see
    // `crate_profile`), so no stored artifact is invalidated by this.
    let key <- Build.input_hash src root (crate_profile crate (profile_name debug))
        target.triple (Build.gpu_stamp gpu_chip);
    // The key names the IR, so it is resolved from the key, and a key that
    // could not be taken leaves the IR where it always was (beside the
    // output). That is the ONLY case where a `build` puts `-o` inside the
    // artifact, and it is the case the cache has already declined to serve
    // -- so nothing stored can ever disagree with it.
    let ir : Option Path := match key {
        Result.ok h => Option.some (Build.artifact_ir_path target_dir h),
        Result.err _ => Option.none,
    };
    let enabled <- cache_enabled no_cache;
    if Bool.not enabled
    then do {
        stage verbose "cache off: MONAD_NO_CACHE (or --no-cache) is set";
        compile_file { file_path := src, output_dir := dest_dir,
            output_name := dest_name, ir := ir, verbose := verbose,
            debug := debug, no_kernel_cache := no_kernel_cache, target := target,
            kernel_store := Option.none, gpu_chip := gpu_chip, crate := crate }
    }
    else match key {
        Result.err m => do {
            stage verbose ("cache off: " ++ m);
            compile_file { file_path := src, output_dir := dest_dir,
                output_name := dest_name, ir := ir, verbose := verbose,
                debug := debug, no_kernel_cache := no_kernel_cache, target := target,
                kernel_store := Option.none, gpu_chip := gpu_chip, crate := crate }
        },
        Result.ok h => build_cached_keyed { src := src, target_dir := target_dir,
            h := h, ir := ir, dest_name := dest_name, verbose := verbose,
            debug := debug, no_kernel_cache := no_kernel_cache, target := target,
            gpu_chip := gpu_chip, crate := crate }
    }
}

/// The IR path to hand `llvm.link.link_ir`, given the caller's optional
/// key-derived one.
///
/// `Option.some` is a caller that HAS a cache key, and therefore a
/// standard, key-derived IR path (`Build.artifact_ir_path`); it is passed
/// through untouched, because the entire point is that the file `llc`
/// reads is named by the key rather than by the output.
///
/// `Option.none` is every caller with no key to name one by -- `run`, the
/// test driver, and a `build` whose compiler digest could not be taken --
/// and it falls back to the output-derived `<dest>.ll`, which is the
/// behaviour all of them had before this became a parameter. That fallback
/// is precisely what a cached build must NOT do: it puts the user's `-o`
/// into the artifact, by way of the filename `llc` records in the object
/// it emits. See `Build.artifact_ir_path` for the one-byte measurement
/// that makes this a correctness requirement rather than tidiness.
def resolve_ir_path (ir : Option Path) (output_dir : Path) (output_name : Path) : Path :=
    match ir {
        Option.some p => p,
        Option.none => Path.with_suffix (Path.join output_dir output_name) ".ll",
    }

/// `<target-dir>/<profile>` -- where a binary lands when the caller did
/// not name an absolute path.
///
/// This replaces `/tmp/monad_out_<pid>` as the DEFAULT only. An absolute
/// `-o` still wins outright, because `link_ir` joins with `Path.join` and
/// an absolute name replaces the directory -- which is what every ladder
/// script relies on (`self-compile-turn.sh`, `build-self-hosted.sh` and
/// `check-external-mote.sh` all pass absolute `-o` paths), so none of
/// them change behaviour.
def build_dest_dir (target_dir : Path) (debug : Bool) : Path :=
    Path.unsafe (String.concat (Path.to_string target_dir) (String.concat "/" (profile_name debug)))

/// A HIT leaves the destination exactly as a MISS would -- binary AND IR.
///
/// The store holds the IR (`Build.artifact_ir_path`) because that is the
/// file `llc` read to make the artifact, so it is meaningful to replay
/// beside the binary, where the miss path's convenience copy lands. Two
/// callers read that file rather than the binary: the ladder
/// (`scripts/self-compile-turn.sh` promises `<out-dir>/<name>.ll`, and
/// `scripts/bootstrap-compile.sh` `cmp`s it against the previous rung's)
/// and `tools/debug_transparency_oracle.sh`. Without this a warm store made
/// the ladder fail on a missing file -- and, worse, made its rung vacuous.
/// Restoring it is also the honest reading of what the cache claims: the
/// entry is valid for the source AND the compiler digest it was keyed on,
/// so recompiling to re-derive a file already recorded is work the key has
/// proved unnecessary.
///
/// `cmp -s` first, so a hit does not rewrite a file that already holds the
/// right bytes -- `cp` would move its mtime, and "the `.ll` did not move" is
/// how a reader tells a hit from a miss (`target-monad/verify/escape_hatch.sh`
/// prints it as one of three signals). Nothing depends on it for
/// correctness: the ladder `cmp`s content. `cmp` is POSIX, so unlike the
/// digest tool of Phase 0c it needs no probe.
///
/// An entry whose IR has gone is a no-op, not an error. The cache is a
/// cache; a missing convenience copy costs a reader one `monad build`.
def replay_ir_beside (ir : Option Path) (dest : String) : IO Unit :=
    match ir {
        Option.none => return unit,
        Option.some p => do {
            let store_ir : String := Path.to_string p;
            let beside : String := String.concat dest ".ll";
            if String.beq store_ir beside
            then return unit
            else do {
                let stored <- IO.file_exists (Path.path store_ir);
                let have <- IO.file_exists (Path.path beside);
                if stored
                then do {
                    let same : I64 <- if have then exec_cmd "cmp" ["-s", store_ir, beside] else return 1;
                    if same == 0
                    then return unit
                    else do {
                        let _c <- exec_cmd "cp" ["-f", store_ir, beside];
                        return unit
                    }
                }
                else return unit
            }
        },
    }

#[partial]
def build_cached_keyed (src : String) (target_dir : Path) (h : String)
    (ir : Option Path) (dest_name : Path) (verbose : Bool) (debug : Bool)
    (no_kernel_cache : Bool) (target : TargetSpec) (gpu_chip : Option String)
    (crate : CrateType) : IO I64 := do {
    let dest_dir : Path := build_dest_dir target_dir debug;
    let dest : Path := Path.join dest_dir dest_name;
    let dest_s : String := Path.to_string dest;
    // No slug. It used to be the output's bare name, which made the name an
    // INPUT: a build under `-o a` could not share with the same build under
    // `-o b`, so one unchanged source compiled twice. The name reached the
    // artifact through the intermediate `.ll` -- named after the output, and
    // recorded by `llc` in the object it emits. Now the IR is keyed
    // (`Build.artifact_ir_path`), so the artifact is a function of the key
    // alone and the entry can be named by the key alone. The human-readable
    // half belongs in `db/<hash>.json`, the metadata kind the plan's layout
    // reserves for it.
    let entry : Path := Build.store_path target_dir Entry.artifact h "";
    let hit <- IO.file_exists entry;
    if hit
    then do {
        // `dest`'s own parent, not `dest_dir`: `-o sub/hello` nests, and the
        // MISS path gets that directory from `link_ir`'s own mkdir while a
        // hit has to make it here. Without it `cp` fails and the run still
        // prints `cached:` -- a success line over a failing exit code.
        let _mk <- mkdir_parent dest;
        let rc <- exec_cmd "cp" ["-f", Path.to_string entry, dest_s];
        let _ir <- replay_ir_beside ir dest_s;
        ok_line ("cached: " ++ dest_s ++ " (" ++ h ++ ")");
        return rc
    }
    else do {
        // Reached only when the cache is ON, so there is always a store root
        // for the kernel kind; `--no-cache` takes the other branch below.
        let kernel_store : Option Path := Option.some (Build.store_kernel_dir target_dir);
        let rc <- compile_file { file_path := src,
            output_dir := dest_dir, output_name := dest_name,
            ir := ir, verbose := verbose, debug := debug,
            no_kernel_cache := no_kernel_cache, target := target,
            kernel_store := kernel_store, gpu_chip := gpu_chip, crate := crate };
        if rc == 0
        then do {
            let _d <- Build.ensure_entry_dir target_dir Entry.artifact;
            // Temp then rename, with the status CHECKED. `cp -f` straight to
            // `entry` leaves a truncated file when it dies (an interrupt, a
            // full disk), and the hit test is a bare `file_exists` -- so a
            // stump would be served as a hit, printing `cached:` over a
            // binary that is not the one this key names. `mv` inside the
            // store directory is the atomic step that lets an entry appear
            // complete or not at all.
            let tmp : String := Path.to_string entry ++ ".tmp";
            let wrc <- exec_cmd "cp" ["-f", dest_s, tmp];
            if wrc == 0
            then do {
                let _m <- exec_cmd "mv" ["-f", tmp, Path.to_string entry];
                return rc
            }
            else do {
                let _r <- exec_cmd "rm" ["-f", tmp];
                return wrc
            }
        }
        else return rc
    }
}

/// The declared target whose `name` is `wanted`, or `none`. Linear rather
/// than `List.filter` because this file has no `Option`-returning finder,
/// and a name is unique by convention anyway.
def bin_named (bs : List BinTarget) (wanted : String) : Option BinTarget :=
    match bs {
        List.empty => Option.none,
        List.cons b rest =>
            if String.beq (BinTarget.target_name b) wanted
            then Option.some b
            else bin_named rest wanted
    }

/// The targets whose files actually EXIST, in declaration order, appended
/// onto `acc`. This is the half `MoteManifest.bins` cannot do: the parser
/// is pure, so it records where a target would be, and this asks the
/// filesystem.
def existing_bin_targets (bs : List BinTarget) (acc : List BinTarget) : IO (List BinTarget) := do {
    match bs {
        List.empty => do { return acc },
        List.cons b rest => do {
            let there <- IO.file_exists (BinTarget.target_path b);
            if there
            then existing_bin_targets rest (List.append acc (List.cons b List.empty))
            else existing_bin_targets rest acc
        }
    }
}

/// The targets' names, comma-separated, for an error that has to say what
/// it found rather than only that it failed.
def bin_names_joined (bs : List BinTarget) : String :=
    match bs {
        List.empty => "",
        List.cons b rest =>
            if List.is_empty rest
            then BinTarget.target_name b
            else String.concat (BinTarget.target_name b) (String.concat ", " (bin_names_joined rest))
    }

/// Which target a `monad build <mote>` builds, or the message saying why
/// there is not exactly one.
///
/// `--bin <name>` selects by name, and the named target is checked against
/// the filesystem too -- a name that matches nothing, and a name that
/// matches a file that is not there, are different errors and both are
/// errors. With no flag the rule is "exactly ONE target exists": zero is a
/// library mote (or a binary mote whose declared file has gone missing),
/// and several need `--bin` to say which.
///
/// Nothing here builds a file that is not on disk, which is what keeps the
/// conventional `src/main.mo` default honest -- see `build_target`'s own
/// comment.
def choose_bin_target (manifest : MoteManifest) (path : String) (wanted : String) : IO (Result String BinTarget) := do {
    if Bool.not (String.is_empty wanted) then do {
        match bin_named manifest.bins wanted {
            Option.none => do {
                return (Result.err (String.concat_all [
                    "error: mote `", manifest.name, "` declares no [[bin]] target named `", wanted, "`",
                    "\n  declared: ", bin_names_joined manifest.bins,
                    "\nhint: `monad build ", path, " --bin <name>` names one of those",
                ]))
            },
            Option.some b => do {
                let there <- IO.file_exists (BinTarget.target_path b);
                if there then do { return (Result.ok b) }
                else do {
                    return (Result.err (String.concat_all [
                        "error: mote `", manifest.name, "`'s [[bin]] target `", wanted, "` names a file that is not there",
                        "\n  ", Path.to_string (BinTarget.target_path b),
                        "\nhint: create it, or fix `path` in ", path, "/mote.toml",
                    ]))
                }
            }
        }
    }
    else do {
        let existing <- existing_bin_targets manifest.bins List.empty;
        match existing {
            List.empty => do {
                // Unreachable while `Mote.bin_targets` always conses a target
                // (even `bin = []` falls through to the default); kept as
                // defence, since the fallback below reads badly without it.
                let declared : String := bin_names_joined manifest.bins;
                let named : String :=
                    if String.is_empty declared
                    then "declares no [[bin]] table"
                    else String.concat "names " declared;
                return (Result.err (String.concat_all [
                    "error: mote `", manifest.name, "` has no [[bin]] target to build",
                    "\n  it ", named, ", and none of those files exist",
                    "\nhint: a library mote needs no [[bin]] table -- `monad build <path>",
                    "/src/<file>.mo` still builds one file directly",
                ]))
            },
            List.cons b rest => do {
                if List.is_empty rest then do { return (Result.ok b) }
                else do {
                    return (Result.err (String.concat_all [
                        "error: mote `", manifest.name, "` has several [[bin]] targets that exist and no way to pick",
                        "\n  buildable: ", bin_names_joined existing,
                        "\nhint: `monad build ", path, " --bin <name>` picks one",
                    ]))
                }
            }
        }
    }
}

/// The source a build-shaped command compiles, and the name it lands as --
/// the half of `build_target` that `run` needs too, split out so both verbs
/// answer "file or mote?" the same way.
///
/// `label` is the "building mote ..." line `build` prints for a mote input;
/// empty for a file, whose compile speaks for itself via `compile_file`'s
/// own "compiling:" line.
struct BuildInput {
    src : String,
    name : String,
    label : String,
}

/// A FILE compiles directly under the caller's requested name (`"source"`
/// is `from_args`' literal for "no name given"). A DIRECTORY is read as a
/// mote: `Mote.discover` walks up for a manifest, `choose_bin_target` picks
/// the `[[bin]]` target, and the source is that target's path with the
/// name `compile_out_name` derives -- so `run` and `build` produce the
/// same binary in the same place, sharing one cache entry. The error
/// messages are `build`'s existing ones; `run` inherits them because they
/// describe the input, not the verb.
def resolve_build_input (path : String) (bin : String) (out_name : String) : IO (Result String BuildInput) := do {
    let is_a_dir : Bool <- IO.is_dir (Path.path path);
    if Bool.not is_a_dir
    then return (Result.ok { src := path, name := out_name, label := "" })
    else do {
        let m <- Mote.discover (Path.unsafe_dir path);
        match m {
            Option.none => do {
                return (Result.err (String.concat_all [
                    "error: ", path, " is a directory, and no mote.toml was found in it or above it",
                    "\nhint: `monad build <file.mo>` builds a single file",
                ]))
            },
            Option.some manifest => do {
                let chosen <- choose_bin_target manifest path bin;
                match chosen {
                    Result.err msg => return (Result.err msg),
                    Result.ok target => do {
                        let src := Path.to_string (BinTarget.target_path target);
                        let name : String := compile_out_name out_name target;
                        let label : String := String.concat_all [
                            "building mote `", manifest.name, "`'s [[bin]] target `",
                            BinTarget.target_name target, "`: ", src,
                        ];
                        return (Result.ok { src := src, name := name, label := label })
                    }
                }
            }
        }
    }
}

/// The build verb: verify the lock for this target first, then compile.
#[partial]
def build_target (path : String) (out_name : String) (bin : String) (verbose : Bool)
    (debug : Bool) (no_cache : Bool) (no_kernel_cache : Bool) (locked : Bool)
    (target_dir_flag : String) (spec : TargetSpec) (gpu_chip : Option String) (crate : CrateType) : IO I64 := do {
    let locks <- check_locks [path] locked build_commit;
    match locks {
        Option.some e => do { println ("error: " ++ e); return 1 },
        Option.none => build_target_body path out_name bin verbose debug no_cache
            no_kernel_cache target_dir_flag spec gpu_chip crate
    }
}

#[partial]
def build_target_body (path : String) (out_name : String) (bin : String)
    (verbose : Bool) (debug : Bool) (no_cache : Bool) (no_kernel_cache : Bool)
    (target_dir_flag : String) (spec : TargetSpec) (gpu_chip : Option String)
    (crate : CrateType) : IO I64 := do {
    let resolved <- resolve_build_input path bin out_name;
    match resolved {
        Result.err msg => do {
            println msg;
            return 1
        },
        Result.ok input => do {
            // Resolve the target BEFORE loading modules: a missing wasi-sdk
            // is then an immediate error, not one printed after the whole
            // parse/typecheck/codegen pipeline (or a self-compile).
            let plan_result <- TargetPlan.resolve spec;
            match plan_result {
                Result.err msg => do { println msg; return 1 },
                Result.ok plan => do {
                    if Bool.not (String.is_empty input.label) then println input.label
                    else return unit;
                    // The suffix lives in ONE place (`TargetPlan`), and is
                    // crate-aware: a cdylib lands as `<name>.so`. Applied
                    // here, before the cache, because the build layer copies
                    // the artifact from exactly `dest_name`; a suffix added
                    // only in `link_ir` would make every cached wasm or
                    // cdylib build miss its own output.
                    let final_name : String := TargetPlan.output_name_for_crate crate plan.kind input.name;
                    build_cached { src := input.src, dest_name := (Path.path final_name),
                        target_dir_flag := target_dir_flag,
                        verbose := verbose, debug := debug, no_cache := no_cache,
                        no_kernel_cache := no_kernel_cache || no_cache, target := spec,
                        gpu_chip := gpu_chip, crate := crate }
                }
            }
        }
    }
}

/// `install`: build the release artifact through the normal cached path,
/// then copy it into `$MONAD_HOME/bin`. The build is the same one `build`
/// would do (`release` profile, DWARF off); the only new work is choosing
/// the destination and replacing it atomically.
def install_target (path : String) (out_name : String) (bin : String) (verbose : Bool) (no_cache : Bool) (spec : TargetSpec) : IO I64 := do {
    // Resolve the destination BEFORE compiling: no home is a usage error,
    // not something to discover after a full build.
    let home_opt <- Build.monad_home;
    match home_opt {
        Option.none => do {
            println "error: MONAD_HOME and HOME are unset; cannot choose an install directory";
            return 1
        },
        Option.some home => install_resolved home path out_name bin verbose no_cache spec,
    }
}

def install_resolved (home : String) (path : String) (out_name : String) (bin : String) (verbose : Bool) (no_cache : Bool) (spec : TargetSpec) : IO I64 := do {
    let resolved <- resolve_build_input path bin out_name;
    match resolved {
        Result.err msg => do {
            println msg;
            return 1
        },
        Result.ok input => do {
            // A single source file has no name of its own; installing the
            // `build` sentinel would create a binary called `source`.
            if input.name == "source" then do {
                println "error: install needs a name for a source file (use -o <name>)";
                return 1
            } else do {
                let plan_result <- TargetPlan.resolve spec;
                match plan_result {
                    Result.err msg => do { println msg; return 1 },
                    Result.ok plan => do {
                        let final_name : String := TargetPlan.output_name plan input.name;
                        if String.ends_with final_name ".wasm" then do {
                            println "error: install only supports native binaries";
                            return 1
                        } else do {
                            if Bool.not (String.is_empty input.label) then println input.label else IO.pure Unit.unit;
                            let rc <- build_cached { src := input.src, dest_name := (Path.path final_name),
                                target_dir_flag := "",
                                verbose := verbose, debug := false, no_cache := no_cache,
                                no_kernel_cache := no_cache, target := spec,
                                gpu_chip := Option.none, crate := CrateType.bin };
                            if not (rc == 0) then do {
                                println "install: compilation failed";
                                return 1
                            } else install_binary home input.src final_name
                        }
                    }
                }
            }
        }
    }
}

/// Copy the built artifact to `<home>/bin/<name>` as a regular executable.
/// `mv -f` replaces a destination SYMLINK itself (monadup points
/// `bin/monad` at a nightly) instead of writing through it, which `cp -f`
/// would do.
def install_binary (home : String) (src : String) (name : String) : IO I64 := do {
    let target_dir <- Build.target_dir_for src;
    let dest_dir : Path := build_dest_dir target_dir false;
    let built : String := Path.to_string (Path.join dest_dir (Path.path name));
    let bin_dir : String := raw_path_join home "bin";
        let dest : String := raw_path_join bin_dir name;
        let tmp : String := dest ++ ".tmp";
        let _ <- exec_cmd "mkdir" ["-p", bin_dir];
        let link_status <- exec_cmd "test" ["-L", dest];
        let cp_status <- exec_cmd "cp" ["-f", built, tmp];
        if not (cp_status == 0) then do {
            let _ <- exec_cmd "rm" ["-f", tmp];
            println ("error: could not copy " ++ built ++ " to " ++ tmp);
            return 1
        } else do {
            let mv_status <- exec_cmd "mv" ["-f", tmp, dest];
            if not (mv_status == 0) then do {
                let _ <- exec_cmd "rm" ["-f", tmp];
                println ("error: could not install " ++ dest);
                return 1
            } else do {
                let chmod_status <- exec_cmd "chmod" ["755", dest];
                if not (chmod_status == 0) then do {
                    println ("error: could not make " ++ dest ++ " executable");
                    return 1
                } else do {
                    let _ <- if link_status == 0 then println ("note: replaced the existing symlink at " ++ dest) else IO.pure Unit.unit;
                    println ("installed " ++ name ++ " to " ++ dest);
                    return 0
                }
            }
        }
}

/// Parse a source file and compile + run it via LLVM. Stage 3 of
/// `bootstrapping/unify-check-compile-test-elaboration.md`: gates on the
/// target file itself actually type-checking cleanly (via
/// `elaborate_loaded_modules` + `check_module_with_scope_path`, the same
/// pipeline `check` uses) BEFORE attempting codegen at all -- previously
/// `compile` skipped type-checking entirely and went straight to codegen,
/// so a real type error in the program being compiled either silently
/// produced wrong LLVM IR or surfaced as an obscure link-time failure
/// instead of a real diagnostic. Scoped to the TARGET file only (not the
/// whole loaded dependency graph, `check_deps=false`) to match `check`'s
/// own existing semantics and avoid blocking every compile on an
/// unrelated, pre-existing gap somewhere in prelude/init — `check_deps=true`
/// exists (see `elaborate_loaded_modules`'s own doc comment) but is not
/// safe to default to anywhere: it runs `check_termination_all` over the
/// whole closure, which is only sound per module (188 spurious diagnostics
/// in `slow_tests/typecheck_init_tests.mo`), and it is superlinear in
/// closure size. It is also redundant with the sweep, which checks every
/// `.mo` file as its own target; see
/// `bootstrapping/check-deps-memory-blowup.md` for the measurements. The
/// consequence is known: a type error in an imported module is not caught
/// by compiling one importer (the sessions RSS helper's bare do-tail was
/// one such case), so the per-file sweeps remain the safety net.
/// `compile_loaded_modules_to_ir` (`lang.codegen.emit`) separately attempts
/// whole-graph elaboration on its own, with its own graceful fallback,
/// purely to improve codegen's own dictionary-dispatch resolution (see its
/// own doc comment) -- that is NOT a second copy of this gate.
#[partial]
def compile_file (file_path : String) (output_dir : Path) (output_name : Path)
    (ir : Option Path) (verbose : Bool) (debug : Bool) (no_kernel_cache : Bool)
    (target : TargetSpec) (kernel_store : Option Path) (gpu_chip : Option String)
    (crate : CrateType) : IO I64 {
    // Checked HERE, before anything is printed: a missing input is not a
    // load failure to be recovered from, and reporting it as one
    // ("FAILED at stage: load (could not load dependencies: ...)") buries
    // the actual problem under a stage name. `compile_file_codegen` has
    // the same guard for its own direct callers.
    let input_exists : Bool <- file_exists (Path.path file_path);
    if not input_exists then do {
        println ("error: file not found: " ++ file_path);
        return 1
    } else do {
        let total_start : I64 <- Bench.now;
        println <| "compiling: " ++ file_path ++ " to " ++ Path.to_string (Path.join output_dir output_name);
        stage verbose "load + elaborate modules";
        let t_elaborate : I64 <- Bench.now;
        let elaborated_result <- elaborate_loaded_modules file_path false verbose;
        if verbose then do {
            Bench.report_since "elaborate_loaded_modules" t_elaborate;
            return unit
        } else return unit;
        match elaborated_result {
            Result.ok em =>
            do {
                let empty_locs : LocalScope := { vars := List.empty, parent := Option.none };
                stage verbose "typecheck target";
                let t_check : I64 <- Bench.now;
                let target_decls : List Decl := Checked.decls_to_decls em.target_decls;
                let checked <- check_module_with_scope_path em.scope target_decls empty_locs file_path verbose;
                if verbose then do {
                    Bench.report_since "check_module_with_scope_path" t_check;
                    return unit
                } else return unit;
                // Warnings (the affine rule in a `warn` mote) never
                // fail the stage; errors do, exactly as before.
                let _shown <- print_diagnostics (CheckDiagnostics.warnings checked);
                let diags : List String := CheckDiagnostics.errors checked;
                match diags {
                    List.cons _ _ => do {
                        fail_line "FAILED at stage: typecheck (target file did not typecheck cleanly)";
                        print_diagnostics diags;
                        if verbose then do {
                            Bench.report_since "compile_file total (failed at typecheck)" total_start;
                            return unit
                        } else return unit;
                        return 1
                    },
                    List.empty => do {
                        stage verbose "codegen + link";
                        let link_result <- compile_file_codegen
                            { file_path := file_path, output_dir := output_dir, output_name := output_name,
                                ir := ir, verbose := verbose, debug := debug, no_kernel_cache := no_kernel_cache,
                                target := target, kernel_store := kernel_store, preloaded := Option.some em.loaded,
                                gpu_chip := gpu_chip, crate := crate };
                        if verbose then do {
                            Bench.report_since "compile_file total" total_start;
                            return unit
                        } else return unit;
                        return link_result
                    },
                }
            },
            Result.err e => do {
                fail_line ("FAILED at stage: load (could not load dependencies: " ++ e ++ ")");
                let link_result <- compile_file_codegen
                    { file_path := file_path, output_dir := output_dir, output_name := output_name,
                        ir := ir, verbose := verbose, debug := debug, no_kernel_cache := no_kernel_cache,
                        target := target, kernel_store := kernel_store, preloaded := Option.none,
                        gpu_chip := gpu_chip, crate := crate };
                if verbose then do {
                    Bench.report_since "compile_file total" total_start;
                    return unit
                } else return unit;
                return link_result
            },
        }
    }
}

/// Compile a source file (or a mote's `[[bin]]` target) and execute the
/// resulting native binary. Mirrors the Rust host's `monad-rs run <file>` —
/// but through `build_cached`, so a `run` is a cache entry exactly like a
/// `build`'s: the binary lands where `build` would put it
/// (`<target-dir>/<profile>/<name>`), the key ignores the output name, and
/// the second identical `run` prints `cached:` and skips the compile.
/// `program_args` are forwarded to the binary after the `--`.
#[partial]
def run_file (path : String) (verbose : Bool) (debug : Bool) (program_args : List String) : IO I64 {
    let native <- TargetSpec.native;
    let resolved <- resolve_build_input path "" "source";
    match resolved {
        Result.err msg => do {
            println msg;
            return 1
        },
        Result.ok input => do {
            let rc <- build_cached { src := input.src,
                dest_name := (Path.path input.name), target_dir_flag := "",
                verbose := verbose, debug := debug, no_cache := false,
                no_kernel_cache := false, target := native, gpu_chip := Option.none, crate := CrateType.bin };
            if not (rc == 0) then do {
                println "run: compilation failed";
                return 1
            } else do {
                // The same two steps `build_cached` took to name the
                // destination, retraced here to exec it: which mote owns
                // the source, then `<target-dir>/<profile>`.
                let target_dir <- Build.target_dir_for input.src;
                let dest_dir : Path := build_dest_dir target_dir debug;
                let bin_path : String := Path.to_string (Path.join dest_dir (Path.path input.name));
                let exit_code <- exec_cmd bin_path program_args;
                return exit_code
            }
        }
    }
}

// ── [[script]] ──────────────────────────────────────────────────────────

#[terminating]
def script_find (name : String) (scripts : List ScriptTarget) : Option ScriptTarget :=
    match scripts {
        List.empty => Option.none,
        List.cons t rest =>
            if String.beq (ScriptTarget.script_name t) name
            then Option.some t
            else script_find name rest,
    }

#[terminating]
def script_count (name : String) (scripts : List ScriptTarget) : I64 :=
    match scripts {
        List.empty => 0i64,
        List.cons t rest =>
            if String.beq (ScriptTarget.script_name t) name
            then I64.add 1i64 (script_count name rest)
            else script_count name rest,
    }

#[terminating]
def script_dep_dir (name : String) (deps : List (Pair String Path)) : Option Path :=
    match deps {
        List.empty => Option.none,
        List.cons p rest =>
            match p {
                Pair.pair k v =>
                    if String.beq k name then Option.some v else script_dep_dir name rest,
            },
    }

#[partial]
def script_member_root (dir : Path) (depth : I64) : IO (Option Path) := do {
    if I64.lt depth 1i64 then IO.pure Option.none
    else do {
        let members <- Mote.workspace_members dir;
        if Bool.not (List.is_empty members)
        then IO.pure (Option.some dir)
        else match Mote.dir_above dir {
            Option.none => IO.pure Option.none,
            Option.some p => script_member_root p (I64.sub depth 1i64),
        }
    }
}

#[partial]
def script_member_named (root : Path) (members : List Path) (name : String) : IO (Option Path) :=
    match members {
        List.empty => IO.pure Option.none,
        List.cons m rest => do {
            let dir := Path.child_under root (Path.to_string m);
            let man <- Mote.manifest_at dir;
            match man {
                Option.some x =>
                    if String.beq x.name name
                    then IO.pure (Option.some dir)
                    else script_member_named root rest name,
                Option.none => script_member_named root rest name,
            }
        },
    }

def script_owner_dir (base_dir : String) (mote_name : String) : IO (Option String) := do {
    let here : Path := Path.unsafe_dir base_dir;
    let own <- Mote.manifest_at here;
    match own {
        Option.some m =>
            if String.beq m.name mote_name
            then IO.pure (Option.some (Path.to_string m.dir))
            else match script_dep_dir mote_name m.dep_dirs {
                Option.some d => IO.pure (Option.some (Path.to_string d)),
                Option.none => do {
                    let root <- script_member_root here 32i64;
                    match root {
                        Option.none => IO.pure Option.none,
                        Option.some r => do {
                            let members <- Mote.workspace_members r;
                            let found <- script_member_named r members mote_name;
                            IO.pure (match found { Option.some p => Option.some (Path.to_string p), Option.none => Option.none })
                        }
                    }
                },
            },
        Option.none => do {
            let root <- script_member_root here 32i64;
            match root {
                Option.none => IO.pure Option.none,
                Option.some r => do {
                    let members <- Mote.workspace_members r;
                    let found <- script_member_named r members mote_name;
                    IO.pure (match found { Option.some p => Option.some (Path.to_string p), Option.none => Option.none })
                }
            }
        },
    }
}

#[partial]
def script_find_in_members (root : Path) (members : List Path) (name : String) :
    IO (Option (Pair String ScriptTarget)) :=
    match members {
        List.empty => IO.pure Option.none,
        List.cons m rest => do {
            let dir := Path.child_under root (Path.to_string m);
            let found <- Mote.scripts_at_path (Path.child_under dir "mote.toml");
            match found {
                Option.some pr =>
                    match pr {
                        Pair.pair mdir scripts =>
                            match script_find name scripts {
                                Option.some t => IO.pure (Option.some (Pair.pair mdir t)),
                                Option.none => script_find_in_members root rest name,
                            },
                    },
                Option.none => script_find_in_members root rest name,
            }
        },
    }

def script_display_dir (dir : String) : String :=
    if String.is_empty dir then "." else dir

#[terminating]
def script_print_lines (dir : String) (scripts : List ScriptTarget) : IO Unit :=
    match scripts {
        List.empty => IO.pure unit,
        List.cons t rest => do {
            println (String.concat (script_display_dir dir)
                (String.concat "/" (String.concat (ScriptTarget.script_name t)
                    (String.concat " -> " (Path.to_string (ScriptTarget.script_path t))))));
            script_print_lines dir rest
        },
    }

def script_print (dir : String) (scripts : List ScriptTarget) : IO I64 :=
    match scripts {
        List.empty => do {
            println (String.concat "no [[script]] entries in " (script_display_dir dir));
            return 1
        },
        List.cons _ _ => do {
            script_print_lines dir scripts;
            return 0
        },
    }

def script_build_and_run (manifest_dir : String) (t : ScriptTarget)
    (verbose : Bool) (debug : Bool) (no_cache : Bool) (target_dir_flag : String)
    (mote_name : String) (watch : Bool) (program_args : List String) : IO I64 := do {
    let owner_opt <-
        if String.is_empty mote_name
        then IO.pure (Option.some manifest_dir)
        else script_owner_dir manifest_dir mote_name;
    match owner_opt {
        Option.none => do {
            println (String.concat "error: no mote `" (String.concat mote_name
                (String.concat "` for script `" (String.concat (ScriptTarget.script_name t) "`"))));
            return 1
        },
        Option.some owner =>
            if watch
            then script_watch manifest_dir owner t target_dir_flag verbose debug no_cache
                program_args
            else script_build_and_run_once owner t target_dir_flag verbose debug no_cache
                program_args
    }
}

/// Build the script once and run its binary in the foreground.
def script_build_and_run_once (owner : String) (t : ScriptTarget) (target_dir_flag : String)
    (verbose : Bool) (debug : Bool) (no_cache : Bool) (program_args : List String)
    : IO I64 := do {
    let spec <- TargetSpec.native;
    let src := Path.to_string (ScriptTarget.script_path t);
    let out_name : Path := Path.path (ScriptTarget.script_name t);
    let rc <- build_cached_at src (Path.unsafe_dir owner) out_name target_dir_flag
        verbose debug no_cache no_cache spec Option.none CrateType.bin;
    if Bool.not (I64.beq rc 0i64)
    then do {
        println "script: compilation failed";
        return 1
    }
    else do {
        let bin_path <- script_binary_path target_dir_flag src out_name debug;
        exec_cmd bin_path program_args
    }
}

/// Where a script target's binary lands -- the path `build_cached_at` writes.
def script_binary_path (target_dir_flag : String) (src : String) (out_name : Path)
    (debug : Bool) : IO String := do {
    let target_dir <- build_target_dir target_dir_flag src;
    let dest_dir : Path := build_dest_dir target_dir debug;
    IO.pure (Path.to_string (Path.join dest_dir out_name))
}

// ── `monad script --watch` ───────────────────────────────────────────────
//
// Watch the manifest's tree with `std::watch` (one directory watch per
// directory; `target*`, VCS and dependency caches are skipped) and keep one
// child running against it: a change kills and reaps the child, the build runs
// again (the store decides whether that actually compiles), and the new binary
// starts with the same argv.
//
// The child's three stdio streams are PIPES (`Proc.spawn`), so two pump fibers
// copy stdout and stderr into ours; they stop at EOF or when `Proc.kill`
// closes the pipes under them.

/// Build the script and start its binary. `None` when the build failed or the
/// binary could not start: the watch loop keeps running with no child, so the
/// next edit retriggers it.
def script_build_and_start (owner : String) (src : String) (out_name : Path)
    (target_dir_flag : String) (verbose : Bool) (debug : Bool) (no_cache : Bool)
    (spec : TargetSpec) (program_args : List String) : IO (Option Child) := do {
    let rc <- build_cached_at src (Path.unsafe_dir owner) out_name target_dir_flag
        verbose debug no_cache no_cache spec Option.none CrateType.bin;
    if Bool.not (I64.beq rc 0i64)
    then do {
        println "script --watch: compilation failed; waiting for the next change";
        IO.pure Option.none
    }
    else do {
        let bin_path <- script_binary_path target_dir_flag src out_name debug;
        let spawned <- Proc.spawn bin_path program_args;
        match spawned {
            Result.err e => do {
                println (String.concat "script --watch: cannot run `"
                    (String.concat bin_path (String.concat "`: " e.message)));
                IO.pure Option.none
            },
            Result.ok c => script_start_pumps c
        }
    }
}

def script_start_pumps (c : Child) : IO (Option Child) := do {
    let _ <- forkIO (fn (_ : Unit) => script_pump_stdout c);
    let _ <- forkIO (fn (_ : Unit) => script_pump_stderr c);
    IO.pure (Option.some c)
}

#[terminating]
def script_pump_stdout (c : Child) : IO Unit := do {
    let r <- Proc.read_line c;
    match r {
        Result.ok more => script_stdout_line c more,
        Result.err _ => IO.pure Unit.unit
    }
}

#[terminating]
def script_stdout_line (c : Child) (more : Option String) : IO Unit :=
    match more {
        Option.some line => do {
            println line;
            script_pump_stdout c
        },
        Option.none => IO.pure Unit.unit
    }

#[terminating]
def script_pump_stderr (c : Child) : IO Unit := do {
    let r <- Proc.read_stderr_line c;
    match r {
        Result.ok more => script_stderr_line c more,
        Result.err _ => IO.pure Unit.unit
    }
}

#[terminating]
def script_stderr_line (c : Child) (more : Option String) : IO Unit :=
    match more {
        Option.some line => do {
            IO.write_stderr (String.concat line "\n");
            script_pump_stderr c
        },
        Option.none => IO.pure Unit.unit
    }

/// SIGKILL and reap the running script, if any. `Proc.kill` is idempotent, so
/// a child that already exited is not an error.
def script_stop (child : Option Child) : IO Unit :=
    match child {
        Option.none => IO.pure Unit.unit,
        Option.some c => Proc.kill c
    }

/// Any event at all, or a lost-event overflow, means rerun.
def script_batch_changed (batch : WatchBatch) : Bool :=
    match batch.events {
        List.empty => batch.overflow,
        List.cons _ _ => true
    }

/// Discard events that arrived while we reacted (killing, building): the build
/// reads the files fresh, so swallowing them cannot lose a change, and it
/// stops a burst from triggering a second rebuild.
def script_settle (w : Watch) : IO Unit := do {
    let _ <- Watch.drain (w) 0 50;
    IO.pure Unit.unit
}

#[terminating]
def script_watch_loop (w : Watch) (owner : String) (src : String) (out_name : Path)
    (target_dir_flag : String) (verbose : Bool) (debug : Bool) (no_cache : Bool)
    (spec : TargetSpec) (program_args : List String) (child : Option Child) : IO I64 := do {
    // `Watch.drain` returns the batch AND the handle it consumed, so the loop
    // threads `w1` on rather than reusing `w`.
    let got <- Watch.drain w 1000 50;
    match got {
        Pair.pair r w1 =>
            script_watch_got w1 r owner src out_name target_dir_flag verbose debug no_cache
                spec program_args child,
    }
}

#[terminating]
def script_watch_got (w : Watch) (r : Result StreamError WatchBatch) (owner : String)
    (src : String) (out_name : Path) (target_dir_flag : String) (verbose : Bool)
    (debug : Bool) (no_cache : Bool) (spec : TargetSpec) (program_args : List String)
    (child : Option Child) : IO I64 :=
    match r {
        Result.err e => do {
            let _ <- Watch.close w;
            println (String.concat "script --watch: the tree changed under the watcher: " e.message);
            script_stop child;
            return 1
        },
        Result.ok batch =>
            if script_batch_changed batch
            then script_watch_rerun w owner src out_name target_dir_flag verbose debug no_cache spec
                program_args child
            else script_watch_loop w owner src out_name target_dir_flag verbose debug no_cache spec
                program_args child
    }

#[terminating]
def script_watch_rerun (w : Watch) (owner : String) (src : String) (out_name : Path)
    (target_dir_flag : String) (verbose : Bool) (debug : Bool) (no_cache : Bool)
    (spec : TargetSpec) (program_args : List String) (child : Option Child) : IO I64 := do {
    script_stop child;
    script_settle w;
    let next <- script_build_and_start owner src out_name target_dir_flag verbose debug no_cache
        spec program_args;
    script_watch_loop w owner src out_name target_dir_flag verbose debug no_cache spec
        program_args next
}

def script_watch_opened (w : Watch) (owner : String) (t : ScriptTarget)
    (target_dir_flag : String) (verbose : Bool) (debug : Bool) (no_cache : Bool)
    (program_args : List String) : IO I64 := do {
    let src := Path.to_string (ScriptTarget.script_path t);
    let out_name : Path := Path.path (ScriptTarget.script_name t);
    let spec <- TargetSpec.native;
    let child <- script_build_and_start owner src out_name target_dir_flag verbose debug no_cache
        spec program_args;
    script_watch_loop w owner src out_name target_dir_flag verbose debug no_cache spec
        program_args child
}

/// `monad script <name> --watch`. The manifest's tree is the watch root: the
/// script path resolves from it, and a workspace root contains its members.
/// Output under `target/`/`target-*` is ignored by the walker, so building does
/// not retrigger a rebuild; a script that WRITES into the watched tree will,
/// so generated files belong under `target/` or outside the tree.
def script_watch (manifest_dir : String) (owner : String) (t : ScriptTarget)
    (target_dir_flag : String) (verbose : Bool) (debug : Bool) (no_cache : Bool)
    (program_args : List String) : IO I64 := do {
    // The nearest-manifest walk reports the working directory as `.`, which
    // is a fine closure root but not normalized for opening; a caller may
    // still hand `""` (a bare filename's directory), so keep the guard.
    let root : String := if String.is_empty manifest_dir then "." else manifest_dir;
    let opened <- Watch.recursive (Path.path root) Watch.default_ignored;
    match opened {
        Result.err e => do {
            println (String.concat "script --watch: cannot watch `"
                (String.concat root (String.concat "`: " e.message)));
            println "  hint: rerun without --watch to run the script once";
            return 1
        },
        Result.ok w => do {
            println (String.concat "script --watch: watching " root);
            script_watch_opened w owner t target_dir_flag verbose debug no_cache program_args
        }
    }
}

#[partial]
def script_run_in_workspace (base_dir : String) (name : String) (verbose : Bool)
    (debug : Bool) (no_cache : Bool) (target_dir_flag : String) (mote_name : String)
    (watch : Bool) (program_args : List String) : IO I64 := do {
    let root <- script_member_root (Path.unsafe_dir base_dir) 32i64;
    match root {
        Option.none => do {
            println (String.concat "error: no script `" (String.concat name "`"));
            return 1
        },
        Option.some r => do {
            let members <- Mote.workspace_members r;
            let hit <- script_find_in_members r members name;
            match hit {
                Option.some pr =>
                    match pr {
                        Pair.pair mdir t =>
                            script_build_and_run mdir t verbose debug no_cache
                                target_dir_flag mote_name watch program_args,
                    },
                Option.none => do {
                    println (String.concat "error: no script `" (String.concat name "`"));
                    return 1
                },
            }
        },
    }
}

def script_run_named (dir : String) (scripts : List ScriptTarget) (name : String)
    (verbose : Bool) (debug : Bool) (no_cache : Bool) (target_dir_flag : String)
    (workspace : Bool) (watch : Bool) (mote_name : String) (program_args : List String)
    : IO I64 := do {
    if String.is_empty name
    then do {
        println "error: script: no script name given (use --list)";
        return 1
    }
    else do {
        let n := script_count name scripts;
        if I64.beq n 0i64
        then
            if workspace
            then script_run_in_workspace dir name verbose debug no_cache target_dir_flag
                mote_name watch program_args
            else do {
                println (String.concat "error: no script `" (String.concat name
                    (String.concat "` in " dir)));
                return 1
            }
        else if I64.beq n 1i64
        then match script_find name scripts {
            Option.some t =>
                script_build_and_run dir t verbose debug no_cache target_dir_flag
                    mote_name watch program_args,
            Option.none => do {
                println (String.concat "error: no script `" (String.concat name "`"));
                return 1
            },
        }
        else do {
            println (String.concat "error: duplicate script name `" (String.concat name "`"));
            return 1
        }
    }
}

def run_script (name : String) (verbose : Bool) (debug : Bool) (no_cache : Bool)
    (target_dir_flag : String) (list_mode : Bool) (workspace : Bool) (watch : Bool)
    (mote_name : String) (program_args : List String) : IO I64 := do {
    let found <- Mote.scripts_at_path (Path.unsafe ".");
    match found {
        Option.none => do {
            println "error: no mote.toml above this directory";
            return 1
        },
        Option.some pr =>
            match pr {
                Pair.pair dir scripts =>
                    if list_mode
                    then script_print dir scripts
                    else script_run_named dir scripts name verbose debug no_cache
                        target_dir_flag workspace watch mote_name program_args,
            },
    }
}

/// Evaluate a source file using the self-hosted interpreter. The pipeline
/// lives in `eval::file`/`eval::run`, plan with the /try engine and
/// `monad repl` -- one loader/checker/lowering/evaluator, one error
/// vocabulary. Pure programs only (`basic_native_table`).
def eval_file (file_path : String) (verbose : Bool) : IO I64 := do {
    let r <- Eval.run_file file_path verbose;
    match r {
        Result.ok text => do {
            println text;
            return 0
        },
        Result.err text => do {
            fail_line text;
            return 1
        },
    }
}

// ─── monad asset ────────────────────────────────────────────────────────
//
// An asset is content the toolchain GENERATES or FETCHES rather than
// compiles, declared as an `[[asset]]` and keyed by its inputs (or by its
// pinned content). This runner is the only I/O in the feature: the names and
// the two key formulas live in `build/src/asset.mo`, which is pure, so the
// address arithmetic is testable without a filesystem.
//
// The verbs are deliberately few. `--list` shows what a manifest declares,
// `--dry-run` shows the key a build WOULD use (the quick way to see whether a
// change invalidated anything), `--verify` checks present entries, and no
// flag at all builds.

def run_asset (name : String) (list_mode : Bool) (dry_run : Bool) (force : Bool)
    (verify : Bool) (target_dir_flag : String) (mote_name : String) : IO I64 := do {
    let found <- Mote.assets_at_dir_public (Path.directory (Path.unsafe "."));
    match found {
        Option.none => do {
            println "error: no mote.toml above this directory";
            return 1
        },
        Option.some pr =>
            match pr {
                Pair.pair dir assets => asset_dispatch dir assets name list_mode dry_run
                    force verify target_dir_flag,
            },
    }
}

def asset_dispatch (dir : String) (assets : List AssetTarget) (name : String)
    (list_mode : Bool) (dry_run : Bool) (force : Bool) (verify : Bool)
    (target_dir_flag : String) : IO I64 :=
    if list_mode
    then asset_print dir assets
    else if String.is_empty name
    then do {
        println "error: asset: no asset name given (use --list)";
        return 1
    }
    else match Mote.asset_named assets name {
        Option.none => do {
            println (String.concat "error: no asset `" (String.concat name
                (String.concat "` in " dir)));
            return 1
        },
        Option.some t => asset_one dir t dry_run force verify target_dir_flag,
    }

/// `--list`: every declared asset, its kind and its outputs. No store access,
/// so it works in a checkout that has never built.
def asset_print (dir : String) (assets : List AssetTarget) : IO I64 :=
    // The emptiness probe and the two print branches each read `assets`, and a
    // `List` has no `Copy`; the alias is the one owner under its only name.
    let xs := assets in
    if List.is_empty xs
    then do {
        println (String.concat "asset: none declared in " dir);
        return 0
    }
    else do {
        println (String.concat "assets in " dir ++ ":");
        asset_print_each xs
    }

#[partial]
def asset_print_each (assets : List AssetTarget) : IO I64 :=
    match assets {
        List.empty => return 0,
        List.cons t rest => do {
            println (String.concat "  " (String.concat (AssetTarget.asset_name t)
                (String.concat "  (" (String.concat (asset_kind_word t) (String.concat ")  -> "
                    (List.intercalate ", " (Build.asset_short_outputs
                        (AssetTarget.asset_outputs t))))))));
            asset_print_each rest
        }
    }

def asset_kind_word (t : AssetTarget) : String :=
    match AssetTarget.asset_source t {
        AssetSource.generated _ _ => "generated",
        AssetSource.fetched _ _ => "fetched",
    }

/// One asset: work out its key, then report it, verify it, or build and
/// materialise it.
def asset_one (dir : String) (t : AssetTarget) (dry_run : Bool) (force : Bool)
    (verify : Bool) (target_dir_flag : String) : IO I64 := do {
    // All four resolution tiers of `resolve_target_dir` (flag, env, config,
    // default) come from `target_dir_at`, rooted where the manifest is; the
    // flag is layered on by `target_dir_of` so `--target-dir` still wins.
    let root <- if String.is_empty target_dir_flag
        then Build.target_dir_at dir
        else Build.target_dir_of target_dir_flag Option.none dir;
    // `AssetTarget` is `Copy`, so every accessor reads `t` directly.
    match AssetTarget.asset_source t {
        AssetSource.fetched url pin => do {
            let key := Build.asset_fetch_key pin;
            let plan := Build.asset_plan root (AssetTarget.asset_name t)
                AssetKind.fetched key (AssetTarget.asset_outputs t);
            let _ <- asset_report plan dry_run;
            if verify then asset_verify plan
            else if dry_run then return 0
            else do {
                let there <- IO.file_exists (AssetPlan.plan_meta_path plan);
                if there && Bool.not force
                then do {
                    println "  (store hit)";
                    let _ <- asset_materialise plan t;
                    return 0
                }
                else asset_fetch_to plan t url pin
            }
        },
        AssetSource.generated command args =>
            asset_generated_asset dir t command args root dry_run force verify,
    }
}

/// The generated branch: digest the inputs, form the key, then build.
def asset_generated_asset (dir : String) (t : AssetTarget) (command : String)
    (args : List String) (root : Path) (dry_run : Bool) (force : Bool) (verify : Bool)
    : IO I64 := do {
    let tool_r <- Build.probe_digest_tool;
    match tool_r {
        Result.err m => do {
            println (String.concat "error: " m);
            return 1
        },
        Result.ok tool => do {
            let ins := AssetTarget.asset_inputs t;
            let sources_r <- asset_source_lines tool ins;
            match sources_r {
                Result.err m => do {
                    println (String.concat "error: " m);
                    return 1
                },
                Result.ok sources => do {
                    let closure_r <- Build.closure_digest_with tool (Path.unsafe_dir dir);
                    match closure_r {
                        Result.err m => do {
                            println (String.concat "error: " m);
                            return 1
                        },
                        Result.ok closure => do {
                            let compiler_r <- Build.compiler_key_with tool;
                            match compiler_r {
                                Result.err m => do {
                                    println (String.concat "error: " m);
                                    return 1
                                },
                                Result.ok compiler => do {
                                    let outs := List.map Path.to_string
                                        (AssetTarget.asset_outputs t);
                                    let ins := List.map Path.to_string
                                        (AssetTarget.asset_inputs t);
                                    let key := Build.asset_generate_key sources closure
                                        compiler command args outs ins;
                                    let plan := Build.asset_plan root
                                        (AssetTarget.asset_name t)
                                        AssetKind.generated key
                                        (AssetTarget.asset_outputs t);
                                    let _ <- asset_report plan dry_run;
                                    if dry_run then return 0
                                    else if verify then asset_verify plan
                                    else do {
                                        let there <- IO.file_exists
                                            (AssetPlan.plan_meta_path plan);
                                        if there && Bool.not force
                                        then do {
                                            println "  (store hit)";
                                            let _ <- asset_materialise plan
                                                t;
                                            return 0
                                        }
                                        else asset_generate_to plan t
                                            command args sources
                                    }
                                },
                            }
                        },
                    }
                },
            }
        },
    }
}

/// Digest every declared input, as `path digest` lines. Sorted, so a walk
/// order cannot move the key -- the property
/// `asset_tests::test_generate_key_is_order_sensitive_so_the_caller_sorts`
/// makes this function responsible for.
def asset_source_lines (tool : DigestTool) (inputs : List Path)
    : IO (Result String (List String)) := do {
    let sorted := List.sort_by
        (fn (a : Path) => fn (b : Path) => String.lt (Path.to_string a) (Path.to_string b))
        inputs;
    asset_digest_each tool (List.map Path.to_string sorted) List.empty
}

#[partial]
def asset_digest_each (tool : DigestTool) (paths : List String) (acc : List String)
    : IO (Result String (List String)) :=
    // `tool` is used by the digest AND carried into the recursion; the alias is
    // the same owner under its only name.
    let t0 := tool in
    match paths {
        List.empty => return (Result.ok (List.reverse acc)),
        List.cons p rest => do {
            let d <- Build.file_digest_with t0 p;
            match d {
                Result.err m =>
                    return (Result.err (String.concat p (String.concat ": " m))),
                Result.ok digest =>
                    asset_digest_each t0 rest
                        (List.cons (Build.asset_source_line p digest) acc),
            }
        },
    }

/// Print the plan: name, kind, key and outputs.
def asset_report (plan : AssetPlan) (dry_run : Bool) : IO I64 := do {
    println (String.concat "asset " (String.concat (AssetPlan.plan_name plan)
        (String.concat ": "
            (String.concat (asset_plan_kind_word plan)
                (String.concat " " (AssetPlan.plan_key plan))))));
    println (String.concat "  -> " (List.intercalate ", "
        (Build.asset_short_outputs (AssetPlan.plan_outputs plan))));
    if dry_run
    then do {
        println "  (dry run: nothing written)";
        return 0
    }
    else return 0
}

def asset_plan_kind_word (plan : AssetPlan) : String :=
    match AssetPlan.plan_kind plan {
        AssetKind.generated => "generated",
        AssetKind.fetched => "fetched",
    }

/// A present entry's verdict, using the same completeness rule `store ls` and
/// `store verify` apply, so the three verbs cannot disagree about what
/// complete means.
def asset_verify (plan : AssetPlan) : IO I64 := do {
    let dir := AssetPlan.plan_store_dir plan;
    let there <- IO.is_dir dir;
    let members <- Build.dir_names dir;
    // `members` is read by the size walk and again by the state check; a `List`
    // has no `Copy`, so the alias is its one owner.
    let ms := members;
    let size <- Build.dir_tree_size dir ms 0;
    match Build.asset_state there (List.length ms) size {
        Pair.pair ok detail =>
            if ok
            then do {
                println (String.concat "  OK " (String.concat detail
                    (String.concat " (" (String.concat (I64.to_string size) " bytes)"))));
                return 0
            }
            else do {
                println (String.concat "  INCOMPLETE " detail);
                return 1
            }
    }
}

/// Run the generator, then move its declared outputs into the entry.
///
/// The generator writes where the manifest says (its own relative paths), so
/// this runs it in the manifest's directory and then copies each output into
/// `asset/<key>/`, keeping the declared relative shape. That keeps a
/// generator simple -- it never has to know the store exists -- and makes the
/// stored tree self-describing.
def asset_generate_to (plan : AssetPlan) (t : AssetTarget) (command : String)
    (args : List String) (sources : List String) : IO I64 := do {
    // `args` is named THREE times (the echo, `exec_cmd`, and the recorded command
    // line) and a `List` has no `Copy`, so `Clone.clone` is applied twice to buy
    // the third owner.
    match Clone.clone args {
        Pair.pair echo args1 =>
            match Clone.clone args1 {
                Pair.pair to_exec to_record =>
                    asset_generate_run plan t command echo to_exec to_record sources
            },
    }
}

/// The generation proper: every argument list it receives is already owned.
def asset_generate_run (plan : AssetPlan) (t : AssetTarget) (command : String)
    (echo : List String) (to_exec : List String) (to_record : List String)
    (sources : List String) : IO I64 := do {
    let _ <- Build.ensure_dir (AssetPlan.plan_store_dir plan);
    println (String.concat "  running "
        (List.intercalate " " (List.cons command echo)));
    let rc <- exec_cmd command to_exec;
    if Bool.not (I64.beq rc 0)
    then do {
        println (String.concat "error: generator exited " (I64.to_string rc));
        return 1
    }
    else do {
        let copied <- asset_copy_into (AssetPlan.plan_store_dir plan)
            (AssetTarget.asset_outputs t) 0;
        let _ <- Build.ensure_dir (Build.asset_meta_dir plan);
        let _ <- write_file (AssetPlan.plan_meta_path plan)
            (Build.asset_meta_json plan
                (List.intercalate " " (List.cons command to_record)) sources);
        if I64.beq copied 0
        then do {
            println "error: the generator produced none of the declared outputs";
            return 1
        }
        else do {
            println (String.concat "  stored " (String.concat (I64.to_string copied)
                (String.concat " file(s) at "
                    (Path.to_string (AssetPlan.plan_store_dir plan)))));
            let _ <- asset_materialise plan t;
            return 0
        }
    }
}

/// Copy each declared output INTO the entry, preserving its path under the
/// manifest. Returns how many existed.
#[partial]
def asset_copy_into (store_dir : Path) (outputs : List Path) (n : I64) : IO I64 :=
    match outputs {
        List.empty => return n,
        List.cons src rest => do {
            let there <- IO.file_exists src;
            if Bool.not there
            then asset_copy_into store_dir rest n
            else do {
                let dest := asset_entry_path store_dir src;
                let _ <- mkdir_parent dest;
                let rc <- exec_cmd "cp" ["-f", Path.to_string src, Path.to_string dest];
                asset_copy_into store_dir rest (if I64.beq rc 0 then n + 1 else n)
            }
        }
    }

/// Copy each stored entry OUT to where the manifest declares it, so a
/// project's `dist/` is the artifact of record. A store hit still copies:
/// the entry is cached, but `dist/` may have been cleaned.
def asset_materialise (plan : AssetPlan) (t : AssetTarget) : IO I64 := do {
    let copied <- asset_copy_out (AssetPlan.plan_store_dir plan)
        (AssetTarget.asset_outputs t) 0;
    return copied
}

#[partial]
def asset_copy_out (store_dir : Path) (outputs : List Path) (n : I64) : IO I64 :=
    match outputs {
        List.empty => return n,
        List.cons src rest => do {
            let stored := asset_entry_path store_dir src;
            let there <- IO.file_exists stored;
            if Bool.not there
            then asset_copy_out store_dir rest n
            else do {
                let _ <- mkdir_parent src;
                let rc <- exec_cmd "cp" ["-f", Path.to_string stored, Path.to_string src];
                asset_copy_out store_dir rest (if I64.beq rc 0 then n + 1 else n)
            }
        }
    }

/// Where a declared output lives inside an entry. The manifest's relative
/// shape is kept (`dist/web.js` -> `<entry>/dist/web.js`); an absolute path
/// has no relative shape, so only its file name is used.
def asset_entry_path (store_dir : Path) (output : Path) : Path :=
    let rel := if Path.is_absolute output
        then Path.file_name output
        else Path.to_string output in
    Path.child_under store_dir rel

/// The fetch branch: download to the entry, then materialise.
///
/// `curl` rather than a native: the store already shells out to `rm` and
/// `cp`, and this keeps the feature out of the compiler-source native
/// surface. The pin is the address, so the bytes are verified after download
/// and an entry that does not match its own key is refused rather than
/// stored -- that check is the whole value of pinning.
def asset_fetch_to (plan : AssetPlan) (t : AssetTarget) (url : String) (pin : String)
    : IO I64 := do {
    let _ <- Build.ensure_dir (AssetPlan.plan_store_dir plan);
    println (String.concat "  fetching " url);
    // An `[[asset]]` always declares an output (`Mote.asset_target_of` skips
    // one that does not), so the plan's own first output is the destination
    // name; there is no unnamed case to invent a path for.
    let first := match AssetTarget.asset_outputs t {
        List.cons p _ => p,
        List.empty => AssetPlan.plan_store_dir plan,
    };
    let dest := asset_entry_path (AssetPlan.plan_store_dir plan) first;
    let _ <- mkdir_parent dest;
    let rc <- exec_cmd "curl" ["-fsSL", "-o", Path.to_string dest, url];
    if Bool.not (I64.beq rc 0)
    then do {
        println (String.concat "error: curl exited " (I64.to_string rc));
        return 1
    }
    else do {
        // The manifest's pin is a plain sha256 of the bytes, so it must be
        // checked with a plain sha256 -- `Build.file_digest_with` hashes its
        // own output text (it is the compiler-identity digest, deliberately
        // independent of path), and comparing that to a pin would never match.
        let read <- IO.read_file_bytes dest;
        match read {
            Result.err _ => do {
                println (String.concat "error: could not read "
                    (Path.to_string dest));
                return 1
            },
            Result.ok bytes => asset_check_pin plan t pin
                (Sha256.hash (String.from_list bytes)),
        }
    }
}

/// Compare the downloaded bytes' digest to the pin, and only then store.
def asset_check_pin (plan : AssetPlan) (t : AssetTarget) (pin : String) (actual : String)
    : IO I64 :=
    let actual_norm := Build.asset_fetch_key actual in
    if String.beq actual_norm (Build.asset_fetch_key pin)
    then do {
        let _ <- asset_store_fetch_meta plan pin;
        let _ <- asset_materialise plan t;
        return 0
    }
    else do {
        // A refused fetch must not leave an entry behind: a directory under
        // `asset/<pin>/` whose bytes are NOT that pin would be served by the
        // next run's store hit, which is exactly the trust the pin exists to
        // buy. Removing it keeps "present in the store" meaning "verified".
        let rc <- exec_cmd "rm" ["-rf", Path.to_string (AssetPlan.plan_store_dir
            plan)];
        println (String.concat "error: fetched bytes are "
            (String.concat actual_norm (String.concat ", manifest pins " pin)));
        println "  (refusing to store an entry whose bytes are not its key)";
        return 1
    }

/// The preimage of a fetched entry, and nothing else: an `[[asset]]`
/// declared this exactly.
def asset_store_fetch_meta (plan : AssetPlan) (url : String) : IO I64 := do {
    let _ <- Build.ensure_dir (Build.asset_meta_dir plan);
    let _ <- write_file (AssetPlan.plan_meta_path plan)
        (Build.asset_meta_json plan url
            (List.cons (String.concat url " pin") List.empty));
    return 0
}

/// `monad repl`: the terminal loop over `Eval.step`. The session itself is
/// `eval::session`'s (no I/O); this function only reads lines, gathers a
/// continuation while the classifier says the entry is unfinished, and
/// prints the response. Prompts go to stderr so stdout stays
/// machine-parseable; stdout is flushed after every response because
/// `IO.println` is buffered.
def repl_main : IO I64 := do {
    let session <- Eval.new_session "repl.mo";
    println "Monad (self-hosted) -- type :help for commands";
    repl_loop session "";
}

#[terminating]
def repl_loop (s : EvalSession) (pending : String) : IO I64 := do {
    IO.write_stderr (if String.is_empty pending then ">> " else ".. ");
    let line <- IO.read_line;
    match line {
        Result.err _ => do {
            fail_line "repl: could not read stdin";
            return 1
        },
        Result.ok maybe => repl_line s pending maybe,
    }
}

#[terminating]
def repl_line (s : EvalSession) (pending : String) (maybe : Option String) : IO I64 :=
    match maybe {
        Option.none => repl_eof pending,
        Option.some text => repl_text s pending text,
    }

#[terminating]
def repl_text (s : EvalSession) (pending : String) (text : String) : IO I64 := do {
    let combined : String := append_pending pending text;
    let classified := Eval.classify s combined;
    match classified {
        Pair.pair s2 input => repl_input s2 combined input,
    }
}

#[terminating]
def repl_input (s : EvalSession) (combined : String) (input : EvalInput) : IO I64 :=
    match input {
        EvalInput.eval_input_continue => repl_loop s combined,
        _ => repl_step s input,
    }

#[terminating]
def repl_step (s : EvalSession) (input : EvalInput) : IO I64 := do {
    let stepped <- Eval.step s input;
    match stepped {
        Pair.pair s2 response => repl_printed s2 response,
    }
}

#[terminating]
def repl_printed (s : EvalSession) (response : EvalResponse) : IO I64 := do {
    let quit <- print_response response;
    IO.flush_stdout;
    if quit then return 0 else repl_loop s ""
}

def repl_eof (pending : String) : IO I64 :=
    if String.is_empty pending
    then IO.pure 0
    else do {
        fail_line "repl: input ended inside an unfinished definition";
        return 1
    }

def append_pending (pending : String) (line : String) : String :=
    if String.is_empty pending then line else String.concat pending (String.concat "\n" line)

/// Print one response; `true` means the session should end.
def print_response (r : EvalResponse) : IO Bool :=
    match r {
        EvalResponse.eval_response_blank => IO.pure false,
        EvalResponse.eval_response_ok warnings => do {
            print_warnings warnings;
            println "ok";
            return false
        },
        EvalResponse.eval_response_value text typ warnings => do {
            print_warnings warnings;
            println (String.concat text (String.concat " : " typ));
            return false
        },
        EvalResponse.eval_response_meta text => do {
            println text;
            return false
        },
        EvalResponse.eval_response_error message => do {
            fail_line message;
            return false
        },
        EvalResponse.eval_response_quit => IO.pure true,
    }

def print_warnings (warnings : List String) : IO Unit :=
    match warnings {
        List.empty => IO.pure unit,
        List.cons w rest => do {
            println (String.concat "warning: " w);
            print_warnings rest
        },
    }

/// The original `compile_file` body, unchanged -- codegen's own loading
/// + compile pipeline, run only once the gate above has confirmed the
/// target file itself checks cleanly (or the gate's own dependency load
/// failed, in which case this redundant re-attempt produces the same
/// real, rendered diagnostic the old code already did via its own
/// fallback path below, rather than a bare "gate failed").
/// `debug` (from `Command.build`'s own field -- on by default,
/// `--release` opts out, `--debug`/`-g` opts back in) gates whether DWARF
/// is EMITTED, and nothing else. It used to also decide the SHAPE of the
/// term tree: the wrappers the debug info is built from were added by
/// re-parsing every loaded module (`with_located_decls`), so `--release`
/// and `--debug` ran the rest of the pipeline on structurally different
/// trees. `parse_all_decls` (`lang/module.mo`) now locates on every path,
/// so both modes see the same tree and this flag only reaches
/// `source_path`/`debug_files` -- see `parse_all_decls`' own doc comment
/// for the bug that divergence caused.
#[partial]
def compile_file_codegen (file_path : String) (output_dir : Path) (output_name : Path)
    (ir : Option Path) (verbose : Bool) (debug : Bool) (no_kernel_cache : Bool)
    (target : TargetSpec) (kernel_store : Option Path)
    (preloaded : Option LoadedModules) (gpu_chip : Option String)
    (crate : CrateType) : IO I64 {
    // `preloaded` is the module set the typecheck gate already loaded, if
    // it got that far -- reusing it avoids reading and re-parsing the
    // target's ENTIRE transitive closure (prelude and init included) a
    // second time, which is exactly what this function used to do on
    // every successful compile. `Option.none` (the gate's own load
    // failed) falls back to loading here, so the error path still
    // produces the same rendered diagnostic it always did.
    // Fail FAST on a missing input, before any loading: otherwise the
    // load below fails, the error path falls back to "parse without
    // dependencies for error reporting", and the report names the
    // fallback's read failure rather than the simplest possible mistake.
    let input_exists : Bool <- file_exists (Path.path file_path);
    if not input_exists then do {
        println ("error: file not found: " ++ file_path);
        return 1
    } else do {
        let res <-
        match preloaded {
            Option.some already => do { return (Result.ok already) },
            Option.none => load_file_modules file_path verbose,
        };
        match res {
            Result.ok loaded => do {
                // Ownership mode is only sound on error-mode affine code, so
                // refuse a build whose loaded closure still contains a
                // `[affine] mode = "warn"` mote rather than mis-freeing.
                let refusal <- ownership_refusal_of_loaded loaded;
                match refusal {
                    Option.some msg => do { println msg; return 1 },
                    Option.none => do {
                        // `source_path` is only set under `--debug`: it is what the debug
                        // info names as the compile's source file. `parse_all_decls`
                        // (`lang/module.mo`) locates every term on every path now, so
                        // there is no debug-only re-parse to gate on anything.
                        let source_path : Option String := if debug then Option.some file_path else Option.none;
                        // `verbose` thread-through: previously this branch dumped the
                        // ENTIRE `loaded : LoadedModules` struct (`Show.show loaded`,
                        // walking every loaded module's full content) on every
                        // successful compile -- pure noise on a working build AND a
                        // real perf hit. Now `verbose` is forwarded to
                        // `compile_loaded_modules_to_ir_with_debug`, whose own
                        // `--verbose`-gated stage trace (its per-stage printlns, plus
                        // the `Loaded N modules` count it prints on entry) is the one
                        // place that progress is reported -- a count printed here too
                        // would duplicate it two calls later.
                        // Each ready `#[kernel]` is compiled through MLIR beside the
                        // other artifacts and linked in (`codegen/src/kernel/build.mo`).
                        let kernel_off <- kernel_mode_off;
                        // A kernel object is content-addressed, so it belongs in
                        // the store's `kernel/` kind like every other addressed
                        // artifact -- `gc`, `store ls` and `store verify` can see
                        // it there, and `clean` leaves it alone. A caller with no
                        // store root (a `--no-cache` compile) keeps the scratch
                        // copy beside the output, which is what "not stored"
                        // means for it.
                        //
                        // `MONAD_KERNEL=off` wins over both: it changes the
                        // emitted IR, so there is no object to place, and the
                        // store root is dropped to say so.
                        let kernel_dir : Option Path :=
                            if kernel_off then Option.none
                            else match kernel_store {
                                Option.some kdir => Option.some kdir,
                                Option.none => Option.some (Path.join output_dir (Path.path "kernels")),
                            };
                        let mod_result <- compile_loaded_program loaded verbose source_path
                            target.triple kernel_dir gpu_chip no_kernel_cache crate;
                        // `[link] libs` from every mote in the dependency closure --
                        // a package-level build property, read from the manifests
                        // rather than from any `#[extern "c"]` attribute.
                        let link_libs : List String <- collect_link_libs (get_loaded_all loaded);
                        let link_pkgs : List String <- collect_link_pkgs (get_loaded_all loaded);
                        // `#[export "c"]` symbols for the wasm link. Read from the
                        // LOADED decls (unqualified names, which `unqualify_def_name`
                        // leaves alone); `link_ir` only turns them into flags on the
                        // web profile. The same helper runs inside codegen over the
                        // qualified list, and both agree by construction -- see
                        // `decls.export_names`.
                        let export_syms : List String :=
                        export_names (Checked.decls_of_decls
                            (collect_all_decls_from_modules (get_loaded_all loaded) List.empty));
                        link_compiled_module { mod_result := mod_result, link_libs := link_libs, link_pkgs := link_pkgs,
                            export_syms := export_syms,
                            base_dir := extract_directory file_path,
                            output_dir := output_dir, output_name := output_name,
                            ir := ir, verbose := verbose, target := target, crate := crate }
                    },
                }
            },
            Result.err e => do {
                println ("Failed to parse dependencies: " ++ e);
                // Fallback to simple parsing without dependencies (for error reporting).
                // `file_path` was already used successfully by `load_file_modules`
                // just above (that's the error being handled), so it's known
                // non-empty -- `Path.path` directly, not `Path.of`.
                let source_read <- read_source_reporting file_path;
                match source_read {
                    Option.none => do { return 1 },
                    Option.some source =>
                    match try_parse_decls_str source {
                        Option.some decl_list => do {
                            let source_path : Option String := if debug then Option.some file_path else Option.none;
                            compile_parsed_decls { decl_list := decl_list,
                                base_dir := extract_directory file_path,
                                output_dir := output_dir, output_name := output_name,
                                ir := ir, verbose := verbose, source_path := source_path,
                                target := target, crate := crate }
                        },
                        Option.none => do {
                            // `try_parse_decls` (leniently truncate-and-succeed) just
                            // told us decls_parser bailed outright — genuinely rare
                            // (it usually silently "succeeds" with a truncated decl
                            // list instead), but when it does happen there's no
                            // information left to build a diagnostic from. Re-parse
                            // with the strict twin specifically to recover a real,
                            // rendered, Rust-diag.rs-style error instead of the bare
                            // "Parse error: <path>" this used to print.
                            match try_parse_decls_strict source (Option.some file_path) {
                                Result.ok _ => do {
                                    // Can't actually happen (strict succeeding implies
                                    // lenient does too), but keep this path total.
                                    println (String.concat "Parse error: " file_path);
                                    return 1
                                },
                                Result.err diagnostic => do {
                                    println diagnostic;
                                    return 1
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The source at `path`, or `none` after printing why it could not be
/// read -- every failure reported, a missing file included.
def read_source_reporting (path : String) : IO (Option String) := do {
    let r : Result StreamError String <- read_file (Path.path path);
    match r {
        Result.ok source => return (Option.some source),
        Result.err e => do {
            println ("error: reading " ++ path ++ ": " ++ e.message);
            return Option.none
        }
    }
}

/// Print one diagnostic per line — `check_file_cached`'s per-file diagnostics
/// are already fully rendered (parse diagnostics via
/// `render_parse_error`, type errors via `render_type_error`), so this
/// is just a sequenced println loop.
#[partial]
def print_diagnostics (diags : List String) : IO I64 :=
    match diags {
        List.empty => do { return 0 },
        List.cons d rest => do {
            println d;
            print_diagnostics rest
        }
    }

/// The `check` verb's option flags in one bundle: threading (and later
/// adding or removing) a flag is then a single `opts` parameter, not a
/// positional at every call site along the check path.
struct CheckOptions {
    verbose : Bool,
    workspace : Bool,
    no_cache : Bool,
    /// `--locked`: a git dependency whose pin no longer matches the
    /// manifest is an error here. Without it the lock is the authority and
    /// a changed tag is ignored, which is what makes a locked build
    /// stable.
    locked : Bool,
    /// `--target-dir`: where the store and the check entries live. Empty
    /// means the config (`monad.toml`'s `[build] target-dir`) and then the
    /// default.
    target_dir : String,
}

/// The precomputed result for `f`, from the run's one batched check.
#[partial]
def lookup_check_result (f : String) (results : List (Pair String FileCheckResult)) : Option FileCheckResult :=
    match results {
        List.empty => Option.none,
        List.cons p rest =>
            match p {
                Pair.pair file result =>
                    if String.beq file f then Option.some result else lookup_check_result f rest,
            },
    }

/// The files this run must actually check: every file with no key and
/// every file whose key has no stored entry. Cache hits are replayed in
/// place by `run_check_loop` and are not part of the batch.
#[partial]
def planned_misses (plan : CachePlan) (files : List String) : IO (List String) :=
    match files {
        List.empty => IO.pure List.empty,
        List.cons f rest => do {
            let rest_misses <- planned_misses plan rest;
            match Build.cache_plan_key plan f {
                Option.none => IO.pure (List.cons f rest_misses),
                Option.some key => do {
                    let stored <- Build.check_entry_read_opt (Build.cache_plan_root plan) key;
                    match stored {
                        Option.some _ => IO.pure rest_misses,
                        Option.none => IO.pure (List.cons f rest_misses),
                    }
                },
            }
        },
    }

def empty_batch (cache : ModuleInfoCache) : BatchCheckResult :=
    let out : BatchCheckResult := { results := List.empty, cache := cache } in
    out

/// `MONAD_CHECK_BATCH` is an escape hatch in the same shape as
/// `MONAD_NO_CACHE`: any non-empty value turns the batched run off and
/// restores the per-file path.
#[partial]
def check_batch_enabled : IO Bool := do {
    let e <- IO.get_env "MONAD_CHECK_BATCH";
    match e {
        Option.none => IO.pure true,
        Option.some v => IO.pure (String.is_empty v),
    }
}

/// `MONAD_KERNEL=off` compiles every `#[kernel]` as its ordinary Monad body.
///
/// The escape hatch the plan always named, and Phase 3's differential
/// oracle: the same source built twice -- once with kernels compiled through
/// MLIR, once with their reference bodies -- so the two binaries' output can
/// be compared. Exact `"off"` rather than "any non-empty value" because
/// `MONAD_KERNEL` reads like a mode, and `MONAD_KERNEL=on` must not be a
/// surprising way to spell off.
def kernel_mode_off : IO Bool := do {
    let e <- IO.get_env "MONAD_KERNEL";
    match e {
        Option.none => IO.pure false,
        Option.some v => IO.pure (String.beq (String.trim v) "off"),
    }
}

/// `checked`/`errors` accumulate across all files — errors are counted
/// per-diagnostic (a file with 3 failing defs contributes 3), matching
/// `monad-rs check`'s own error-tally convention. Every file gets an
/// explicit `ok`/`FAIL` line (a passing file used to print nothing at
/// all, indistinguishable from "not reached" — see the corpus-check
/// driver this feeds, which needs a real per-file pass/fail matrix,
/// not just a final count).
///
/// `plan` is the `check` cache's decision for this run, and a HIT IS
/// REPLAYED IN PLACE — inside this one loop, at this file's own position
/// in the output. That is the whole point of the shape. The loop threads
/// ONE `ModuleInfoCache`, and that cache is what makes a file's
/// dependency closure free once an earlier file has loaded it (measured
/// at 75% of dependency loads across 5 files, `lang/src/module.mo`). A
/// cache that split the run into "the hits" and "the misses" — or worse,
/// into one invocation per file — would throw exactly that away, which is
/// why one large file on its own never finishes while all 195 together
/// are 789 seconds. Composability comes from the recorded keys, never
/// from splitting the work.
///
/// An inactive plan is the same code path with no keys: every file is
/// checked, nothing is recorded, and the output is byte-identical to what
/// this command printed before any cache existed.
#[partial]
def run_check_loop (cache : ModuleInfoCache) (files : List String) (checked : I64) (errors : I64) (warns : I64) (opts : CheckOptions) (plan : CachePlan) (batch : List (Pair String FileCheckResult)) : IO I64 :=
    match files {
        List.empty => do {
            let summary : String := I64.to_string checked ++ " file(s) checked, " ++ I64.to_string errors ++ " error(s)";
            // The warning total rides the same line only when nonzero:
            // the clean-corpus line stays byte-identical to what it
            // always printed, which is also what pins and muscle memory
            // grep for.
            if I64.gt warns 0
            then println (summary ++ ", " ++ I64.to_string warns ++ " warning(s)")
            else println summary;
            // Whole-run module cache visibility: `hits` counts dependency
            // loads served from an EARLIER file's own load in this same
            // run, instead of re-reading and re-parsing the file from
            // disk -- the direct measure of the cross-file redundancy
            // `ModuleInfoCache` (lang/module.mo) exists to remove.
            if opts.verbose then
                match cache {
                    ModuleInfoCache.mk _ hits misses =>
                        println ("module cache: " ++ I64.to_string hits ++ " hit(s), " ++ I64.to_string misses ++ " miss(es)")
                }
            else do { return unit };
            return (if I64.gt errors 0 then 1 else 0)
        },
        List.cons f rest => do {
            match Build.cache_plan_key plan f {
                // No key for this file (the plan is inactive, or its
                // digest failed): check it, and record nothing.
                Option.none => run_check_file cache f rest checked errors warns opts plan Option.none batch,
                Option.some key => do {
                    let stored <- Build.check_entry_read_opt (Build.cache_plan_root plan) key;
                    match stored {
                        // A hit: replay what was recorded, verbatim, and
                        // count it exactly as the original run counted
                        // it. No `check_file_cached` call at all.
                        Option.some p =>
                            match p {
                                Pair.pair tally block => do {
                                    println block;
                                    run_check_loop cache rest (checked + 1) (errors + tally.errors) (warns + tally.warnings) opts plan batch
                                }
                            },
                        Option.none => run_check_file cache f rest checked errors warns opts plan (Option.some key) batch
                    }
                }
            }
        }
    }

/// Check one file and record the result. The only place a `check` result
/// is produced, replayed or not.
///
/// The whole per-file report is printed as ONE string built by
/// `Build.check_block`, where this used to print a header and then each
/// diagnostic on its own line. Same bytes -- `println (intercalate "\n"
/// xs)` is `mapM_ println xs` -- and routing both the printing and the
/// storing through one function is what keeps a replayed hit from
/// drifting out of step with a fresh miss.
///
/// `check_file_cached` is the one file checker: ordinary diagnostics plus
/// the affine rule's, classified by the file's own mote policy (an
/// `[affine] mode = "warn"` mote reports them without failing; every
/// other mote fails). See `lang/module.mo`'s
/// `check_file_cached`/`check_module_with_scope_classified`.
#[partial]
def run_check_file (cache : ModuleInfoCache) (f : String) (rest : List String) (checked : I64) (errors : I64) (warns : I64) (opts : CheckOptions) (plan : CachePlan) (key : Option String) (batch : List (Pair String FileCheckResult)) : IO I64 :=
    match lookup_check_result f batch {
        Option.some result => run_check_result cache result rest checked errors warns opts plan key batch,
        Option.none => do {
            let checked_and_cache <- check_file_cached cache f opts.verbose;
            match checked_and_cache {
                FileCheckAndCache.mk result updated_cache =>
                    run_check_result updated_cache result rest checked errors warns opts plan key batch,
            }
        },
    }

/// Record and print one file's result. The only place a `check` result is
/// produced, replayed or not; a batched result and a per-file fallback
/// both land here, so the two paths cannot print or store differently.
#[partial]
def run_check_result (cache : ModuleInfoCache) (result : FileCheckResult) (rest : List String) (checked : I64) (errors : I64) (warns : I64) (opts : CheckOptions) (plan : CachePlan) (key : Option String) (batch : List (Pair String FileCheckResult)) : IO I64 :=
    match result {
        FileCheckResult.mk path diags warnings => do {
            let block : String := Build.check_block (Path.to_string path) diags warnings;
            // `counted` is ERRORS ONLY -- warnings neither fail
            // the file nor feed the error total, so a replayed
            // hit and a fresh miss count the same file the same
            // way. The warning count is stored beside it so the
            // summary's total survives the hit.
            let counted : I64 := List.length diags;
            println block;
            let _rec <- Build.check_maybe_write plan key counted (List.length warnings) block;
            run_check_loop cache rest (checked + 1) (errors + counted) (warns + List.length warnings) opts plan batch
        }
    }

/// Parse + typecheck each file with `lang.module.check_file_cached` — no
/// execution, no compilation. See lang/module.mo's `check_file_cached`/
/// `check_module_with_scope_classified` for what "does this file compile"
/// means today: real parse diagnostics (strict, not the lenient
/// truncate-and-succeed parser), plus every failing `def`/`type`
/// declaration's type error — other declaration kinds (use/open/
/// class/instance/struct) aren't checked yet, matching the self-hosted
/// typechecker's current coverage.
///
/// Any argument that's a directory is expanded to every `.mo` file
/// under it first (`lang.module.expand_check_paths`, recursive, via
/// `IO.list_dir`/`IO.is_dir`) — so `check init std lang examples` walks
/// the whole corpus the same way `monad-rs check --workspace` does,
/// without needing an external `find`. `verbose` (`--verbose`/`-v`)
/// prints a per-declaration progress trace as each file is checked —
/// for isolating exactly where a large file's check gets stuck, since
/// the flat diagnostic list alone doesn't say where the checker got to.
///
/// The cross-file redundancy this used to guard against — every file
/// independently reloading and reparsing prelude/init — is now removed
/// by `ModuleInfoCache` (`lang/module.mo`), threaded through every
/// `check_file_cached` call below. A separate `PreludeInitBase`,
/// prebuilt here and handed down, was accepted but never read by
/// `check_file_cached`, so building it cost ~3.7s of dead work on
/// every `check` invocation; it is gone.
/// Decide WHICH files `check` and `test` run, from the three modes the
/// two subcommands share:
///
///   * explicit paths -> exactly those (directories expanded by the
///                       caller, since `expand_check_paths` is one more
///                       I/O step neither wants inside here);
///   * `--workspace`  -> every mote in the enclosing workspace;
///   * neither        -> the mote containing the working directory, so
///                       `monad check` inside `std/` checks `std`.
///
/// `Option.none` means "nothing was asked for": no explicit paths, and
/// no `mote.toml` above. Both callers answer that with
/// `no_target_diagnostic` and exit 1 -- a bare subcommand in an
/// arbitrary directory has nothing to do, so it should say so rather
/// than sweep the filesystem, and it should NOT exit 0 while saying it.
/// Printing the whole usage screen and returning 0 (what this used to
/// do) is the shape a first-time user meets in an empty directory:
/// `mkdir game && cd game && monad check` reads as a pass on a mote that
/// does not exist yet, which is the one thing a check command must not
/// do.
///
/// `Option.some List.empty` is the other empty case and is deliberately
/// NOT folded into `Option.none`: `--workspace` was given, and no
/// `[workspace] members` was found above, so the subcommand was asked
/// to enumerate something and found nothing. The diagnostic is printed
/// here, where the flag is still in hand, and both callers turn the
/// empty list into a failing exit -- an invocation that was told to
/// cover a workspace and covered zero files is a broken invocation, not
/// a pass. (The explicit-path branch can never return `some []`, since
/// it only runs when the caller's list is non-empty.)
///
/// `verb` is the gerund the found mote is reported with ("Checking" /
/// "Testing") and `subcommand` the spelled-out name in the `--workspace`
/// diagnostic, so one helper serves both without either printing the
/// other's word.
///
/// **The mote root is what resolution keys off now, not the working
/// directory.** `lang/module.mo`'s `resolve_via_manifest` discovers the
/// manifest of the file being resolved and reads that manifest's own
/// `[dependencies.<name>] path = "..."` entries, so a mote found from
/// inside its own directory resolves its dependencies from its own
/// manifest wherever the CWD is. This used to be untrue -- resolution
/// walked a fixed directory cascade relative to the CWD, so
/// `monad test` from inside `llvm/` reported a wall of "unknown
/// variable" -- and the note that this def used to print saying so is
/// gone with the cause.
#[partial]
def resolve_target_paths (verb : String) (subcommand : String) (native_only : Bool) (files : List String) (workspace : Bool) : IO (Option (List String)) := do {
    // `List.empty`/`List.cons` are deliberately NOT used as match
    // patterns here: this file's test driver loads the whole compiler
    // closure, where `BTreeMap` and `Vec` also declare `empty`/`cons`
    // and the bare pattern names turn ambiguous.
    if Bool.not (List.is_empty files) then return (Option.some files)
    else if workspace then do {
        // The workspace root is where the `[workspace]` manifest is.
        // `Mote.discover` stops AT a virtual root (returning none,
        // since a root declares no `[mote]`), so the root is found by
        // looking for the members list directly, walking up from here.
        // The walk hands back members already joined onto the root it
        // found, which is why `--workspace` works from a subdirectory.
        let members <- find_workspace_members (Path.unsafe_dir "") 32;
        if List.is_empty members then do {
            println ("monad " ++ subcommand ++ " --workspace: no workspace manifest found (no [workspace] members above this directory)");
            return (Option.some List.empty)
        } else return (Option.some (List.map (fn (p : Path) => Path.to_string p) members))
    } else do {
        let m <- Mote.discover (Path.unsafe_dir "");
        match m {
            Option.none => return Option.none,
            Option.some manifest => do {
                // `manifest.dir` is where the manifest was found,
                // RELATIVE to the working directory -- the CWD when the
                // mote root is the working directory, which
                // `Path.unsafe_dir` spells `"."`. The roots come back as
                // `Path`s and are rendered for the directory sweep, which
                // is still string-keyed.
                let dir : Path := manifest.dir;
                let roots : List String := List.map (fn (p : Path) => Path.to_string p)
                    (if native_only then Mote.native_test_roots manifest dir else Mote.target_roots manifest dir);
                // An empty verb is the machine-readable callers' way of
                // asking for no banner (`monad fmt --check`/`--diff`).
                if Bool.not (String.is_empty verb) then
                    println (verb ++ " mote " ++ manifest.name ++ " (" ++ Path.to_string dir ++ ")")
                else do { return unit };
                return (Option.some roots)
            }
        }
    }
}

/// The message a bare subcommand prints when nothing was named and no
/// manifest was found above the working directory, paired with the exit
/// code that makes it a failure. A sibling of `resolve_target_paths`'s
/// `--workspace` arm, which prints its own reason and lets its caller
/// `return 1` for the same reason: an invocation that covered zero files
/// is a broken invocation, not a pass.
///
/// It replaces the old usage screen in the `Option.none` arms rather than
/// sitting beside it. The usage screen answers "how do I use this
/// command", which is not the question asked here -- the question is
/// "why did nothing happen", and the answer is three concrete things the
/// user can do next. Help remains reachable by asking for it
/// (`monad`, `monad --help`), where it is what was wanted.
///
/// `subcommand` appears twice so one def serves both callers: as the
/// command that did nothing ("monad check: ...") and as the command
/// whose file form is the first way out.
def no_target_diagnostic (subcommand : String) : IO I64 := do {
    println ("monad " ++ subcommand ++ ": no mote.toml above this directory and no paths given");
    println ("  hint: name a file, run this inside a mote, or pass --workspace");
    return 1
}

// ----------------------------- monad fmt -----------------------------

struct FmtRun {
    checked : I64,
    changed : I64,
    failed : I64,
}

/// `monad fmt`: canonicalize whitespace in place, or report drift.
///
/// The parser is the semantic gate. A file that does not strictly parse is
/// refused rather than reformatted, and the formatted text is parsed again
/// before it is written. `Fmt.format_source` has its own token-stream check;
/// this second gate is what guarantees the compiler accepts what we write.
///
/// `--check` and `--diff` exit 1 when anything would change (the check-mode
/// convention `monad check` uses) and never write. `--stdin` is a filter:
/// stdin to stdout, no banner and no summary, with diagnostics on stderr.
def run_fmt
    (files : List String) (check : Bool) (diff : Bool)
    (stdin_mode : Bool) (workspace : Bool) (verbose : Bool) : IO I64 := do {
    if stdin_mode then do {
        if Bool.not (List.is_empty files) || workspace then do {
            println "monad fmt: --stdin takes no paths and no --workspace";
            return 2
        } else run_fmt_stdin check diff
    } else do {
        // Machine-readable modes must not be prefixed by the mote banner.
        let verb : String := if check then "" else if diff then "" else "Formatting";
        let targets <- resolve_target_paths verb "fmt" false files workspace;
        match targets {
            Option.none => no_target_diagnostic "fmt",
            Option.some ts =>
                if List.is_empty ts then return 1
                else do {
                    let expanded : List String <- expand_check_paths ts;
                    run_fmt_files expanded check diff verbose
                },
        }
    }
}

#[partial]
def run_fmt_files (files : List String) (check : Bool) (diff : Bool) (verbose : Bool) : IO I64 := do {
    let start : FmtRun := { checked := 0, changed := 0, failed := 0 };
    let done : FmtRun <- run_fmt_loop files check diff verbose start;
    if check || diff then do {
        if I64.gt done.changed 0 then do {
            println (I64.to_string done.changed ++ " file(s) would change; " ++
                I64.to_string done.checked ++ " file(s) checked");
            return 1
        } else do {
            println (I64.to_string done.checked ++ " file(s) checked");
            return (if I64.gt done.failed 0 then 1 else 0)
        }
    } else do {
        println (I64.to_string done.checked ++ " file(s) checked, " ++
            I64.to_string done.changed ++ " changed");
        return (if I64.gt done.failed 0 then 1 else 0)
    }
}

#[partial]
def run_fmt_loop
    (files : List String) (check : Bool) (diff : Bool) (verbose : Bool)
    (st : FmtRun) : IO FmtRun := do {
    match files {
        List.empty => return st,
        List.cons path rest => do {
            let outcome <- run_fmt_file path check diff verbose;
            match outcome {
                Option.none => do {
                    let next : FmtRun := {
                        checked := I64.add st.checked 1,
                        changed := st.changed,
                        failed := I64.add st.failed 1,
                    };
                    run_fmt_loop rest check diff verbose next
                },
                Option.some changed => do {
                    let next : FmtRun := {
                        checked := I64.add st.checked 1,
                        changed := if changed then I64.add st.changed 1 else st.changed,
                        failed := st.failed,
                    };
                    run_fmt_loop rest check diff verbose next
                },
            }
        },
    }
}

/// Returns `none` on any error (already reported), `some changed` otherwise.
def run_fmt_file
    (path : String) (check : Bool) (diff : Bool) (verbose : Bool) : IO (Option Bool) := do {
    let src_opt <- read_source_reporting path;
    match src_opt {
        Option.none => return Option.none,
        Option.some src => do {
            match try_parse_decls_strict src (Option.some path) {
                Result.err rendered => do { println rendered; return Option.none },
                Result.ok _ => do {
                    match Fmt.format_source Fmt.default_config src {
                        Result.err e => do {
                            println ("error: " ++ path ++ " (byte " ++
                                I64.to_string e.offset ++ "): " ++ e.message);
                            return Option.none
                        },
                        Result.ok out => do {
                            match try_parse_decls_strict out (Option.some path) {
                                Result.err rendered => do {
                                    println ("error: " ++ path ++
                                        ": formatted output does not parse:");
                                    println rendered;
                                    return Option.none
                                },
                                Result.ok _ => do {
                                    if String.beq src out then return (Option.some false)
                                    else if check then do {
                                        println ("would reformat " ++ path);
                                        return (Option.some true)
                                    } else if diff then do {
                                        write_stdout (Diff.unified path src out);
                                        flush_stdout;
                                        return (Option.some true)
                                    } else do {
                                        let w : Result StreamError Unit <-
                                            write_file (Path.path path) out;
                                        match w {
                                            Result.err e => do {
                                                println ("error: writing " ++ path ++
                                                    ": " ++ e.message);
                                                return Option.none
                                            },
                                            Result.ok _ => do {
                                                if verbose then
                                                    println ("formatted " ++ path)
                                                else do { return unit };
                                                return (Option.some true)
                                            },
                                        }
                                    }
                                },
                            }
                        },
                    }
                },
            }
        },
    }
}

/// Read stdin to EOF. A short read (including "") is the documented EOF
/// signal for `read_stdin_exact`.
#[partial]
def read_all_stdin (acc : List String) : IO String := do {
    let chunk <- read_stdin_exact 65536;
    if I64.lt (String.length chunk) 65536
    then return (String.concat_list (List.reverse (List.cons chunk acc)))
    else read_all_stdin (List.cons chunk acc)
}

def run_fmt_stdin (check : Bool) (diff : Bool) : IO I64 := do {
    let src <- read_all_stdin List.empty;
    match try_parse_decls_strict src (Option.some "<stdin>") {
        Result.err rendered => do { write_stderr (rendered ++ "\n"); return 1 },
        Result.ok _ => do {
            match Fmt.format_source Fmt.default_config src {
                Result.err e => do {
                    write_stderr ("error: <stdin>: " ++ e.message ++ "\n");
                    return 1
                },
                Result.ok out => do {
                    match try_parse_decls_strict out (Option.some "<stdin>") {
                        Result.err rendered => do {
                            write_stderr ("error: <stdin>: formatted output does not parse:\n" ++
                                rendered ++ "\n");
                            return 1
                        },
                        Result.ok _ => do {
                            if String.beq src out then do {
                                if check || diff then return 0
                                else do { write_stdout out; flush_stdout; return 0 }
                            } else if check then do {
                                write_stderr "would reformat <stdin>\n";
                                return 1
                            } else if diff then do {
                                write_stdout (Diff.unified "<stdin>" src out);
                                flush_stdout;
                                return 1
                            } else do {
                                write_stdout out;
                                flush_stdout;
                                return 0
                            }
                        },
                    }
                },
            }
        },
    }
}

/// Whether a run may use the store at all, from BOTH switches.
///
/// `--no-cache` and `MONAD_NO_CACHE` are one decision, and the environment
/// half treats ANY non-empty value as off -- `MONAD_NO_CACHE=0` included.
/// An escape hatch that the value someone happened to write can silently
/// disarm is not an escape hatch, and the variable's whole job is to be
/// believed.
///
/// Read by `build` as well as `check`, which is why this is named for the
/// decision and not for the caller. The environment half matters more to
/// `build` than the flag does: a gate that wants the compiler to actually
/// RUN -- `tools/debug_transparency_oracle.sh` inspects the `.ll` it emits,
/// and `scripts/check-external-mote.sh`'s config 4 asserts on a linked
/// binary `build` would otherwise copy out of the store -- cannot assume
/// the tool it drives has grown `--no-cache` yet, and a gate that silently
/// replays a stored answer instead of compiling is a gate that passed
/// without testing anything. The variable is how such a caller states its
/// requirement without depending on this flag's existence.
///
/// Off means off in BOTH directions for the ARTIFACT: nothing is read from
/// the store and no entry is recorded. A caller reaching for this is
/// settling a suspicion about a stored entry; recording a new one from the
/// run it asked for as clean is the one thing it did not ask for.
///
/// The key-named IR is the one thing a hatch build still writes, and it
/// writes it INTO the store (`<target-dir>/store/<hash>.ll`), deliberately:
/// the IR filename is what `llc` records in the object it emits, so a hatch
/// build that named its IR after `-o` instead would produce bytes that could
/// not be compared with the cached build it exists to check. That write is a
/// no-op in CONTENT whenever the key is a function of everything reaching
/// the IR -- which is the property the IR filename was made key-derived for
/// -- so it is invisible today in every case where the key is complete.
/// Measured where it is not: two byte-identical toolchain roots share one
/// key but carry different absolute `!DIFile` directories
/// (`llvm_split_path`, llvm/src/ir.mo:979, takes a module's path verbatim),
/// so a hatch build through one root REWRITES the IR the other recorded.
/// The artifact is never touched, so the answer served stays correct; what
/// this note corrects is only the older claim that a hatch run writes
/// nothing at all. See `target-monad/verify/c3c4_build.sh` for the measurement and
/// the plan's resolved-toolchain-root item for the fix.
#[partial]
def cache_enabled (no_cache : Bool) : IO Bool := do {
    if no_cache then return false
    else do {
        // Ownership mode changes the emitted IR (owned allocations, drop
        // calls) and the separately compiled runtime object, so an artifact
        // must never cross modes. Disabling the cache also guarantees the
        // warn-mode refusal gate runs on a real compile: a cache hit has no
        // loaded module set to inspect.
        let own <- IO.get_env "MONAD_OWNERSHIP";
        let ownership_on : Bool := match own {
            Option.none => false,
            Option.some v =>
                let t : String := String.trim v in
                Bool.not (String.is_empty t) && Bool.not (String.beq t "0"),
        };
        if ownership_on then return false
        else do {
            // `MONAD_KERNEL=off` changes the emitted IR exactly as ownership
            // mode does: the kernel stub and its linked MLIR object are
            // replaced by the ordinary body. A cache HIT never reaches
            // `compile_file_codegen`, so the switch must also disable the
            // cache -- otherwise `monad run` (which passes no `--no-cache`)
            // could be served a kernel-on binary built a moment earlier.
            let kernel_off <- kernel_mode_off;
            if kernel_off then return false
            else do {
                let e <- IO.get_env "MONAD_NO_CACHE";
                match e {
                    Option.none => return true,
                    Option.some v => return (String.is_empty v)
                }
            }
        }
    }
}

/// Make the store directory, if there is one to make.
#[partial]
/// The plan's store root, or `.` when the plan is inactive. Every caller
/// consults `cache_plan_key`/`cache_plan_active` first, and an inactive
/// plan has no keys, so the `.` is never joined into a real entry.
def plan_root_or_cwd (plan : CachePlan) : Path :=
    match Build.cache_plan_root plan {
        Option.some root => root,
        Option.none => Path.unsafe ".",
    }

def check_store_ready (plan : CachePlan) : IO I64 := do {
    match Build.cache_plan_root plan {
        Option.some root => Build.ensure_dir root,
        Option.none => return 0,
    }
}

/// Say why the cache is off, when the reason is one a user can act on, and
/// create the store either way.
///
/// Nothing here can change an ANSWER: an inactive plan is exactly the
/// behaviour `check` had before a cache existed. So this is a diagnostic
/// and not a warning, which is why the two deliberate cases -- a
/// single-file run, and `--no-cache` -- carry no message at all, while a
/// missing digest tool or an unreadable `/proc/<pid>/exe` does. A silently
/// disabled cache on the machine that needed it is the one outcome worth
/// a line.
#[partial]
def announce_check_cache (plan : CachePlan) : IO I64 := do {
    let reason : String := Build.cache_plan_reason plan;
    if String.is_empty reason
    then check_store_ready plan
    else do {
        println ("check cache off: " ++ reason);
        check_store_ready plan
    }
}

/// Verify `mote.lock` for every target before compiling: each git
/// dependency is present in the cache and its tree still hashes to what
/// the lock records. A dependency that moved under its pin must never be
/// compiled, and the check has to run once per MOTE, not once per file.
///
/// `Option.none` is success. The first failure wins, because one stale
/// lock is not made clearer by the second.
#[partial]
def verify_locks (targets : List String) (locked : Bool) (compiler_commit : String) (seen : List String) : IO (Option String) :=
    match targets {
        List.empty => return Option.none,
        List.cons t rest => do {
            let root <- target_manifest_root t;
            match root {
                Option.none => verify_locks rest locked compiler_commit seen,
                Option.some m =>
                    if List.contains_by String.beq (Path.to_string m.dir) seen
                    then verify_locks rest locked compiler_commit seen
                    else do {
                        let skew <- Build.toolchain_skew_of_manifest m compiler_commit;
                        match skew {
                            Option.some e => return (Option.some e),
                            Option.none => do {
                                let r <- Build.verify_manifest m locked;
                                match r {
                                    Result.err e => return (Option.some e),
                                    Result.ok _ => verify_locks rest locked compiler_commit (List.cons (Path.to_string m.dir) seen)
                                }
                            },
                        }
                    }
            }
        }
    }

/// The manifest a CLI target belongs to: a directory's own, or a file's
/// nearest enclosing one.
#[partial]
def target_manifest_root (t : String) : IO (Option MoteManifest) := do {
    let is_dir <- IO.is_dir (Path.path t);
    if is_dir
    then Mote.discover (Path.unsafe_dir t)
    else Mote.discover (base_dir_path (extract_directory t))
}

/// `verify_locks` over the CLI's own targets; an empty list means "the
/// mote containing the working directory", the same default `check` has.
#[partial]
def check_locks (targets : List String) (locked : Bool) (compiler_commit : String) : IO (Option String) := do {
    let roots : List String := if List.is_empty targets then ["."] else targets;
    verify_locks roots locked compiler_commit List.empty
}

/// The check verb: verify the lock for every target first, then check.
#[partial]
def run_check (files : List String) (opts : CheckOptions) : IO I64 := do {
    let locks <- check_locks files opts.locked build_commit;
    match locks {
        Option.some e => do { println ("error: " ++ e); return 1 },
        Option.none => run_check_body files opts
    }
}

#[partial]
def run_check_body (files : List String) (opts : CheckOptions) : IO I64 := do {
    let targets <- resolve_target_paths "Checking" "check" false files opts.workspace;
    match targets {
        // Empty only from `--workspace` with no workspace manifest --
        // see `resolve_target_paths`, which has already printed why.
        // Failing rather than "0 file(s) checked" is the point: a
        // `--workspace` run that checked nothing did not pass.
        Option.some ts => if List.is_empty ts then return 1
        else do {
            let expanded : List String <- expand_check_paths ts;
            // One target directory for the whole run, resolved from the
            // working directory rather than per file: every file in a
            // workspace resolves to the same one anyway, and resolving it
            // once is what keeps a `--workspace` run over eleven motes
            // from writing eleven partial stores.
            let target_dir <- target_dir_flagged opts.target_dir;
            let requested <- cache_enabled opts.no_cache;
            // `--verbose` disables the cache outright rather than
            // bypassing hits: its trace is a record of what the checker
            // DID, and a replayed entry has no trace to show. A cache
            // that silently suppressed the trace it was asked for would
            // be worse than a slow one.
            //
            // The affine rule is part of the cached result now, so there
            // is no flag to exclude from the key: the file's own
            // `[affine] mode` lives in `mote.toml`, which the input hash
            // already covers.
            let plan <- Build.check_plan expanded target_dir (requested && Bool.not opts.verbose);
            let _prep <- announce_check_cache plan;
            let misses <- planned_misses plan expanded;
            let batch_enabled <- check_batch_enabled;
            let batch <-
                if batch_enabled && Bool.not (List.is_empty misses)
                then check_files_cached module_info_cache_empty misses opts.verbose
                else IO.pure (empty_batch module_info_cache_empty);
            run_check_loop batch.cache expanded 0 0 0 opts plan batch.results
        },
        // Nothing named, inside no mote: say why, and fail. The usage
        // screen with its exit 0 was the behaviour before any of this existed,
        // and it is exactly the bug -- see `no_target_diagnostic`.
        Option.none => no_target_diagnostic "check"
    }
}

/// The target directory a management verb should act on, resolved exactly
/// the way a build resolves it -- all four tiers of
/// `Build.resolve_target_dir` -- from the working directory.
///
/// `--target-dir` is the flag form of the highest tier, and it earns its
/// place on THESE verbs more than anywhere else: inspecting or reclaiming a
/// store without changing into the tree that owns it is most of the reason
/// to have them. An empty flag leaves the other three tiers to decide,
/// which is what `build` and `check` do.
///
/// `Mote.discover_config_target_dir`, not `Mote.discover`: the config is the
/// tool's, so the walk has no mote boundary to stop at -- and a store owned
/// by a virtual workspace root would otherwise be invisible from inside it.
/// `Build.target_dir_at` makes the same choice for the same reason.
#[partial]
def target_dir_flagged (flag : String) : IO Path := do {
    let d <- Mote.discover_config_target_dir (Path.unsafe_dir "");
    Build.target_dir_of flag d ""
}

/// `monad clean [--all]`: drop the output directories under `<target-dir>`,
/// or the whole directory with `--all`.
///
/// It takes no paths, on purpose. "Which files were built" is `gc`'s
/// question and it needs an answer; "where did the build put things" is
/// this one's and it does not.
#[partial]
def run_clean (all : Bool) (target_dir_flag : String) : IO I64 := do {
    let target_dir <- target_dir_flagged target_dir_flag;
    Build.clean_run target_dir all
}

/// `monad gc [<path>...]`: reclaim what the named files cannot reach.
///
/// Resolution mirrors `run_check`'s, step for step -- the same
/// `resolve_target_paths`, the same `expand_check_paths`, the same
/// directory-vs-file rules -- and it has to, because the reachable set this
/// deletes everything else in favour of is derived from exactly those
/// files. A `gc` that resolved a DIFFERENT set than `check` caches would
/// delete live entries.
#[partial]
def run_gc (files : List String) (workspace : Bool) (apply : Bool) (target_dir_flag : String) : IO I64 := do {
    let targets <- resolve_target_paths "Collecting garbage from" "gc" false files workspace;
    match targets {
        // Empty only from `--workspace` with no workspace manifest, which
        // `resolve_target_paths` has already explained. Failing rather than
        // letting `Build.gc_run` refuse is not redundant: the refusal would
        // be correct and the message here is the one that names the cause.
        Option.some ts => if List.is_empty ts then return 1
        else do {
            let expanded : List String <- expand_check_paths ts;
            let target_dir <- target_dir_flagged target_dir_flag;
            let native <- TargetSpec.native;
            // Every target a build can key under, not just this machine's:
            // `native.triple` alone would make `gc` classify every cross-built
            // artifact as unreachable and remove it.
            Build.gc_run expanded target_dir (TargetSpec.keep_triples native.triple) apply
        },
        Option.none => no_target_diagnostic "gc"
    }
}

/// `monad store ls|verify`: what the store holds.
///
/// The two subcommands share `Build.entry_views`, so they cannot disagree
/// about what an entry IS; what differs is only what they do with it --
/// `ls` prints every entry, `verify` prints the failures and exits non-zero
/// on any. Neither derives a key; see `Build.store_verify` for what that
/// bounding is and why.
#[partial]
def run_store (sub : String) (target_dir_flag : String) : IO I64 := do {
    let target_dir <- target_dir_flagged target_dir_flag;
    if String.beq sub "ls" then Build.store_ls target_dir
    else if String.beq sub "verify" then Build.store_verify target_dir
    else do {
        println ("monad store: unknown subcommand `" ++ sub ++ "`");
        println "  usage: monad store ls|verify [--target-dir <dir>]";
        return 1
    }
}

/// A `monad test <path>...` subcommand mirroring `monad-rs test`: for
/// each resolved file, discover its own `#[test]` defs, compile a
/// native driver binary (`lang.codegen.test_driver`'s
/// `compile_loaded_modules_to_test_ir` — the same discover → synthesize
/// → compile pipeline `compile_file`'s own `compile` command's
/// `link_ir` already links and runs single programs with, reused here
/// per test file), and RUN it — the driver binary's own `println`
/// PASS/FAIL-per-test + summary line streams straight to inherited
/// stdout (`exec_cmd`'s own `std::process::Command::status()` inherits
/// stdio by default, `rust/core/src/core_native.rs`), the same way
/// `lang.codegen.test_driver`'s own doc comment describes.
///
/// Any argument that's a directory is expanded to every `.mo` file
/// under it first (`expand_check_paths`, the same helper `check` uses)
/// — this is what makes `monad test lang/` (a directory) actually work,
/// unlike calling `compile_loaded_modules_to_test_ir` directly, which
/// is scoped to a single already-loaded file.
///
/// A file with no `#[test]`s is reported as `SKIP`, not `FAIL` — not a
/// real problem with that file. A file that defines its own top-level
/// `main` alongside its tests runs normally: the driver renames that
/// `main` out of its way (`rename_user_main`, test_driver.mo).
///
/// Counts are per TEST, not per file, matching the Rust runner. Each
/// driver binary reports its own failure count through a per-binary
/// RESULT FILE (`__MONAD_TEST__ <failed>`, written by the driver just
/// before it returns and read back here) -- a channel with no ceiling,
/// unlike the exit code it replaces, which is 8 bits and wraps past 255
/// failures (that ceiling is what used to refuse
/// `lang/src/parser.mo`, at 288 tests). The exit code is still written
/// by the driver for a human running the binary by hand, but is never
/// trusted here: a missing or unparseable result file means the driver
/// died before finishing, and is classified as a crash.
/// Decide WHICH files `monad test` runs (`resolve_target_paths`, the
/// dispatcher `check` shares), then run them.
///
/// Outside any mote and with no paths, it says why and exits 1
/// (`no_target_diagnostic`) -- a bare `monad test` in an arbitrary
/// directory has nothing to run, so it should say so rather than sweep
/// the filesystem, and it should not report success for having run
/// nothing.
///
/// Note that a mote-enumerating run covers only directories that ARE
/// motes: `examples/` has no manifest, so its 19 files are reached by
/// naming them (or by CI's own explicit sweep), not by `--workspace`.
///
/// `jobs` is `--jobs/-j`: how many files' compile-link-run tails may be
/// in flight at once (see `run_test_loop`'s window). `1` is the serial
/// runner; the default (4) comes from the `test` dispatch in `main`.
#[partial]
def run_test_paths (files : List String) (workspace : Bool) (out_dir : String) (verbose : Bool) (jobs : I64) (target_dir_flag : String) (no_cache : Bool) : IO I64 := do {
    let targets <- resolve_target_paths "Testing" "test" true files workspace;
    match targets {
        // Empty only from `--workspace` with no workspace manifest --
        // see `resolve_target_paths`, which has already printed why.
        // `return 1` rather than reaching `run_test`'s own empty-list
        // "No tests found": same exit code, without a second line
        // saying the same thing.
        Option.some ts => if List.is_empty ts then return 1
        else run_test ts out_dir verbose jobs target_dir_flag no_cache
            (List.is_empty files || workspace),
        // Nothing named, inside no mote: say why, and fail -- see
        // `no_target_diagnostic`.
        Option.none => no_target_diagnostic "test"
    }
}

/// Walk up looking for a manifest with `[workspace] members`, returning
/// its expanded member directories. Bounded the same way `Mote.discover`
/// is, and for the same reason: the walk is string surgery on a path.
#[partial]
def find_workspace_members (dir : Path) (depth : I64) : IO (List Path) := do {
    if I64.lt depth 1 then do { return List.empty }
    else do {
        let here : List Path <- Mote.workspace_members dir;
        // Same bare-pattern ambiguity as `run_test_paths` -- `List.is_empty`
        // instead of matching on the constructors.
        if List.is_empty here then
            match Mote.dir_above dir {
                Option.none => do { return List.empty },
                Option.some p => find_workspace_members p (depth - 1),
            }
        else do { return here }
    }
}

/// A manifest lookup cache for `drop_web_only_bins`: `Pair dir manifest`.
def web_bin_cache_find (dir : String) (cache : List (Pair String (Option MoteManifest)))
    : Option (Option MoteManifest) :=
    match cache {
        List.empty => Option.none,
        List.cons entry rest =>
            match entry {
                Pair.pair key m =>
                    if String.beq dir key then Option.some m else web_bin_cache_find dir rest,
            },
    }

/// Drop files a mote declares as a `[[bin]]` target while its
/// `[mote] targets` exclude the native profile. Cached per directory.
#[partial]
def drop_web_only_bins (files : List String)
    (cache : List (Pair String (Option MoteManifest))) : IO (List String) :=
    match files {
        List.empty => IO.pure List.empty,
        List.cons f rest => do {
            let dir := extract_directory f;
            let found : Pair (Option MoteManifest) (List (Pair String (Option MoteManifest))) <-
                match web_bin_cache_find dir cache {
                    Option.some m => IO.pure (Pair.pair m cache),
                    Option.none => do {
                        let m <- Mote.discover (Path.unsafe_dir dir);
                        IO.pure (Pair.pair m (List.cons (Pair.pair dir m) cache))
                    },
                };
            match found {
                Pair.pair m next_cache => drop_bin_tail f rest m next_cache,
            }
        }
    }

/// `drop_web_only_bins`'s per-file tail, split out so the `match` arm above
/// is a single expression: multi-statement `let`/`let <-` bodies inside a
/// match arm inside a do block are the shape the parser does not accept.
#[partial]
def drop_bin_tail (f : String) (rest : List String) (m : Option MoteManifest)
    (next_cache : List (Pair String (Option MoteManifest))) : IO (List String) := do {
    let keep : Bool :=
        match m {
            Option.none => true,
            Option.some man => Bool.not (Mote.web_only_bin_file man f),
        };
    let kept <- drop_web_only_bins rest next_cache;
    if keep then IO.pure (List.cons f kept) else IO.pure kept
}

#[partial]
def run_test (files : List String) (out_dir : String) (verbose : Bool) (jobs : I64) (target_dir_flag : String) (no_cache : Bool) (target_aware : Bool) : IO I64 := do {
    let expanded_all : List String <- expand_check_paths files;
    let expanded : List String <- if target_aware
        then drop_web_only_bins expanded_all List.empty
        else IO.pure expanded_all;
    let total_files : I64 := List.length expanded;
    // The driver cache (Phase 2c). `--verbose` disables it for the same
    // reason it disables the check cache: the trace is a record of what
    // the run DID, and a hit skips the compile stages it would print.
    let requested <- cache_enabled no_cache;
    let native <- TargetSpec.native;
    // RESOLVED, exactly as `run_check_body` resolves its own: the flag
    // arrives EMPTY when `--target-dir` was not given, and an empty root
    // is not "no store" -- `Build.entry_root_named "" "test"` is the
    // ABSOLUTE `/test`, which on a read-only root (CI's) fails every entry
    // write and on any other root writes outside the checkout. Measured:
    // `monad test motes/clap motes/monadup` in CI, `mkdir: cannot create
    // directory '/test': Read-only file system`.
    let target_dir <- target_dir_flagged target_dir_flag;
    let plan <- Build.test_plan expanded target_dir native.triple (requested && Bool.not verbose);
    let _announced <- announce_test_cache plan;
    run_test_loop { files := expanded, out_dir := out_dir, bin_idx := 0, tests_passed := 0, tests_failed := 0, files_failed := 0, skipped := 0, file_idx := 0, total_files := total_files, verbose := verbose, jobs := jobs, cache := module_info_cache_empty, pending := List.empty, plan := plan }
}

/// Say why the driver cache is off, when it is off for a reason the user
/// did not ask for -- the same rule `announce_check_cache` applies, and
/// the reason `run_test` now prints one: an inactive plan is otherwise
/// invisible, and "no entries were written" is not a diagnosis.
#[partial]
def announce_test_cache (plan : CachePlan) : IO I64 := do {
    let reason : String := Build.cache_plan_reason plan;
    if String.is_empty reason
    then return 0
    else do {
        println ("test cache: " ++ reason);
        return 0
    }
}

// --- The `--jobs` parallel test runner --------------------------------------
//
// The per-file work splits into two halves with very different shapes. The
// GATE half (elaborate + typecheck, in `run_test_loop` below) reads and
// extends the whole-run `ModuleInfoCache`, so it stays in the parent: one
// serial cache stays warm for every file, while a fiber that extended its
// own private copy would only be re-doing another fiber's elaboration. The
// TAIL half (driver IR codegen, `emit_module`, `link_ir`'s three llc/clang
// subprocesses, running the driver) touches nothing plan -- every path it
// writes is `bin_idx`-unique and every value it reads is the file's own
// immutable `loaded` closure -- so THAT half is what `--jobs` overlaps:
// `forkIO` starts it on its own thread, and the parent awaits the OLDEST
// in-flight tail (FIFO, so the window is bounded and the lines stay in file
// order), prints its verdict lines, and folds its counters.
//
// Every runner-authored line -- headers, SKIP/FAIL, the totals -- therefore
// comes out in file order at any `--jobs`; only the drivers' own stdout
// interleaves. A gate verdict (a file that never reached its tail) prints
// when its gate runs, which can precede an OLDER file's tail verdict -- the
// lines are grouped per file either way, and no sweep grep depends on the
// interleaving.
//
// `--jobs 1` is the off switch and is exactly the serial runner the window
// replaces: one tail in flight, awaited before the next file's gate runs.
// Under the Rust host `forkIO` is deferred to `await_fiber`
// (core_native.rs's "Rust Host Status" note), so an interpreted `monad-rs`
// run of the runner is correct at any `--jobs` -- the tails just never
// overlap there. The `--verbose` Bench spans report WALL time per phase, so
// with tails in flight they overlap and their sums exceed the run's wall;
// they are per-file attribution, not a serial phase table.

/// The per-file verdict, phrased as data rather than as a printed line, so
/// a tail can hand it back and the PARENT does the printing -- keeping every
/// runner-authored line in file order however many tails are in flight.
/// `tests_outcome` is a driver that ran and reported; the other two are the
/// file-level outcomes that move `skipped`/`files_failed`.
pub type TestFileOutcome {
    tests_outcome (total : I64) (failed : I64),
    skip_outcome (reason : String),
    fail_outcome (reason : String),
}

/// One in-flight test tail. `file` lives here rather than on the fiber's
/// result because the parent already knows it, and a `Fiber` handle is
/// opaque -- there is nothing else to read off it.
pub struct PendingTestFile {
    fiber : Fiber TestFileOutcome,
    file : String,
}

/// The four counters `run_test_loop` threads, as one value: a fiber's
/// outcome is folded wherever the fiber is awaited, and one struct hands
/// that fold to a helper instead of re-threading four parameters.
pub struct TestFold {
    tests_passed : I64,
    tests_failed : I64,
    files_failed : I64,
    skipped : I64,
}

/// What `await_head` gives back: the counters with the awaited file's
/// outcome folded in, and the tails still in flight behind it.
pub struct FoldAndRest {
    fold : TestFold,
    rest : List PendingTestFile,
}

/// The colored per-file FAIL line, spelled once. Byte-identical to the FAIL
/// lines the serial runner printed inline, so the sweep's `^FAIL ` greps
/// cannot tell the runners apart.
def test_fail_line (f : String) (reason : String) : String :=
    "[31mFAIL  " ++ f ++ " (" ++ reason ++ ")[0m"

/// Print a file's outcome line (when it has one) and fold its counters.
/// The SKIP/FAIL lines are the same ones the serial runner printed inline.
#[partial]
def fold_outcome (f : String) (o : TestFileOutcome) (acc : TestFold) : IO TestFold := do {
    match o {
        TestFileOutcome.tests_outcome total failed => do {
            let out : TestFold := { acc with tests_passed := acc.tests_passed + (total - failed), tests_failed := acc.tests_failed + failed };
            return out
        },
        TestFileOutcome.skip_outcome reason => do {
            println ("SKIP  " ++ f ++ " (" ++ reason ++ ")");
            let out : TestFold := { acc with skipped := acc.skipped + 1 };
            return out
        },
        TestFileOutcome.fail_outcome reason => do {
            println (test_fail_line f reason);
            let out : TestFold := { acc with files_failed := acc.files_failed + 1 };
            return out
        },
    }
}

/// A tail fiber's outcome; a fiber with no result fails its file.
def fiber_outcome (r : Result FiberError TestFileOutcome) : TestFileOutcome :=
    match r {
        Result.ok o => o,
        Result.err e => TestFileOutcome.fail_outcome (FiberError.message e),
    }

/// Await the OLDEST pending tail and fold its outcome. The `--jobs` window
/// is held open by calling this before the next fork; the drain at the end
/// of the file list is the same call in a loop.
#[partial]
def await_head (pending : List PendingTestFile) (acc : TestFold) : IO FoldAndRest := do {
    match pending {
        List.cons p rest => do {
            let r <- await_fiber p.fiber;
            let acc2 <- fold_outcome p.file (fiber_outcome r) acc;
            let out : FoldAndRest := { fold := acc2, rest := rest };
            return out
        },
        List.empty => do {
            let out : FoldAndRest := { fold := acc, rest := List.empty };
            return out
        },
    }
}

/// Await every pending tail, oldest first, so the drain's verdict lines come
/// out in file order too.
#[partial]
def await_pending (pending : List PendingTestFile) (acc : TestFold) : IO TestFold := do {
    let fr <- await_head pending acc;
    match fr.rest {
        List.empty => do { return fr.fold },
        List.cons _ _ => await_pending fr.rest fr.fold,
    }
}

/// One file's post-gate tail: codegen the driver IR, link it, run it, and
/// read its result file. This is the serial runner's old
/// `run_test_loop_codegen` body, returning its verdict as a
/// `TestFileOutcome` instead of printing and recursing, so it can run on a
/// fiber under `--jobs` (or inline; the loop awaits it either way, and
/// under the Rust host `forkIO`'s defer-to-await makes those the same
/// thing).
///
/// The outcome classification is unchanged from the serial runner:
///   SKIP  the IR compile reports the file has no `#[test]` defs at all
///         (`is_no_tests_error`, matched by full equality -- an instance
///         error starts with the same `no `);
///   FAIL  any other IR compile error, a non-zero `link_ir` (its own
///         message went to the console), or a driver that died (a negative
///         `exec_cmd` status, or a missing/unparseable/over-total result
///         file).
/// The driver's authoritative report is its result FILE, not its exit
/// code: it writes `__MONAD_TEST__ <failed>` to `result_path` right before
/// returning, `result_path` is `bin_idx`-unique and the out dir is
/// pid-unique, so a driver that dies before writing leaves either no file
/// or its OWN missing one -- never a sibling's count.
#[partial]
def run_test_file_tail (f : String) (loaded : LoadedModules) (out_dir : String) (bin_idx : I64) (verbose : Bool) (plan : CachePlan) : IO TestFileOutcome := do {
    let key : Option String := Build.cache_plan_key plan f;
    let root : Path := plan_root_or_cwd plan;
    let cached <- Build.test_cached_ready root key;
    if cached
    then Build.test_tail_cached root key
    else Build.test_tail_build f loaded out_dir bin_idx verbose plan
}

/// A HIT: run the driver the store already holds.
///
/// The store's binary is the whole saving -- codegen, `llc` and the three
/// clang invocations are skipped -- but it is RUN, not replayed. Its
/// report path is compiled in and key-derived
/// (`Build.test_entry_report`), so it writes where this run reads.
#[partial]
def Build.test_tail_cached (root : Path) (key : Option String) : IO TestFileOutcome :=
    match key {
        Option.none => return (TestFileOutcome.fail_outcome "test cache: no key"),
        Option.some k => do {
            let total <- Build.test_entry_count_read root k;
            match total {
                // Unreachable in practice -- readiness reads the same leaf
                // -- but a count that vanished between the two reads is a
                // miss, not a wrong denominator.
                Option.none => return (TestFileOutcome.fail_outcome "test cache: no count"),
                Option.some n => do {
                    let bin_path : Path := Build.test_entry_bin root k;
                    let exit_code <- exec_cmd (Path.to_string bin_path) [];
                    let report : Result StreamError String <- read_file (Build.test_entry_report root k);
                    Build.test_tail_report n exit_code report
                }
            }
        }
    }

/// A MISS: compile, link and run, storing the binary when the plan gave
/// this file a key.
///
/// With a key the link target IS the entry directory, so a successful run
/// leaves the entry in place for the next invocation; without one it is
/// the pid-scoped scratch directory, exactly as before this cache existed.
#[partial]
def Build.test_tail_build (f : String) (loaded : LoadedModules) (out_dir : String) (bin_idx : I64) (verbose : Bool) (plan : CachePlan) : IO TestFileOutcome := do {
    let native <- TargetSpec.native;
    let key : Option String := Build.cache_plan_key plan f;
    let root : Path := plan_root_or_cwd plan;
    let dir : String := Build.test_tail_dir out_dir root key;
    let name : String := Build.test_tail_bin_name bin_idx key;
    let result_path : String := Build.test_tail_report_path out_dir root bin_idx key;
    let _prepared <- Build.test_tail_prepare root key;
    let t_ir : I64 <- Bench.now;
    let ir_res <- compile_loaded_modules_to_test_ir loaded result_path native.triple;
    if verbose then do {
        Bench.report_since "test: ir" t_ir;
        return unit
    } else return unit;
    match ir_res {
        Result.err e =>
            // Two outcomes, not three, exactly as before: no-`#[test]`s is
            // a SKIP, every other IR failure is a FAIL -- a file that
            // genuinely stopped compiling must not pass CI silently as a
            // skip (`skipped` affects no exit code).
            if is_no_tests_error e then do { return (TestFileOutcome.skip_outcome (CodegenError.render e)) }
            else do { return (TestFileOutcome.fail_outcome (CodegenError.render e)) },
        Result.ok ir_result => do {
            let total : I64 := ir_result.total_tests;
            let t_emit : I64 <- Bench.now;
            let ir_text := emit_module ir_result.mod_;
            if verbose then do {
                Bench.report_since "test: emit" t_emit;
                return unit
            } else return unit;
            // The mote's `[link] libs` travel with the loaded set exactly
            // as on the compile path: the set holds the TEST file's own
            // module, so `collect_link_libs` discovers this file's mote
            // the same way and a test calling an `#[extern "c"]` binding
            // whose symbol lives in a declared library gets the same
            // `-l<name>` at link instead of an `undefined reference`.
            let link_libs : List String <- collect_link_libs (get_loaded_all loaded);
            let link_pkgs : List String <- collect_link_pkgs (get_loaded_all loaded);
            let runtime_src : String <- resolve_runtime_src (extract_directory f);
            // `link_ir` reports its own llc / clang runtime.c / clang link
            // spans under `--verbose`, so the tail does not re-time them.
            let link_result <- link_ir { crate := CrateType.bin, runtime_c := runtime_src,
                ir_text := ir_text,
                ir_path := resolve_ir_path Option.none (Path.path dir) (Path.path name),
                output_dir := (Path.path dir),
                output_name := (Path.path name),
                link_libs := link_libs, link_pkgs := link_pkgs,
                export_syms := List.empty,
                extra_objects := List.empty,
                cuda := false, amd := false,
                compiler_commit := build_commit,
                verbose := verbose, spec := native };
            if not (link_result == 0) then do { return (TestFileOutcome.fail_outcome "compilation failed") }
            else do {
                let _recorded <- Build.test_tail_record_count root key total;
                // The link's intermediates (`<name>.o`, `<name>_runtime.o`)
                // are not part of the entry: `bin` and `bin.ll` are what a
                // hit runs and what `store verify` checks.
                let _clean <- Build.test_tail_drop_objects dir name;
                let bin_path := dir ++ "/" ++ name;
                let t_run : I64 <- Bench.now;
                let exit_code <- exec_cmd bin_path [];
                if verbose then do {
                    Bench.report_since "test: run" t_run;
                    return unit
                } else return unit;
                let report : Result StreamError String <- read_file (Path.path result_path);
                Build.test_tail_report total exit_code report
            }
        }
    }
}

/// Where a driver is linked: the entry directory when the file has a key,
/// the caller's scratch directory when it does not.
def Build.test_tail_dir (out_dir : String) (root : Path) (key : Option String) : String :=
    match key {
        Option.none => out_dir,
        Option.some k => Path.to_string (Build.test_entry_dir root k)
    }

/// The driver's file name. Keyed entries use one fixed name because the
/// directory is already unique; the scratch path keeps `bin_idx` so
/// concurrent tails cannot collide.
def Build.test_tail_bin_name (bin_idx : I64) (key : Option String) : String :=
    match key {
        Option.none => "monad_test_bin_" ++ I64.to_string bin_idx,
        Option.some _ => "bin"
    }

def Build.test_tail_report_path (out_dir : String) (root : Path) (bin_idx : I64) (key : Option String) : String :=
    match key {
        Option.none => out_dir ++ "/monad_test_result_" ++ I64.to_string bin_idx ++ ".txt",
        Option.some k => Path.to_string (Build.test_entry_report root k)
    }

/// Remove the link's object files from the entry directory.
#[partial]
def Build.test_tail_drop_objects (dir : String) (name : String) : IO I64 :=
    exec_cmd "rm" ["-f", dir ++ "/" ++ name ++ ".o", dir ++ "/" ++ name ++ "_runtime.o"]

/// Record the file's test count in its entry, so a later hit knows the
/// denominator its driver's report cannot supply.
#[partial]
def Build.test_tail_record_count (root : Path) (key : Option String) (total : I64) : IO I64 :=
    match key {
        Option.none => IO.pure 0,
        Option.some k => Build.test_entry_count_write root k total
    }

#[partial]
def Build.test_tail_prepare (root : Path) (key : Option String) : IO I64 :=
    match key {
        Option.none => IO.pure 0,
        Option.some k => Build.test_entry_prepare root k
    }

/// The verdict both paths share, once the driver has run and its report
/// has been read.
///
/// `total` is the file's own test count, and both paths have one: a miss
/// counts it out of the IR it just compiled, and a hit reads the `count`
/// leaf the miss recorded (`Build.test_entry_count_read`) -- that leaf
/// exists because the driver's report carries only the FAILED count.
///
/// The `total = 0` arm is a fallback, unreachable while every test file has
/// at least one test (a file with none is refused earlier): with no
/// denominator to bound `failed` against, it trusts the parse and the exit
/// status rather than declaring every non-empty report garbage. A cached
/// driver that reports a failure therefore still fails, which is the
/// property that matters: the cache stores the BINARY, never a verdict.
#[partial]
def Build.test_tail_report (total : I64) (exit_code : I64) (report : Result StreamError String) : IO TestFileOutcome := do {
    let parsed : Option I64 := driver_report_parsed report;
    let usable : Bool := match parsed {
        Option.some failed => if I64.beq total 0 then true else Bool.not (I64.gt failed total),
        Option.none => false,
    };
    let bad : Bool := I64.lt exit_code 0 || Bool.not usable;
    if bad then do { return (TestFileOutcome.fail_outcome ("driver exited " ++ I64.to_string exit_code ++ driver_report_note report)) }
    else do {
        let failed : I64 := match parsed {
            Option.some f2 => f2,
            Option.none => 0,
        };
        let count : I64 := if I64.beq total 0 then failed else total;
        return (TestFileOutcome.tests_outcome count failed)
    }
}

/// `tests_passed`/`tests_failed` count individual TESTS across all files;
/// `files_failed` counts files whose driver never produced usable results
/// (compile failure, or a driver that died), and `skipped` counts files
/// that had no runnable tests to begin with. The three are kept apart
/// deliberately: a file that failed to compile contributed no test results
/// either way, so folding it into the per-test totals would invent results
/// that do not exist.
///
/// `bin_idx` names each compiled test binary uniquely
/// (`monad_test_bin_<N>` in `out_dir`). It is bumped per FORKED tail rather
/// than per linked binary: uniqueness is the only invariant the binary and
/// result-file paths need, and a pre-assigned index is what makes the
/// `--jobs` window safe -- no two in-flight tails can share a name, because
/// the parent hands each its own before it starts.
///
/// `cache` is the same whole-run `ModuleInfoCache` `run_check_loop`
/// threads: every file in one `test` invocation shares most of its
/// dependency closure (prelude/init at minimum, plus whatever `std`/
/// `lang` modules the files have in common), and without the cache each
/// file re-read and re-parsed all of it from disk. Measured on a 5-file
/// `check` run over `lang/`, the same cache serves 69 of 92 dependency
/// loads (75%) from an earlier file's work. It is threaded by the GATE
/// only; a tail never loads anything (it is handed the loaded set), which
/// is what makes the tails safe to run concurrently.
///
/// `pending` is the in-flight tail window, oldest first; `jobs` bounds it
/// (`--jobs/-j`, default 4; `1` is the serial runner). A full window is
/// opened by awaiting the OLDEST tail before the next file's gate runs, so
/// verdict lines come out in file order at every `jobs`.
#[partial]
def run_test_loop (files : List String) (out_dir : String) (bin_idx : I64) (tests_passed : I64) (tests_failed : I64) (files_failed : I64) (skipped : I64) (file_idx : I64) (total_files : I64) (verbose : Bool) (jobs : I64) (cache : ModuleInfoCache) (pending : List PendingTestFile) (plan : CachePlan) : IO I64 :=
    match files {
        List.empty => do {
            // Drain whatever is still in flight, oldest first, so the last
            // files' verdicts print before the summary the fold feeds.
            let start : TestFold := { tests_passed := tests_passed, tests_failed := tests_failed, files_failed := files_failed, skipped := skipped };
            let fold : TestFold <- await_pending pending start;
            // A file that failed to compile is one entry on the FAILED
            // side of this ratio: it contributed no runnable test, but
            // leaving it out let an all-compile-failures run print
            // `No tests found` -- indistinguishable from a corpus with
            // no #[test]s at all, which is the ambiguity
            // check-monad-tests.sh's `shard_verdict` used to have to
            // disentangle by hand.
            let total_tests := fold.tests_passed + fold.tests_failed + fold.files_failed;
            // `No tests found` + a failing exit, matching the Rust
            // runner: a sweep that silently found nothing is a broken
            // invocation, not a pass. Under the definition above this
            // fires only when no file produced tests AND none failed to
            // compile -- a compile-broken sweep belongs on the ratio.
            if I64.beq total_tests 0 then do {
                println "No tests found";
                return 1
            } else do {
                let color : String := if I64.gt fold.tests_failed 0 || I64.gt fold.files_failed 0 then "[31m" else "[32m";
                println (color ++ I64.to_string fold.tests_passed ++ "/" ++ I64.to_string total_tests ++ " total tests passed" ++ "[0m");
                // Skips are reported separately rather than folded into
                // the ratio above -- a skipped file contributed no tests
                // to either side of it, and hiding that in a denominator
                // would misreport both. A compile failure is the opposite
                // case: the file DID fail this run's work, so it counts.
                if I64.gt fold.skipped 0 then
                    println (I64.to_string fold.skipped ++ " file(s) skipped (no tests)")
                else do { return unit };
                // Same whole-run cache visibility `run_check_loop` prints --
                // `hits` counts dependency loads served from an earlier
                // file's own load in this same run.
                if verbose then
                    match cache {
                        ModuleInfoCache.mk _ hits misses =>
                            println ("module cache: " ++ I64.to_string hits ++ " hit(s), " ++ I64.to_string misses ++ " miss(es)")
                    }
                else do { return unit };
                return (if I64.gt fold.tests_failed 0 || I64.gt fold.files_failed 0 then 1 else 0)
            }
        },
        List.cons f rest => do {
            if not (I64.lt (List.length pending) jobs) then do {
                // Window full: await the oldest tail, fold its outcome, and
                // try THIS file again with the window opened. The retry
                // (rather than falling through) keeps the gate's code below
                // in one place. `jobs >= 1` means a full window is never
                // empty, so `await_head`'s `List.empty` arm cannot fire
                // here.
                let acc : TestFold := { tests_passed := tests_passed, tests_failed := tests_failed, files_failed := files_failed, skipped := skipped };
                let fr <- await_head pending acc;
                run_test_loop { files := files, out_dir := out_dir, bin_idx := bin_idx, tests_passed := fr.fold.tests_passed, tests_failed := fr.fold.tests_failed, files_failed := fr.fold.files_failed, skipped := fr.fold.skipped, file_idx := file_idx, total_files := total_files, verbose := verbose, jobs := jobs, cache := cache, pending := fr.rest, plan := plan }
            } else do {
                // The per-file header goes out BEFORE the typecheck gate,
                // so a file that ends up skipped still shows which file it
                // was.
                println ("[33m[" ++ I64.to_string (file_idx + 1) ++ "/" ++ I64.to_string total_files ++ "] Testing " ++ f ++ "...[0m");
                // Stage 3 gate (see `compile_file`'s own identical doc
                // comment for the full rationale, including `check_deps`):
                // a file whose own decls don't type-check cleanly is
                // reported `SKIP`, not `FAIL` -- matching the existing
                // "no #[test]s" SKIP convention just below (a pre-existing
                // problem with the file, not a new test failure this run
                // introduced).
                let t_elab : I64 <- Bench.now;
                let ec <- elaborate_loaded_modules_cached f false cache verbose;
                if verbose then do {
                    Bench.report_since "test: elaborate" t_elab;
                    return unit
                } else return unit;
                // `out_cache`, not `cache`: this file's load extended it,
                // and every later file in the run needs the extended one.
                let out_cache : ModuleInfoCache := ec.cache;
                match ec.elaborated {
                    Result.err e => do {
                        // A file that will not even load is a FAILURE, not
                        // a skip -- same reasoning as the driver-compile
                        // classification below, one gate earlier. Counting
                        // it as `skipped` (which affects no exit code) is
                        // what let broken files pass CI silently.
                        println (test_fail_line f e);
                        run_test_loop { files := rest, out_dir := out_dir, bin_idx := bin_idx, tests_passed := tests_passed, tests_failed := tests_failed, files_failed := files_failed + 1, skipped := skipped, file_idx := file_idx + 1, total_files := total_files, verbose := verbose, jobs := jobs, cache := out_cache, pending := pending, plan := plan }
                    },
                    Result.ok em =>
                        do {
                            let empty_locs : LocalScope := { vars := List.empty, parent := Option.none };
                            let t_check : I64 <- Bench.now;
                            let target_decls : List Decl := Checked.decls_to_decls em.target_decls;
                            let checked <- check_module_with_scope_path em.scope target_decls empty_locs f verbose;
                            if verbose then do {
                                Bench.report_since "test: check" t_check;
                                return unit
                            } else return unit;
                            let _shown <- print_diagnostics (CheckDiagnostics.warnings checked);
                            let diags : List String := CheckDiagnostics.errors checked;
                            match diags {
                                List.cons _ _ => do {
                                    print_diagnostics diags;
                                    // Also a FAILURE, not a skip: the
                                    // diagnostics were already printed,
                                    // and a file whose tests cannot even
                                    // be type-checked has run nothing.
                                    println (test_fail_line f "does not typecheck");
                                    run_test_loop { files := rest, out_dir := out_dir, bin_idx := bin_idx, tests_passed := tests_passed, tests_failed := tests_failed, files_failed := files_failed + 1, skipped := skipped, file_idx := file_idx + 1, total_files := total_files, verbose := verbose, jobs := jobs, cache := out_cache, pending := pending, plan := plan }
                                },
                                List.empty => do {
                                    // The gate passed: fork the tail on its
                                    // own fiber and keep walking. Under the
                                    // Rust host `forkIO` defers the body to
                                    // `await_fiber`, so an interpreted run
                                    // is exactly the serial order; on the
                                    // compiled runtime the tail overlaps the
                                    // next file's gate up to `jobs` deep.
                                    let act : Unit -> IO TestFileOutcome := fn (_ : Unit) => run_test_file_tail f em.loaded out_dir bin_idx verbose plan;
                                    let fiber <- forkIO act;
                                    let entry : PendingTestFile := { fiber := fiber, file := f };
                                    let pending2 : List PendingTestFile := List.append pending (List.cons entry List.empty);
                                    run_test_loop { files := rest, out_dir := out_dir, bin_idx := bin_idx + 1, tests_passed := tests_passed, tests_failed := tests_failed, files_failed := files_failed, skipped := skipped, file_idx := file_idx + 1, total_files := total_files, verbose := verbose, jobs := jobs, cache := out_cache, pending := pending2, plan := plan }
                                },
                            }
                        },
                }
            }
        }
    }

/// Current main entrypoint of self hosted compiler
/// The process entry point: parse argv with the clap spec, decode it into a
/// `Command`, and dispatch. Help/version print and exit 0; a usage error
/// prints `error: ...` plus usage and exits 2.
def main (args : List String) : IO I64 :=
    Command.parse_and_run build_commit args Command.dispatch

def Command.dispatch (cmd : Command) : IO I64 :=
    match cmd {
        Command.build file name verbose debug release no_cache no_kernel_cache locked
            target_dir bin target crate_type gpu_chip offline output => do {
            let _ignored : Bool := offline;
            let path : String := Option.get_or_default "." file;
            // `--crate-type` decides the PRODUCT, so it is parsed before
            // anything is resolved: a typo (`--crate-type dylib`) is then a
            // usage error rather than a silently-ignored flag that produces
            // the wrong artifact. Absent means `bin`, which is what every
            // invocation meant before this flag existed.
            let crate_result : Result String CrateType :=
                match crate_type {
                    Option.none => Result.ok CrateType.bin,
                    Option.some s => CrateType.parse s,
                };
            // An explicit `--output` wins over the legacy positional name;
            // `"source"` is the sentinel `build_target` reads as "keep the
            // default name".
            let out_name : String := match output {
                Option.some o => o,
                Option.none => match name {
                    Option.some n => n,
                    Option.none => "source",
                },
            };
            // Resolved HERE rather than in the parser: it needs IO to probe
            // the toolchain. An empty name is this machine, and a name this
            // compiler does not know is still taken verbatim (see
            // `TargetSpec.resolve`); `--print-targets` is what answers "can
            // this toolchain build that?".
            let resolved <- TargetSpec.resolve (Option.get_or_default "" target);
            match resolved {
                Result.err m => do {
                    println m;
                    return 1
                },
                Result.ok spec =>
                    match crate_result {
                        Result.err m => do { println m; return 1 },
                        Result.ok crate => do {
                            build_target path out_name (Option.get_or_default "" bin) verbose
                                (if debug then true else Bool.not release)
                                no_cache no_kernel_cache locked (Option.get_or_default "" target_dir) spec
                                gpu_chip crate
                        },
                    }
            }
        },
        Command.install file output bin verbose no_cache target => do {
            let path : String := Option.get_or_default "." file;
            let out_name : String := Option.get_or_default "source" output;
            let resolved <- TargetSpec.resolve (Option.get_or_default "" target);
            match resolved {
                Result.err m => do {
                    println m;
                    return 1
                },
                Result.ok spec => do {
                    install_target path out_name (Option.get_or_default "" bin) verbose no_cache spec
                },
            }
        },
        Command.run file args verbose debug release => do {
            run_file file verbose (if debug then true else Bool.not release) args
        },
        Command.script name args verbose debug release no_cache workspace watch list target_dir mote => do {
            run_script (Option.get_or_default "" name) verbose
                (if debug then true else Bool.not release) no_cache
                (Option.get_or_default "" target_dir) list workspace watch
                (Option.get_or_default "" mote) args
        },
        Command.asset { name, list, dry_run, force, verify, target_dir, mote } => do {
            run_asset (Option.get_or_default "" name) list dry_run force verify
                (Option.get_or_default "" target_dir) (Option.get_or_default "" mote)
        },
        Command.eval file verbose => do {
            eval_file file verbose
        },
        Command.repl => do {
            repl_main
        },
        Command.pretty file => do {
            // Prints the TARGET FILE's own declarations, pretty-printed
            // back to source text via `lang.pretty.show_decls`. Only
            // `file`'s own decls are shown (not its transitive `use`
            // dependencies), matching `ModuleInfo.decl_list`'s existing
            // "this module's own decls only" convention (see
            // `lang/codegen/test_driver.mo`'s `discover_test_defs` for the
            // same convention elsewhere) — so this loads just the ONE
            // target module (`load_module_with_info`, no dependency walk
            // at all) rather than `load_file_modules`'s full transitive
            // closure (prelude/init/everything), which this command used
            // to pay for in full only to discard all of it but the
            // target's own decls.
            let base_dir : String := extract_directory file;
            let module_name : String := module_name_from_path file;
            let mp : ModulePath := ModulePath.mk [Identifier.id module_name];
            let module_opt <- load_module_with_info base_dir mp;
            match module_opt {
                Option.some mi => do {
                    let decls : List Decl := module_decls_of mi;
                    println (show_decls decls);
                    return 0
                },
                Option.none => do {
                    println ("Failed to parse " ++ file);
                    return 1
                }
            }
        },
        Command.fmt files check diff stdin_mode workspace verbose =>
            run_fmt files check diff stdin_mode workspace verbose,
        Command.check files verbose workspace no_cache locked target_dir offline => do {
            let _ignored : Bool := offline;
            let opts : CheckOptions := {
                verbose := verbose,
                workspace := workspace,
                no_cache := no_cache,
                locked := locked,
                target_dir := Option.get_or_default "" target_dir,
            };
            run_check files opts
        },
        Command.test files verbose workspace locked no_cache target_dir jobs offline => do {
            let _ignored : Bool := offline;
            // The parallel runner is ON by default; a value below 1 is
            // clamped to 1 (`--jobs 0` reads as "no parallelism").
            let jobs_n : I64 := match jobs {
                Option.none => 4,
                Option.some n => if I64.lt n 1 then 1 else n,
            };
            let locks <- check_locks files locked build_commit;
            match locks {
                Option.some e => do { println ("error: " ++ e); return 1 },
                Option.none => run_test_paths files workspace (Path.to_string default_output_dir) verbose jobs_n
                    (Option.get_or_default "" target_dir) no_cache
            }
        },
        Command.clean all target_dir => do {
            run_clean all (Option.get_or_default "" target_dir)
        },
        Command.gc files workspace apply target_dir => do {
            run_gc files workspace apply (Option.get_or_default "" target_dir)
        },
        Command.store sub target_dir => do {
            run_store sub (Option.get_or_default "" target_dir)
        },
        Command.fetch dir offline => do {
            Build.fetch_run (Option.get_or_default "." dir) FetchMode.fetch offline
        },
        Command.update dir offline => do {
            Build.fetch_run (Option.get_or_default "." dir) FetchMode.update offline
        },
        // The two feature-gated subcommands. Both ARMS stay (the spec is one
        // declaration and the help text must not depend on the build), but
        // the body each reaches for is only there when its feature is, so
        // the arm has to say which build it is in rather than fail to
        // compile. `unavailable_subcommand` is that message; nothing else in
        // the dispatch changes.
        Command.doc motes output include_private => do {
            run_doc motes (Option.get_or_default "target/docs" output) include_private
        },
        // A field pattern, not eight positional binders: `Command`'s variants
        // have NAMED parameters, so a positional pattern four fields wide is
        // the `AGENTS.md` style-rule-2 violation (`scripts/style_metrics.py`'s
        // `wide_positional_pattern_violation`). The names are also the same
        // ones `cli/src/cli.mo` declares, so the two lists can be read against
        // each other.
        Command.lint { files, workspace, quiet, deny, allow, list_rules, verbose } =>
            run_lint files workspace quiet deny allow list_rules verbose,
        Command.kernels { file, verbose, probe_dir, gpu_dir } =>
            run_kernels file verbose probe_dir gpu_dir,
        // A field pattern for the same reason as `Command.lint` above: the
        // variant's parameters are NAMED, so a four-wide positional pattern is
        // the style ratchet's `wide_positional_pattern_violation`.
        //
        // The arm itself is unguarded and the two `run_contract_cmd` defs below
        // carry the gate, exactly as `Command.doc`/`Command.lint` do: the spec is
        // one declaration and the help text must not depend on the build, so an
        // arm that vanished without its feature would be a non-exhaustive match.
        Command.contract { path, artifact, expect, explain } =>
            run_contract_cmd path (contract_source_of artifact) expect explain,
        Command.print_targets => run_print_targets,
        Command.lsp => run_lsp,
        Command.version => do {
            println build_commit;
            return 0
        },
        Command.help => do {
            println (Command.help_text build_commit);
            return 0
        }
    }

/// `monad kernels`: one line per `#[kernel]` -- its MLIR signature, C ABI
/// and verdict -- then each diagnostic that keeps it an ordinary function.
/// Diagnostic only: nothing is compiled, and a kernel that is not ready is
/// not an error (exit 0); a program that fails to load is (exit 1).
///
/// `--probe-dir DIR` additionally writes `<stem>.probe.mlir` for every ready
/// kernel: the kernel's own function plus a zero-argument `<stem>__probe`
/// the CPU runner can execute (`codegen/src/kernel/probe.mo`). Those files
/// are lowered by `mlir-opt` and fed to `mlir-runner` by
/// `scripts/check-mlir-probes.sh`; this command only renders them.
#[partial]
def run_kernels
    (path : String) (verbose : Bool) (probe_dir : Option String) (gpu_dir : Option String)
    : IO I64 := do {
    let resolved <- resolve_build_input path "" "kernels";
    match resolved {
        Result.err msg => do { println msg; return 1 },
        Result.ok input => do {
            let res <- load_file_modules input.src verbose;
            match res {
                Result.err e => do { println ("error: " ++ e); return 1 },
                Result.ok loaded => do {
                    let plans <- plan_loaded_kernels loaded verbose;
                    match plans {
                        Result.err e => do { println ("error: " ++ CodegenError.render e); return 1 },
                        Result.ok ps => do {
                            print_kernel_plans verbose ps;
                            write_kernel_probes probe_dir ps;
                            write_kernel_gpus gpu_dir ps;
                            return 0
                        },
                    }
                },
            }
        },
    }
}

/// Whether `monad contract` reads a saved text file or a `.so`.
///
/// UNGATED and duplicated here rather than reusing `contract_cmd.Source`: this is
/// the one thing the dispatch arm needs from the gated module, and a four-line
/// local type keeps the arm identical in both builds (the gate then lives only on
/// the two `run_contract_cmd` defs, which is the shape `run_doc`/`run_lint` use).
type ContractSource {
    contract_source_text,
    contract_source_artifact,
}

def contract_source_of (artifact : Bool) : ContractSource :=
    if artifact then ContractSource.contract_source_artifact
    else ContractSource.contract_source_text

/// With the `contract` feature: hand off to the module that owns the work.
#[cfg {feature := "contract"}]
def run_contract_cmd (path : String) (source : ContractSource) (expect : Option String)
    (explain : Bool) : IO I64 :=
    run path (Source.of_flag (contract_source_is_artifact source)) expect explain

/// `ContractSource`'s artifact flag, back as the `Bool` `Source.of_flag` takes.
def contract_source_is_artifact (s : ContractSource) : Bool := match s {
    ContractSource.contract_source_artifact => true,
    ContractSource.contract_source_text => false,
}

/// WITHOUT the feature there is no `contract_cmd` module, so the answer is the
/// same message the other gated subcommands give. `Pair`-packing the arguments
/// keeps this def's shape identical to the gated twin, so the arm above compiles
/// the same either way.
#[cfg [not {feature := "contract"}]]
def run_contract_cmd (path : String) (source : ContractSource) (expect : Option String)
    (explain : Bool) : IO I64 := do {
    let _ignored : Pair (String) (Pair ContractSource (Pair (Option String) Bool)) :=
        Pair.pair path (Pair.pair source (Pair.pair expect explain));
    unavailable_subcommand "contract" "contract"
}

def write_kernel_probes (dir : Option String) (plans : List KernelPlan) : IO Unit := match dir {
    Option.none => IO.pure Unit.unit,
    Option.some d => write_kernel_probes_go d plans,
}

#[partial]
def write_kernel_probes_go (dir : String) (plans : List KernelPlan) : IO Unit := match plans {
    List.empty => IO.pure Unit.unit,
    List.cons p rest => do {
        let _ <- write_one_probe dir p;
        write_kernel_probes_go dir rest
    },
}

/// One kernel's probe, or a line saying why there is none. A probe that cannot
/// be built is a skip, not an error: the runner assertions are a verification
/// extra, and a kernel with an `f64` result or a rank-2 buffer is simply not
/// one the runner can print.
def write_one_probe (dir : String) (p : KernelPlan) : IO Unit :=
    if KernelPlan.ready p then
        match probe_module (file_stem p.name) p.shape p.text {
            Option.none =>
                probe_skip p.name "no runner probe for this kernel's shape",
            Option.some m => write_probe_file dir (file_stem p.name) m,
        }
    else probe_skip p.name "kernel is not ready"

def probe_skip (name : String) (reason : String) : IO Unit :=
    println (String.concat_all ["probe skipped for '", name, "': ", reason])

def write_probe_file (dir : String) (stem : String) (m : ProbeModule) : IO Unit :=
    match Path.of dir {
        Result.err _ =>
            println (String.concat_all
                ["probe skipped for '", stem, "': the probe directory is empty"]),
        Result.ok root => do {
            let path : Path := Path.child_under root (String.concat stem ".probe.mlir");
            let _mk <- mkdir_parent path;
            let _w <- IO.write_file path m.text;
            IO.pure Unit.unit
        },
    }

/// Write a GPU module per ready, GPU-ready kernel when `--gpu-dir` was given.
/// The text is the `gpu.module` + host launch pair; `scripts/check-mlir-ptx.sh`
/// lowers it through the NVVM pipeline. Nothing here links.
def write_kernel_gpus (dir : Option String) (plans : List KernelPlan) : IO Unit := match dir {
    Option.none => IO.pure Unit.unit,
    Option.some d => write_kernel_gpus_go d plans,
}

#[partial]
def write_kernel_gpus_go (dir : String) (plans : List KernelPlan) : IO Unit := match plans {
    List.empty => IO.pure Unit.unit,
    List.cons p rest => do {
        let _ <- write_one_gpu dir p;
        write_kernel_gpus_go dir rest
    },
}

def write_one_gpu (dir : String) (p : KernelPlan) : IO Unit :=
    if KernelPlan.ready p then write_gpu_ready dir p
    else println (String.concat_all ["gpu skipped for '", p.name, "': kernel is not ready"])

def write_gpu_ready (dir : String) (p : KernelPlan) : IO Unit :=
    let g : GpuKernel := render_gpu_kernel p.shape p.extract in
    if String.is_empty g.text then gpu_skip_diags p.name g.diagnostics
    else write_gpu_file dir g.stem g.text

#[partial]
def gpu_skip_diags (name : String) (diags : List KernelDiagnostic) : IO Unit := match diags {
    List.empty => IO.pure Unit.unit,
    List.cons d rest => do {
        println (String.concat_all ["gpu skipped for '", name, "': ", KernelDiagnostic.render d]);
        gpu_skip_diags name rest
    },
}

def write_gpu_file (dir : String) (stem : String) (text : String) : IO Unit :=
    match Path.of dir {
        Result.err _ =>
            println (String.concat_all
                ["gpu skipped for '", stem, "': the gpu directory is empty"]),
        Result.ok root => do {
            let path : Path := Path.child_under root (String.concat stem ".gpu.mlir");
            let _mk <- mkdir_parent path;
            let _w <- IO.write_file path text;
            IO.pure Unit.unit
        },
    }

#[partial]
def print_kernel_plans (verbose : Bool) (plans : List KernelPlan) : IO Unit := match plans {
    List.empty => IO.pure Unit.unit,
    List.cons p rest => do {
        println (KernelPlan.describe p);
        print_kernel_diagnostics p.diagnostics;
        print_kernel_detail verbose p;
        print_kernel_plans verbose rest
    },
}

/// `-v`: the extracted body `scalar.mo` lowered, and the `.mlir` it produced.
#[partial]
def print_kernel_detail (verbose : Bool) (p : KernelPlan) : IO Unit :=
    if verbose then println (String.concat_all ["    body: ", show_term p.extract.body, "\n", p.text])
    else IO.pure Unit.unit

#[partial]
def print_kernel_diagnostics (diags : List KernelDiagnostic) : IO Unit := match diags {
    List.empty => IO.pure Unit.unit,
    List.cons d rest => do {
        println ("    " ++ KernelDiagnostic.render d);
        print_kernel_diagnostics rest
    },
}

/// The message a subcommand prints when the binary was built without the
/// feature that implements it. One def so the two gated arms cannot word it
/// differently, and so the text lives beside the gates rather than inside a
/// `match`.
def unavailable_subcommand (name : String) (feature : String) : IO I64 := do {
    IO.write_stderr (String.concat_all [
        "monad: this binary was built without the `", feature, "` feature, so `monad ",
        name, "` is unavailable\n",
        "hint: rebuild without `MONAD_FEATURES=\"not cli/", feature, "\"` (or with `cli/default`), which is what\n",
        "      supplies it -- see cli/mote.toml's [features]",
    ]);
    return 2
}

/// `monad lsp`, gated on the `lsp` feature. Without it `lsp::server` is not
/// loaded at all, so the honest answer is "this build has no editor server"
/// rather than a link error.
#[cfg {feature := "lsp"}]
def run_lsp : IO I64 := lsp_serve

#[cfg [not {feature := "lsp"}]]
def run_lsp : IO I64 := unavailable_subcommand "lsp" "lsp"

/// `monad doc`: an API reference for the named mote directories, written
/// under `--output`. The work is docgen's (`DocGen.build`), so the CLI and
/// the standalone `docgen` binary cannot diverge on what a page shows.
///
/// With no motes named, the enclosing mote's directory is documented -- the
/// same default `check` and `test` take, so `monad doc` inside a mote does
/// the obvious thing.
/// `monad lint`: run the linter over the named files (or the enclosing
/// mote), re-level findings from `--deny`/`--allow`, and answer an exit code.
///
/// THE FILE SET is whatever `resolve_target_paths` + `expand_check_paths`
/// returns -- the same pair `check`, `test` and `fmt` use -- so `--workspace`
/// and the "no mote.toml above this directory" diagnostic behave identically
/// here and there.
///
/// The linter's own work is `linter::lint_source`, which parses with the
/// compiler's front end; this arm owns the argument plumbing, the printing
/// and the exit code, and nothing else.
#[cfg {feature := "linter"}]
def run_lint
    (files : List String) (workspace : Bool) (quiet : Bool)
    (deny : Option String) (allow : Option String) (list_rules : Bool) (verbose : Bool) : IO I64 := do {
    if list_rules then do {
        print_lint_rules;
        return 0
    } else do {
        let targets <- resolve_target_paths "Linting" "lint" false files workspace;
        match targets {
            Option.none => no_target_diagnostic "lint",
            Option.some ts =>
                if List.is_empty ts then return 1
                else do {
                    let expanded : List String <- expand_check_paths ts;
                    let config : LintConfig := lint_config_of deny allow;
                    let results <- lint_paths expanded config verbose List.empty;
                    if quiet then do { return (lint_exit config results) }
                    else do {
                        let _u <- lint_report config results;
                        return (lint_exit config results)
                    }
                },
        }
    }
}

/// The rule registry, for `--list-rules`. A registry a user cannot enumerate
/// is one they cannot `--deny`.
///
/// The STRINGS come from the library (`linter::rule_lines`), not from a
/// rendering here: this arm and the standalone `monad-lint` each used to
/// format the list themselves, and they had already drifted -- the standalone
/// printed `name<TAB>level` and this printed the bare name, from the same
/// registry. Keeping one definition is the whole reason the work lives in a
/// library the two entry points share.
#[cfg {feature := "linter"}]
def print_lint_rules : IO Unit := do {
    let _u <- lint_print_rule_lines rule_lines;
    return unit
}

#[partial]
#[cfg {feature := "linter"}]
def lint_print_rule_lines (ls : List String) : IO Unit := do {
    match ls {
        List.empty => do { return unit },
        List.cons line rest => do {
            let _p : Unit <- println line;
            lint_print_rule_lines rest
        },
    }
}

/// `--deny`/`--allow`, comma- or space-separated, so a caller can name
/// several without repeating the flag.
#[cfg {feature := "linter"}]
def lint_config_of (deny : Option String) (allow : Option String) : LintConfig :=
    LintConfig.with_denied (split_names deny) (LintConfig.with_allowed (split_names allow) LintConfig.empty)

#[cfg {feature := "linter"}]
def split_names (o : Option String) : List String :=
    match o {
        Option.none => List.empty,
        Option.some s => lint_split s 0 0 (String.length s) List.empty,
    }

#[terminating]
#[cfg {feature := "linter"}]
def lint_split (s : String) (i : I64) (from : I64) (n : I64) (acc : List String) : List String :=
    if I64.lt i n
    then
        if lint_is_sep (String.get s i)
        then lint_split s (I64.add i 1) (I64.add i 1) n (lint_push s from i acc)
        else lint_split s (I64.add i 1) from n acc
    else List.reverse (lint_push s from n acc)

#[cfg {feature := "linter"}]
def lint_is_sep (b : Option U8) : Bool :=
    match b {
        Option.some c =>
            let x : I64 := U8.to_i64 c in
            I64.beq x 44 || I64.beq x 32 || I64.beq x 10 || I64.beq x 9,
        Option.none => false,
    }

#[cfg {feature := "linter"}]
def lint_push (s : String) (from : I64) (stop : I64) (acc : List String) : List String :=
    if I64.lt from stop then List.cons (String.slice s from (I64.sub stop from)) acc else acc

#[partial]
#[cfg {feature := "linter"}]
def lint_paths (paths : List String) (config : LintConfig) (verbose : Bool) (acc : List LintResult)
    : IO (List LintResult) := do {
    match paths {
        List.empty => do { return List.reverse acc },
        List.cons p rest => do {
            if verbose then do { let _u <- println ("linting " ++ p); return unit } else do { return unit };
            let read <- IO.read_file (Path.path p);
            match read {
                Result.err e => do {
                    IO.write_stderr (String.concat_all ["monad lint: ", p, ": ", e.message, "\n"]);
                    lint_paths rest config verbose acc
                },
                Result.ok src => do {
                    let r : LintResult := lint_source p src config;
                    lint_paths rest config verbose (List.cons r acc)
                },
            }
        },
    }
}

#[partial]
#[cfg {feature := "linter"}]
def lint_report (config : LintConfig) (results : List LintResult) : IO Unit := do {
    match results {
        List.empty => do { return unit },
        List.cons r rest => do {
            let _u <- lint_report_one config r;
            lint_report config rest
        },
    }
}

#[cfg {feature := "linter"}]
def lint_report_one (config : LintConfig) (r : LintResult) : IO Unit := do {
    match lint_result_parse_error r {
        Option.some msg => do {
            IO.write_stderr (String.concat_all ["error: ", msg, "\n"]);
            return unit
        },
        Option.none => do {
            let _u <- lint_print_diags config (lint_result_diagnostics r);
            return unit
        },
    }
}

#[partial]
#[cfg {feature := "linter"}]
def lint_print_diags (config : LintConfig) (ds : List LintDiagnostic) : IO Unit := do {
    match ds {
        List.empty => do { return unit },
        List.cons d rest => do {
            let _p : Unit <- println (render_lint (lint_level config d) d);
            lint_print_diags config rest
        },
    }
}

/// A finding's level, from the LIBRARY's one definition. This arm and
/// `monad-lint` each used to carry their own copy of this lookup -- the same
/// duplication that let their `--list-rules` output drift -- so the re-leveling
/// rule now lives in exactly one place (`linter::rule_level`).
#[cfg {feature := "linter"}]
def lint_level (config : LintConfig) (d : LintDiagnostic) : LintLevel :=
    rule_level config d

#[cfg {feature := "linter"}]
def lint_exit (config : LintConfig) (results : List LintResult) : I64 :=
    exit_code_of config results

/// Without the feature the subcommand still PARSES (the spec is one
/// declaration and the help text must not depend on the build), so the arm
/// says which build this is.
///
/// The parameters go UNUSED, which is fine for a function: the affine rule
/// counts uses of a VALUE in a body, and a binder that is never mentioned is
/// not a use. (An earlier version of this arm threaded all seven into a
/// `lint_args_ignored` conjunction to satisfy a suspected unused-parameter
/// warning; there is no such warning, and the conjunction produced a `Bool`
/// that nothing read.)
#[cfg [not {feature := "linter"}]]
def run_lint
    (files : List String) (workspace : Bool) (quiet : Bool)
    (deny : Option String) (allow : Option String) (list_rules : Bool) (verbose : Bool) : IO I64 :=
    unavailable_subcommand "lint" "linter"

/// docgen's entry point, gated on the `doc` feature. `Result` rather than
/// the `IO (Result ...)` shape `DocGen.build` has, so the two arms below
/// agree and the caller's `match` reads the same whether the generator is
/// in this build or not.
#[cfg {feature := "doc"}]
def doc_build (dirs : List String) (out : String) (include_private : Bool)
    : IO (Result String I64) := DocGen.build dirs out include_private

/// Without the feature there is no generator, so the answer is an error the
/// caller already knows how to render -- the same path a generator failure
/// takes, which keeps `run_doc` one function.
#[cfg [not {feature := "doc"}]]
def doc_build (dirs : List String) (out : String) (include_private : Bool)
    : IO (Result String I64) := do {
    let _ignored : Pair (List String) (Pair String Bool) := Pair.pair dirs (Pair.pair out include_private);
    return (Result.err "this binary was built without the `doc` feature (see cli/mote.toml's [features])")
}

def run_doc (motes : List String) (out : String) (include_private : Bool) : IO I64 := do {
    let dirs : List String := if List.is_empty motes then ["."] else motes;
    let wrote <- doc_build dirs out include_private;
    match wrote {
        Result.err e => do {
            IO.write_stderr (String.concat "monad doc: " (String.concat e "\n"));
            return 1
        },
        Result.ok n => do {
            println (String.concat "monad doc: wrote "
                (String.concat (I64.to_string n) (String.concat " files under " out)));
            return 0
        },
    }
}

/// `monad print-targets`. The tabulated targets, each marked when this llc
/// cannot build for it; then this machine's own target (what no `--target`
/// means); then llc's whole registered architecture list, which is what
/// `--target` is validated against.
#[partial]
def run_print_targets : IO I64 := do {
    let archs <- TargetSpec.registered_archs;
    let native <- TargetSpec.native;
    println "Targets this compiler has a measured spelling for:";
    println (TargetSpec.describe_all archs TargetSpec.known_targets);
    println (String.concat "This machine: " (String.concat native.triple "  (what no --target builds for)"));
    println "Architectures this llc registers (--target accepts any target built on one):";
    println (TargetSpec.arch_line archs);
    return 0
}
