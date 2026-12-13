/// External-tool glue: LLVM IR text -> object file -> linked binary.
///
/// This lived twice -- `link_ir` in the compiler's CLI and an inlined copy
/// of the same llc/clang/link sequence in the codegen e2e harness, which
/// had already drifted (different flags, no build-commit define). It is one
/// implementation here, in the `llvm` mote, because none of it knows
/// anything about Monad terms: it is the LLVM toolchain seen from outside.
///
/// The runtime C file is a PARAMETER, never a literal. The `runtime` mote
/// owns that path (`Runtime.c_path`) and depends on this one, so baking it
/// in here would invert the dependency -- and it was previously copied into
/// four call sites, each of which had to be found and fixed by hand when
/// the file moved.

open IO {println}
use std::process {exec_cmd, Proc.capture}
use std::stream {StreamError}
use std::bench {Bench.now, Bench.report_since}
use std::log {fail_line, ok_line, stage}
use lib::target {TargetSpec, TargetPlan, TargetKind, CrateType}

/// `llc -filetype=obj`, for the machine this compiler is running on.
///
/// A sibling-function wrapper rather than a required argument, for the same
/// reason `compile_db_decls_ir` gives: the codegen e2e harnesses that call
/// this build and immediately run a binary, so a target is not a thing any
/// of them has. A native spec is flag-free, so this buys argv stability, not
/// portability: the module header is still `emit.mo`'s x86_64 literal.
#[partial]
pub def compile_ir_to_obj (ir_path : Path) (obj_path : Path) : IO I64 := do {
    let native <- TargetSpec.native;
    compile_ir_to_obj_with native ir_path obj_path
}

/// The optimization level every llc and clang invocation uses unless the
/// caller supplies one. `MONAD_OPT_LEVEL` overrides it (see
/// `link_opt_level`); the default matches llc's own historical `-O2`, so a
/// build's generated code is no worse than before, while the runtime (which
/// clang compiled at `-O0`) now matches it.
def default_opt_level : String := "2"

/// `-O<level>` for a validated level.
def opt_flag (level : String) : List String := List.cons ("-O" ++ level) List.empty

/// Is `level` one of the optimization levels llc/clang accept? Only these
/// are ever spliced into an argv, so `MONAD_OPT_LEVEL` cannot inject flags.
def opt_level_ok (level : String) : Bool :=
    Bool.or (String.beq level "0")
        (Bool.or (String.beq level "1")
            (Bool.or (String.beq level "2")
                (Bool.or (String.beq level "3")
                    (Bool.or (String.beq level "s") (String.beq level "z")))))

/// The level a build should use: `$MONAD_OPT_LEVEL` when set, otherwise
/// `default_opt_level`. An invalid value is an error rather than a silent
/// fallback, because the level changes the binary and the cache key.
pub def link_opt_level : IO (Result String String) := do {
    let v <- IO.get_env "MONAD_OPT_LEVEL";
    match v {
        Option.none => return (Result.ok default_opt_level),
        Option.some s =>
            let want : String := String.trim s in
            if String.is_empty want then return (Result.ok default_opt_level)
            else if opt_level_ok want then return (Result.ok want)
            else
                return
                    (Result.err
                        ("invalid MONAD_OPT_LEVEL '" ++ want
                            ++ "': expected 0, 1, 2, 3, s or z")),
    }
}

/// `llc -filetype=obj` for `target` at `level`. Returns llc's exit code.
///
/// The target supplies `-mtriple` only when llc's spelling differs from the
/// module header's (`llvm/src/target.mo`), so a native build's argv is
/// byte-for-byte what it was before targets existed and only a cross build's
/// changes.
pub def compile_ir_to_obj_at (level : String) (target : TargetSpec) (ir_path : Path) (obj_path : Path) : IO I64 := do {
    exec_cmd "llc" (List.append ["-filetype=obj"] (List.append (List.append (opt_flag level) (TargetSpec.llc_argv target))
        [Path.to_string ir_path, "-o", Path.to_string obj_path]))
}

/// `compile_ir_to_obj_at` at the default level (the test harnesses' entry).
#[partial]
pub def compile_ir_to_obj_with (target : TargetSpec) (ir_path : Path) (obj_path : Path) : IO I64 :=
    compile_ir_to_obj_at default_opt_level target ir_path obj_path

/// `cuda_shim.c` beside the runtime source. Every staged layout keeps the
/// two together (`scripts/stage-mote-sources.sh` copies `runtime/src`
/// wholesale and `nix/monad.nix`'s source filter takes every `.c` under
/// `runtime`), so a sibling is the honest lookup -- and `Path.parent`
/// preserves the CWD-relative spelling `resolve_runtime_src` deliberately
/// returns.
def shim_source (runtime_c : Path) : Option Path := shim_source_for "cuda_shim.c" runtime_c

/// The shim source for a given FILE NAME, beside the runtime source.
///
/// Phase 7 A4: there are two shims, `cuda_shim.c` and `rocm_shim.c`, in the same
/// directory. They are separate files rather than one file with a vendor `#if`
/// because they `dlopen` different libraries and call different symbol families
/// -- and because linking the AMD one into an NVIDIA build (or the reverse)
/// would be a `dlopen` of a library the target machine does not have.
def shim_source_for (file : String) (runtime_c : Path) : Option Path :=
    match Path.parent runtime_c {
        Option.none => Option.none,
        Option.some dir => Option.some (Path.child_under dir file),
    }

/// `clang -c` on the runtime at `level`. `extra_flags` carries anything the
/// caller wants defined at compile time (the build-commit define, `-v`).
///
/// The optimization level is not decoration: every allocation, GC helper and
/// string/number native lives in this file, so an unoptimized runtime slows
/// every compiled program. `llc` and the runtime now share one level
/// (`link_opt_level`), where clang previously compiled the runtime at `-O0`
/// no matter the build profile.
///
/// `-pthread` is not decoration: the runtime is a THREADED Boehm build
/// (`GC_THREADS` at the head of runtime/src/runtime.c) and its fiber
/// objects are real OS threads, so the compile needs `_REENTRANT` set for
/// the system headers and the link needs the threads library. On a glibc
/// 2.34+ system the symbols live in libc and the link would happen to
/// succeed without it, which is exactly why it is spelled out.
pub def compile_runtime_obj_at (level : String) (runtime_c : Path) (extra_flags : List String) (obj_path : Path) : IO I64 := do {
    let inc <- darwin_gc_flag "-I" "includedir";
    exec_cmd "clang" (List.append (List.append (opt_flag level) ["-pthread", "-c", Path.to_string runtime_c])
        (List.append inc (List.append extra_flags ["-o", Path.to_string obj_path])))
}

/// `compile_runtime_obj_at` at the default level.
pub def compile_runtime_obj (runtime_c : Path) (extra_flags : List String) (obj_path : Path) : IO I64 :=
    compile_runtime_obj_at default_opt_level runtime_c extra_flags obj_path

/// `compile_runtime_obj_for` at `level`: the native arm is the same compile,
/// the wasm arms use wasi-sdk's clang and the plan's target/sysroot and
/// platform define, with no `-pthread` and no Boehm include.
pub def compile_runtime_obj_for_at (level : String) (plan : TargetPlan) (runtime_c : Path) (extra_flags : List String) (obj_path : Path) : IO I64 := do {
    match plan.kind {
        TargetKind.native => compile_runtime_obj_at level runtime_c extra_flags obj_path,
        // Byte-identical to the `_` arm ON PURPOSE: a mingw cc already emits
        // PE for `-c`, so the plan's defines are the whole difference from a
        // native compile. It is written out rather than folded in because the
        // `-c` step is where a cross link goes wrong without saying so -- a
        // HOST cc producing an ELF runtime object here links against llc's PE
        // program object and dies with `error: 0-bit reloc in dll` on every
        // `.pdata`/`.xdata` entry, which names neither the target nor the
        // cause. Spelling the arm out makes the next reader look at it.
        TargetKind.windows => exec_cmd plan.clang (List.append (List.append (opt_flag level) ["-c", Path.to_string runtime_c])
            (List.append plan.compile_flags (List.append plan.runtime_defines (List.append extra_flags ["-o", Path.to_string obj_path])))),
        _ => exec_cmd plan.clang (List.append (List.append (opt_flag level) ["-c", Path.to_string runtime_c])
            (List.append plan.compile_flags (List.append plan.runtime_defines (List.append extra_flags ["-o", Path.to_string obj_path])))),
    }
}

/// `compile_runtime_obj_for_at` at the default level (the test harnesses'
/// entry).
#[partial]
pub def compile_runtime_obj_for (plan : TargetPlan) (runtime_c : Path) (extra_flags : List String) (obj_path : Path) : IO I64 :=
    compile_runtime_obj_for_at default_opt_level plan runtime_c extra_flags obj_path

/// Link objects into an executable. Boehm GC is linked statically when
/// the static archive (`libgc.a`) is available: on Linux via
/// `-Wl,-Bstatic -lgc -Wl,-Bdynamic` (the linker searches its `-L` paths
/// for the `.a`, then switches back to dynamic for user libraries that
/// follow in `extra_flags`); on Darwin by passing the archive's full path
/// (ld64 does not support `-Bstatic`, so the `.a` is named directly). When
/// pkg-config cannot find the gc libdir on Darwin, the link falls back to
/// dynamic `-lgc`. The nix dev shell and the packaged `monad` both ship
/// `libgc.a` via `boehmgc.override { enableStatic = true; }`
/// (nix/packages.nix, nix/monad.nix).
///
/// `-pthread` here for the same reason as `compile_runtime_obj` above.
#[partial]
pub def link_objects (objs : List Path) (output : Path) (extra_flags : List String) : IO I64 := do {
    let darwin <- os_is_darwin;
    let gc_args <- if darwin then do {
        let dir <- capture_line "pkg-config" ["--variable=libdir", "bdw-gc"];
        return (match dir {
            Option.some d => [d ++ "/libgc.a"],
            Option.none => ["-lgc"]
        })
    } else return ["-Wl,-Bstatic", "-lgc", "-Wl,-Bdynamic"];
    let objs_s : List String := List.map (fn (p : Path) => Path.to_string p) objs;
    exec_cmd "clang" (List.append ["-pthread"]
        (List.append objs_s (List.append gc_args
            (List.append extra_flags (List.append dynamic_export_flags ["-o", Path.to_string output])))))
}

/// `-Wl,--export-dynamic`, so a `dlopen`ed shared object can bind the host's own
/// symbols -- `plans/implementations/dynamic-loading.md` Phase 0, MEASURED:
///
/// A DSO that leaves `monad_*`/`GC_*` undefined resolves them against whatever
/// the loader exposes, and a host linked WITHOUT this flag exposes nothing:
/// `nm -D` on the release binary showed **0** `monad_*` entries in `.dynsym`
/// against **880** in `.symtab`. The failure mode is a hard one to read from the
/// outside -- `dlopen` reports `undefined symbol: monad_string_concat` (or the
/// program SEGVs inside the DSO, measured here as exit 139) -- and it happens
/// only at run time, only for a library that actually calls back into the host.
///
/// The wildcard is deliberate rather than a list: a plugin's needs are not known
/// to the linker, and `--export-dynamic-symbol='monad_*'` was also verified to
/// work. The broad form is used because the code generator also emits
/// `monad_plugin_*` shims for `#[export]`ed defs (`codegen/src/emit.mo`), which a
/// `monad_*`-only wildcard would miss.
///
/// The cost is a larger `.dynsym` and a slower start; the benefit is that every
/// `monad` binary can host a plugin without a special link. Applied to the NATIVE
/// arm only -- `wasm` has no `dlopen`, and wasi-sdk's linker does not know the
/// flag.
#[partial]
def dynamic_export_flags : List String := ["-Wl,--export-dynamic"]

/// `link_objects` for `plan`: the native arm is byte-identical to it, the
/// wasm arms use wasi-sdk's clang with the plan's link flags and never add
/// `-pthread` or `-lgc`.
#[partial]
pub def link_objects_for (plan : TargetPlan) (objs : List Path) (output : Path) (extra_flags : List String) : IO I64 := do {
    match plan.kind {
        TargetKind.native => link_objects objs output extra_flags,
        // `-lgc` is added explicitly here, and only its NAME: the archive is
        // found through whatever `-L` the mingw cc wrapper carries (nix's
        // `windowsShim`), so no store path becomes a compiler constant.
        // `-static` from the plan makes that archive link into the image
        // instead of becoming a `libgc-1.dll` load-time dependency -- without
        // it the `.exe` dies under wine with `import_dll Library libgc-1.dll
        // ... not found`. `-pthread` is absent: there are no threads here, and
        // mingw has no such library.
        TargetKind.windows => exec_cmd plan.clang (List.append plan.link_flags
            (List.append (List.map (fn (p : Path) => Path.to_string p) objs)
                (List.append ["-lgc"] (List.append extra_flags ["-o", Path.to_string output])))),
        _ => exec_cmd plan.clang (List.append plan.link_flags
            (List.append (List.map (fn (p : Path) => Path.to_string p) objs)
                (List.append extra_flags ["-o", Path.to_string output]))),
    }
}

/// `<flag><dir>` for Boehm GC's `var` directory (`includedir`, `libdir`)
/// as `pkg-config` reports it -- macOS only, and nothing when pkg-config
/// is absent or does not know `bdw-gc`.
///
/// On Linux the toolchain already finds libgc (the nix cc-wrapper via
/// `boehmgc` in nix/packages.nix, or the distro's default paths), so the argv
/// there stays exactly what it was. On macOS outside nix, nothing puts a
/// package manager's prefix on clang's search path. Asking pkg-config
/// rather than naming one keeps this neutral between Homebrew, MacPorts
/// and nix: each ships `bdw-gc.pc`, and `PKG_CONFIG_PATH` picks between
/// them. Temporary along with libgc itself (see `link_objects`).
#[partial]
def darwin_gc_flag (flag : String) (var : String) : IO (List String) := do {
    let darwin <- os_is_darwin;
    if darwin then do {
        let dir <- capture_line "pkg-config" ["--variable=" ++ var, "bdw-gc"];
        return (dir_flag flag dir)
    } else return List.empty
}

/// Whether this compiler is running on macOS, by `uname -s`.
#[partial]
def os_is_darwin : IO Bool := do {
    let os <- capture_line "uname" ["-s"];
    return (match os {
        Option.some s => String.beq s "Darwin",
        Option.none => false,
    })
}

def dir_flag (flag : String) (dir : Option String) : List String := match dir {
    Option.some d => [flag ++ d],
    Option.none => List.empty,
}

/// A command's trimmed output, or `none` when it fails (including when it
/// is not installed) or prints nothing.
#[partial]
def capture_line (cmd : String) (args : List String) : IO (Option String) := do {
    let r <- Proc.capture cmd args;
    match r {
        Pair.pair code out =>
            let text := String.trim out in
            if code == 0 && Bool.not (String.is_empty text)
            then return (Option.some text)
            else return Option.none
    }
}

/// Maps library names (e.g. `["m"]` from a mote's `[link] libs`) to the
/// `clang` flags that link them (`["-lm"]`). Lives here rather
/// than in the compiler because `link_objects` above is what knows the
/// linker's argv shape -- codegen collects the names and deliberately
/// does not translate them.
#[partial]
pub def map_dash_l (libs : List String) : List String := match libs {
    List.empty => List.empty,
    List.cons hd tl => List.cons (String.concat "-l" hd) (map_dash_l tl),
}

/// Maps `#[export "c"]` symbol names to the `wasm-ld` flags that export
/// them (`["oak_mount"]` -> `["-Wl,--export=oak_mount"]`). The same split of
/// duties as `map_dash_l`: codegen collects the names, the linker knows the
/// argv shape.
pub def map_export_flags (syms : List String) : List String := match syms {
    List.empty => List.empty,
    List.cons hd tl => List.cons (String.concat "-Wl,--export=" hd) (map_export_flags tl),
}

/// The `-L` flags for a program's `[link] pkg-config` packages (the
/// closure's union, `lang.module`'s `collect_link_pkgs`), as
/// `pkg-config --libs-only-L` reports them.
///
/// This is what makes WHERE a mote's libs live the compiler's business
/// rather than the environment's. Leaving it to the nix cc-wrapper's
/// `NIX_LDFLAGS` broke `-lssl` in CI: the store-built rung-1's wrapper
/// SETS `NIX_LDFLAGS` to libgc's directory alone, so the devshell's
/// openssl `-L` never reached the linker, while every other link (only
/// `-lgc`) went through fine.
///
/// No packages, no fork, and the argv stays exactly what it was. A failed
/// query (pkg-config missing, or a package it does not know) warns with
/// the names and links on with no extra flags: the toolchain's own search
/// path may still find the libs, and when it does not, ld's
/// `cannot find -l...` follows a line saying why.
#[partial]
pub def pkg_config_link_flags (pkgs : List String) : IO (List String) :=
    // `pkgs` is named three times (the emptiness probe, the message and the
    // argv). A `List String` has a `Clone`, so two splits buy three owners; the
    // split is written in the head so each arm is a plain call.
    let split : Pair (List String) (List String) := Clone.clone pkgs in
    match split {
        Pair.pair for_test pkgs1 =>
            let split2 : Pair (List String) (List String) := Clone.clone pkgs1 in
            match split2 {
                Pair.pair for_msg argv_src =>
                    pkg_config_link_go for_test for_msg argv_src
            },
    }

/// The body of `pkg_config_link_flags`; every list it receives is already owned.
#[partial]
def pkg_config_link_go (for_test : List String) (for_msg : List String)
    (argv_src : List String) : IO (List String) :=
    match for_test {
        List.empty => do { return List.empty },
        List.cons _ _ => do {
            let msg := ws_join for_msg;
            let r <- Proc.capture "pkg-config" (List.cons "--libs-only-L" argv_src);
            match r {
                Pair.pair code out =>
                    if code == 0
                    then return (split_ws_bytes (String.to_list out) List.empty)
                    else do {
                        fail_line ("pkg-config could not resolve [link] pkg-config = " ++ msg
                            ++ "; linking with the toolchain's default search path");
                        return List.empty
                    }
            }
        }
    }

/// Whitespace-separated words, empty ones dropped. `cur` is the word
/// being read, reversed.
#[partial]
def split_ws_bytes (bytes : List U8) (cur : List U8) : List String := match bytes {
    List.empty => ws_word cur,
    List.cons b rest =>
        if U8.beq b 32u8 || U8.beq b 9u8 || U8.beq b 10u8 || U8.beq b 13u8
        then List.append (ws_word cur) (split_ws_bytes rest List.empty)
        else split_ws_bytes rest (List.cons b cur),
}

#[partial]
def ws_join (xs : List String) : String := match xs {
    List.empty => "",
    List.cons hd tl => match tl {
        List.empty => hd,
        List.cons _ _ => hd ++ " " ++ ws_join tl,
    },
}

def ws_word (rev : List U8) : List String := match rev {
    List.empty => List.empty,
    // Rebuild the reversed word from the pattern binders: mentioning `rev`
    // again would spend the match's affine budget twice.
    List.cons hd tl => [String.from_list (List.reverse (List.cons hd tl))],
}

#[test]
def test_split_ws_bytes_reads_pkg_config_output : Bool :=
    match split_ws_bytes (String.to_list "-L/a/lib  -L/b/lib \n") List.empty {
        List.cons a rest => match rest {
            List.cons b tail => String.beq a "-L/a/lib" && String.beq b "-L/b/lib" && List.is_empty tail,
            List.empty => false,
        },
        List.empty => false,
    }

#[test]
def test_split_ws_bytes_of_blank_output_is_empty : Bool :=
    List.is_empty (split_ws_bytes (String.to_list " \n") List.empty)

/// `-v`, or NOTHING AT ALL. An empty STRING in argv is a FILENAME, not an
/// absent flag -- the wrapped native clang tolerates `clang -c "" x.c`, which
/// is why this went unnoticed, while a cross gcc refuses the whole command
/// with `error: : linker input file not found`.
def verbose_argv (verbose : Bool) : List String :=
    if verbose then ["-v"] else List.empty

/// `MONAD_BUILD_COMMIT`, trimmed, or `""` when it is unset (or set to
/// nothing but whitespace). A nix build's source is a store copy: no `.git`,
/// so the compiler inside it cannot name its own revision, and the flake
/// exports the one it is building instead.
#[partial]
def env_commit_hash (from_env : Option String) : String := match from_env {
    Option.some s => String.trim s,
    Option.none => ""
}

/// The commit to bake into a linked binary as `-DMONAD_BUILD_COMMIT`, from
/// the two sources that can know it, in the order that lets the more
/// specific answer win.
///
/// `MONAD_BUILD_COMMIT` wins because a nix build's source is a store copy
/// with no `.git` in it: the flake exports the revision it is building, and
/// that is the only source that can answer there.
///
/// Otherwise the answer is the COMPILER's own revision -- the string
/// `monad version` prints, threaded down from `cli/src/main.mo`'s
/// `build_commit` native. This used to be a `git rev-parse --short HEAD`
/// probe run in the WORKING DIRECTORY, which asked the wrong repository
/// entirely: a user compiling their own program got their own repo's HEAD
/// stamped into monad's runtime (two forks per link to do it). Outside any
/// repository the probe's redirect still created the file, so the trim
/// produced `""` rather than the `unknown` the docs promise -- the
/// compiler could always have named itself here, and now does.
///
/// `unknown` survives as the last resort, for a compiler that cannot name
/// itself (the `monad-rs run cli/src/main.mo` prototype, where the native
/// falls back to its own default): the string it stamps is then the one the
/// docs already described.
pub def build_commit_define (from_env : Option String) (compiler_commit : String) : String :=
    let env_hash := env_commit_hash from_env in
    if String.is_empty env_hash then
        (if String.is_empty (String.trim compiler_commit) then "unknown" else String.trim compiler_commit)
    else env_hash

/// Whether ownership mode has no allocator to free to on `kind`: wasi's
/// malloc heap is never freed into, so drop glue there is refused.
priv def ownership_unsupported (kind : TargetKind) : Bool := match kind {
    TargetKind.wasi => true,
    // Windows' allocator is Boehm (`platform_win32.c` forwards the Owned half
    // exactly as the default native build does), so a `MONAD_OWNERSHIP` build
    // there would emit `monad_owned_free` calls with nothing to free into --
    // the same reason wasi is refused. Refusing it here makes that a clear
    // `#error` rather than a silently leaky binary.
    TargetKind.windows => true,
    TargetKind.native => false,
    TargetKind.web => false,
}

/// The runtime-object defines for `$MONAD_OWNERSHIP` (ownership phase 1).
///
/// `1` enables the owned allocator (real `calloc`/`free`); `poison` enables
/// it and makes every free a 0xDE fill instead, so a use-after-free is
/// deterministic during bring-up. Unset, empty and `0` add nothing, which
/// keeps the default build's argv and runtime identical to before.
///
/// The compiler reads the same variable to decide whether to emit owned
/// allocations and drop calls, so the two halves of the ABI cannot disagree.
/// Anything else (`yes`, `true`, ...) is treated as `1`: the value is a
/// switch, not a configuration language.
pub def ownership_runtime_flags (from_env : Option String) : List String :=
    match from_env {
        Option.none => List.empty,
        Option.some raw =>
            let v : String := String.trim raw in
            if String.is_empty v || String.beq v "0" then List.empty
            else if String.beq v "poison" then ["-DMONAD_OWNERSHIP", "-DMONAD_OWNERSHIP_POISON"]
            else ["-DMONAD_OWNERSHIP"],
    }

/// The flags a crate type adds to the LINK step.
///
/// A cdylib is `-shared`: `clang` produces a shared object instead of an
/// executable, which is what makes `dlopen` possible at all. A `bin` adds
/// nothing, so every existing argv stays byte-identical.
///
/// Deliberately NOT `-Wl,--export-dynamic` here: that flag belongs on the
/// HOST (the program doing the loading) rather than on the library being
/// loaded, and it is the host the plan's Phase 0 measured. A cdylib needs
/// its own exported names instead, which arrive as `-Wl,--export-dynamic-symbol=`
/// from the caller's `export_syms`.
def crate_link_flags (crate : CrateType) : List String := match crate {
    CrateType.bin => List.empty,
    CrateType.cdylib => ["-shared"],
}

/// `mkdir -p` the directory `p` sits in; nothing when it names none
/// (the current directory). The exit status, 0 for nothing to make.
pub def mkdir_parent (p : Path) : IO I64 :=
    match Path.parent p {
        Option.none => IO.pure 0,
        Option.some d => exec_cmd "mkdir" ["-p", Path.to_string d]
    }

/// Write LLVM IR to disk and link it into a native binary via llc + clang.
/// Returns 0 on success, 1 on any tool failure (each reported on the way
/// out).
///
/// `ir_path` is the file `llc` is pointed at, and the CALLER owns it.
/// That is deliberate: `llc` records its input's name in the object it
/// emits, so this path ends up inside the linked binary. Naming it after
/// the caller's output would therefore make the artifact depend on
/// something that is not an input, and two builds of one source under two
/// output names would differ by a byte -- see `Build.artifact_ir_path`,
/// which is what the cached `build` path passes here. A caller with no
/// key to name it by (a `run`, a test driver, a build whose compiler
/// digest could not be taken) passes the output-derived path by way of
/// `cli/src/main.mo`'s `resolve_ir_path`, which is the behaviour every one
/// of them had before this was a parameter.
///
/// The output-derived `.ll` is still written, as a convenience copy, for
/// the readers that already know that path -- `tools/debug_transparency_
/// oracle.sh` and anyone inspecting a build by hand. It is written from
/// the same text rather than copied, and it is never what `llc` reads:
/// a convenience copy that the compiler consulted would put the leak
/// straight back.
///
/// `link_libs` is the deduplicated union of `[link] libs` across every mote
/// in the program's dependency closure (`lang.module`'s `collect_link_libs`);
/// each becomes a `-l<lib>` on the final link, which is what makes a mote
/// declaring `libs = ["m"]` actually link libm. Empty preserves the original
/// no-extra-flags behaviour.
///
/// `link_pkgs` is the same union over `[link] pkg-config`: where those
/// libs live, resolved to `-L` flags by `pkg_config_link_flags` rather
/// than left to the environment.
///
/// `extra_objects` are linked beside the program's own object: the
/// `#[kernel]` objects `codegen/src/kernel/build.mo` compiled. Empty for
/// a program with none.
///
/// `compiler_commit` is the revision of the COMPILER doing the linking
/// (`cli/src/main.mo`'s `build_commit` native, the same string `monad
/// version` prints), which is what gets stamped into the linked program
/// unless `MONAD_BUILD_COMMIT` overrides it -- see `build_commit_define`.
/// It is a parameter rather than something this def works out for itself
/// because the answer is the caller's identity, and because finding it out
/// used to cost a `git` fork in the working directory that named the wrong
/// repository.
///
/// Per-stage `Bench.report` timing is gated on `verbose`, same convention as
/// `lang.codegen.emit`'s `compile_loaded_modules_to_ir` -- added to measure
/// where the "compile_file total minus compile_loaded_modules_to_ir total"
/// remainder actually goes, before guessing at a fix.
#[partial]
pub def link_ir (crate : CrateType) (runtime_c : String) (ir_text : String) (ir_path : Path)
    (output_dir : Path) (output_name : Path) (link_libs : List String) (link_pkgs : List String)
    (export_syms : List String) (extra_objects : List Path) (cuda : Bool) (amd : Bool)
    (compiler_commit : String) (verbose : Bool) (spec : TargetSpec) : IO I64 := do {
    let level <- link_opt_level;
    match level {
        Result.err m => do {
            fail_line m;
            return 1
        },
        Result.ok opt_level => do {
            let plan <- TargetPlan.resolve spec;
            match plan {
                Result.err e => do {
                    fail_line e;
                    return 1
                },
                Result.ok p =>
                    link_ir_plan crate runtime_c ir_text ir_path output_dir output_name link_libs
                        link_pkgs export_syms extra_objects cuda amd compiler_commit verbose
                        opt_level spec p,
            }
        },
    }
}

#[partial]
def link_ir_plan (crate : CrateType) (runtime_c : String) (ir_text : String) (ir_path : Path)
    (output_dir : Path) (output_name : Path) (link_libs : List String)
    (link_pkgs : List String) (export_syms : List String) (extra_objects : List Path)
    (cuda : Bool) (amd : Bool) (compiler_commit : String) (verbose : Bool)
    (opt_level : String) (spec : TargetSpec) (plan : TargetPlan) : IO I64 {
    // `Path.join` here is THE fix for the mangled-double-slash bug this
    // whole `Path` type exists to prevent: if `output_name` is already
    // absolute, it replaces `output_dir` outright instead of naively
    // concatenating (`os.path.join`-style semantics).
    // A wasm profile's default output gets `.wasm`; an explicit name that
    // already ends in it is left alone. `Path.path` keeps an absolute name
    // absolute through `Path.join`.
    let final_name : Path := if Bool.or (TargetKind.is_wasm plan.kind) (Bool.not (CrateType.is_bin crate))
        then Path.path (TargetPlan.output_name_for_crate crate plan.kind (Path.to_string output_name))
        else output_name;
    let target := Path.join output_dir final_name;
    let obj_path := Path.with_suffix target ".o";
    // Beside the other artifacts (i.e. next to `target`), NOT in
    // `output_dir` -- an absolute or directory-bearing `output_name`
    // makes those two different places, and only the former is created
    // below.
    let runtime_obj := Path.with_suffix target "_runtime.o";
    // The vendor picks which shim object the link needs -- and its name, so an
    // AMD build does not leave a `_cuda_shim.o` behind that a reader would
    // misread as evidence of a CUDA build.
    let shim_base : String := if amd then "_rocm_shim.o" else "_cuda_shim.o";
    let shim_obj := Path.with_suffix target shim_base;
    let ir_path_s := Path.to_string ir_path;
    let runtime_c_path : Path := Path.unsafe runtime_c;
    // The shim sits beside `runtime.c` in every staged layout (the source
    // tarball copies `runtime/src` wholesale; nix's fileset takes every .c).
    let shim_file : String := if amd then "rocm_shim.c" else "cuda_shim.c";
    let shim_c_path : Option Path := shim_source_for shim_file runtime_c_path;

    // Nothing creates the directory these artifacts are written into.
    // The CLI's default output dir is `/tmp/monad_out_<pid>` -- a fresh
    // path every single run -- so `clang -o .../monad_runtime.o` failed
    // with "unable to open output file ... No such file or directory"
    // AFTER a full ~18-minute codegen had already succeeded. Derived from
    // the JOINED target rather than `output_dir` alone, because
    // `Path.join` lets an absolute `output_name` replace `output_dir`
    // outright, and because a relative name like `out/hello` puts the
    // real directory inside the NAME. No directory part means the
    // current one, which needs no mkdir.
    let _mkdir <- mkdir_parent target;

    // ...and the IR's own directory, which is a DIFFERENT one on the
    // cached `build` path: the target sits in `<target-dir>/<profile>/`
    // while the IR sits in `<target-dir>/store/`. Two calls rather than
    // one because which two directories those are is the caller's
    // business; `mkdir -p` is idempotent, and this is two forks against a
    // compile that costs tens of seconds.
    let _mkdir_ir <- mkdir_parent ir_path;

    let t_write : I64 <- Bench.now;
    // The convenience copy, for a reader that already knows this path
    // because `-o` implies it. Skipped when it IS the IR (the callers with
    // no key to name one by), so the common case still writes one file.
    let beside : Path := Path.with_suffix target ".ll";
    let wrote <- write_ir_files ir_path ir_path_s beside ir_text;
    if verbose then do {
        Bench.report_since "link_ir: write .ll" t_write;
        return unit
    } else return unit;
    match write_failure_of wrote {
        Option.some msg => do {
            fail_line ("Writing ir " ++ ir_path_s ++ " failed: " ++ msg);
            return 1
        },
        Option.none => do {

            // Stage trace (`std.log`): each line prints BEFORE its `Bench.now`
            // start, so a user watching a long stage sees life before it ends.
            stage verbose "link: llc";
            let t_llc : I64 <- Bench.now;
            // A cdylib's object must be POSITION INDEPENDENT: without this
            // `dlopen` fails at relocation time with `relocation R_X86_64_32
            // ... can not be used when making a shared object`. `llc`'s
            // `-relocation-model=pic` is the same flag `target.mo`'s riscv64
            // entry already carries, so this is a spelling that is known to
            // work rather than a guess.
            let llc_spec : TargetSpec := if CrateType.is_bin crate
                then spec
                else TargetSpec.pic spec;
            let result <- compile_ir_to_obj_at opt_level llc_spec ir_path obj_path;
            if verbose then do {
                Bench.report_since "link_ir: llc" t_llc;
                return unit
            } else return unit;
            if not (result == 0) then do {
                fail_line ("Compiling ir " ++ ir_path_s ++ " with llc failed");
                return 1
            } else do {
                stage verbose "link: clang runtime.c";
                let t_rtc : I64 <- Bench.now;
                let from_env <- IO.get_env "MONAD_BUILD_COMMIT";
                let build_hash : String := build_commit_define from_env compiler_commit;
                let commit_flag := "-DMONAD_BUILD_COMMIT=\"" ++ build_hash ++ "\"";
                // Ownership mode is a compile-time define on the runtime object,
                // not a run-time flag: the compiler emits `alloc_constructor_owned`
                // and `monad_owned_free` calls, and the C must agree about which
                // of those are real. Read here so both halves come from one value.
                // Native and web have an allocator to free to (web: gc_wasm.c);
                // wasi does not, so a wasi build gets a define that turns into a
                // clear `#error` in `runtime_abi.h` instead of invalid IR at `llc`.
                let own_env <- IO.get_env "MONAD_OWNERSHIP";
                let ownership_flags : List String := ownership_runtime_flags own_env;
                let runtime_flags : List String :=
                    match ownership_flags {
                        List.empty => List.append [commit_flag] (verbose_argv verbose),
                        List.cons hd tl =>
                            if ownership_unsupported plan.kind
                            then ["-DMONAD_OWNERSHIP_UNSUPPORTED_TARGET"]
                            else List.append (List.cons hd tl) (List.append [commit_flag] (verbose_argv verbose)),
                    };
                let result <- compile_runtime_obj_for_at opt_level plan runtime_c_path runtime_flags runtime_obj;
                if verbose then do {
                    Bench.report_since "link_ir: clang runtime.c" t_rtc;
                    return unit
                } else return unit;
                if not (result == 0) then do {
                    fail_line "compiling runtime failed";
                    return 1
                } else do {
                    // The CUDA driver shim is a separate object linked only
                    // into a program that actually launches device code. It is
                    // NOT part of runtime.c: the compiler is linked statically
                    // and a `dlopen` in every binary would be both needless and
                    // a static-libc hazard.
                    // The shim reads no runtime macros; the verbose flag is
                    // the only useful one, and reusing `runtime_flags` here
                    // would use an affine list twice.
                    let shim_result <- if cuda
                        then match shim_c_path {
                            Option.none => IO.pure 1,
                            Option.some shim_c =>
                                compile_runtime_obj_for_at opt_level plan shim_c
                                    (verbose_argv verbose) shim_obj,
                        }
                        else IO.pure 0;
                    if not (shim_result == 0) then do {
                        fail_line (String.concat "compiling the "
                            (String.concat shim_file
                                " failed (is it beside runtime.c?)"));
                        return 1
                    } else do {
                        stage verbose "link: clang link";
                        let t_link : I64 <- Bench.now;
                        // `-l<lib>` for every library the program's motes declared,
                        // ahead of the verbose flag. An empty `link_libs` leaves the
                        // argv exactly as it was.
                        let dash_l : List String := map_dash_l link_libs;
                        // `-L` before the `-l`s it serves; `link_objects` puts both
                        // after the objects.
                        let pkg_flags : List String <- pkg_config_link_flags link_pkgs;
                        // `#[export "c"]` symbols: `wasm-ld` exports a symbol under
                        // its own name, so each one becomes `-Wl,--export=<name>`.
                        // Only the web profile has an export ABI; a native link
                        // would reject the flag outright.
                        let export_flags : List String :=
                        if String.beq (TargetKind.name plan.kind) "web"
                        then map_export_flags export_syms
                        else List.empty;
                        // `-ldl` carries `dlopen` on glibc before 2.34; on newer
                        // glibc it is a stub and harmless. Darwin has it in
                        // libSystem and rejects the flag.
                        let darwin <- os_is_darwin;
                        let dl_flags : List String :=
                        if cuda && Bool.not darwin then ["-ldl"] else List.empty;
                        let link_flags : List String :=
                        List.append export_flags (List.append pkg_flags
                            (List.append dash_l
                                (List.append dl_flags
                                    (List.append (crate_link_flags crate) (verbose_argv verbose)))));
                        let cuda_objects : List Path := if cuda then [shim_obj] else List.empty;
                        // A cdylib links NO runtime: it is loaded into a host
                        // that already has one, and its `monad_*`/`GC_*`
                        // references are resolved from the host's dynamic
                        // symbol table at `dlopen` (measured 2026-12-11 --
                        // `dynamic-loading.md` Open question 1). Linking
                        // `runtime_obj` in would give the process a SECOND
                        // Boehm heap, which is the disqualifying outcome that
                        // plan names.
                        let objects : List Path :=
                        if CrateType.is_bin crate
                        then List.append [obj_path, runtime_obj] (List.append extra_objects cuda_objects)
                        else List.append [obj_path] extra_objects;
                        let result <- link_objects_for plan objects target link_flags;
                        if verbose then do {
                            Bench.report_since "link_ir: clang link" t_link;
                            return unit
                        } else return unit;
                        if not (result == 0) then do {
                            fail_line "linking failed";
                            return 1
                        } else do {
                            ok_line "Compilation finished";
                            return 0
                        }
                    }
                }
            }
        }
    }
}

/// Write the IR, then its convenience copy `beside` unless that IS the
/// IR's own path; the first failure stops both.
def write_ir_files (ir_path : Path) (ir_path_s : String) (beside : Path) (ir_text : String) : IO (Result StreamError Unit) := do {
    let w <- IO.write_file ir_path ir_text;
    write_ir_beside w ir_path_s beside ir_text
}

def write_ir_beside (w : Result StreamError Unit) (ir_path_s : String) (beside : Path) (ir_text : String) : IO (Result StreamError Unit) :=
    match w {
        Result.err e => IO.pure (Result.err e),
        Result.ok _ =>
            if String.beq (Path.to_string beside) ir_path_s
            then IO.pure (Result.ok Unit.unit)
            else IO.write_file beside ir_text
    }

/// The reason a write failed, for the link error; `none` on success. One
/// match rather than `is_ok` and then a second look: `wrote` is a
/// non-`Copy` `Result`, and the affine rule allows the caller one use.
def write_failure_of (w : Result StreamError Unit) : Option String :=
    match w {
        Result.ok _ => Option.none,
        Result.err e => Option.some e.message
    }

// `build_commit_define`'s three answers, pinned. Its whole job is to pick
// between sources that disagree -- the flake's export, the compiler's own
// revision and "no answer at all" -- and the middle one is the only case a
// developer ever sees, which is why it is the one a regression would land in
// silently: a binary stamped with the wrong revision still builds and runs.

#[test]
def test_build_commit_define_prefers_the_environment : Bool :=
    String.beq (build_commit_define (Option.some "env-c0ffee") "compiler-1") "env-c0ffee"

#[test]
def test_build_commit_define_trims_the_environment : Bool :=
    String.beq (build_commit_define (Option.some "  env-c0ffee  ") "compiler-1") "env-c0ffee"

// A set-but-blank variable is the shape `git rev-parse` left behind when it
// had nothing to say (the redirect still wrote the file), so it has to read
// as unset rather than as a revision spelled with spaces.
#[test]
def test_build_commit_define_reads_a_blank_environment_as_unset : Bool :=
    String.beq (build_commit_define (Option.some "   ") "compiler-1") "compiler-1"

#[test]
def test_build_commit_define_falls_back_to_the_compiler : Bool :=
    String.beq (build_commit_define Option.none "compiler-1") "compiler-1"

#[test]
def test_build_commit_define_keeps_unknown_as_the_last_resort : Bool :=
    String.beq (build_commit_define Option.none "") "unknown"

#[test]
def test_build_commit_define_keeps_unknown_when_the_compiler_is_blank : Bool :=
    String.beq (build_commit_define Option.none "   ") "unknown"

// An empty STRING in argv is a filename, not an absent flag -- a cross cc dies
// on it where the wrapped native clang tolerates it -- so the non-verbose
// answer has to be an empty LIST.
#[test]
def test_verbose_argv_is_empty_when_not_verbose : Bool :=
    List.is_empty (verbose_argv false)

#[test]
def test_verbose_argv_is_the_flag_when_verbose : Bool :=
    match verbose_argv true {
        List.cons hd tl => String.beq hd "-v" && List.is_empty tl,
        List.empty => false,
    }
