// Which triple a build is for, and what the LLVM tools must be told about
// it.
//
// Three fields rather than one, because the tools do not agree and the ABI
// is not derivable from the triple. Measured 2026-10-06 against llc 21.1.8:
//
//   * `llc` REJECTS `riscv64gc-unknown-linux-gnu` -- the spelling both
//     `clang --print-target-triple` and nixpkgs' sysroot use -- with
//     "unable to get target for ..."; llc wants `riscv64-unknown-linux-gnu`.
//     Hence `llc_triple`.
//   * llc's default for that triple is soft-float, which does not match the
//     rv64gc/lp64d sysroot `pkgsCross.riscv64` builds against, and no triple
//     spelling selects the hard-float ABI. Hence `llc_flags`.
//
// An EMPTY `llc_triple` means "pass no `-mtriple`": llc then takes the triple
// from the module header, which is `triple`. So for every target whose
// spelling llc already accepts the header is the whole answer, and the
// native argv is unchanged from what it was before this file existed.
//
// The C compiler is deliberately NOT told a triple here. `runtime.c` is
// compiled and the objects are linked by whatever `clang` is on PATH, and
// each cross leg puts that target's own cc there (a two-line
// `writeShellScriptBin "clang"` shim exec'ing `pkgsCross.<x>.stdenv.cc`).
// Handing such a wrapper `--target=` fights it: nixpkgs' own cc-wrapper
// refuses outright on riscv64 with "unsupported option
// '-fzero-call-used-regs=used-gpr' for target 'riscv64-unknown-linux-gnu'".
//
// WINDOWS IS A DELIBERATE EXCEPTION, and for the same reason wasi-sdk is one:
// a mingw cc IS the target toolchain rather than a nixpkgs cc-wrapper being
// shimmed, so there is no `--target=` it would fight. It is addressed by the
// bare name `x86_64-w64-mingw32-gcc` (or whatever `MONAD_WINDOWS_CC` names)
// instead of by an absolute path, because unlike wasi-sdk there is no SDK
// root to point at: the cross cc is either on PATH or it is not, and "not" is
// the `missing_cc_message` diagnostic rather than a `command not found`
// twenty seconds into a link.
//
// The directories a mingw link cannot find on its own -- Boehm's `include`
// (for `<gc.h>`) and its `lib` (for `-lgc`), plus mingw's own
// `-lmcfgthread` -- reach the cc as ARGV from a shim (nix/monad.nix's
// `windowsShim`), exactly as `crossMonadFor` does it for aarch64/riscv64.
// Store paths are the shim's business and never this file's.

use std::process {Proc.capture}
use std::io {IO.get_env}
open IO {println}

/// One target: the spelling the toolchain is addressed by, the spelling llc
/// needs if it differs, and the ABI flags no spelling can carry.
pub struct TargetSpec {
    triple : String,
    llc_triple : String,
    llc_flags : List String,
    /// `i64` or `i32` -- the width of `LLVMType.word` on this target. A
    /// field rather than a function of the triple because it IS the ABI
    /// fact the triple only implies: every target this compiler knows is
    /// LP64 except wasm32, and a future 32-bit target would say so here
    /// rather than by a second spelling of the wasm check.
    pointer_bits : I64,
}

/// An immutable config record: duplicating it aliases the same `llc_flags`
/// list, which no caller mutates. It contains a `List`, so it is
/// Region-classified and never freed individually.
pub instance Copy TargetSpec {
    def copy (s : TargetSpec) : Pair TargetSpec TargetSpec := Pair.pair s s
}

/// The targets this compiler has a measured spelling for. A name that is not
/// here is still accepted -- see `TargetSpec.resolve` -- and gets the same
/// string for both tools and no flags, which is right for everything but
/// riscv64, which is here for three reasons: llc spells its triple differently,
/// its ABI is not derivable from that spelling, and nixpkgs' riscv64 cc links
/// PIE, so llc's default non-PIC object dies at the link with
/// `relocation R_RISCV_HI20 ... recompile with -fPIC`.
pub def TargetSpec.known_targets : List TargetSpec := [
    TargetSpec.mk "x86_64-unknown-linux-gnu" "" List.empty 64,
    TargetSpec.mk "aarch64-unknown-linux-gnu" "" List.empty 64,
    TargetSpec.mk "aarch64-apple-darwin" "" List.empty 64,
    // Windows x86_64: the experimental OUTPUT target (compile here, run
    // there). llc's target is `x86_64-pc-windows-gnu`, the same spelling
    // mingw-w64's clang reports, so the header is the whole target selection
    // and `llc_triple` is empty -- llc needs no ABI flags either (the
    // Windows x64 calling convention is the only one). 64-bit pointers, like
    // every other non-wasm entry.
    //
    // It is a table entry rather than an `unvalidated` acceptance so that
    // `monad print-targets` lists it, `TargetSpec.keep_triples` spares its
    // build-cache entries, and `--target x86_64-pc-windows-gnu` costs no
    // `clang --print-target-triple` fork.
    TargetSpec.mk "x86_64-pc-windows-gnu" "" List.empty 64,
    TargetSpec.mk "riscv64gc-unknown-linux-gnu" "riscv64-unknown-linux-gnu" [
        "-mattr=+m,+a,+f,+d,+c", "-target-abi=lp64d", "-relocation-model=pic",
    ] 64,
    TargetSpec.mk "wasm32-unknown-wasip1" "" List.empty 32,
    TargetSpec.mk "wasm32-unknown-unknown" "" List.empty 32,
]

/// The pointer width a triple implies, for the sites that build a
/// `TargetSpec` from a spelling that is not in `known_targets` (and for
/// tests). Only the wasm family is 32-bit, which is the same test
/// `TargetKind.of_triple` makes.
pub def pointer_bits_of (triple : String) : I64 :=
    pointer_bits_in TargetSpec.known_targets triple

/// The width `known_targets` says for `triple`, falling back to the wasm
/// test for a spelling the list does not carry (an unknown target is
/// accepted by `resolve`, so this must answer for one).
///
/// The list is the ONE place the fact lives: `TargetSpec.pointer_bits` is
/// the field a future cc/target-plan consumer reads, and routing this
/// through it means the emitter and that consumer cannot disagree.
#[partial]
def pointer_bits_in (targets : List TargetSpec) (triple : String) : I64 :=
    match targets {
        List.empty => if String.starts_with "wasm" triple then 32 else 64,
        List.cons t rest =>
            if String.beq t.triple triple then t.pointer_bits else pointer_bits_in rest triple
    }

/// The target families the compiler knows, by what their RUNTIME and LINK
/// need rather than by which machine they name.
///
/// `windows` is a fourth kind rather than an arm of `native` because every
/// `TargetKind.native` site in the tree means "the host's own POSIX/Boehm/PIE
/// link": `llvm/src/link.mo`'s `compile_runtime_obj_for` and
/// `link_objects_for`, `codegen/src/validate.mo`'s export gate, and
/// `codegen/src/natives.mo`'s availability table. A Windows build differs
/// from it on all three counts -- a mingw cc instead of `clang`, a static
/// `.exe` instead of an ELF, and a runtime with no pthreads -- so classifying
/// it as `native` would make each of those `match`es silently answer for the
/// wrong platform.
///
/// The `Copy` instance is manual for the Rust-host-capture reason
/// `llvm/src/ir.mo`'s `DbgLoc` gives.
pub type TargetKind {
    native,
    wasi,
    web,
    windows,
}

pub instance Copy TargetKind {
    def copy (k : TargetKind) : Pair TargetKind TargetKind := Pair.pair k k
}

/// `kind`'s name in diagnostics (`native`, `wasi`, `web`, `windows`).
pub def TargetKind.name (kind : TargetKind) : String := match kind {
    TargetKind.native => "native",
    TargetKind.wasi => "wasi",
    TargetKind.web => "web",
    TargetKind.windows => "windows",
}

/// Whether `kind` is one of the wasm profiles.
pub def TargetKind.is_wasm (kind : TargetKind) : Bool := match kind {
    TargetKind.native => false,
    TargetKind.wasi => true,
    TargetKind.web => true,
    TargetKind.windows => false,
}

/// Classify a resolved triple. Any `wasm*` spelling is a wasm profile --
/// non-`wasm32` ones are then rejected by `TargetPlan.resolve` rather than
/// silently treated as native and linked with the host toolchain. A
/// `*windows*` spelling is the mingw output target.
///
/// Both `windows` and `mingw` are matched because the two spellings are in
/// use: the toolchain triple is `x86_64-pc-windows-gnu`, while the cross cc
/// (and nixpkgs' attribute for it, `pkgsCross.mingwW64`) says
/// `x86_64-w64-mingw32`. `TargetSpec.names` accepts either spelling of a
/// table entry, so a user may type the second and must still land on
/// `TargetKind.windows` rather than on the host's native link.
pub def TargetKind.of_triple (triple : String) : TargetKind :=
    if String.starts_with "wasm" triple
    then if String.contains triple "wasi" then TargetKind.wasi else TargetKind.web
    else if String.contains triple "windows" then TargetKind.windows
    else if String.contains triple "mingw" then TargetKind.windows
    else TargetKind.native

/// The output suffix for `kind` (`.wasm` for both wasm profiles, `.exe` for
/// Windows, none for the host's own target).
pub def TargetKind.output_ext (kind : TargetKind) : String := match kind {
    TargetKind.native => "",
    TargetKind.wasi => ".wasm",
    TargetKind.web => ".wasm",
    TargetKind.windows => ".exe",
}

/// Whether a build produces a program or a shared object.
///
/// A crate type is NOT a target property — the same triple can produce
/// either — so it is its own type rather than a `TargetPlan` field. What
/// it changes is the LINK (`-shared` instead of an executable entry, and
/// no statically-linked Boehm: a loaded DSO uses the host's runtime, per
/// `plans/implementations/dynamic-loading.md`'s measured answer to Open
/// question 1) and the OBJECT (`-relocation-model=pic`, without which a
/// relocation at `dlopen` fails).
///
/// `bin` is the default everywhere, so every existing call site keeps its
/// behaviour by naming it.
pub type CrateType {
    bin,
    cdylib,
}

/// `crate`'s name in diagnostics and in `--crate-type`.
pub def CrateType.name (c : CrateType) : String := match c {
    CrateType.bin => "bin",
    CrateType.cdylib => "cdylib",
}

/// A payload-free two-constructor enum: sharing it aliases no mutable
/// state, so a caller that reads it more than once — a link step reads the
/// same crate type for its object flags, its link flags, its object list
/// and its output name — needs no `Shared`.
pub instance Copy CrateType {
    def copy (c : CrateType) : Pair CrateType CrateType := Pair.pair c c
}

/// Whether a build of this crate type links an executable entry point. A
/// cdylib has none: it is loaded, not run.
pub def CrateType.is_bin (c : CrateType) : Bool := match c {
    CrateType.bin => true,
    CrateType.cdylib => false,
}

/// Parse `--crate-type`'s value. Anything but the two known spellings is a
/// value (`Result.err`), so the CLI can refuse rather than guess.
pub def CrateType.parse (s : String) : Result String CrateType :=
    if String.beq s "bin" then Result.ok CrateType.bin
    else if String.beq s "cdylib" then Result.ok CrateType.cdylib
    else Result.err (String.concat "unknown crate type `"
        (String.concat s "`: expected `bin` or `cdylib`"))

/// The output suffix `crate` adds, given the target's own. `cdylib` on
/// Linux is `.so`; a `.dylib`/`.dll` arm is macOS/Windows work this plan
/// defers (`dynamic-loading.md` Phase 1), so those spellings stay `.so`
/// here rather than pretending to be right.
pub def CrateType.output_ext (c : CrateType) (kind : TargetKind) : String :=
    match c {
        CrateType.bin => TargetKind.output_ext kind,
        CrateType.cdylib => ".so",
    }

/// Everything `llvm/src/link.mo` needs to know about a target beyond the
/// llc triple: which C compiler and flags, which runtime platform define,
/// and the output suffix. Kept OFF `TargetSpec` so that its nine
/// construction sites and every existing caller stay unchanged.
pub struct TargetPlan {
    kind : TargetKind,
    triple : String,
    clang : String,
    compile_flags : List String,
    link_flags : List String,
    runtime_defines : List String,
    output_ext : String,
}

/// An immutable config record; sharing it aliases the same flag lists.
pub instance Copy TargetPlan {
    def copy (p : TargetPlan) : Pair TargetPlan TargetPlan := Pair.pair p p
}

/// The plan for a native target: same bare `clang`, no flags, no suffix.
pub def TargetPlan.native_plan (triple : String) : TargetPlan :=
    TargetPlan.mk TargetKind.native triple "clang" List.empty List.empty List.empty
        (TargetKind.output_ext TargetKind.native)

/// A wasm plan, addressed through the wasi-sdk `clang` by absolute path.
/// This is the deliberate exception to the "do not pass --target to the C
/// compiler" rule above: wasi-sdk IS the target toolchain, not a nixpkgs
/// cc-wrapper being shimmed.
pub def TargetPlan.for_wasm (kind : TargetKind) (triple : String) (clang : String) (sysroot : String) : TargetPlan :=
    match kind {
        TargetKind.wasi => TargetPlan.mk kind triple clang
            ["--target=" ++ triple, "--sysroot=" ++ sysroot]
            ["--target=" ++ triple, "--sysroot=" ++ sysroot, "-Wl,-z,stack-size=8388608"]
            ["-DMONAD_TARGET_WASI"] (TargetKind.output_ext kind),
        TargetKind.web => TargetPlan.mk kind triple clang
            ["--target=wasm32-unknown-unknown", "-ffreestanding", "-fno-builtin"]
            ["--target=wasm32-unknown-unknown", "-nostdlib", "-Wl,--no-entry",
                "-Wl,--export-memory",
                // `monad_main` is exported by runtime/src/platform_web.c's
                // `__attribute__((export_name("monad_main")))`; a
                // `--export=monad_main` here would look for a C symbol of that
                // name and fail, because the C function is `monad_web_entry`.
                "-Wl,--export=monad_alloc", "-Wl,--export=monad_string_length",
                // 32 MiB (the wasi profile uses 8). The browser REPL runs the
                // compiler's own front end plus a recursive interpreter, and
                // its step budget bounds *steps*, not stack depth. Measured:
                // the interpreter uses ~120 KiB of wasm stack per user call
                // (large codegen frames), so 1 MiB trapped at a few dozen
                // frames and 32 MiB holds about 250. The evaluator's own
                // `max_call_depth` (200) stops cleanly below that; this size
                // is what makes the counter's bound safe.
                "-Wl,--export=monad_i64_to_string", "-Wl,-z,stack-size=33554432"]
            ["-DMONAD_TARGET_WEB"] (TargetKind.output_ext kind),
        TargetKind.native => TargetPlan.native_plan triple,
        TargetKind.windows => TargetPlan.windows_plan triple "x86_64-w64-mingw32-gcc",
    }

/// The plan for the Windows output target, addressed through a mingw cc.
///
/// No `--target=` and no sysroot: a mingw `x86_64-w64-mingw32-gcc` carries
/// both, which is why `link.mo` hands it the runtime and the objects with no
/// target flag at all (the rule at the head of this file, which windows is an
/// exception to only in the sense that its cc IS the target toolchain).
///
/// The flags are the ones measured to produce a self-contained `.exe` that
/// runs on Windows with no install step -- the same property the Linux
/// nightly buys with `-static`:
///
///   * `-static` links mingw's runtime (libgcc, mcfgthread, the CRT) into
///     the image, so the `.exe` depends only on KERNEL32.dll and msvcrt.dll.
///     Without it `libgc-1.dll` becomes a runtime dependency and the binary
///     dies at load on a machine that has no such DLL -- measured under wine
///     as `err:module:import_dll Library libgc-1.dll ... not found`, exit 53.
///   * `-Wl,--stack=33554432` is the `monad_stack_bytes` default
///     (`runtime/src/platform_posix.c`), which Windows has to be TOLD: there
///     is no `setrlimit`, and the image header's `SizeOfStackReserve` is the
///     whole answer. 32 MiB matches the POSIX runtime's fiber stack, which is
///     a 4x margin over the deepest recursion anything has measured.
///   * `-DMONAD_TARGET_WINDOWS` selects `platform_win32.c` in
///     `runtime/src/runtime.c`.
///
/// `gcLink` is NOT part of a plan: `llvm/src/link.mo` adds `-lgc` for the
/// native kind only, and a mingw link reaches Boehm through whatever `-L` its
/// shim carries (nix/monad.nix's `windowsShim`). Keeping the archive path out
/// of here is what stops a store path from becoming a compiler constant.
pub def TargetPlan.windows_plan (triple : String) (cc : String) : TargetPlan :=
    TargetPlan.mk TargetKind.windows triple cc
        ["-DMONAD_TARGET_WINDOWS"]
        ["-DMONAD_TARGET_WINDOWS", "-static", "-Wl,--stack=33554432"]
        ["-DMONAD_TARGET_WINDOWS"] (TargetKind.output_ext TargetKind.windows)

/// The C compiler a Windows build addresses. `MONAD_WINDOWS_CC` wins, and
/// the default is the cross cc's conventional name.
///
/// There is no "SDK root" half, unlike `web_cc`: mingw-w64 has no single
/// directory a compiler could be composed from, and every toolchain that
/// installs it either puts `x86_64-w64-mingw32-gcc` on PATH or leaves the
/// whole thing absent. An empty override reads as unset, the same convention
/// `web_cc` uses, so a shell that exports `MONAD_WINDOWS_CC=""` does not
/// silently try to execute "" as a compiler.
pub def TargetPlan.windows_cc (override : Option String) : String :=
    match override {
        Option.some raw =>
            let cc : String := String.trim raw in
            if String.is_empty cc then "x86_64-w64-mingw32-gcc" else cc,
        Option.none => "x86_64-w64-mingw32-gcc",
    }

/// The C compiler the web profile uses. `MONAD_WEB_CC` wins; otherwise
/// `WASI_SDK_PATH/bin/clang` when the SDK is set (a dedicated,
/// non-nix-wrapped cross toolchain); otherwise the bare host `clang`.
///
/// The host fallback is the newcomer path (no wasi-sdk needed). A
/// nixpkgs WRAPPED clang injects `-fzero-call-used-regs=used-gpr`, which
/// the wasm target rejects, so a nix user points `MONAD_WEB_CC` at
/// `clang-unwrapped` (the dev shell does when the SDK is absent).
def TargetPlan.web_cc (override : Option String) (sdk_root : Option String) : String :=
    match override {
        Option.some raw =>
            let cc : String := String.trim raw in
            if String.is_empty cc then TargetPlan.web_cc_sdk sdk_root else cc,
        Option.none => TargetPlan.web_cc_sdk sdk_root,
    }

/// The `WASI_SDK_PATH` half of `web_cc`, split out so the override's
/// empty case is a plain call rather than a self-recursion the termination
/// checker rejects.
def TargetPlan.web_cc_sdk (sdk_root : Option String) : String :=
    match sdk_root {
        Option.some raw =>
            let root : String := String.trim raw in
            if String.is_empty root then "clang"
            else String.concat root "/bin/clang",
        Option.none => "clang",
    }

/// The plan for `spec`. Native and web resolve without requiring
/// `WASI_SDK_PATH`; the WASI profile requires it, and Windows requires a
/// mingw cc to be reachable.
#[partial]
pub def TargetPlan.resolve (spec : TargetSpec) : IO (Result String TargetPlan) := do {
    let kind := TargetKind.of_triple spec.triple;
    match kind {
        TargetKind.native => return (Result.ok (TargetPlan.native_plan spec.triple)),
        TargetKind.windows => do {
            let override <- IO.get_env "MONAD_WINDOWS_CC";
            let cc : String := TargetPlan.windows_cc override;
            let cap <- Proc.capture cc ["--version"];
            match cap {
                Pair.pair code _out =>
                    if code == 0
                    then return (Result.ok (TargetPlan.windows_plan spec.triple cc))
                    else return (Result.err (TargetPlan.missing_cc_message spec.triple cc)),
            }
        },
        TargetKind.web =>
            if Bool.not (TargetPlan.is_supported_wasm_triple spec.triple)
            then return (Result.err (TargetPlan.unsupported_wasm_message spec.triple))
            else do {
                let sdk <- IO.get_env "WASI_SDK_PATH";
                let override <- IO.get_env "MONAD_WEB_CC";
                let cc : String := TargetPlan.web_cc override sdk;
                return (Result.ok (TargetPlan.for_wasm TargetKind.web spec.triple cc ""))
            },
        TargetKind.wasi => do {
            if Bool.not (TargetPlan.is_supported_wasm_triple spec.triple) then
                return (Result.err (TargetPlan.unsupported_wasm_message spec.triple))
            else do {
                let env <- IO.get_env "WASI_SDK_PATH";
                match env {
                    Option.none => return (Result.err (TargetPlan.missing_sdk_message spec.triple kind)),
                    Option.some raw => do {
                        let root := String.trim raw;
                        if String.is_empty root then
                            return (Result.err (TargetPlan.missing_sdk_message spec.triple kind))
                        else do {
                            let clang := root ++ "/bin/clang";
                            let sysroot := root ++ "/share/wasi-sysroot";
                            let cap <- Proc.capture clang ["--version"];
                            match cap {
                                Pair.pair code _out =>
                                    if code == 0
                                    then return (Result.ok (TargetPlan.for_wasm kind spec.triple clang sysroot))
                                    else return (Result.err (TargetPlan.bad_sdk_message root clang)),
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The wasm spellings this compiler has a runtime and link recipe for.
/// `wasm64` (and any other `wasm*`) is deliberately rejected rather than
/// silently classified as native.
pub def TargetPlan.is_supported_wasm_triple (triple : String) : Bool :=
    String.starts_with "wasm32" triple

/// The diagnostic for a wasm spelling we do not build (e.g. `wasm64`).
#[partial]
def TargetPlan.unsupported_wasm_message (triple : String) : String :=
    "error: target `" ++ triple ++ "` is not a supported wasm profile: use wasm32-unknown-wasip1 or wasm32-unknown-unknown"

#[partial]
def TargetPlan.missing_sdk_message (triple : String) (kind : TargetKind) : String :=
    "error: target `" ++ triple ++ "` (" ++ TargetKind.name kind ++ ") needs the wasi-sdk toolchain, but `WASI_SDK_PATH` is not set. Install wasi-sdk 34 (https://github.com/WebAssembly/wasi-sdk/releases) and set `WASI_SDK_PATH` to its root (the directory containing bin/clang and share/wasi-sysroot), or enter the project dev shell (`devenv` pins one). The web profile (`wasm32-unknown-unknown`) needs only a host clang with the wasm32 backend."

#[partial]
def TargetPlan.bad_sdk_message (root : String) (clang : String) : String :=
    "error: WASI_SDK_PATH=`" ++ root ++ "` does not name a wasi-sdk installation: `" ++ clang ++ "` is not executable."

/// The diagnostic for a Windows build whose cross cc is not there. It has to
/// name the variable, the conventional package that supplies it, and the
/// distinction that matters to whoever reads it: a Windows-hosted `monad` is
/// not what this builds, so "just install the Windows nightly" is not an
/// answer to it.
///
/// No `#[partial]`: this is a string literal with concatenation, not a table
/// of clauses, so there is nothing for the attribute to mark. The neighbouring
/// `*_message` builders carry one by copy-paste, and the style ratchet counts
/// each of those.
pub def TargetPlan.missing_cc_message (triple : String) (cc : String) : String :=
    "error: target `" ++ triple ++ "` (" ++ TargetKind.name TargetKind.windows ++ ") needs a mingw-w64 cross compiler, but `" ++ cc ++ "` is not executable. Install mingw-w64 (Debian/Ubuntu: `apt install gcc-mingw-w64-x86-64`; nix: the dev shell's `pkgsCross.mingwW64.stdenv.cc`, which `nix build .#monad-windows` wires up), or set `MONAD_WINDOWS_CC` to the compiler to use. The compiler still RUNS on this machine: `--target` only chooses what the output binary is for."

/// `spec` with `-relocation-model=pic` added to its llc flags, for a build
/// whose object must be loadable as a shared object (`CrateType.cdylib`).
///
/// The flag goes in `llc_flags` rather than `llc_triple` so it composes with
/// a cross target's own flags: `llc_argv` appends the flags in order, so a
/// riscv64 cdylib gets its ABI flags and PIC once each (the riscv64 entry
/// already carries `-relocation-model=pic`, and appending it twice is
/// harmless — llc takes the last).
pub def TargetSpec.pic (spec : TargetSpec) : TargetSpec :=
    TargetSpec.mk spec.triple spec.llc_triple
        (List.append spec.llc_flags ["-relocation-model=pic"]) spec.pointer_bits

/// `name` with `kind`'s output suffix, unless it already has it. The one
/// place the suffix rule lives; the CLI and the linker both call this.
pub def TargetPlan.output_name_for (kind : TargetKind) (name : String) : String :=
    let ext := TargetKind.output_ext kind in
    if String.is_empty ext then name
    else if String.ends_with name ext then name
    else name ++ ext

/// `name` with `crate`'s (target-aware) output suffix, unless it already has
/// it. The crate-aware sibling of `output_name_for`, which knows only a
/// target; `CrateType.bin` defers to it, so a `bin` build's name is
/// unchanged by construction.
pub def TargetPlan.output_name_for_crate (crate : CrateType) (kind : TargetKind) (name : String) : String :=
    let ext := CrateType.output_ext crate kind in
    if String.is_empty ext then name
    else if String.ends_with name ext then name
    else name ++ ext

/// `name` with the plan's output suffix, unless it already has it.
pub def TargetPlan.output_name (plan : TargetPlan) (name : String) : String :=
    TargetPlan.output_name_for plan.kind name

/// The aliases the toolchain accepts for the two wasm profiles, canonicalised
/// before the table lookup so `--target wasm32-wasip1` reaches the measured
/// `wasm32-unknown-wasip1` entry without a `clang` probe.
pub def TargetSpec.alias (name : String) : String :=
    if String.beq name "wasm32-wasip1" then "wasm32-unknown-wasip1"
    else if String.beq name "wasm32-wasi" then "wasm32-unknown-wasip1"
    else name

/// The `-mtriple` and ABI flags `llc` gets for this target. Empty for a
/// native target, which is what keeps this change out of the native argv.
def TargetSpec.llc_argv (t : TargetSpec) : List String :=
    if String.is_empty t.llc_triple
    then t.llc_flags
    else List.cons (String.concat "-mtriple=" t.llc_triple) t.llc_flags

/// `--target`'s value -> the spec to build with.
///
/// An empty name is the machine this compiler is running on. A name in
/// `known_targets` is taken verbatim. Anything else is resolved from the
/// spelling the toolchain itself canonicalises to -- `wasm32-wasip1` answers
/// `wasm32-unknown-wasip1`, so a resolver keyed on what the user TYPED would
/// miss the entry the emitter and llc need -- and then accepted only if llc
/// registers its architecture. `--print-targets` answers the same question at
/// length.
///
/// The two lookups are deliberate: the measured five spellings resolve with no
/// fork at all, and only a name that is already unrecognised pays for the
/// probe.
#[partial]
pub def TargetSpec.resolve (name : String) : IO (Result String TargetSpec) := do {
    if String.is_empty name then do {
        let native <- TargetSpec.native;
        return (Result.ok native)
    } else do {
        match TargetSpec.lookup TargetSpec.known_targets (TargetSpec.alias name) {
            Option.some t => return (Result.ok t),
            Option.none => TargetSpec.resolve_unrecognised (TargetSpec.alias name),
        }
    }
}

/// `--target`'s value when it is not one of the measured spellings.
///
/// Split out of `resolve` only so that the `canonical` probe -- a dotted bind
/// -- does not sit immediately before a `match`; see `run_test_loop_codegen`
/// in `cli/src/main.mo` for what that costs.
#[partial]
def TargetSpec.resolve_unrecognised (name : String) : IO (Result String TargetSpec) := do {
    let want <- TargetSpec.canonical name;
    match TargetSpec.lookup TargetSpec.known_targets want {
        Option.some t => return (Result.ok t),
        Option.none => TargetSpec.unvalidated want,
    }
}

/// `want` (canonical, and not in `known_targets`) -> a spec, or a rejection.
///
/// Validation is by ARCHITECTURE, never by triple: llc lists architectures
/// (`x86-64`, not `x86_64-unknown-linux-gnu`), and it is llc that has to accept
/// what comes out of here. An llc that lists nothing at all is an absent
/// oracle, not a target set of zero -- validating against it would reject every
/// name -- so the target is accepted with a note, the same loud fallback
/// `TargetSpec.native` makes.
#[partial]
def TargetSpec.unvalidated (want : String) : IO (Result String TargetSpec) := do {
    let archs <- TargetSpec.registered_archs;
    match archs {
        List.empty => do {
            println (String.concat "note: `llc --version` listed no registered targets; accepting " want);
            return (Result.ok (TargetSpec.mk want "" List.empty (pointer_bits_of want)))
        },
        List.cons hd tl =>
            if TargetSpec.arch_registered (List.cons hd tl) want then
                return (Result.ok (TargetSpec.mk want "" List.empty (pointer_bits_of want)))
            else
                return (Result.err (TargetSpec.unknown_message want))
    }
}

/// The spelling the toolchain canonicalises `name` to.
///
/// `clang --print-target-triple` echoes an unknown target VERBATIM, so this
/// canonicalises and does not validate -- `--target wasm32-wasip1` is how it
/// earns its keep. The nix wrapper PREPENDS its multi-target warning, so the
/// answer is the LAST non-empty line, unlike `-dumpmachine`'s first (see
/// `last_line`). A cc that cannot answer at all -- the cross legs put a
/// two-line `clang` shim on PATH that execs a gcc wrapper, which has no such
/// flag -- gets a note and the name stands as typed.
#[partial]
def TargetSpec.canonical (name : String) : IO String := do {
    let cap <- Proc.capture "clang" ["--print-target-triple", String.concat "--target=" name];
    match cap {
        Pair.pair code out => do {
            if code == 0 then do {
                let probed := TargetSpec.last_line out;
                if String.is_empty probed then do {
                    println (String.concat "note: `clang --print-target-triple` named no triple for " name);
                    return name
                } else return probed
            } else do {
                println (String.concat "note: `clang` cannot spell a triple for " name);
                return name
            }
        }
    }
}

/// Whether `t` answers to `triple`: either spelling, because `--target` accepts
/// the one `print-targets` prints in the parens as well as the table's. An
/// empty `llc_triple` names nothing -- without that guard every flagless entry
/// would answer to "".
def TargetSpec.names (t : TargetSpec) (triple : String) : Bool :=
    String.beq t.triple triple
        || (not (String.is_empty t.llc_triple) && String.beq t.llc_triple triple)

/// The first entry of `specs` that `names` accepts for `triple`.
#[partial]
def TargetSpec.lookup (specs : List TargetSpec) (triple : String) : Option TargetSpec :=
    match specs {
        List.empty => Option.none,
        List.cons hd tl =>
            if TargetSpec.names hd triple then Option.some hd else TargetSpec.lookup tl triple,
    }

/// The table's entry for `triple`, or a bare spec that is told no `-mtriple`.
///
/// Pure, so `native` consults the table without a second probe: a host the
/// table measured -- riscv64 is the one that matters -- gets its ABI and PIC
/// flags, where a host it did not (darwin's version-suffixed
/// `arm64-apple-darwin24.x`) gets today's flagless spec. x86_64-unknown-linux-gnu
/// is a table hit whose entry is already flagless, so its native argv is
/// byte-identical to what it was before targets existed.
#[partial]
def TargetSpec.table_or (triple : String) : TargetSpec :=
    match TargetSpec.lookup TargetSpec.known_targets triple {
        Option.some t => t,
        Option.none => TargetSpec.mk triple "" List.empty (pointer_bits_of triple),
    }

/// The triples a store may hold artifacts under, for `gc` to spare.
///
/// A build keys with the RESOLVED spec's `triple`, so the table's own fields
/// cover every `--target` -- `resolve` answers a table hit with the entry
/// verbatim, either spelling of it. `native_triple` is appended because a host
/// the table does not know (darwin's version-suffixed `arm64-apple-darwin24.x`)
/// keys under its probe verbatim. A `--target` accepted by `unvalidated` keys
/// under a name no list here holds, so `gc` still collects it.
#[partial]
pub def TargetSpec.keep_triples (native_triple : String) : List String :=
    List.append (TargetSpec.triples_of TargetSpec.known_targets) [native_triple]

/// The `triple` field of each spec, in order.
#[partial]
def TargetSpec.triples_of (specs : List TargetSpec) : List String :=
    match specs {
        List.empty => List.empty,
        List.cons hd tl => List.cons hd.triple (TargetSpec.triples_of tl),
    }

/// The architectures llc on PATH was built with, from `llc --version`.
#[partial]
pub def TargetSpec.registered_archs : IO (List String) := do {
    let cap <- Proc.capture "llc" ["--version"];
    match cap {
        Pair.pair _code out => return (TargetSpec.archs_of out),
    }
}

/// The `Registered Targets:` block's arch words -- the first token of every
/// line after that header. An output with no header (a failed `llc`) is empty,
/// which callers must read as "no oracle", not "no targets".
#[partial]
def TargetSpec.archs_of (text : String) : List String :=
    TargetSpec.archs_after text false

/// `rest` shrinks by one line per call and the empty `rest` is the
/// terminator. Without that case the blank-line skip below cannot stop --
/// `line_rest ""` is `""` too, so it recurs forever and the compiled driver
/// dies on the stack (the self-hosted checker sees nothing wrong).
#[partial]
def TargetSpec.archs_after (rest : String) (seen : Bool) : List String :=
    if String.is_empty rest
    then List.empty
    else let line := String.trim (TargetSpec.up_to "\n" rest) in
    if String.is_empty line then TargetSpec.archs_after (TargetSpec.line_rest rest) seen
    else if seen then List.cons (TargetSpec.up_to " " line) (TargetSpec.archs_after (TargetSpec.line_rest rest) seen)
    else if String.beq line "Registered Targets:" then TargetSpec.archs_after (TargetSpec.line_rest rest) true
    else TargetSpec.archs_after (TargetSpec.line_rest rest) seen

/// Whether llc's registered `archs` covers the architecture `triple` names.
///
/// Prefix, with `_` and `-` dropped from both sides: llc registers `x86-64`
/// where triples say `x86_64`, `riscv64` where they say `riscv64gc` (llc
/// rejects that spelling itself), and `thumb` where they say `thumbv7em`. A
/// false accept is the safe direction -- llc fails loudly on its own -- where a
/// false reject would refuse a target that works.
#[partial]
pub def TargetSpec.arch_registered (archs : List String) (triple : String) : Bool :=
    TargetSpec.any_arch archs (TargetSpec.letters (TargetSpec.first_component triple))

#[partial]
def TargetSpec.any_arch (archs : List String) (want : String) : Bool :=
    match archs {
        List.empty => false,
        List.cons hd tl =>
            if String.starts_with (TargetSpec.letters hd) want then true
            else TargetSpec.any_arch tl want,
    }

/// `s` with `_` and `-` dropped, so the two spellings of one arch compare equal.
#[partial]
def TargetSpec.letters (s : String) : String :=
    TargetSpec.letters_from s (String.length s) 0

#[partial]
def TargetSpec.letters_from (s : String) (len : I64) (i : I64) : String :=
    if I64.lt i len then
        let c := String.slice s i 1 in
        let rest := TargetSpec.letters_from s len (i + 1) in
        if String.beq c "_" then rest
        else if String.beq c "-" then rest
        else String.concat c rest
    else ""

/// `triple`'s architecture word: everything before its first `-`.
def TargetSpec.first_component (triple : String) : String :=
    TargetSpec.up_to "-" triple

/// One `--print-targets` line: the triple, and llc's argv when it says more
/// than the triple does.
pub def TargetSpec.describe (t : TargetSpec) : String :=
    let argv := TargetSpec.joined " " (TargetSpec.llc_argv t) in
    if String.is_empty argv then t.triple
    else String.concat t.triple (String.concat "  (llc " (String.concat argv ")"))

/// A `--print-targets` line per spec, newline-separated.
#[partial]
pub def TargetSpec.describe_all (archs : List String) (specs : List TargetSpec) : String :=
    match specs {
        List.empty => "",
        List.cons hd tl =>
            // `archs` is read by the recursion and by `marked`; `Clone` (a
            // `List String` has one) supplies the second owner.
            match Clone.clone archs {
                Pair.pair for_rest for_line =>
                    let rest := TargetSpec.describe_all for_rest tl in
                    let line := TargetSpec.marked for_line hd in
                    if String.is_empty rest
                    then line
                    else String.concat line (String.concat "\n" rest),
            }
    }

/// `t`'s line, marked when this llc cannot build for it.
#[partial]
def TargetSpec.marked (archs : List String) (t : TargetSpec) : String :=
    if TargetSpec.arch_registered archs t.triple then TargetSpec.describe t
    else String.concat (TargetSpec.describe t)
        (String.concat "  (llc registers no " (String.concat (TargetSpec.first_component t.triple) ")"))

/// `xs` joined by `sep`; empty for an empty list.
#[partial]
pub def TargetSpec.joined (sep : String) (xs : List String) : String :=
    match xs {
        List.empty => "",
        List.cons hd tl =>
            let rest := TargetSpec.joined sep tl in
            if String.is_empty rest then hd else String.concat hd (String.concat sep rest),
    }

/// The `--print-targets` architecture list, or the note that there is none --
/// an llc that could not answer must not print as an empty list of targets.
pub def TargetSpec.arch_line (archs : List String) : String :=
    match archs {
        List.empty => "(llc --version listed none; `--target` accepts any name unvalidated)",
        List.cons hd tl => TargetSpec.joined ", " (List.cons hd tl)
    }

/// `triple` -> what `--target` fails with.
#[partial]
def TargetSpec.unknown_message (triple : String) : String :=
    String.concat "unknown target `"
        (String.concat triple
            (String.concat "`: llc registers no `"
                (String.concat (TargetSpec.first_component triple)
                    "` architecture -- `monad print-targets` lists what this compiler knows")))

/// The target this compiler is running on.
///
/// `clang -dumpmachine` rather than `llc --version`'s "Default target": the
/// C compiler is the one that has to agree with the objects llc emits, and
/// it is the one the link step will call. The probe is then answered from
/// `known_targets`, so a host the table measured gets its flags (see
/// `table_or`). A toolchain that cannot answer
/// leaves the historical x86_64 default in place, loudly -- a silent
/// fallback here would compile for the wrong machine and fail at ld, which
/// is a worse diagnostic than the one printed.
#[partial]
pub def TargetSpec.native : IO TargetSpec := do {
    let cap <- Proc.capture "clang" ["-dumpmachine"];
    match cap {
        Pair.pair _ out => do {
            let probed := TargetSpec.first_line out;
            if String.is_empty probed then do {
                println "note: `clang -dumpmachine` named no triple; assuming x86_64-unknown-linux-gnu";
                return (TargetSpec.table_or "x86_64-unknown-linux-gnu")
            } else return (TargetSpec.table_or probed)
        }
    }
}

/// `text`'s first line, trimmed.
///
/// `Proc.capture` merges stderr, and a wrapper that warns puts the warning on
/// line 1 -- but `clang -dumpmachine` puts its answer on its FIRST line, so
/// this is the end of the stream the answer is at for that tool. A tool that
/// appends to stderr rather than prepending needs `last_line` instead.
#[partial]
def TargetSpec.first_line (text : String) : String :=
    String.trim (TargetSpec.up_to "\n" text)

/// `text`'s last non-empty line, trimmed -- for a tool that appends rather
/// than prepends, which is `clang --print-target-triple` behind the nix
/// wrapper's warning.
#[partial]
def TargetSpec.last_line (text : String) : String :=
    TargetSpec.last_line_go text ""

#[partial]
def TargetSpec.last_line_go (rest : String) (acc : String) : String :=
    if String.is_empty (String.trim rest) then acc
    else TargetSpec.last_line_go (TargetSpec.line_rest rest) (TargetSpec.first_line rest)

/// `text` after its first line (empty when it has no newline left).
#[partial]
def TargetSpec.line_rest (text : String) : String :=
    let at := TargetSpec.char_at text (String.length text) 0 "\n" in
    if I64.lt at 0 then "" else String.drop (at + 1) text

/// `s` up to its first `ch`, or the whole of `s` when `ch` does not occur.
def TargetSpec.up_to (ch : String) (s : String) : String :=
    let at := TargetSpec.char_at s (String.length s) 0 ch in
    if I64.lt at 0 then s else String.slice s 0 at

/// Byte index of the first `ch` in `text` at or after `from`, or -1.
///
/// `#[partial]`: `from` counts UP, which the structural termination
/// checker cannot see is bounded by `len`.
#[partial]
def TargetSpec.char_at (text : String) (len : I64) (from : I64) (ch : String) : I64 :=
    if I64.lt from len
    then if String.beq (String.slice text from 1) ch then from
        else TargetSpec.char_at text len (from + 1) ch
    else -1

/// The header line and the indented `arch - description` lines llc prints, with
/// the versions and build flags before them, which must not become arch words.
#[test]
def test_archs_of_reads_the_registered_block : Bool :=
    let text := "LLVM (http://llvm.org/):\n  LLVM version 21.1.8\n  Optimized build.\n\n  Registered Targets:\n    aarch64     - AArch64 (little endian)\n    riscv64     - 64-bit RISC-V\n    x86-64      - 64-bit X86: EM64T and AMD64\n" in
    String.beq (TargetSpec.joined "," (TargetSpec.archs_of text)) "aarch64,riscv64,x86-64"

/// An llc that failed prints no header, which is no oracle -- callers accept
/// the target rather than reject it -- so this must be empty, not garbage.
#[test]
def test_archs_of_without_the_header_is_empty : Bool :=
    List.is_empty (TargetSpec.archs_of "LLVM (http://llvm.org/):\n  LLVM version 21.1.8\n")

/// The three measured spellings llc's arch words disagree with triples about.
#[test]
def test_arch_registered_normalises_the_spellings : Bool :=
    let archs := ["aarch64", "riscv64", "thumb", "wasm32", "x86-64"] in
    TargetSpec.arch_registered archs "x86_64-unknown-linux-gnu"
        && TargetSpec.arch_registered archs "riscv64gc-unknown-linux-gnu"
        && TargetSpec.arch_registered archs "aarch64-apple-darwin"
        && TargetSpec.arch_registered archs "thumbv7em-none-eabi"
        && TargetSpec.arch_registered archs "wasm32-unknown-wasip1"

#[test]
def test_arch_registered_rejects_an_unknown_architecture : Bool :=
    TargetSpec.arch_registered ["aarch64", "x86-64"] "bogus-target-xyz" == false

/// The llc argv is printed only when it says more than the triple already does,
/// so the four targets that need no extra spelling stay one token long.
#[test]
def test_describe_names_the_llc_spelling_only_when_it_differs : Bool :=
    let riscv := TargetSpec.mk "riscv64gc-unknown-linux-gnu" "riscv64-unknown-linux-gnu" ["-mattr=+m,+a,+f,+d,+c", "-target-abi=lp64d", "-relocation-model=pic"] 64 in
    let linux := TargetSpec.mk "x86_64-unknown-linux-gnu" "" List.empty 64 in
    String.beq (TargetSpec.describe linux) "x86_64-unknown-linux-gnu"
        && String.beq (TargetSpec.describe riscv)
            "riscv64gc-unknown-linux-gnu  (llc -mtriple=riscv64-unknown-linux-gnu -mattr=+m,+a,+f,+d,+c -target-abi=lp64d -relocation-model=pic)"

#[test]
def test_describe_all_marks_what_this_llc_cannot_build : Bool :=
    String.beq (TargetSpec.describe_all ["aarch64"] [
        TargetSpec.mk "aarch64-unknown-linux-gnu" "" List.empty 64,
        TargetSpec.mk "wasm32-unknown-wasip1" "" List.empty 32,
    ]) "aarch64-unknown-linux-gnu\nwasm32-unknown-wasip1  (llc registers no wasm32)"

#[test]
def test_unknown_message_names_the_architecture : Bool :=
    String.beq (TargetSpec.unknown_message "bogus-target-xyz")
        "unknown target `bogus-target-xyz`: llc registers no `bogus` architecture -- `monad print-targets` lists what this compiler knows"

/// The llc spelling reaches the same entry as the measured one, so
/// `--target riscv64-unknown-linux-gnu` gets lp64d and PIC instead of the
/// empty argv a table miss would hand it.
#[test]
def test_lookup_answers_the_llc_spelling_too : Bool :=
    String.beq (TargetSpec.describe (TargetSpec.table_or "riscv64-unknown-linux-gnu"))
        (TargetSpec.describe (TargetSpec.table_or "riscv64gc-unknown-linux-gnu"))

/// The x86_64 entry is a table hit and is already flagless, which is what keeps
/// the native argv byte-identical to what it was before targets existed.
#[test]
def test_x86_64_stays_flagfree : Bool :=
    List.is_empty (TargetSpec.llc_argv (TargetSpec.table_or "x86_64-unknown-linux-gnu"))

/// A triple the table does not know passes no `-mtriple` and no flags, exactly
/// as `unvalidated` builds it: a miss, not a wrong hit.
#[test]
def test_unknown_triple_is_untouched : Bool :=
    String.beq (TargetSpec.describe (TargetSpec.table_or "bogus-target-xyz")) "bogus-target-xyz"

/// An empty name is not a spelling of anything. Every entry but riscv64 has an
/// empty `llc_triple`, so without the guard in `names` the first of them would
/// answer it.
#[test]
def test_empty_name_matches_no_entry : Bool :=
    match TargetSpec.lookup TargetSpec.known_targets "" {
        Option.some _ => false,
        Option.none => true,
    }

#[test]
def test_target_kind_of_triple : Bool :=
    String.beq (TargetKind.name (TargetKind.of_triple "wasm32-unknown-wasip1")) "wasi"
        && String.beq (TargetKind.name (TargetKind.of_triple "wasm32-unknown-unknown")) "web"
        && String.beq (TargetKind.name (TargetKind.of_triple "x86_64-unknown-linux-gnu")) "native"

/// Both Windows spellings land on the windows kind. The toolchain triple is
/// `x86_64-pc-windows-gnu`; the cross cc (and nixpkgs' attribute) says
/// `x86_64-w64-mingw32`, and a user may type either -- neither may fall
/// through to `native`, which would link a PE object with the host's ELF
/// linker and fail with an error that names neither the target nor the flag.
#[test]
def test_windows_spellings_are_the_windows_kind : Bool :=
    String.beq (TargetKind.name (TargetKind.of_triple "x86_64-pc-windows-gnu")) "windows"
        && String.beq (TargetKind.name (TargetKind.of_triple "x86_64-w64-mingw32")) "windows"
        && Bool.not (TargetKind.is_wasm TargetKind.windows)

/// A windows build's output is a `.exe`, and the suffix is applied once. The
/// `native` arm still answers "" -- windows must not have changed that, since
/// every host build's output name depends on it.
#[test]
def test_windows_output_gets_an_exe_suffix_once : Bool :=
    String.beq (TargetKind.output_ext TargetKind.windows) ".exe"
        && String.beq (TargetPlan.output_name (TargetPlan.windows_plan "x86_64-pc-windows-gnu" "cc") "hello") "hello.exe"
        && String.beq (TargetPlan.output_name (TargetPlan.windows_plan "x86_64-pc-windows-gnu" "cc") "hello.exe") "hello.exe"
        && String.beq (TargetPlan.output_name (TargetPlan.native_plan "x86_64-unknown-linux-gnu") "hello") "hello"

/// The windows plan carries the runtime define on BOTH the compile and the
/// link, because `platform_win32.c` is selected by it at compile time while
/// the link is what must not pull `-lgc` dynamically. `-static` is what makes
/// the `.exe` self-contained: measured, without it the image imports
/// libgc-1.dll and dies at load on a machine that has none.
#[test]
def test_windows_plan_is_static_and_self_contained : Bool :=
    let plan := TargetPlan.windows_plan "x86_64-pc-windows-gnu" "x86_64-w64-mingw32-gcc" in
    String.beq plan.clang "x86_64-w64-mingw32-gcc"
        && String.beq plan.triple "x86_64-pc-windows-gnu"
        && String.beq plan.output_ext ".exe"
        && List.length plan.compile_flags == 1
        && (match plan.link_flags {
            List.cons _ rest => List.length rest == 2,
            List.empty => false,
        })

/// `MONAD_WINDOWS_CC` wins, and an empty value reads as unset rather than as
/// a request to execute "" as a compiler.
#[test]
def test_windows_cc_precedence : Bool :=
    String.beq (TargetPlan.windows_cc (Option.some "/x/cc")) "/x/cc"
        && String.beq (TargetPlan.windows_cc (Option.some "   ")) "x86_64-w64-mingw32-gcc"
        && String.beq (TargetPlan.windows_cc (Option.some "/x/cc ")) "/x/cc"
        && String.beq (TargetPlan.windows_cc Option.none) "x86_64-w64-mingw32-gcc"

/// The windows table entry is a plain header-carried target: no `-mtriple`, no
/// ABI flags. llc's own x86-64 default IS the Windows x64 calling convention,
/// so anything here would be a second spelling of the same fact.
#[test]
def test_windows_entry_is_flagfree : Bool :=
    let t := TargetSpec.table_or "x86_64-pc-windows-gnu" in
    List.is_empty (TargetSpec.llc_argv t)
        && I64.beq t.pointer_bits 64
        && String.beq (TargetKind.name (TargetKind.of_triple t.triple)) "windows"

/// The diagnostic names the variable it read and the compiler it could not
/// run, and says out loud that the compiler itself still runs here -- the
/// deferred half of the experiment is a Windows-HOSTED compiler, not this.
#[test]
def test_missing_cc_message_names_the_variable_and_the_cc : Bool :=
    let m := TargetPlan.missing_cc_message "x86_64-pc-windows-gnu" "x86_64-w64-mingw32-gcc" in
    String.contains m "MONAD_WINDOWS_CC"
        && String.contains m "x86_64-w64-mingw32-gcc"
        && String.contains m "windows"
        && String.contains m "still RUNS on this machine"

#[test]
def test_wasm_aliases_resolve_to_a_known_entry : Bool :=
    let t := TargetSpec.table_or (TargetSpec.alias "wasm32-wasip1") in
    String.beq (TargetSpec.alias "wasm32-wasip1") "wasm32-unknown-wasip1"
        && String.beq (TargetSpec.alias "wasm32-wasi") "wasm32-unknown-wasip1"
        && String.beq t.triple "wasm32-unknown-wasip1"

#[test]
def test_wasm64_is_classified_wasm_but_rejected : Bool :=
    String.beq (TargetKind.name (TargetKind.of_triple "wasm64-unknown-unknown")) "web"
        && Bool.not (TargetPlan.is_supported_wasm_triple "wasm64-unknown-unknown")
        && TargetPlan.is_supported_wasm_triple "wasm32-unknown-wasip1"

#[test]
def test_web_plan_uses_the_host_clang : Bool :=
    match TargetPlan.for_wasm TargetKind.web "wasm32-unknown-unknown" "clang" "" {
        { clang, triple, .. } =>
            String.beq clang "clang" && String.beq triple "wasm32-unknown-unknown",
    }

/// `MONAD_WEB_CC` wins, then the SDK's clang, then the host clang.
#[test]
def test_web_cc_precedence : Bool :=
    String.beq (TargetPlan.web_cc (Option.some "/x/clang") (Option.some "/sdk")) "/x/clang"
        && String.beq (TargetPlan.web_cc (Option.some "  ") (Option.some "/sdk")) "/sdk/bin/clang"
        && String.beq (TargetPlan.web_cc Option.none (Option.some "/sdk")) "/sdk/bin/clang"
        && String.beq (TargetPlan.web_cc Option.none Option.none) "clang"

#[test]
def test_output_ext_is_shared_by_both_wasm_profiles : Bool :=
    String.beq (TargetKind.output_ext TargetKind.wasi) ".wasm"
        && String.beq (TargetKind.output_ext TargetKind.web) ".wasm"
        && String.beq (TargetKind.output_ext TargetKind.native) ""
        && String.beq (TargetPlan.output_name_for TargetKind.web "fib") "fib.wasm"
        && String.beq (TargetPlan.output_name_for TargetKind.web "fib.wasm") "fib.wasm"

#[test]
def test_wasm_output_gets_the_wasm_suffix_once : Bool :=
    let plan := TargetPlan.for_wasm TargetKind.wasi "wasm32-unknown-wasip1" "/sdk/clang" "/sdk/sysroot" in
    String.beq (TargetPlan.output_name plan "fib") "fib.wasm"
        && String.beq (TargetPlan.output_name plan "fib.wasm") "fib.wasm"

#[test]
def test_native_output_name_is_untouched : Bool :=
    String.beq (TargetPlan.output_name (TargetPlan.native_plan "x86_64-unknown-linux-gnu") "fib") "fib"
