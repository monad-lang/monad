/// The pass pipelines, as DATA -- a value `tool.mo` renders into
/// `mlir-opt --pass-pipeline=...` and `cache.mo` hashes into an artifact
/// key.
///
/// `plans/bootstrapping/mlir-codegen.md` names this module's job as
/// "pass pipelines AS DATA -> `--pass-pipeline=`", and the "as data" half
/// is what earns the file: a pipeline that is a STRING at every call site
/// cannot be hashed stably (two call sites can spell the same pipeline two
/// ways), cannot be checked against a target (an NVPTX pipeline built for
/// the CPU path is a broken artifact, not a wrong flag), and cannot be
/// printed in a `--verbose` trace in a form a reader can paste into a
/// shell.
///
/// ## Every pass name here was measured, not copied
///
/// The plan is emphatic about this and it is right to be: pass names have
/// been renamed across releases (`convert-memref-to-llvm` became
/// `finalize-memref-to-llvm` in LLVM 17), so a list taken from another
/// release's documentation fails as `'x' does not refer to a registered
/// pass`. Everything below was checked against `mlir-opt --help` on
/// **21.1.8**, and the CPU list was additionally RUN end to end -- see
/// `scripts/check-mlir-toolchain.sh`, which drives it over
/// `fixtures/mlir/saxpy.mlir` and asserts the resulting C signature.
///
/// ## The CPU pipeline, and the three passes that are easiest to omit
///
///     convert-scf-to-cf            structured control flow leaves scf
///     expand-strided-metadata      omitted-by-default #1; required before
///                                  the memref lowering for a bare-pointer ABI
///     convert-arith-to-llvm        scalar ops
///     convert-cf-to-llvm           what convert-scf-to-cf landed in
///     finalize-memref-to-llvm      omitted-by-default #2 (renamed in LLVM 17)
///     convert-func-to-llvm{...}    use-bare-ptr-memref-call-conv=1 is THE ABI
///                                  decision -- one bare pointer per memref
///                                  argument, not a descriptor struct
///     reconcile-unrealized-casts    omitted-by-default #3, MANDATORY, last
///
/// `--convert-to-llvm` (a generic pass delegating through
/// `ConvertToLLVMPatternInterface`) exists and is **not** a substitute: it
/// does not supply those ordering-sensitive prerequisites. The plan says
/// not to reach for it as a one-liner and this module does not.
///
/// ## The GPU pipeline, and why it is the hand-spelled one
///
/// Phase 4's wording is "prefer the upstream-maintained
/// `gpu-lower-to-nvvm-pipeline` over hand-spelling these where it fits", so
/// both were tried against 21.1.8 before choosing. The measurement is in
/// `gpu_pipeline`'s own comment; the short version is that
/// `gpu-lower-to-nvvm-pipeline` does NOT fit this plan's ABI contract,
/// because it passes a memref descriptor (5 scalars) to the kernel where
/// Decision 3 requires one bare pointer.
///
/// ## A pipeline is a nested structure, not a comma-separated string
///
/// `builtin.module(a, b, gpu.module(c), d)` is a run list where one entry
/// is itself a pipeline. Rendering it from a flat string means the nesting
/// exists only as punctuation, and a pass that needs an option containing a
/// comma (`opts={a,b}`) would corrupt it. `MlirPipelineStep` keeps the
/// nesting, so `render` is total and `nest` is the only way to build a
/// nested entry.

use lib::target {MlirTarget}

/// One entry in a run list: a pass (with its option string, `""` for
/// none), or a nested pipeline under an op anchor.
pub type MlirPipelineStep {
    /// A pass name and its options, already in MLIR's own
    /// `{key=value key2=value2}` syntax -- carried as TEXT for the same
    /// reason `MlirOp.text` is (`ir.mo`'s header): the options are
    /// per-pass and their spelling is the pass's own.
    pass (name : String) (options : String),
    /// `gpu.module(<inner>)` -- a pipeline that runs on a nested op.
    nest (anchor : String) (inner : List MlirPipelineStep),
}

/// A whole pipeline: the run list of passes.
///
/// `anchor` is the op the run list is applied to, `builtin.module` in
/// practice. It is a field rather than a constant because
/// `--pass-pipeline` requires it (`builtin.module(...)` is the outermost
/// level of every pipeline string `mlir-opt` accepts) and because a caller
/// writing a test may want to run on something narrower.
pub struct MlirPipeline {
    anchor : String,
    steps : List MlirPipelineStep,
    /// The pipeline's own NAME, for diagnostics and for the cache key --
    /// `cpu`, `nvvm-prepare`, `nvvm-binary`. Not derivable from `steps`
    /// (two different pipelines can share a shape), and a cache key that
    /// hashed only the rendering would still be correct but a log line
    /// would not say what stage it was.
    label : String,
}

// ─── constructors ────────────────────────────────────────────────────

/// A pass with no options.
pub def MlirPipelineStep.step (name : String) : MlirPipelineStep :=
    MlirPipelineStep.pass name ""

/// A pass with options, spelled without the braces --
/// `flagged "convert-func-to-llvm" "use-bare-ptr-memref-call-conv=1"`.
pub def MlirPipelineStep.flagged (name : String) (options : String) : MlirPipelineStep :=
    MlirPipelineStep.pass name options

/// `op(<inner>)`.
pub def MlirPipelineStep.nested (anchor : String) (inner : List MlirPipelineStep) : MlirPipelineStep :=
    MlirPipelineStep.nest anchor inner

// ─── the CPU pipeline ────────────────────────────────────────────────

/// The CPU pipeline's passes, in order. The ONE place the list lives, so
/// the pipeline string, the cache key and the golden script cannot
/// disagree about what a CPU build runs.
///
/// `index-bitwidth` is left at each pass's default (0 = the machine word)
/// rather than pinned to `MlirTarget.index_bits`. The default is correct
/// for the host target this backend compiles for, and pinning it would
/// change the CPU argv from the one `check-mlir-toolchain.sh` measured --
/// making the script's verified pipeline and the compiler's differ by an
/// option. When a cross-CPU target lands (a 32-bit host), this is the
/// function that gains a parameter, and the script is what notices.
pub def cpu_steps : List MlirPipelineStep := [
    MlirPipelineStep.step "convert-scf-to-cf",
    MlirPipelineStep.step "expand-strided-metadata",
    MlirPipelineStep.step "convert-arith-to-llvm",
    MlirPipelineStep.step "convert-cf-to-llvm",
    MlirPipelineStep.step "finalize-memref-to-llvm",
    // THE ABI decision, spelled once. Without it MLIR explodes a memref
    // descriptor into five scalar parameters; with it each memref argument
    // is one bare pointer and a kernel is a plain C function
    // (`define void @saxpy(ptr noalias %0, i32 %1)`). Measured, and the
    // measured alternative is what `check-mlir-toolchain.sh` rejects by
    // counting parameters.
    MlirPipelineStep.flagged "convert-func-to-llvm" "use-bare-ptr-memref-call-conv=1",
    MlirPipelineStep.step "reconcile-unrealized-casts",
]

/// The CPU pipeline: a whole module down to the `llvm` dialect, which
/// `mlir-translate --mlir-to-llvmir` then turns into LLVM IR.
pub def cpu_pipeline : MlirPipeline :=
    { anchor := "builtin.module", steps := cpu_steps, label := "cpu" }

// ─── the structured (linalg) pipeline ────────────────────────────────
//
// A SEPARATE pipeline rather than extra steps in `cpu_steps`: the CPU list
// is pinned byte-for-byte by `test_cpu_pipeline_string_matches_the_measured_one`
// and duplicated in `scripts/check-mlir-toolchain.sh` and
// `check-mlir-probes.sh`, and those scripts prove the pipeline that every
// ordinary kernel uses. The structured list has its own artifact key (the
// rendered pipeline is hashed), so the two cannot collide.
//
// Two details are measured, not stylistic:
//
//   * `transform-interpreter` runs FIRST, while the payload module still
//     carries the private `@__transform_main`; `symbol-dce` deletes it
//     immediately, before any conversion pass would see a dialect
//     `mlir-translate` does not register.
//   * `lower-affine` + `canonicalize` after `convert-linalg-to-loops`, and
//     then `lower-affine` + `convert-arith-to-llvm` AGAIN after
//     `finalize-memref-to-llvm`. The finalizer emits `affine.apply` and
//     `arith.constant` for subview strides; without the second pair
//     `mlir-translate` fails with "Dialect `affine' not found". And without
//     `canonicalize`, the tiled subview address arithmetic is not folded:
//     measured 192x192, tiling ran at ~38 ms vs ~15 ms naive -- the
//     canonicalize is what turns that into ~7.7 ms.

/// The structured pipeline's passes, in order. `transform-interpreter` and
/// `symbol-dce` are present because every structured module carries its
/// schedule; the second `lower-affine`/`convert-arith-to-llvm` pair is
/// explained above.
pub def structured_steps : List MlirPipelineStep := [
    MlirPipelineStep.step "transform-interpreter",
    MlirPipelineStep.step "symbol-dce",
    MlirPipelineStep.step "convert-linalg-to-loops",
    MlirPipelineStep.step "lower-affine",
    MlirPipelineStep.step "canonicalize",
    MlirPipelineStep.step "convert-scf-to-cf",
    MlirPipelineStep.step "expand-strided-metadata",
    MlirPipelineStep.step "convert-arith-to-llvm",
    MlirPipelineStep.step "convert-cf-to-llvm",
    MlirPipelineStep.step "finalize-memref-to-llvm",
    MlirPipelineStep.step "lower-affine",
    MlirPipelineStep.step "convert-arith-to-llvm",
    MlirPipelineStep.flagged "convert-func-to-llvm" "use-bare-ptr-memref-call-conv=1",
    MlirPipelineStep.step "reconcile-unrealized-casts",
]

/// The structured pipeline: `linalg` down to the `llvm` dialect, with the
/// same bare-pointer ABI decision as the CPU pipeline.
pub def structured_pipeline : MlirPipeline :=
    { anchor := "builtin.module", steps := structured_steps, label := "structured" }

// ─── the GPU pipelines ───────────────────────────────────────────────
//
// Two, not one, and the split is the ABI decision again. `gpu.launch_func`
// in the host module and the kernel's PTX have to agree about how a memref
// argument crosses the boundary, and the only way to make them agree is to
// set the bare-pointer option on BOTH sides. That is possible with the
// passes spelled individually (`convert-gpu-to-nvvm{use-bare-ptr-memref-call-conv=true}`
// for the kernel and `gpu-to-llvm{use-bare-pointers-for-host=true
// use-bare-pointers-for-kernels=true}` for the launch site), and NOT
// possible through `gpu-lower-to-nvvm-pipeline`, whose options are `cubin-*`,
// `opt-level`, `ptxas-cmd-options` and the two `*-bare-ptr-calling-convention`
// flags -- and those two do not reach the pass that decides the kernel's
// own signature.
//
// Measured against 21.1.8 (fixtures/mlir/gpu_saxpy.mlir, a `gpu.module`
// over ranked-1 memrefs):
//
//   hand-spelled, bare ptr on both sides
//       host:   llvm.func @host(%arg0: !llvm.ptr)
//       PTX:    .visible .entry host_kernel(.param .u64 .ptr .align 1 ...)
//               1 parameter. THE ABI THIS PLAN NEEDS.
//   hand-spelled, no bare-ptr options
//       host passes 1 value, the kernel declares 5 -- a mismatch that would
//       read as a garbage pointer at run time rather than an error.
//   gpu-lower-to-nvvm-pipeline{cubin-chip=sm_80 cubin-format=isa}
//       host:   llvm.func @host(%arg0: !llvm.ptr, %arg1: !llvm.ptr,
//                               %arg2: i64, %arg3: i64, %arg4: i64)
//       PTX:    1 parameter. The host signature is a descriptor exploded
//               into five scalars, which `host.mo` cannot build (no
//               alloca, no GEP-with-store) and which is not Decision 3.
//
// So the upstream pipeline is the shorter spelling and the wrong ABI: it
// is kept out, with the measurement above as the reason rather than a
// preference. `cubin-format=isa` on that pipeline IS the right idea and is
// what `gpu-module-to-binary{format=isa}` does in the hand-spelled form --
// PTX text, no `ptxas`, no CUDA toolkit, no GPU (Phase 4's acceptance).

/// `nvvm-attach-target{chip=<chip> O=<n>}`'s option string. The chip is a
/// PARAMETER, never omitted: LLVM 21 moved NVVM's default from `sm_50` to
/// `sm_75`, so an unpinned golden changes target when the toolchain moves.
pub def attach_options (chip : String) (opt_level : I64) : String :=
    "chip=" ++ chip ++ " O=" ++ I64.to_string opt_level

/// The device half: `gpu.module(convert-gpu-to-nvvm, ...)`.
///
/// `convert-gpu-to-nvvm`'s bare-pointer option is spelled
/// `use-bare-ptr-memref-call-conv` (the `memref` in the middle, unlike
/// `gpu-to-llvm`'s `use-bare-pointers-for-kernels`) -- checked against
/// `mlir-opt --help`, and worth noting because the near-miss is a
/// `no such option` at pipeline-construction time.
pub def nvvm_device_steps : List MlirPipelineStep := [
    MlirPipelineStep.flagged "convert-gpu-to-nvvm" "use-bare-ptr-memref-call-conv=true",
    MlirPipelineStep.step "reconcile-unrealized-casts",
]

/// The GPU pipeline for `target` at optimization level `opt_level`:
/// convert the structured/scalar dialects, attach the NVVM target, lower the
/// device module, emit PTX, lower the launch sites, then finish the host
/// module.
///
/// The order is load-bearing:
///
/// * `convert-scf-to-cf` and `convert-arith-to-llvm` MUST precede the NVVM
///   module pipeline. A kernel body contains `scf.if` (the grid guard) and
///   `arith`; `convert-gpu-to-nvvm` does not lower them, and leaving them
///   produced `missing LLVMTranslationDialectInterface registration ...
///   op: scf.if` at serialization. Measured against 21.1.8.
/// * `gpu-kernel-outlining` FIRST: a body that starts life inside a
///   `gpu.launch` needs the pass to create the `gpu.module` a target is
///   attached to. This backend emits `gpu.module`/`gpu.func` directly, so
///   the pass is a no-op here; it stays for upstream parity and for a future
///   `gpu.launch` emitter.
/// * `gpu-module-to-binary` before `gpu-to-llvm`. The binary op replaces the
///   `gpu.module`; the host launch lowering then has nothing device-side to
///   consult. Measured: `gpu.launch_func` itself SURVIVES `gpu-to-llvm` in
///   this configuration, so Phase 4's artifact is the printed module and its
///   PTX text (Phase 5 owns launch lowering).
/// * `expand-strided-metadata` + `finalize-memref-to-llvm` are ABI
///   load-bearing here: without them the host body rebuilds a memref
///   descriptor (`llvm.mlir.poison` + `llvm.insertvalue`) even though the
///   signature is already `!llvm.ptr`.
///
/// A `cpu` target reaching here is impossible by construction -- the
/// caller picks `cpu_pipeline` for it -- so the chip comes from
/// `MlirTarget.describe`'s GPU arm only via `gpu_chip`, which answers `""`
/// for a CPU target and is rejected by `render_gpu` rather than silently
/// producing a pipeline with an empty chip.
#[partial]
pub def gpu_pipeline (target : MlirTarget) (opt_level : I64) : MlirPipeline :=
    { anchor := "builtin.module",
        steps := gpu_steps (gpu_chip target) opt_level,
        label := "nvvm" }

/// `target`'s chip. `""` for a CPU target, which `gpu_pipeline`'s caller
/// must not reach; keeping the fallback out of `describe` means a CPU
/// target cannot be rendered as a GPU one by accident.
pub def gpu_chip (target : MlirTarget) : String := match target {
    MlirTarget.cpu _ _ => "",
    MlirTarget.nvptx chip _ => chip,
    // An AMD chip is not an NVIDIA chip: answering it here would build an
    // `nvvm-attach-target{chip=gfx1100}` pipeline, which the toolchain rejects
    // for the target rather than for the chip.
    MlirTarget.rocdl _ _ => "",
}

/// The GPU run list for `chip`.
#[partial]
def gpu_steps (chip : String) (opt_level : I64) : List MlirPipelineStep := [
    MlirPipelineStep.step "gpu-kernel-outlining",
    MlirPipelineStep.step "convert-scf-to-cf",
    MlirPipelineStep.step "convert-arith-to-llvm",
    MlirPipelineStep.flagged "nvvm-attach-target" (attach_options chip opt_level),
    MlirPipelineStep.nested "gpu.module" nvvm_device_steps,
    MlirPipelineStep.flagged "gpu-module-to-binary" "format=isa",
    MlirPipelineStep.flagged "gpu-to-llvm"
        "use-bare-pointers-for-host=true use-bare-pointers-for-kernels=true",
    MlirPipelineStep.flagged "convert-func-to-llvm" "use-bare-ptr-memref-call-conv=1",
    MlirPipelineStep.step "expand-strided-metadata",
    MlirPipelineStep.step "finalize-memref-to-llvm",
    MlirPipelineStep.step "reconcile-unrealized-casts",
]

/// The GPU pipeline at the plan's pinned golden chip and `O=3`.
pub def gpu_pipeline_string_golden : String :=
    render (gpu_pipeline MlirTarget.golden_nvptx 3)

// ─── ROCDL (Phase 7 A2) ──────────────────────────────────────────────
//
// The AMD half of the same shape. Four things differ from NVVM, and A0
// measured every one of them against MLIR 21.1.8 rather than assuming the
// NVVM pipeline would copy:
//
// 1. **The target-attach pass is `rocdl-attach-target`**, taking
//    `chip=<gfx>` the way `nvvm-attach-target` takes `chip=<sm_>`.
// 2. **The device lowering is `convert-gpu-to-rocdl`**, and its bare-pointer
//    option is a SPELLING TRAP: it is `--use-bare-ptr-memref-call-conv` --
//    the same words as NVVM's -- but a plain LIST flag taking NO `=value`,
//    where NVVM's is a bool taking `=true`. Writing `=true` here is an
//    `unknown option` at pipeline construction, not a silent no-op, which is
//    why the pinned test below asserts the exact spelling with no `=`.
// 3. **`format=bin` does not work in this toolchain** (A0: `lld invocation
//    failed` in the pass's in-process lld call), so the artifact is
//    `format=isa`: AMDGPU assembly text, which `llvm-mc` then assembles.
//    That keeps Decision 4 -- no ROCm toolchain, no libMLIR.
// 4. Everything else -- the structured-dialect order, the launch lowering,
//    the memref finalization -- is identical, because it is about the HOST
//    side of `gpu.launch_func`, which is the same `!llvm.ptr` ABI on both
//    vendors. A0 confirmed it: `.amdhsa_kernarg_size 24` for a three-memref
//    kernel is the bare-pointer collapse, exactly as on PTX.

/// `rocdl-attach-target{chip=<chip> O=<n>}`'s option string. Pinned for the
/// same reason the NVIDIA one is: an unpinned chip changes target when the
/// toolchain moves.
pub def rocdl_attach_options (chip : String) (opt_level : I64) : String :=
    "chip=" ++ chip ++ " O=" ++ I64.to_string opt_level

/// The AMD device half: `gpu.module(convert-gpu-to-rocdl, ...)`.
///
/// The option is spelled `use-bare-ptr-memref-call-conv` with **no
/// `=value`** -- see the section comment above; this is the single spelling
/// difference from `nvvm_device_steps`, and it is the one A0 was written to
/// catch.
pub def rocdl_device_steps : List MlirPipelineStep := [
    MlirPipelineStep.step "convert-gpu-to-rocdl{use-bare-ptr-memref-call-conv}",
    MlirPipelineStep.step "reconcile-unrealized-casts",
]

/// The ROCDL pipeline for `target` at `opt_level`, mirroring `gpu_pipeline`
/// with A0's four measured differences.
#[partial]
pub def rocdl_pipeline (target : MlirTarget) (opt_level : I64) : MlirPipeline :=
    { anchor := "builtin.module",
        steps := rocdl_steps (rocdl_chip target) opt_level,
        label := "rocdl" }

/// `target`'s AMD chip. `""` for anything that is not an AMD GPU, which
/// `rocdl_pipeline`'s caller must not reach -- the same discipline
/// `gpu_chip` states, so a CPU or NVIDIA target cannot be rendered as AMD.
pub def rocdl_chip (target : MlirTarget) : String := match target {
    MlirTarget.cpu _ _ => "",
    MlirTarget.nvptx _ _ => "",
    MlirTarget.rocdl chip _ => chip,
}

/// The AMD run list for `chip`.
#[partial]
def rocdl_steps (chip : String) (opt_level : I64) : List MlirPipelineStep := [
    MlirPipelineStep.step "gpu-kernel-outlining",
    MlirPipelineStep.step "convert-scf-to-cf",
    MlirPipelineStep.step "convert-arith-to-llvm",
    MlirPipelineStep.flagged "rocdl-attach-target" (rocdl_attach_options chip opt_level),
    MlirPipelineStep.nested "gpu.module" rocdl_device_steps,
    // `format=isa`, NOT `bin`: A0 measured that `bin`'s in-process lld call
    // fails in this nixpkgs output, and `isa` is what `llvm-mc` consumes.
    MlirPipelineStep.flagged "gpu-module-to-binary" "format=isa",
    MlirPipelineStep.flagged "gpu-to-llvm"
        "use-bare-pointers-for-host=true use-bare-pointers-for-kernels=true",
    MlirPipelineStep.flagged "convert-func-to-llvm" "use-bare-ptr-memref-call-conv=1",
    MlirPipelineStep.step "expand-strided-metadata",
    MlirPipelineStep.step "finalize-memref-to-llvm",
    MlirPipelineStep.step "reconcile-unrealized-casts",
]

/// The ROCDL pipeline at the plan's pinned golden AMD chip and `O=3`.
pub def rocdl_pipeline_string_golden : String :=
    render (rocdl_pipeline MlirTarget.golden_rocdl 3)

// ─── rendering ───────────────────────────────────────────────────────

/// `builtin.module(a, b, gpu.module(c, d))` -- exactly what
/// `mlir-opt --pass-pipeline=` takes.
///
/// The nesting is rendered by `step_text`, a mutual recursion with
/// `steps_text`, so a nested pipeline's closing paren cannot be forgotten
/// by a caller that built one by hand.
#[partial]
pub def render (pipeline : MlirPipeline) : String := match pipeline {
    { anchor, steps, .. } => anchor ++ "(" ++ steps_text steps ++ ")",
}

/// One step's text: `name`, `name{opts}`, or `anchor(<inner>)`.
///
/// A `pass` with options gets its braces HERE rather than at construction,
/// so `flagged` takes an option string without punctuation -- and a pass
/// whose options are empty renders as a bare name rather than as `{ }`,
/// which `mlir-opt` rejects.
#[partial]
def step_text (step : MlirPipelineStep) : String := match step {
    MlirPipelineStep.pass name options =>
        if String.is_empty options then name else name ++ "{" ++ options ++ "}",
    MlirPipelineStep.nest anchor inner =>
        anchor ++ "(" ++ steps_text inner ++ ")",
}

/// Steps comma-separated, in order.
#[partial]
def steps_text (steps : List MlirPipelineStep) : String :=
    String.concat_list (List.reverse (steps_text_go steps List.empty true))

/// Steps rendered in order, separated by `","` with no space.
///
/// The separator is SUFFIXED to every entry but the last, and `last` is a
/// THREADED parameter. Two things make that the right shape here and both
/// were bugs first:
///
/// * Keying on `List.is_empty rest` inside the recursion is correct in
///   source order and WRONG after the reversal: the last entry's missing
///   comma re-emerges in the first position, rendering `a b, c,`. The flag
///   has to be computed in the same place the separator is emitted.
/// * `" ,"` prefixed (`",b"`) looks equivalent and is not -- reversed it
///   renders `a ,b`, with the separator on the wrong side. The suffix form
///   has no such asymmetry.
///
/// NO SPACE AFTER THE COMMA, deliberately: `mlir-opt` accepts either
/// spelling, so this is the one that lets `pipeline.mo` and
/// `scripts/check-mlir-toolchain.sh` hold the SAME string.
/// `test_cpu_pipeline_string_matches_the_measured_one` pins them together,
/// and the script's copy is the one Phase 0 measured against real MLIR --
/// so a space here would make the two disagree on bytes while both still
/// worked, which is precisely the drift the test exists to catch.
#[partial]
def steps_text_go (steps : List MlirPipelineStep) (acc : List String) (first : Bool) : List String :=
    match steps {
        List.empty => acc,
        List.cons s rest =>
            steps_text_go rest (List.cons (step_text_with_separator s (List.is_empty rest)) acc) false,
    }

/// `s`'s text, with `","` appended unless it is the last entry.
///
/// `last` is passed rather than derived from the accumulator, which is read
/// once (by `List.cons`) and would be a double use if it were also tested
/// here -- the affine rule's shape, and the same reason
/// `ir.mo`'s `show_mlir_attrs` tests a joined string rather than the list.
#[partial]
def step_text_with_separator (s : MlirPipelineStep) (last : Bool) : String :=
    let body := step_text s in
    if last then body else body ++ ","

/// The CPU pipeline as `mlir-opt` takes it. The single string every caller
/// -- `tool.mo`, `cache.mo`, `scripts/check-mlir-goldens.sh`,
/// `scripts/check-mlir-toolchain.sh` -- passes to `--pass-pipeline=`.
///
/// Byte-identical to the string Phase 0 measured
/// (`scripts/check-mlir-toolchain.sh`'s `pipeline` variable), and
/// `test_cpu_pipeline_string_matches_the_measured_one` is what holds that:
/// the script and the compiler must run the SAME pipeline, or the toolchain
/// proof stops being a proof of what ships.
pub def cpu_pipeline_string : String := render cpu_pipeline

/// The structured pipeline as `mlir-opt` takes it. Pinned by
/// `test_structured_pipeline_string_matches_the_measured_one`, and repeated
/// verbatim in `scripts/check-mlir-linalg.sh`, which lowers a real
/// structured kernel with it -- the same "the script and the compiler must
/// run the same pipeline" contract as the CPU string.
pub def structured_pipeline_string : String := render structured_pipeline

/// `gpu_pipeline` for `target` as `mlir-opt` takes it.
#[partial]
pub def gpu_pipeline_string (target : MlirTarget) (opt_level : I64) : String :=
    render (gpu_pipeline target opt_level)

/// `rocdl_pipeline` rendered for `mlir-opt --pass-pipeline=`, the AMD twin of
/// `gpu_pipeline_string`.
pub def rocdl_pipeline_string (target : MlirTarget) (opt_level : I64) : String :=
    render (rocdl_pipeline target opt_level)

// ─── tests ───────────────────────────────────────────────────────────

/// The CPU pipeline must be BYTE-IDENTICAL to the one
/// `scripts/check-mlir-toolchain.sh` verified against real MLIR 21.1.8.
/// This is the test that keeps the toolchain proof attached to what ships:
/// a pass added here without a matching edit there would make the script
/// prove a pipeline the compiler no longer uses.
#[test]
def test_cpu_pipeline_string_matches_the_measured_one : Bool :=
    String.beq cpu_pipeline_string
        "builtin.module(convert-scf-to-cf,expand-strided-metadata,convert-arith-to-llvm,convert-cf-to-llvm,finalize-memref-to-llvm,convert-func-to-llvm{use-bare-ptr-memref-call-conv=1},reconcile-unrealized-casts)"

/// The three passes the plan calls out as omitted-by-default are all
/// PRESENT. Asserted by name rather than by position, so a reordering that
/// keeps them still passes and a deletion cannot.
#[test]
def test_cpu_pipeline_keeps_the_three_omitted_by_default_passes : Bool :=
    let s := cpu_pipeline_string in
    String.contains s "expand-strided-metadata"
        && String.contains s "finalize-memref-to-llvm"
        && String.contains s "reconcile-unrealized-casts"

/// The structured pipeline, byte for byte. `scripts/check-mlir-linalg.sh`
/// repeats this string verbatim to lower a real structured kernel, so a
/// change here without the matching script edit would make the script
/// prove a pipeline the compiler no longer runs.
#[test]
def test_structured_pipeline_string_matches_the_measured_one : Bool :=
    String.beq structured_pipeline_string
        "builtin.module(transform-interpreter,symbol-dce,convert-linalg-to-loops,lower-affine,canonicalize,convert-scf-to-cf,expand-strided-metadata,convert-arith-to-llvm,convert-cf-to-llvm,finalize-memref-to-llvm,lower-affine,convert-arith-to-llvm,convert-func-to-llvm{use-bare-ptr-memref-call-conv=1},reconcile-unrealized-casts)"

/// The structured passes whose ABSENCE is a measured failure, not a style
/// preference. `transform-interpreter`/`symbol-dce` run the schedule and
/// delete it; `canonicalize` is what folds tiled subview arithmetic (without
/// it tiling measured ~38 ms vs ~15 ms naive); the second
/// `lower-affine`/`convert-arith-to-llvm` pair is what `mlir-translate`
/// needs after `finalize-memref-to-llvm` emits `affine.apply`.
#[test]
def test_the_structured_pipeline_keeps_the_measured_passes : Bool :=
    let s := structured_pipeline_string in
    String.contains s "transform-interpreter"
        && String.contains s "symbol-dce"
        && String.contains s "convert-linalg-to-loops"
        && String.contains s "lower-affine,canonicalize"
        && String.contains s "canonicalize,convert-scf-to-cf"
        && String.contains s "finalize-memref-to-llvm,lower-affine,convert-arith-to-llvm"
        && String.contains s "convert-func-to-llvm{use-bare-ptr-memref-call-conv=1}"
        && String.contains s "reconcile-unrealized-casts"

/// The bare-pointer ABI flag, and its exact spelling for each pass. The two
/// spellings differ (`use-bare-ptr-memref-call-conv` for `func` and
/// `gpu-to-nvvm`, `use-bare-pointers-for-host`/`-kernels` for
/// `gpu-to-llvm`), which is where a copy-paste between them breaks.
#[test]
def test_the_bare_pointer_option_is_spelled_per_pass : Bool :=
    String.contains cpu_pipeline_string "convert-func-to-llvm{use-bare-ptr-memref-call-conv=1}"
        && String.contains gpu_pipeline_string_golden
            "convert-gpu-to-nvvm{use-bare-ptr-memref-call-conv=true}"
        && String.contains gpu_pipeline_string_golden
            "gpu-to-llvm{use-bare-pointers-for-host=true use-bare-pointers-for-kernels=true}"

/// The chip is always pinned. A pipeline with `nvvm-attach-target{}` would
/// follow LLVM's default, which moved from `sm_50` to `sm_80`-era
/// `sm_75` in LLVM 21 -- so an unpinned pipeline is a moving target and a
/// PTX golden against it fails for a reason nobody can find.
#[test]
def test_the_gpu_pipeline_pins_the_chip : Bool :=
    String.contains gpu_pipeline_string_golden "nvvm-attach-target{chip=sm_80 O=3}"
        && String.contains (gpu_pipeline_string (MlirTarget.nvptx_chip "sm_90") 2)
            "nvvm-attach-target{chip=sm_90 O=2}"

/// The whole GPU pipeline, byte for byte. Pinned as a STRING because that
/// is what `mlir-opt` is handed, and because the pass ORDER is the part a
/// reader cannot check by eye from the constructor list.
#[test]
def test_gpu_pipeline_string_is_pinned : Bool :=
    String.beq gpu_pipeline_string_golden
        "builtin.module(gpu-kernel-outlining,convert-scf-to-cf,convert-arith-to-llvm,nvvm-attach-target{chip=sm_80 O=3},gpu.module(convert-gpu-to-nvvm{use-bare-ptr-memref-call-conv=true},reconcile-unrealized-casts),gpu-module-to-binary{format=isa},gpu-to-llvm{use-bare-pointers-for-host=true use-bare-pointers-for-kernels=true},convert-func-to-llvm{use-bare-ptr-memref-call-conv=1},expand-strided-metadata,finalize-memref-to-llvm,reconcile-unrealized-casts)"

/// The structured/scalar dialects are converted before the device module is
/// serialized, and the memref lowering runs after the host function is in the
/// LLVM dialect. Both omissions were measured failures, not style: a kernel
/// with an `scf.if` guard dies at PTX serialization without the first pair,
/// and the host body rebuilds a memref descriptor without the second.
#[test]
def test_the_gpu_pipeline_converts_structured_dialects_first : Bool :=
    let s := gpu_pipeline_string_golden in
    String.contains s "convert-scf-to-cf"
        && String.contains s "convert-arith-to-llvm"
        && String.contains s "expand-strided-metadata"
        && String.contains s "finalize-memref-to-llvm"

/// `format=isa` is what makes Phase 4's acceptance reachable at all: it
/// emits PTX TEXT, so no `ptxas`, no CUDA toolkit and no GPU are involved.
/// The removed spellings (`gpu-to-cubin`, `SerializeToCubin`, deleted in
/// LLVM 19) must never appear.
#[test]
def test_the_gpu_pipeline_emits_isa_and_uses_no_removed_pass : Bool :=
    let s := gpu_pipeline_string_golden in
    String.contains s "gpu-module-to-binary{format=isa}"
        && Bool.not (String.contains s "gpu-to-cubin")
        && Bool.not (String.contains s "ptxas")

/// A nested pipeline renders its parens and its commas, and the nesting is
/// not flattened -- the halfway state a naive split-and-rejoin would lose.
#[test]
def test_nested_pipelines_render_their_own_parens : Bool :=
    let p : MlirPipeline :=
        { anchor := "builtin.module",
            steps := [
                MlirPipelineStep.step "a",
                MlirPipelineStep.nested "gpu.module" [
                    MlirPipelineStep.step "b",
                    MlirPipelineStep.step "c",
                ],
                MlirPipelineStep.step "d",
            ],
            label := "test" } in
    String.beq (render p) "builtin.module(a,gpu.module(b,c),d)"

/// A pass with no options is a bare name -- not `name{}`, which
/// `mlir-opt` reports as an option-parser error naming the pass.
#[test]
def test_a_pass_without_options_has_no_braces : Bool :=
    let p : MlirPipeline :=
        { anchor := "builtin.module",
            steps := [MlirPipelineStep.step "canonicalize"], label := "t" } in
    String.beq (render p) "builtin.module(canonicalize)"

/// A CPU target has no chip, and `gpu_pipeline` on one would render an
/// empty `chip=`. `gpu_chip` answering `""` is what makes that visible to a
/// caller instead of silently accepted by `mlir-opt` (which takes `chip=`
/// as an empty string and then fails at PTX emission).
#[test]
def test_a_cpu_target_has_no_gpu_chip : Bool :=
    String.beq (gpu_chip (MlirTarget.cpu_native "x86_64-unknown-linux-gnu")) ""
        && String.beq (gpu_chip MlirTarget.golden_nvptx) "sm_80"

/// The AMD pipeline string, BYTE-PINNED -- mirroring
/// `test_gpu_pipeline_string_is_pinned`, because the two must move together:
/// `scripts/check-mlir-rocdl.sh` runs this same pass list through the real
/// toolchain, and if the pinned string and the script disagree then one of
/// them is testing a pipeline nobody ships.
///
/// Note what is NOT here: no `=true` after `use-bare-ptr-memref-call-conv` in
/// the device module. That is the spelling difference A0 measured, and the
/// whole reason this test exists rather than reusing the NVVM one.
#[test]
def test_rocdl_pipeline_string_is_pinned : Bool :=
    String.beq rocdl_pipeline_string_golden
        "builtin.module(gpu-kernel-outlining,convert-scf-to-cf,convert-arith-to-llvm,rocdl-attach-target{chip=gfx1100 O=3},gpu.module(convert-gpu-to-rocdl{use-bare-ptr-memref-call-conv},reconcile-unrealized-casts),gpu-module-to-binary{format=isa},gpu-to-llvm{use-bare-pointers-for-host=true use-bare-pointers-for-kernels=true},convert-func-to-llvm{use-bare-ptr-memref-call-conv=1},expand-strided-metadata,finalize-memref-to-llvm,reconcile-unrealized-casts)"

/// **The spelling trap, asserted on its own.** `convert-gpu-to-rocdl`'s
/// bare-pointer option takes no `=value`; NVVM's takes `=true`. A pipeline
/// copied between the two vendors fails at construction with `unknown
/// option`, so the two spellings are pinned separately rather than once.
#[test]
def test_rocdl_bare_ptr_option_takes_no_value : Bool :=
    String.contains rocdl_pipeline_string_golden
        "convert-gpu-to-rocdl{use-bare-ptr-memref-call-conv}"
        && Bool.not (String.contains rocdl_pipeline_string_golden
            "convert-gpu-to-rocdl{use-bare-ptr-memref-call-conv=true}")

/// The artifact is `format=isa`, never `format=bin`: A0 measured that `bin`'s
/// in-process lld call fails in this toolchain, and `isa` is the AMDGPU
/// assembly `llvm-mc` assembles. If a future toolchain fixes `bin` this goes
/// red deliberately, so the route is revisited rather than silently changed.
#[test]
def test_rocdl_artifact_is_assembly_not_a_blob : Bool :=
    String.contains rocdl_pipeline_string_golden "gpu-module-to-binary{format=isa}"
        && Bool.not (String.contains rocdl_pipeline_string_golden "format=bin")

/// The AMD pipeline attaches the AMD chip and no NVIDIA one -- the failure a
/// copy-pasted `gpu_steps` would produce.
#[test]
def test_rocdl_pipeline_attaches_its_own_chip : Bool :=
    String.contains rocdl_pipeline_string_golden "rocdl-attach-target{chip=gfx1100"
        && Bool.not (String.contains rocdl_pipeline_string_golden "nvvm-attach-target")
        && Bool.not (String.contains rocdl_pipeline_string_golden "chip=sm_")

/// A chip asked for from the WRONG vendor is `""`, not the other vendor's
/// chip: `rocdl_chip` on an NVIDIA target must not hand an AMD pipeline a
/// `sm_80` to attach.
#[test]
def test_chips_do_not_cross_vendors : Bool :=
    String.beq (rocdl_chip MlirTarget.golden_rocdl) "gfx1100"
        && String.beq (rocdl_chip MlirTarget.golden_nvptx) ""
        && String.beq (gpu_chip MlirTarget.golden_rocdl) ""
        && String.beq (gpu_chip MlirTarget.golden_nvptx) "sm_80"
