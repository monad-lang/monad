/// The `IO` half of a kernel build: each ready `KernelPlan`'s `.mlir` text
/// through `mlir-opt` (the CPU pipeline), `mlir-translate` and `llc`, to an
/// object the final link takes beside the program's own.
///
/// Split from the pure `compile_db_def_ir` the way `link_ir` is split from
/// `compile_db_module_with_debug`: codegen only needs each compiled kernel's
/// ABI, and this step is what decides which kernels have an object at all.
/// A kernel whose tools fail is reported and compiles as its ordinary body,
/// so a missing `mlir-opt` slows a program down rather than breaking it.
///
/// ## The GPU path (Phase 5)
///
/// When `KernelBuildOptions.gpu` names a chip, a GPU-ready plan is compiled
/// differently: the same `.gpu.mlir` text `monad kernels --gpu-dir` writes is
/// lowered through the NVVM pipeline, the PTX is extracted from the
/// `gpu.binary`, and `gpu_host.mo` wraps it in a function with the CPU
/// kernel's own C symbol and ABI. `llc` then compiles that tiny wrapper --
/// there is no `mlir-translate` step, because nothing from the GPU module's
/// host half is used (`gpu.launch_func` survives `gpu-to-llvm`; Phase 5 owns
/// launch lowering via the shim).
///
/// A plan that is not GPU-ready, or whose lowering fails, falls back to the
/// CPU object under the CPU KEY and says so. The two keys are separate on
/// purpose: a CPU object must never be served for a GPU request or the
/// reverse. The fallback message deliberately does NOT contain "compiles as
/// its ordinary body" -- the Phase 3 differential script greps that string
/// as the signal that MLIR failed.
///
/// ## The cache
///
/// Running three subprocesses per kernel per build is the cost `cache.mo`'s key
/// exists to remove: a build whose MLIR text, pipeline, target and toolchain
/// versions all match the previous one reuses the object and makes ZERO tool
/// calls. `--no-kernel-cache` (and `--no-cache`, which already means "compile
/// for real") turns it off and keeps the readable stem-named artifacts.
use lib::kernel::cache {
    KernelArtifacts, NamedArtifacts, artifact_paths, kernel_key, named_artifact_paths,
}
use lib::kernel::detect {KernelDiagnostic}
use lib::kernel::gpu {GpuKernel, render_gpu_kernel}
use lib::kernel::gpu_host {host_module}
use lib::kernel::host {KernelAbi}
use lib::kernel::plan {KernelPlan}
use lib::kernel::rocm_host {rocm_host_module}
use lib::kernel::scalar {GpuLaunch}
use lib::kernel::symbol {file_stem}
use llvm::ir {emit_module}
use llvm::link {compile_ir_to_obj, mkdir_parent}
use lang::module {bench_step}
use mlir::assembly {extract_assembly}
use mlir::pipeline {
    MlirPipeline, cpu_pipeline, cpu_pipeline_string, gpu_pipeline, gpu_pipeline_string,
    rocdl_pipeline, rocdl_pipeline_string,
    structured_pipeline, structured_pipeline_string,
}
use mlir::target {MlirTarget}
use mlir::tool {MlirToolRun, run_mlir_opt, run_mlir_opt_verified, run_mlir_translate, tool_version}
use std::bench {Bench.now}
use std::log {fail_line}
use std::process {exec_cmd}

/// A kernel with an object: its symbol, its C ABI, and the `.o` to link.
pub struct CompiledKernel {
    name : String,
    abi : KernelAbi,
    object : Path,
    /// True when the object launches device code through a shim at all.
    /// The program link uses this to decide whether a shim object is needed.
    ///
    /// Phase 7 A4: the VENDOR decides which shim (`cuda_shim.c` vs
    /// `rocm_shim.c`). It is carried rather than re-derived from the chip
    /// because the link step has no chip: the object is what it sees.
    gpu : Bool,
    /// True when this kernel's shim is `rocm_shim.c` (AMD) rather than
    /// `cuda_shim.c`. Meaningless unless `gpu`.
    amd : Bool,
    /// A SECOND object the link must also take, for the AMD route.
    ///
    /// `object` is the launch wrapper, which is what DEFINES the kernel's C
    /// symbol. The HSACO's bytes live in a separate object (they cannot ride
    /// in the module; see `rocm_host.mo`), and that object defines only the
    /// `_binary_*` symbols the wrapper references. Linking one without the
    /// other fails: the wrapper alone leaves those references undefined, the
    /// embed alone leaves `main::<kernel>` undefined. Both failure modes were
    /// hit before this field existed.
    ///
    /// `Option.none` on the PTX and CPU paths, which need one object.
    companion : Option Path,
}

/// What `compile_db_module_with_kernels` takes.
pub def CompiledKernel.entry (k : CompiledKernel) : Pair String KernelAbi := Pair.pair k.name k.abi

/// Everything the kernel build needs beyond its plans: the trace flag, whether
/// the artifact cache is on, the triple the key is scoped to, and the GPU chip
/// when this build opted into device execution.
pub struct KernelBuildOptions {
    verbose : Bool,
    enabled : Bool,
    triple : String,
    gpu : Option String,
}

pub def default_kernel_build_options (verbose : Bool) (enabled : Bool) (triple : String)
    (gpu : Option String) : KernelBuildOptions :=
    KernelBuildOptions.mk verbose enabled triple gpu

/// Compile every ready plan into `dir`; report every other plan's diagnostics
/// and every tool failure on stderr. Plans that are not ready are not errors:
/// their defs compile as ordinary functions.
///
/// The tool versions are probed ONCE per build, because they are the same for
/// every kernel and each probe is a fork.
#[partial]
pub def compile_kernels (plans : List KernelPlan) (dir : Path) (opts : KernelBuildOptions) : IO (List CompiledKernel) :=
    if Bool.not opts.enabled
    then compile_kernels_with plans dir opts "" ""
    else do {
        let mlir_v <- tool_version "mlir-opt";
        let llc_v <- tool_version "llc";
        compile_kernels_with plans dir opts mlir_v llc_v
    }

#[partial]
def compile_kernels_with (plans : List KernelPlan) (dir : Path) (opts : KernelBuildOptions)
    (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) := match plans {
    List.empty => IO.pure List.empty,
    List.cons p rest => do {
        let t0 : I64 <- Bench.now;
        let here <- compile_kernel p dir opts mlir_v llc_v;
        let label : String := KernelPlan.build_label p;
        let _t : I64 <- bench_step opts.verbose (String.concat "  kernel: " label) t0
            (String.length (KernelPlan.build_text p));
        let later <- compile_kernels_with rest dir opts mlir_v llc_v;
        return (List.append here later)
    },
}

#[partial]
def compile_kernel (p : KernelPlan) (dir : Path) (opts : KernelBuildOptions)
    (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) :=
    if KernelPlan.ready p then match opts.gpu {
        Option.none => compile_ready_kernel p dir opts mlir_v llc_v,
        Option.some chip => compile_gpu_kernel p dir opts chip mlir_v llc_v,
    }
    else do {
        report_not_a_kernel p.name p.diagnostics;
        return List.empty
    }

/// The `MlirTarget` a chip spelling names.
///
/// The VENDOR is decided here, once, from the spelling -- because that is the
/// only place a chip string enters this backend. `gfx*` is AMD (RDNA/CDNA use
/// that prefix throughout: `gfx1100`, `gfx90a`, ...), everything else is
/// treated as NVIDIA's `sm_*`. `emit.mo`'s `valid_chip` has already rejected
/// anything that is neither, so the fallback arm is unreachable in practice
/// and exists only to keep this function total.
///
/// A wrong vendor here is not a subtle wrong answer: the pipeline attaches
/// `nvvm-attach-target` or `rocdl-attach-target`, and the toolchain rejects a
/// chip from the other vendor's dialect outright.
pub def target_of_chip (chip : String) : MlirTarget :=
    if String.starts_with "gfx" chip
    then MlirTarget.rocdl chip ""
    else MlirTarget.nvptx chip ""

/// Whether `chip` names an AMD device, i.e. whether this kernel's artifact is a
/// HSACO rather than PTX text. The caller needs to know because the two need
/// different downstream tooling (A3: `llvm-mc` then `ld.lld`).
pub def chip_is_amd (chip : String) : Bool := String.starts_with "gfx" chip

/// The rendered pipeline for `chip` -- one function so the vendor test is
/// written once. The CPU pipeline is not reachable here: this module's GPU arm
/// is only entered with a chip.
pub def pipeline_string_of (chip : String) : String :=
    if chip_is_amd chip
    then rocdl_pipeline_string (target_of_chip chip) 3
    else gpu_pipeline_string (target_of_chip chip) 3

/// The pipeline RECORD for `chip`, for the run that also wants the steps.
pub def pipeline_of (chip : String) : MlirPipeline :=
    if chip_is_amd chip
    then rocdl_pipeline (target_of_chip chip) 3
    else gpu_pipeline (target_of_chip chip) 3

/// **The HSACO route (Phase 7 A3).** AMDGPU text to a loadable code object.
///
/// Three tools, and the count is A0's measurement rather than a preference.
/// `gpu-module-to-binary{format=bin}` -- the obvious one-step spelling, which
/// would emit the ELF blob directly -- FAILS in this toolchain: its in-process
/// lld call does not work in this nixpkgs output, and the pass reports "An
/// error happened while serializing the module". So the route is:
///
/// ```
///   format=isa        AMDGPU assembly text (what `extract_assembly` returns)
///   llvm-mc           --triple=amdgcn-amd-amdhsa -mcpu=<chip> -filetype=obj
///   ld.lld -shared    the HSACO, carrying .note (the HSA metadata a loader
///                     reads to FIND the kernel descriptor) and <entry>.kd
///   llvm-objcopy      -I binary -O elf64-x86-64, emitting _binary_*_start/
///                     _end/_size so the shim can read the bytes
/// ```
///
/// All four come from the pinned LLVM, so Decision 4 holds: no ROCm toolchain,
/// no libMLIR, no driver-side JIT.
///
/// Why `objcopy` at all: a HSACO is 4128 bytes of which 2326 are NUL, and a
/// Monad `String` TRUNCATES AT THE FIRST NUL (measured in A0's script:
/// `String.length (String.from_list [65u8, 0u8, 67u8])` is `1`). So the bytes
/// cannot ride in the emitted module the way PTX can; an object file is the
/// route, and the shim reads the three symbols it defines.
///
/// Returns the exit status of whichever step failed, or 0. Callers report the
/// failure as a CPU fallback rather than a build error, like every other
/// kernel-tool failure.
#[partial]
pub def hsaco_route (asm_path : Path) (chip : String) (obj_path : Path)
    (code_path : Path) (embed_path : Path) : IO I64 := do {
    let mc <- exec_cmd "llvm-mc"
        ["--triple=amdgcn-amd-amdhsa", "-mcpu=" ++ chip, "-filetype=obj",
            Path.to_string asm_path, "-o", Path.to_string obj_path];
    if Bool.not (I64.beq mc 0)
    then return mc
    else do {
        let ld <- exec_cmd "ld.lld"
            ["-shared", Path.to_string obj_path, "-o", Path.to_string code_path];
        if Bool.not (I64.beq ld 0)
        then return ld
        else do {
            let cp <- exec_cmd "llvm-objcopy"
                ["-I", "binary", "-O", "elf64-x86-64", "-B", "i386:x86-64",
                    Path.to_string code_path, Path.to_string embed_path];
            return cp
        }
    }
}

/// The stem `objcopy` gives its three symbols for `path`: the file's basename
/// with every byte that is not alphanumeric replaced by `_`.
///
/// `llvm-objcopy -I binary` derives `_binary_<file>_start` from the INPUT
/// FILENAME, so the shim's symbol is a function of the path the compiler chose
/// -- which is why the path is built from the entry stem in the first place.
#[terminating]
def objcopy_stem (basename : String) (i : I64) (acc : String) : String :=
    if I64.lt i (String.length basename)
    then
        let c : String := String.slice basename i 1 in
        let safe : String :=
            if String.contains "abcdefghijklmnopqrstuvwxyz0123456789" c
            then c
            else "_" in
        objcopy_stem basename (i + 1) (String.concat acc safe)
    else acc

/// The GPU arm: render the device module, lower it to PTX, and wrap it.
/// Every failure is a CPU fallback with a reason -- a GPU build of a program
/// with one awkward kernel must still produce a working binary.
#[partial]
def compile_gpu_kernel (p : KernelPlan) (dir : Path) (opts : KernelBuildOptions)
    (chip : String) (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) :=
    match render_gpu_kernel p.shape p.extract {
        { text, diagnostics, stem, launch } =>
            if String.is_empty text
            then do {
                gpu_fallback_message p.name (first_reason diagnostics);
                compile_ready_kernel p dir opts mlir_v llc_v
            }
            else do {
                let pipeline : String := pipeline_string_of chip;
                let arts : KernelArtifacts :=
                    gpu_artifact_paths p dir opts text pipeline mlir_v llc_v;
                compile_gpu_miss p dir stem launch text arts opts chip mlir_v llc_v
            },
    }

/// The GPU key, or the stem-named artifacts when the cache is off.
#[partial]
def gpu_artifact_paths (p : KernelPlan) (dir : Path) (opts : KernelBuildOptions)
    (gtext : String) (pipeline : String) (mlir_v : String) (llc_v : String) : KernelArtifacts :=
    if opts.enabled
    then artifact_paths dir (kernel_key gtext pipeline opts.triple mlir_v llc_v)
    else named_as_artifacts (named_artifact_paths dir (file_stem p.name))

/// The AMD device arm: AMDGPU text through `hsaco_route`, then the launch
/// wrapper that embeds the code object.
///
/// The difference from the PTX arm is not cosmetic. PTX is ASCII, so it rides
/// inside the launch wrapper's LLVM module as a global constant and the shim
/// reads it as a string. A HSACO is 4128 bytes of mostly NUL (A0 measured
/// 2326), and a Monad `String` truncates at the first NUL -- so it cannot ride
/// in the module. `hsaco_route` therefore produces an ELF OBJECT whose
/// `_binary_*` symbols the shim reads, and `object` here is the link input
/// that carries it.
///
/// Both arms produce `object`, which is what the caller's link consumes, so
/// nothing above this function needs to know which vendor it built for.
#[partial]
def compile_amd_device (p : KernelPlan) (dir : Path) (stem : String) (launch : GpuLaunch)
    (asm_text : String) (chip : String) (ll : Path) (object : Path)
    (opts : KernelBuildOptions) (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) := do {
    let asm : Path := Path.path (String.concat (Path.to_string object) ".s");
    let amdgpu_obj : Path := Path.path (String.concat (Path.to_string object) ".amdgpu.o");
    let code : Path := Path.path (String.concat (Path.to_string object) ".hsaco");
    let embed : Path := Path.path (String.concat (Path.to_string object) ".hsaco.o");
    let _wa <- IO.write_file asm asm_text;
    let rc <- hsaco_route asm chip amdgpu_obj code embed;
    if Bool.not (I64.beq rc 0)
    then gpu_tool_failed p "llvm-mc / ld.lld / llvm-objcopy failed on the HSACO route"
        dir opts mlir_v llc_v
    else do {
        // The wrapper (which references the `_binary_*` symbols) is what
        // DEFINES the kernel's C symbol, so it must be the object the caller
        // links -- exactly as on the PTX path, where `host_module` produces it.
        // The embed object rides alongside it: dropping the wrapper in favour
        // of the embed left `main::saxpy` undefined at link time, which is the
        // bug this comment exists to keep from coming back.
        // The entry symbol INSIDE the code object is `stem` -- A0 read it
        // straight out of the assembly (`.amdhsa_kernel main__saxpy`).
        match rocm_host_module opts.triple p.shape launch stem
            (embed_symbol_path object) {
            Option.none => gpu_tool_failed p
                "the ROCm launch wrapper could not be built" dir opts mlir_v llc_v,
            Option.some wrapper => do {
                let _w2 <- IO.write_file ll (emit_module wrapper);
                // The wrapper references the embed's three symbols; they are
                // DECLARED `external` in the module (see `LLVMGlobal.external`),
                // which is what makes `llc` accept them. The two objects are
                // then BOTH link inputs -- the wrapper defines `main::<k>`, the
                // embed defines `_binary_*`. Linking one alone fails, and the
                // failure names a different symbol depending on which.
                let rcw <- compile_ir_to_obj ll object;
                if Bool.not (I64.beq rcw 0)
                then gpu_tool_failed p "llc failed on the ROCm launch wrapper"
                    dir opts mlir_v llc_v
                else return [CompiledKernel.mk p.name p.abi object true true (Option.some embed)]
            },
        }
    }
}

/// The embed object, as the path `objcopy` was handed -- the symbol names are
/// derived from exactly this string (see `rocm_host.objcopy_symbols`).
def embed_symbol_path (object : Path) : String :=
    String.concat (Path.to_string object) ".hsaco.o"

/// `NamedArtifacts` as the cache-shaped record whose `object_tmp` the atomic
/// rename needs. The hash is unused on the named path.
def named_as_artifacts (n : NamedArtifacts) : KernelArtifacts :=
    let tmp : Path := Path.path (String.concat (Path.to_string n.object) ".tmp") in
    KernelArtifacts.mk "" n.mlir n.lowered n.ll n.object tmp

#[partial]
def compile_gpu_miss (p : KernelPlan) (dir : Path) (stem : String) (launch : GpuLaunch) (gtext : String)
    (a : KernelArtifacts) (opts : KernelBuildOptions) (chip : String)
    (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) :=
    match a {
        { mlir, lowered, ll, object, object_tmp, .. } =>
            do {
                let hit <- if opts.enabled then IO.file_exists object else IO.pure false;
                if hit
                then return [CompiledKernel.mk p.name p.abi object true (chip_is_amd chip) Option.none]
                else do {
                    let _mk <- mkdir_parent mlir;
                    let _w <- IO.write_file mlir gtext;
                    let pipeline : MlirPipeline := pipeline_of chip;
                    let opt <- run_mlir_opt_verified pipeline (Path.to_string mlir) (Path.to_string lowered);
                    if Bool.not (MlirToolRun.is_ok opt)
                    then gpu_tool_failed p (MlirToolRun.message opt) dir opts mlir_v llc_v
                    else do {
                        let read <- IO.read_file lowered;
                        match read {
                            Result.err _ =>
                                gpu_tool_failed p "could not read the lowered module" dir opts mlir_v llc_v,
                            Result.ok lowered_text => match extract_assembly lowered_text {
                                Option.none => gpu_tool_failed p
                                    "the lowered module carries no gpu.binary assembly" dir opts mlir_v llc_v,
                                Option.some ptx =>
                                    if String.is_empty ptx
                                    then gpu_tool_failed p "the gpu.binary carries an empty assembly"
                                        dir opts mlir_v llc_v
                                    else if Bool.not (String.contains ptx (entry_banner_for chip stem))
                                    then gpu_tool_failed p (String.concat "the assembly has no "
                                        (String.concat (entry_banner_for chip stem) " entry"))
                                        dir opts mlir_v llc_v
                                    else if chip_is_amd chip
                                    then compile_amd_device p dir stem launch ptx chip ll object
                                        opts mlir_v llc_v
                                    else match host_module opts.triple p.shape launch ptx stem {
                                        Option.none => gpu_tool_failed p
                                            "the launch wrapper could not be built" dir opts mlir_v llc_v,
                                        Option.some wrapped => do {
                                            let _w2 <- IO.write_file ll (emit_module wrapped);
                                            let rc <- compile_ir_to_obj ll object_tmp;
                                            if Bool.not (I64.beq rc 0)
                                            then gpu_tool_failed p "llc failed on the launch wrapper"
                                                dir opts mlir_v llc_v
                                            else do {
                                                let moved <- exec_cmd "mv"
                                                    ["-f", Path.to_string object_tmp, Path.to_string object];
                                                if Bool.not (I64.beq moved 0)
                                                then gpu_tool_failed p "could not move the kernel object into place"
                                                    dir opts mlir_v llc_v
                                                else return [CompiledKernel.mk p.name p.abi object true (chip_is_amd chip) Option.none]
                                            }
                                        },
                                    },
                            },
                        }
                    }
                }
            },
    }

/// `.visible .entry <stem>(` -- the one line every extracted PTX must carry
/// for this kernel. Asserting it here means a pipeline that silently
/// serialized a different (or no) kernel is a fallback, not a runtime
/// `cuModuleGetFunction` failure.
def entry_banner (stem : String) : String :=
    String.concat ".visible .entry " (String.concat stem "(")

/// The AMDGPU equivalent of `entry_banner`: the kernel descriptor directive.
///
/// PTX marks an entry `.visible .entry <name>(`, and AMDGPU assembly marks the
/// same thing `.amdhsa_kernel <name>` -- measured in A0's script, which greps
/// exactly this. Checking for the PTX spelling in AMD output would report
/// "the assembly has no entry" on perfectly good assembly, so the vendor
/// decides which banner is looked for.
def amd_entry_banner (stem : String) : String :=
    String.concat ".amdhsa_kernel " stem

/// The banner `chip`'s assembly should carry for entry `stem`.
def entry_banner_for (chip : String) (stem : String) : String :=
    if chip_is_amd chip then amd_entry_banner stem else entry_banner stem

/// A GPU lowering failure: say which kernel and why, then compile the CPU
/// object under the CPU key.
#[partial]
def gpu_tool_failed (p : KernelPlan) (reason : String) (dir : Path)
    (opts : KernelBuildOptions) (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) := do {
    gpu_fallback_message p.name reason;
    compile_ready_kernel p dir opts mlir_v llc_v
}

#[partial]
def gpu_fallback_message (name : String) (reason : String) : IO Unit :=
    fail_line (String.concat_all ["kernel '", name,
        "' uses the CPU kernel object: ", reason])

/// The first diagnostic's rendered text, or a generic reason when the list
/// is empty (which only a programmer error can produce: an empty `text`
/// always comes with at least one diagnostic).
#[partial]
def first_reason (diagnostics : List KernelDiagnostic) : String := match diagnostics {
    List.empty => "not GPU-ready",
    List.cons d _ => KernelDiagnostic.render d,
}

// ─── the CPU path ────────────────────────────────────────────────────

/// The CPU arm: the structured text first when the plan has one, then the
/// scalar text. A structured TOOL failure falls back to the scalar object
/// and says so -- the scalar path is the pre-Phase-6 compiler, so there is
/// never a reason for a linalg lowering bug to cost a kernel.
#[partial]
def compile_ready_kernel (p : KernelPlan) (dir : Path) (opts : KernelBuildOptions)
    (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) :=
    match p.structured_text {
        Option.some stext => do {
            let r <- compile_cpu_text p stext structured_pipeline structured_pipeline_string
                dir opts mlir_v llc_v;
            match r {
                Result.ok ks => IO.pure ks,
                Result.err message => do {
                    structured_fallback p.name message;
                    compile_scalar_ready p dir opts mlir_v llc_v
                },
            }
        },
        Option.none => compile_scalar_ready p dir opts mlir_v llc_v,
    }

/// The scalar arm, unchanged from Phase 2: a tool failure is the ordinary
/// body and the differential's marker stays exactly as it was.
#[partial]
def compile_scalar_ready (p : KernelPlan) (dir : Path) (opts : KernelBuildOptions)
    (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) := do {
    let r <- compile_cpu_text p p.text cpu_pipeline cpu_pipeline_string dir opts mlir_v llc_v;
    match r {
        Result.ok ks => IO.pure ks,
        Result.err message => tool_failed p.name message,
    }
}

/// Compile `text` with `pipeline`, cache-keyed on BOTH (the rendered
/// pipeline is part of the key, so a structured and a scalar object for the
/// same kernel can never collide). The result carries the tool's message
/// instead of logging it, so the caller chooses the fallback wording.
#[partial]
def compile_cpu_text (p : KernelPlan) (text : String) (pipeline : MlirPipeline)
    (pipeline_s : String) (dir : Path) (opts : KernelBuildOptions)
    (mlir_v : String) (llc_v : String) : IO (Result String (List CompiledKernel)) :=
    if opts.enabled
    then do {
        let hash : String := kernel_key text pipeline_s opts.triple mlir_v llc_v;
        let a : KernelArtifacts := artifact_paths dir hash;
        let hit <- IO.file_exists a.object;
        if hit
        then do {
            let k : CompiledKernel := CompiledKernel.mk p.name p.abi a.object false false Option.none;
            IO.pure (Result.ok [k])
        }
        else compile_cpu_miss p text pipeline a.mlir a.lowered a.ll a.object a.object_tmp
    }
    else do {
        let a : NamedArtifacts := named_artifact_paths dir (file_stem p.name);
        compile_cpu_miss p text pipeline a.mlir a.lowered a.ll a.object
            (Path.path (String.concat (Path.to_string a.object) ".tmp"))
    }

/// The miss path: write the text, run the three tools, and move the object into
/// place only when it is complete. A hit test is a bare `file_exists`, so a
/// truncated object must never acquire its final name.
#[partial]
def compile_cpu_miss (p : KernelPlan) (text : String) (pipeline : MlirPipeline)
    (mlir : Path) (lowered : Path) (ll : Path)
    (obj : Path) (tmp : Path) : IO (Result String (List CompiledKernel)) := do {
    let _mk <- mkdir_parent mlir;
    let _w <- IO.write_file mlir text;
    let opt <- run_mlir_opt pipeline (Path.to_string mlir) (Path.to_string lowered);
    if Bool.not (MlirToolRun.is_ok opt)
    then IO.pure (Result.err (MlirToolRun.message opt))
    else do {
        let tr <- run_mlir_translate (Path.to_string lowered) (Path.to_string ll);
        if Bool.not (MlirToolRun.is_ok tr)
        then IO.pure (Result.err (MlirToolRun.message tr))
        else do {
            let rc <- compile_ir_to_obj ll tmp;
            if Bool.not (I64.beq rc 0)
            then IO.pure (Result.err "llc failed on the translated kernel")
            else do {
                let moved <- exec_cmd "mv" ["-f", Path.to_string tmp, Path.to_string obj];
                if Bool.not (I64.beq moved 0)
                then IO.pure (Result.err "could not move the kernel object into place")
                else do {
                    let k : CompiledKernel := CompiledKernel.mk p.name p.abi obj false false Option.none;
                    IO.pure (Result.ok [k])
                }
            }
        }
    }
}

#[partial]
def tool_failed (name : String) (message : String) : IO (List CompiledKernel) := do {
    fail_line (String.concat_all ["kernel '", name, "' compiles as its ordinary body: ", message]);
    return List.empty
}

/// A structured lowering failure is NOT the ordinary-body fallback: the
/// scalar kernel object still compiles. The wording deliberately differs
/// from `tool_failed`'s marker, which the Phase 3 differential greps.
#[partial]
def structured_fallback (name : String) (message : String) : IO Unit :=
    fail_line (String.concat_all [
        "kernel '", name, "' uses the scalar kernel object: structured lowering failed: ", message,
    ])

#[partial]
def report_not_a_kernel (name : String) (diags : List KernelDiagnostic) : IO Unit := match diags {
    List.empty => IO.pure Unit.unit,
    List.cons d rest => do {
        fail_line (String.concat_all ["kernel '", name,
            "' compiles as its ordinary body: ", KernelDiagnostic.render d]);
        report_not_a_kernel name rest
    },
}
