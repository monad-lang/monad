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
use lib::kernel::host {KernelAbi}
use lib::kernel::plan {KernelPlan}
use llvm::link {compile_ir_to_obj, mkdir_parent}
use lang::module {bench_step}
use mlir::pipeline {cpu_pipeline}
use mlir::tool {MlirToolRun, run_mlir_opt, run_mlir_translate, tool_version}
use std::bench {Bench.now}
use std::log {fail_line}
use std::process {exec_cmd}

/// A kernel with an object: its symbol, its C ABI, and the `.o` to link.
pub struct CompiledKernel {
    name : String,
    abi : KernelAbi,
    object : Path,
}

/// What `compile_db_module_with_kernels` takes.
pub def CompiledKernel.entry (k : CompiledKernel) : Pair String KernelAbi := Pair.pair k.name k.abi

/// Everything the kernel build needs beyond its plans: the trace flag, whether
/// the artifact cache is on, and the triple the key is scoped to.
pub struct KernelBuildOptions {
    verbose : Bool,
    enabled : Bool,
    triple : String,
}

pub def default_kernel_build_options (verbose : Bool) (enabled : Bool) (triple : String) : KernelBuildOptions :=
    KernelBuildOptions.mk verbose enabled triple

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
        let _t : I64 <- bench_step opts.verbose (String.concat "  kernel: " p.name) t0 (String.length p.text);
        let later <- compile_kernels_with rest dir opts mlir_v llc_v;
        return (List.append here later)
    },
}

#[partial]
def compile_kernel (p : KernelPlan) (dir : Path) (opts : KernelBuildOptions)
    (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) :=
    if KernelPlan.ready p then compile_ready_kernel p dir opts mlir_v llc_v
    else do {
        report_not_a_kernel p.name p.diagnostics;
        return List.empty
    }

#[partial]
def compile_ready_kernel (p : KernelPlan) (dir : Path) (opts : KernelBuildOptions)
    (mlir_v : String) (llc_v : String) : IO (List CompiledKernel) :=
    if opts.enabled
    then do {
        let hash : String := kernel_key p.text opts.triple mlir_v llc_v;
        let a : KernelArtifacts := artifact_paths dir hash;
        let hit <- IO.file_exists a.object;
        if hit
        then do {
            let k : CompiledKernel := { name := p.name, abi := p.abi, object := a.object };
            return [k]
        }
        else compile_miss p a.mlir a.lowered a.ll a.object a.object_tmp
    }
    else do {
        let a : NamedArtifacts := named_artifact_paths dir (file_stem p.name);
        compile_miss p a.mlir a.lowered a.ll a.object (Path.path (String.concat (Path.to_string a.object) ".tmp"))
    }

/// The miss path: write the text, run the three tools, and move the object into
/// place only when it is complete. A hit test is a bare `file_exists`, so a
/// truncated object must never acquire its final name.
#[partial]
def compile_miss (p : KernelPlan) (mlir : Path) (lowered : Path) (ll : Path)
    (obj : Path) (tmp : Path) : IO (List CompiledKernel) := do {
    let _mk <- mkdir_parent mlir;
    let _w <- IO.write_file mlir p.text;
    let opt <- run_mlir_opt cpu_pipeline (Path.to_string mlir) (Path.to_string lowered);
    if Bool.not (MlirToolRun.is_ok opt) then tool_failed p.name (MlirToolRun.message opt)
    else do {
        let tr <- run_mlir_translate (Path.to_string lowered) (Path.to_string ll);
        if Bool.not (MlirToolRun.is_ok tr) then tool_failed p.name (MlirToolRun.message tr)
        else do {
            let rc <- compile_ir_to_obj ll tmp;
            if Bool.not (I64.beq rc 0) then tool_failed p.name "llc failed on the translated kernel"
            else do {
                let moved <- exec_cmd "mv" ["-f", Path.to_string tmp, Path.to_string obj];
                if Bool.not (I64.beq moved 0)
                then tool_failed p.name "could not move the kernel object into place"
                else do {
                    let k : CompiledKernel := { name := p.name, abi := p.abi, object := obj };
                    return [k]
                }
            }
        }
    }
}

/// The kernel's symbol as a file name: `main::k` -> `main__k`, since `:` is
/// not a portable file-name byte. The symbol itself keeps its `::`.
#[partial]
pub def file_stem (name : String) : String := match String.index_of name "::" {
    Option.none => name,
    Option.some i =>
        String.concat_all [String.slice name 0 i, "__",
            file_stem (String.slice name (i + 2) (String.length name - i - 2))],
}

#[partial]
def tool_failed (name : String) (message : String) : IO (List CompiledKernel) := do {
    fail_line (String.concat_all ["kernel '", name, "' compiles as its ordinary body: ", message]);
    return List.empty
}

#[partial]
def report_not_a_kernel (name : String) (diags : List KernelDiagnostic) : IO Unit := match diags {
    List.empty => IO.pure Unit.unit,
    List.cons d rest => do {
        fail_line (String.concat_all ["kernel '", name,
            "' compiles as its ordinary body: ", KernelDiagnostic.render d]);
        report_not_a_kernel name rest
    },
}
