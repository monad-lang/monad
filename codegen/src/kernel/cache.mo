/// Content-addressed names for a compiled kernel's artifacts.
///
/// A kernel compile runs three subprocesses (`mlir-opt`, `mlir-translate`,
/// `llc`), and none of them is cheap. The key covers everything that can change
/// their output: the rendered MLIR text, the pass pipeline, the target triple,
/// and BOTH toolchains' version lines. A key that omitted the versions would
/// serve one `mlir-opt`'s object as another's after a toolchain upgrade -- the
/// same class of false hit `nix/packages.nix`'s llvmPackages pin exists to
/// prevent, one layer down.
///
/// Pure: this module decides names and answers "what invalidates this"; the
/// I/O (probing versions, testing for the object, writing, renaming) stays in
/// `build.mo`, so the key is testable with no toolchain and no filesystem.
use std::sha256 {Sha256.hash}

/// The key for one kernel compile.
///
/// `pipeline` is the RENDERED pass pipeline, not an enum: a CPU object and a
/// GPU object built from the same text must never share a key, and the GPU
/// pipeline string already carries the chip
/// (`nvvm-attach-target{chip=sm_75 …}`), so one argument covers both the
/// mode and the target. The caller passes `cpu_pipeline_string` or
/// `gpu_pipeline_string (nvptx chip "") 3`.
pub def kernel_key (mlir_text : String) (pipeline : String) (triple : String)
    (mlir_version : String) (llc_version : String) : String :=
    Sha256.hash
        (String.concat_all [mlir_text, "\n", pipeline, "\n", triple, "\n",
            mlir_version, "\n", llc_version])

/// The key for an AMD (HSACO) kernel compile.
///
/// ## Why this is not `kernel_key` with more arguments
///
/// The AMD route runs TWO tools the NVVM route never touches -- `llvm-mc` to
/// assemble the AMDGPU text and `ld.lld` to link the code object (A0: the
/// `format=bin` in-process link fails in this toolchain, so the assembly route
/// is the one that works). Both can change a HSACO's bytes without changing the
/// MLIR text, the pipeline or `mlir-opt`'s version, so a key that omitted them
/// would serve a stale code object after a toolchain upgrade -- the same class
/// of false hit the version lines above exist to prevent.
///
/// They are SEPARATE arguments rather than folded into `llc_version` because a
/// reader debugging a stale hit should be able to see which tool moved. Passing
/// empty strings is what an NVVM build does; the two key functions stay
/// distinct so a caller cannot accidentally reuse an NVVM key for a HSACO.
pub def hsaco_key (mlir_text : String) (pipeline : String) (triple : String)
    (mlir_version : String) (mc_version : String) (lld_version : String) : String :=
    Sha256.hash
        (String.concat_all [mlir_text, "\n", pipeline, "\n", triple, "\n",
            mlir_version, "\n", mc_version, "\n", lld_version, "\nhsaco"])

/// Every artifact a kernel compile produces, under one hash.
pub struct KernelArtifacts {
    hash : String,
    /// The emitted MLIR text, kept for debugging a failed pipeline.
    mlir : Path,
    /// `mlir-opt`'s output (the LLVM dialect).
    lowered : Path,
    /// `mlir-translate`'s output (LLVM IR).
    ll : Path,
    /// `llc`'s object, the file the link takes.
    object : Path,
    /// `llc` writes here first; a rename is what makes a partial object
    /// unservable (the hit test is `file_exists`).
    object_tmp : Path,
}

/// The artifacts for `hash` in `dir`.
pub def artifact_paths (dir : Path) (hash : String) : KernelArtifacts :=
    { hash := hash,
        mlir := artifact_path (dir) (hash) ".mlir",
        lowered := artifact_path (dir) (hash) ".llvm.mlir",
        ll := artifact_path (dir) (hash) ".ll",
        object := artifact_path (dir) (hash) ".o",
        object_tmp := artifact_path (dir) (hash) ".o.tmp" }

def artifact_path (dir : Path) (hash : String) (suffix : String) : Path :=
    Path.join dir (Path.path (String.concat hash suffix))

/// The stem-named artifacts used when the cache is OFF (`--no-kernel-cache`):
/// every build recompiles, and the names stay readable.
pub struct NamedArtifacts {
    mlir : Path,
    lowered : Path,
    ll : Path,
    object : Path,
}

pub def named_artifact_paths (dir : Path) (stem : String) : NamedArtifacts :=
    { mlir := Path.join dir (Path.path (String.concat stem ".mlir")),
        lowered := Path.join dir (Path.path (String.concat stem ".llvm.mlir")),
        ll := Path.join dir (Path.path (String.concat stem ".ll")),
        object := Path.join dir (Path.path (String.concat stem ".o")) }
