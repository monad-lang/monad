/// `codegen::kernel::cache` -- the key and the artifact names.
///
/// The I/O half (probing versions, hit testing, atomic rename) is `build.mo`'s
/// and is exercised end to end by building the example twice; this file pins
/// the pure half, which is what makes a false hit impossible to write by
/// accident.
use lib::kernel::cache {
    KernelArtifacts, NamedArtifacts, artifact_paths, kernel_key, named_artifact_paths,
}

#[test]
def test_the_same_inputs_give_the_same_key : Bool :=
    String.beq (kernel_key "mlir" "pipe" "triple" "21.1.8" "21.1.8")
        (kernel_key "mlir" "pipe" "triple" "21.1.8" "21.1.8")

#[test]
def test_the_mlir_text_changes_the_key : Bool :=
    Bool.not (String.beq (kernel_key "one" "p" "t" "v" "v") (kernel_key "two" "p" "t" "v" "v"))

/// The pipeline separates the CPU and GPU objects of one kernel: the GPU
/// string pins `chip=`, so the mode and the device target are both in the
/// key through this one argument.
#[test]
def test_the_pipeline_changes_the_key : Bool :=
    Bool.not (String.beq (kernel_key "m" "cpu" "t" "v" "v")
        (kernel_key "m" "gpu-chip=sm_75" "t" "v" "v"))

#[test]
def test_the_triple_changes_the_key : Bool :=
    Bool.not (String.beq (kernel_key "m" "p" "aarch64" "v" "v") (kernel_key "m" "p" "x86_64" "v" "v"))

#[test]
def test_the_mlir_version_changes_the_key : Bool :=
    Bool.not (String.beq (kernel_key "m" "p" "t" "21.1.8" "v") (kernel_key "m" "p" "t" "22.0.0" "v"))

#[test]
def test_the_llc_version_changes_the_key : Bool :=
    Bool.not (String.beq (kernel_key "m" "p" "t" "v" "21.1.8") (kernel_key "m" "p" "t" "v" "22.0.0"))

// Each test binds the artifact record before reading a field: the Rust host
// refuses `(call ...).field` at lowering (`.` has no infix entry), and this
// file is on its corpus sweep. A typed `let` is the portable form.
#[test]
def test_the_object_is_named_by_the_hash : Bool :=
    let arts : KernelArtifacts := artifact_paths (Path.path "/k") "abc" in
    let a : Path := arts.object in
    String.beq (Path.to_string a) "/k/abc.o"

#[test]
def test_the_mlir_text_is_named_by_the_hash : Bool :=
    let arts : KernelArtifacts := artifact_paths (Path.path "/k") "abc" in
    let a : Path := arts.mlir in
    String.beq (Path.to_string a) "/k/abc.mlir"

#[test]
def test_the_partial_object_has_its_own_name : Bool :=
    let arts : KernelArtifacts := artifact_paths (Path.path "/k") "abc" in
    let a : Path := arts.object_tmp in
    String.beq (Path.to_string a) "/k/abc.o.tmp"

#[test]
def test_cache_off_uses_the_stem : Bool :=
    let arts : NamedArtifacts := named_artifact_paths (Path.path "/k") "main__saxpy" in
    let a : Path := arts.object in
    String.beq (Path.to_string a) "/k/main__saxpy.o"
