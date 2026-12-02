/// The `gpu.binary` assembly extractor.
///
/// The input is a real line shape from `mlir-opt` 21.1.8 with
/// `gpu-module-to-binary{format=isa}`: one `#gpu.object` carrying a
/// non-deterministic `properties` dictionary beside the deterministic
/// `assembly` string. The expected value is written with the escapes
/// RESOLVED, so a decoder that copied `\0A` through would fail the equality
/// rather than pass a substring test.
use lib::assembly {extract_assembly}

#[test]
def test_assembly_decodes_every_escape : Bool :=
    let text : String :=
        "  gpu.binary @kernels  [#gpu.object<#nvvm.target<O = 3, chip = \"sm_80\">, properties = {LLVMIRToISATimeInMs = 3 : i64}, assembly = \".visible .entry k(\\0A\\09ld.global.b32 %r1, [%rd1];\\0A\\22q\\22\\5C\\0A\">]\n"
    in
    match extract_assembly text {
        Option.none => false,
        Option.some ptx =>
            String.beq ptx ".visible .entry k(\n\tld.global.b32 %r1, [%rd1];\n\"q\"\\\n",
    }

/// No `assembly = "` attribute is `none`, not an empty string: an empty
/// answer would be handed to `cuModuleLoadData` as a valid module.
#[test]
def test_no_assembly_is_none : Bool :=
    match extract_assembly "gpu.binary @kernels [#gpu.object<properties = {}>]\n" {
        Option.none => true,
        Option.some _ => false,
    }

/// An opening delimiter with no closing quote is `none`. The scan must not
/// fall off the end and slice past the text.
#[test]
def test_an_unterminated_assembly_is_none : Bool :=
    match extract_assembly "assembly = \"half a module" {
        Option.none => true,
        Option.some _ => false,
    }

/// Text after the assembly (the closing `>]` and a newline) is not part of
/// the answer, and a second `assembly` later in the file does not win.
#[test]
def test_only_the_first_assembly_is_read : Bool :=
    let text : String :=
        "assembly = \"a\\0Ab\">]\nassembly = \"c\\0Ad\">]\n" in
    match extract_assembly text {
        Option.none => false,
        Option.some ptx => String.beq ptx "a\nb",
    }

/// A `\` not followed by two hex digits is copied literally. The pinned
/// printer never emits one; this pins the decoder's behaviour so the guard
/// cannot silently start dropping bytes.
#[test]
def test_a_stray_backslash_is_preserved : Bool :=
    let text : String := "assembly = \"a\\zb\">]" in
    match extract_assembly text {
        Option.none => false,
        Option.some ptx => String.beq ptx "a\\zb",
    }
