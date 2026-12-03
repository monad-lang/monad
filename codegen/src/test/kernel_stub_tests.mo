/// The third arm of `compile_db_def_ir`: a `#[kernel]` the driver compiled
/// through MLIR gets a host stub, and its ordinary body moves to `__ref`.
///
/// The stub is the only place the boxed-`i64` convention meets the kernel's
/// bare-pointer C ABI, so these tests pin its exact text: a `Buf` becomes its
/// payload address, a folded dim is not passed, a scalar keeps its width, and
/// a `void` kernel still returns a `Unit` box.
use lang::types {AttrArg, Attribute, Def, Identifier, NamePath, Term, Visibility, binder_named}
use llvm::ir {LLVMModule, emit_module}
use llvm::strmap {str_map_empty}
use lib::ctx {ctx_with_kernels, empty_ctx}
use lang::checked {Checked.def_of_def}
use lib::emit {compile_db_def_ir, empty_arities}
use lib::kernel::symbol {file_stem}
use lib::kernel::host {KernelAbi, KernelAbiParam}
use lib::test::support {check_contains}

/// `fn dst => fn n => hole` -- a parsed two-parameter def's term shape.
#[partial]
def saxpy_def : Def :=
    let body := Term.lam (binder_named (Identifier.id "dst")) Term.hole
        (Term.lam (binder_named (Identifier.id "n")) Term.hole Term.hole) in
    Def.mk (NamePath.mk [Identifier.id "saxpy"]) Term.hole body
        List.empty [Attribute.mk (Identifier.id "kernel") List.empty] Visibility.package_private List.empty

/// `saxpy (dst : Buf F32) (n : I64) : Unit`, with `n` folded into the memref.
def saxpy_abi : KernelAbi := KernelAbi.mk [KernelAbiParam.mk "dst" "ptr"] Option.none false Option.none

/// `scale (x : F32) (n : I64) : F32`, nothing folded.
def scale_abi : KernelAbi :=
    KernelAbi.mk [KernelAbiParam.mk "dst" "f32", KernelAbiParam.mk "n" "i64"]
        (Option.some (KernelAbiParam.mk "_ret" "f32")) false Option.none

#[partial]
def stub_text (abi : KernelAbi) : String :=
    let c := ctx_with_kernels (empty_ctx empty_arities str_map_empty str_map_empty str_map_empty str_map_empty) [("saxpy", abi)] in
    match compile_db_def_ir c (Checked.def_of_def saxpy_def) {
        { funcs, .. } => emit_module (LLVMModule.mk "x86_64-unknown-linux-gnu" List.empty funcs List.empty Option.none List.empty),
    }

/// The stub keeps the Monad arity (both boxed params), so every call site
/// is unchanged.
#[test]
def test_stub_keeps_the_monad_arity : Bool :=
    check_contains (stub_text saxpy_abi) "define i64 @monad_extern_saxpy(i64 %p0, i64 %p1)"

/// A `Buf` crosses as its payload address, and the folded dim is dropped.
#[test]
def test_stub_passes_the_buf_payload_and_drops_the_dim : Bool :=
    let text := stub_text saxpy_abi in
    check_contains text "%t1 = call i64 @monad_buf_data_ptr(i64 %p0)"
        && check_contains text "%t2 = inttoptr i64 %t1 to i8*"
        && check_contains text "call void @saxpy(i8* %t2)\n"

/// A `void` kernel returns a real `Unit` box, not a raw 0.
#[test]
def test_void_stub_returns_unit : Bool :=
    check_contains (stub_text saxpy_abi) "%t3 = call i64 @alloc_constructor(i64 0, i64 0)\n  ret i64 %t3"

/// The ordinary body is still emitted, under the reference name.
#[test]
def test_body_moves_to_the_reference_symbol : Bool :=
    let text := stub_text saxpy_abi in
    check_contains text "define i64 @saxpy__ref("
        && Bool.not (check_contains text "define i64 @saxpy(")

/// Scalars keep their C width both ways: `f32` in, `f32` out.
#[test]
def test_scalar_stub_casts_both_ways : Bool :=
    let text := stub_text scale_abi in
    check_contains text "%t1 = call i64 @monad_f32_to_bits(i64 %p0)"
        && check_contains text "%t4 = call float @saxpy(float %t3, i64 %p1)"
        && check_contains text "%t5 = bitcast float %t4 to i32"
        && check_contains text "%t7 = call i64 @monad_f32_of_bits(i64 %t6)"

/// A kernel's artifacts are named after its symbol with `::` made portable.
#[test]
def test_kernel_file_stem_is_portable : Bool :=
    String.beq (file_stem "a.b::main::k") "a.b__main__k" && String.beq (file_stem "k") "k"

/// `saxpy (dst : Buf F32) (n : I64) : IO Unit`: the same C ABI (`void`), but a
/// Monad-visible `IO` box.
def io_abi : KernelAbi := KernelAbi.mk [KernelAbiParam.mk "dst" "ptr"] Option.none true Option.none

/// An `IO Unit` kernel's stub still calls the `void` kernel, then builds
/// `IO.mk (RawIO.io Unit.unit)`: allocs at the fixed tags 0/7/19, with each
/// box's field written by `monad_set_field` (`alloc_constructor` writes only
/// the tag and the field COUNT).
#[test]
def test_io_stub_builds_the_io_box : Bool :=
    let text := stub_text io_abi in
    check_contains text "call void @saxpy(i8* %t2)\n"
        && check_contains text "@alloc_constructor(i64 0, i64 0)"
        && check_contains text "@alloc_constructor(i64 7, i64 1)"
        && check_contains text "@alloc_constructor(i64 19, i64 1)"
        && check_contains text "@monad_set_field("

/// `saxpy (dst : Buf F32) (n : I64) : IO (Buf F32)`: the stub hands the
/// caller's own boxed buffer back as `IO.mk (RawIO.io dst)`, so the affine
/// rule sees one use of the buffer.
def buffer_abi : KernelAbi :=
    KernelAbi.mk [KernelAbiParam.mk "dst" "ptr"] Option.none false (Option.some 0)

#[test]
def test_buffer_stub_returns_the_same_box : Bool :=
    let text := stub_text buffer_abi in
    check_contains text "call void @saxpy(i8* %t2)\n"
        && check_contains text "@alloc_constructor(i64 7, i64 1)"
        && check_contains text "@alloc_constructor(i64 19, i64 1)"
        && check_contains text ", i64 %p0)"

/// `f32 (dst : f32) -> f32`: an F32 word is a DOUBLE payload, so the stub
/// extracts the C `float` pattern on the way in and rebuilds the payload on
/// the way out. Truncating the low half would pass 0.0 for `2.0`.
def f32_abi : KernelAbi :=
    KernelAbi.mk [KernelAbiParam.mk "dst" "f32"]
        (Option.some (KernelAbiParam.mk "_ret" "f32")) false Option.none

#[test]
def test_f32_param_and_return_convert_the_payload : Bool :=
    let text := stub_text f32_abi in
    check_contains text "@monad_f32_to_bits(i64 %p0)"
        && check_contains text "@monad_f32_of_bits(i64 %t"
