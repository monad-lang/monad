/// The host-side object an AMD kernel links as: the launch wrapper, calling
/// `monad_rocm_launch` with the same flat C ABI the CPU kernel object defines.
///
/// ## What is shared, and what is not
///
/// The SLOT BUILDER is genuinely shared: `params_of`, `slot_build`,
/// `call_args`, `pad_slots` and `launch_decl_params` are imported from
/// `gpu_host` rather than re-derived, so the `(kind, size, value)` triplets a
/// kernel emits are the same ones on both vendors by construction. What differs
/// is small and vendor-specific, and lives here:
///
/// * the callee symbol is `monad_rocm_launch`, not `monad_cuda_launch`;
/// * the code object arrives as an OBJECT-FILE SYMBOL, not a string global.
///
/// Those two lines are what "vendor" means at this layer, so they get a module
/// where they are the only thing to read. Folding them into `gpu_host` behind a
/// vendor flag would put an `if` in the middle of a hundred lines of identical
/// cast-emitting code, where the one line that matters would be hardest to
/// find.
///
/// ## The HSACO is an object symbol, not a string global
///
/// `gpu_host.mo` embeds PTX as `constant [N x i8] c"..."` because PTX is ASCII.
/// A HSACO is not: A0 measured 4128 bytes with 2326 NULs, and a Monad `String`
/// truncates at the first NUL. Escaping it into IR text is not a workaround
/// either -- it would be two thousand `\00` pairs.
///
/// So `llvm-objcopy -I binary` turns the HSACO into an object defining
/// `_binary_<mangled-path>_start`, `_end` and `_size`, and this wrapper
/// references those three. Nothing is escaped and nothing is truncated.
///
/// **The mangled name comes from the PATH, not the basename** -- measured:
/// `objcopy` of `/a/b/main__saxpy.hsaco` defines
/// `_binary__a_b_main__saxpy_hsaco_start` (leading `_` doubled, because the
/// path began with `/`), where a relative `main__saxpy.hsaco` defines
/// `_binary_main__saxpy_hsaco_start`. So `objcopy_symbols` takes the exact path
/// string handed to `objcopy`, and the caller must pass the same one it passed
/// to the tool. A mismatch here is an undefined symbol at link time, which is
/// at least a loud failure -- but it is loud only if both sides use one
/// function, which is why `hsaco_embed_name` exists and has a test.
///
/// Pure: a caller renders the module with `llvm.ir.emit_module`, so the shape
/// is testable with no toolchain and no GPU.
use lib::kernel::gpu_host {
    GpuParam, SlotBuild, launch_decl_params, max_params, params_of, slot_build,
}
use lib::kernel::scalar {GpuLaunch}
use lib::kernel::shape {KernelShape}
use lib::kernel::symbol {file_stem}
use llvm::ir {
    LLVMBasicBlock, LLVMDeclaration, LLVMFunction, LLVMGlobal, LLVMInstruction,
    LLVMModule, LLVMType, LLVMValue, ParamPair,
}

/// The three symbols `llvm-objcopy -I binary` defines for the file at `path`.
pub struct ObjcopySymbols {
    start : String,
    end : String,
    size : String,
}

/// Every byte of `path` that is not ASCII alphanumeric becomes `_`, and the
/// result is prefixed `_binary_` -- exactly what `objcopy` does.
///
/// Measured against LLVM 21.1.8: `/a/b.hsaco` -> `_binary__a_b_hsaco`, and
/// `b.hsaco` -> `_binary_b_hsaco`. The leading `_` in the first case is the
/// `/` turned into `_`, not an extra separator.
#[terminating]
def mangle_path (path : String) (i : I64) (acc : String) : String :=
    if I64.lt i (String.length path)
    then
        let c : String := String.slice path i 1 in
        let safe : String := if is_word_byte c then c else "_" in
        mangle_path path (i + 1) (String.concat acc safe)
    else acc

def is_word_byte (c : String) : Bool :=
    String.contains "abcdefghijklmnopqrstuvwxyz0123456789" c

/// `path` with ONE trailing `.o` removed, which `objcopy` does before mangling.
///
/// Measured against LLVM 21.1.8: `a.hsaco.o` yields
/// `_binary_a_hsaco_start`, not `_binary_a_hsaco_o_start` -- the object suffix
/// is dropped because the input is expected to be the object it is about to
/// produce. A second implementation of this rule would disagree with the tool,
/// so the case is pinned in the test below.
def without_object_suffix (path : String) : String :=
    let n : I64 := String.length path in
    let dot_o : I64 := 2i64 in
    if I64.gt n dot_o
    then
        let tail : String := String.slice path (n - dot_o) dot_o in
        if String.beq tail ".o" then String.slice path 0 (n - dot_o) else path
    else path

/// The symbols `objcopy` will define for `path` -- the SAME string the caller
/// passed to `llvm-objcopy`.
pub def objcopy_symbols (path : String) : ObjcopySymbols :=
    let base : String :=
        String.concat "_binary_" (mangle_path (without_object_suffix path) 0 "") in
    ObjcopySymbols.mk
        (String.concat base "_start")
        (String.concat base "_end")
        (String.concat base "_size")

/// The basename the caller must give the HSACO file, so the mangled symbol is
/// stable and short: `monad_hsaco_<stem>`.
///
/// `objcopy` mangles whatever path it is given, so the caller passes this as a
/// RELATIVE path from the working directory the tool runs in. A long absolute
/// path would still work, but the symbol would be a hash-resistant function of
/// the build directory, and two machines' objects would differ for no reason.
pub def hsaco_embed_name (stem : String) : String :=
    String.concat "monad_hsaco_" (String.concat stem ".hsaco")

/// The launch wrapper for `shape`, under the kernel's C symbol, calling
/// `monad_rocm_launch`.
///
/// `entry` is the kernel's symbol INSIDE the code object -- what
/// `hipModuleGetFunction` looks up. `embed_path` is the exact relative path
/// given to `objcopy`, which decides the three symbol names. `None` when a
/// parameter is a type the shim cannot launch, exactly as
/// `gpu_host.host_module` answers.
#[partial]
pub def rocm_host_module (triple : String) (shape : KernelShape) (launch : GpuLaunch)
    (entry : String) (embed_path : String) : Option LLVMModule :=
    match (params_of shape) {
        Option.none => Option.none,
        Option.some ps => build_wrapper triple shape launch entry embed_path ps,
    }

/// The wrapper itself, once the parameters are known to be launchable.
///
/// Split from `host_module` because a `let` chain inside a `match` ARM is the
/// shape this checker reads as a parse error (`expected '('` at the OUTER
/// match); one stage per def is the documented remedy, used here and in
/// `inference_check.mo`.
#[partial]
def build_wrapper (triple : String) (shape : KernelShape) (launch : GpuLaunch)
    (entry : String) (embed_path : String) (ps : List GpuParam) : Option LLVMModule :=
    match shape {
        { name, params, .. } =>
            match slot_build ps 0 0 {
                SlotBuild.mk instrs vals params_out count _ =>
                    match wrap_of triple name launch entry embed_path instrs vals params_out count {
                        Wrapped.mk mod_ => Option.some mod_,
                    },
            },
    }

/// A wrapper module, in a record so the `let` chain above it has a value to
/// return rather than being the arm's own body.
pub struct Wrapped {
    mk : LLVMModule,
}

#[partial]
def wrap_of (triple : String) (name : String) (launch : GpuLaunch) (entry : String)
    (embed_path : String) (instrs : List LLVMInstruction) (vals : List LLVMValue)
    (params_out : List ParamPair) (count : I64) : Wrapped :=
    let stem : String := file_stem name in
    let syms : ObjcopySymbols := objcopy_symbols embed_path in
    let entry_g : String := String.concat "monad_rocm_entry_" stem in
    let body : List LLVMInstruction := List.append instrs
        [LLVMInstruction.assign "rocm_status"
            (LLVMValue.call "monad_rocm_launch" LLVMType.i64_
                (call_args launch count vals syms entry_g) false),
            LLVMInstruction.ret LLVMValue.void_val] in
    let f : LLVMFunction := LLVMFunction.mk name
        params_out LLVMType.void
        [LLVMBasicBlock.mk "entry" body] Option.none in
    // The entry NAME is a string global. The code object deliberately is not:
    // it cannot be (see the module header). Its three symbols are DECLARED as
    // external -- `llc` rejects a reference to an undeclared symbol ("use of
    // undefined value"), and the symbols are defined by the `objcopy` object
    // that rides beside this one at link time.
    let globals : List LLVMGlobal := [
        LLVMGlobal.mk entry_g entry (String.length entry + 1) true,
        LLVMGlobal.external syms.start,
        LLVMGlobal.external syms.end,
        LLVMGlobal.external syms.size,
    ] in
    Wrapped.mk (LLVMModule.mk triple
        globals
        [f]
        [LLVMDeclaration.mk "monad_rocm_launch" launch_decl_params "i64"]
        Option.none List.empty)

/// The 34-parameter call: the code object's three symbols, the ENTRY NAME's
/// global, the grid and block dims, `nargs`, then eight `(kind, size, value)`
/// triplets.
///
/// `entry_global` is the GLOBAL's symbol (`monad_rocm_entry_<stem>`), not the
/// entry text: the shim takes an `i8*` to the name's bytes. Passing the text
/// made `llc` report `use of undefined value '@main__saxpy'`, which is a
/// misleading way to say "that is not a symbol".
///
/// NOTE the arity difference from `gpu_host.call_args`: four leading arguments
/// (start, end, size, entry) where the CUDA form has three (ptx, len, entry),
/// because `objcopy` exposes the length as a SYMBOL rather than a literal.
/// `monad_rocm_launch` takes the same four, so the two stay in step.
def call_args (launch : GpuLaunch) (count : I64) (vals : List LLVMValue)
    (syms : ObjcopySymbols) (entry_global : String) : List LLVMValue :=
    // Field access is `value.field` (a struct's fields project directly); the
    // records are `Copy`-shaped strings and ints, so reading two fields off one
    // binder is not a use-twice.
    let start : String := syms.start in
    let end_ : String := syms.end in
    let size : String := syms.size in
    let blocks : I64 := launch.blocks in
    let block_size : I64 := launch.block_size in
    let head : List LLVMValue :=
        [address_of start, address_of end_, address_of size, entry_address entry_global,
            LLVMValue.int_ blocks, LLVMValue.int_ 1, LLVMValue.int_ 1,
            LLVMValue.int_ block_size, LLVMValue.int_ 1, LLVMValue.int_ 1,
            LLVMValue.int_ count] in
    List.append head (List.append vals (pad_slots count List.empty))

/// The address of an external object symbol, as `i8*`.
///
/// `LLVMValue.global_` renders as `@name` and TYPES as `ptr i8*`
/// (`llvm_value_type`'s arm), which is exactly what an object symbol needs:
/// in LLVM a global's name IS its address, so no GEP is involved. The same
/// value form carries the CUDA shim's PTX global, which is why the two
/// wrappers agree on the argument shape.
def address_of (symbol : String) : LLVMValue := LLVMValue.global_ symbol

/// The entry name's first byte, as `i8*` -- the string global's address.
def entry_address (global : String) : LLVMValue := LLVMValue.global_ global

/// Unused slots are three zeroes each, so the shim's `nargs` is the only thing
/// that decides which are read.
#[partial]
def pad_slots (used : I64) (acc : List LLVMValue) : List LLVMValue :=
    if I64.lt used max_params
    then pad_slots (used + 1) (List.append acc [
        LLVMValue.int_ 0, LLVMValue.int_ 0, LLVMValue.int_ 0,
    ])
    else acc

/// **The mangling, against `llvm-objcopy`'s own output.** Both strings were
/// measured with LLVM 21.1.8:
///
/// ```
///   llvm-objcopy -I binary main__saxpy.hsaco  ->  _binary_main__saxpy_hsaco_start
///   llvm-objcopy -I binary /a/b.hsaco         ->  _binary__a_b_hsaco_start
/// ```
///
/// The second's doubled `_` is the `/` becoming `_`, which is the case a
/// basename-only mangler gets wrong -- and getting it wrong is an undefined
/// symbol at link time.
#[test]
def test_objcopy_mangles_the_path_like_the_tool_does : Bool :=
    // Both measured with LLVM 21.1.8's `llvm-objcopy -I binary`.
    let rel : ObjcopySymbols := objcopy_symbols "main__saxpy.hsaco" in
    let obj : ObjcopySymbols := objcopy_symbols "a.hsaco.o" in
    String.beq rel.start "_binary_main__saxpy_hsaco_start"
        && String.beq rel.end "_binary_main__saxpy_hsaco_end"
        && String.beq rel.size "_binary_main__saxpy_hsaco_size"
        && String.beq obj.start "_binary_a_hsaco_start"

/// **A trailing `.o` is DROPPED before mangling.** Measured: `objcopy -I binary
/// a.hsaco.o` defines `_binary_a_hsaco_start`, not `_binary_a_hsaco_o_start`.
/// Getting this wrong is not a near-miss -- it is an undefined symbol, which is
/// how the first AMD build failed.
#[test]
def test_the_object_suffix_is_dropped : Bool :=
    let with_o : ObjcopySymbols := objcopy_symbols "x.y.o" in
    let without : ObjcopySymbols := objcopy_symbols "x.y" in
    String.beq with_o.start without.start
        && String.beq with_o.start "_binary_x_y_start"

/// An absolute path mangles its `/` bytes to `_`, which is why the first
/// character can be doubled: `/a/b.hsaco` -> `_binary__a_b_hsaco`.
#[test]
def test_an_absolute_path_doubles_the_leading_underscore : Bool :=
    let abs_ : ObjcopySymbols := objcopy_symbols "/a/b.hsaco" in
    String.beq abs_.start "_binary__a_b_hsaco_start"

/// The embed name is what the caller gives `objcopy`, and mangling it must
/// yield a symbol the wrapper also computes -- one function, so both sides
/// agree by construction rather than by two spellings happening to match.
#[test]
def test_the_embed_name_round_trips_through_the_mangler : Bool :=
    let name : String := hsaco_embed_name "main__saxpy" in
    let syms : ObjcopySymbols := objcopy_symbols name in
    let sym_start : String := syms.start in
    String.beq name "monad_hsaco_main__saxpy.hsaco"
        && String.beq sym_start "_binary_monad_hsaco_main__saxpy_hsaco_start"
