/// IR-shape tests for `#[export "c"]` thunks and the `ExportReturn` decision
/// they are built from.
///
/// WHY THIS FILE EXISTS. The contract a cdylib states (`contract_emit.mo`) said
/// one thing and the artifact did another, and NOTHING in the toolchain could
/// see it: `monad check` was green, the module type-checked, and the difference
/// only showed up when a real host called a real `.so`. Measured 2026-12-13:
/// an export declared `: IO I64` answered 125052951396784 (its `IO.mk` box)
/// where the contract promised `-> i64`. Rendering the emitted text is what
/// catches that class, which is the same reason `runtime_ir_tests.mo` renders
/// the generated natives rather than trusting them.
///
/// The decision itself (`export_return`) and the emitted instructions are
/// pinned SEPARATELY, because they are the two halves that disagreed: one test
/// says which of the three ABI shapes a declared type gets, the other says the
/// thunk really emits the field reads for it.
use llvm::ir {
    LLVMBasicBlock, LLVMFunction, LLVMModule, LLVMType, ParamPair, emit_module,
}
use lib::symbols {bare_npath}
use lib::emit {export_shim}
use lib::contract_emit {ExportReturn, export_return, export_return_text}
use lang::types {DebugName, Identifier, Term, binder_named}
use lib::test::support {check_contains, check_count}

/// `Term.var` for a type name: the shape a declared type arrives in.
#[partial]
def tv (name : String) : Term := Term.var 0 (DebugName.named (Identifier.id name))

/// `T A`: one type application, which is how every monadic return type is spelled.
#[partial]
def tapp (head : String) (arg : Term) : Term := Term.app (tv head) arg

/// The shim for `decision`, rendered as IR text.
#[partial]
def shim_text (decision : ExportReturn) : String :=
    let params : List ParamPair := [ParamPair.mk "p0" LLVMType.i64_] in
    let fn_ : LLVMFunction :=
        export_shim "fixture" "m::fixture" params LLVMType.i64_ decision in
    emit_module (LLVMModule.mk "x86_64-unknown-linux-gnu" [] [fn_] [] Option.none [])

// ─── The decision ───────────────────────────────────────────────────────

/// A plain `I64` return is passed through: nothing to peel, and the contract
/// says `i64` because that IS the word.
#[test]
def test_export_return_plain_is_the_value : Bool :=
    match export_return (tv "I64") {
        ExportReturn.export_return_value => true,
        _ => false,
    }

/// `IO I64`: TWO boxes (`IO.mk` over `RawIO.io`) over an `i64` payload.
/// This is the case that was wrong end to end.
#[test]
def test_export_return_io_i64_peels_two_layers : Bool :=
    match export_return (tapp "IO" (tv "I64")) {
        ExportReturn.export_return_payload layers => I64.beq layers 2,
        _ => false,
    }

/// `RawIO I64`: ONE box, so one peel. Recorded separately from the `IO` case
/// because a producer that assumed "monadic means two" would read a field of a
/// payload on this shape.
#[test]
def test_export_return_raw_io_i64_peels_one_layer : Bool :=
    match export_return (tapp "RawIO" (tv "I64")) {
        ExportReturn.export_return_payload layers => I64.beq layers 1,
        _ => false,
    }

/// `IO Unit` is the `ret 0` case. A `Unit` box's payload is a heap address with
/// no meaning, and the contract says `unit`.
#[test]
def test_export_return_io_unit_is_the_unit_word : Bool :=
    match export_return (tapp "IO" (tv "Unit")) {
        ExportReturn.export_return_unit => true,
        _ => false,
    }

/// A declared type carrying parameters (`def f (x : I64) : IO I64`) is a `pi`
/// chain, and the decision must read THROUGH it. Without the binder strip this
/// would be `export_return_value` for every export that takes an argument.
#[test]
def test_export_return_reads_through_binders : Bool :=
    let typ : Term := Term.pi (binder_named (Identifier.id "x"))
        (tv "I64") (tapp "IO" (tv "I64")) in
    match export_return typ {
        ExportReturn.export_return_payload layers => I64.beq layers 2,
        _ => false,
    }

/// The contract's own text for the same shapes, which is what the recorded
/// `-> ...` is rendered from. Paired with the decision tests above so a change
/// to one without the other fails here.
#[test]
def test_export_return_text_peels_the_monad : Bool :=
    String.beq (export_return_text (tapp "IO" (tv "I64"))) "I64"
        && String.beq (export_return_text (tapp "RawIO" (tapp "IO" (tv "I64")))) "I64"
        && String.beq (export_return_text (tv "String")) "String"

// ─── The emitted thunk ──────────────────────────────────────────────────

/// The pass-through case: ONE `monad_get_field` would mean the thunk is peeling
/// a value that is not boxed, and the value handed to `monad_export_leave` must
/// be the def's own result.
///
/// The target symbol is QUOTED in the emitted text (`@"m::fixture"`), because
/// `llvm_symbol_ref` quotes a name containing `::` -- the same spelling a real
/// cdylib's own `.ll` shows.
#[test]
def test_shim_passthrough_peels_nothing : Bool :=
    let t : String := shim_text ExportReturn.export_return_value in
    check_contains t "define i64 @fixture(i64 %p0) {"
        && check_contains t "call i64 @\"m::fixture\"(i64 %p0)"
        && check_contains t "call i64 @monad_export_leave(i64 %t0)"
        && check_contains t "ret i64 %tl"
        && Bool.not (check_contains t "monad_get_field")

/// The `IO I64` case, which is the measured defect: TWO field reads, and the
/// value handed to `monad_export_leave` is the INNER payload, not the box.
#[test]
def test_shim_io_payload_peels_two_fields : Bool :=
    let t : String := shim_text (ExportReturn.export_return_payload 2) in
    check_count t "call i64 @monad_get_field" == 2
        && check_contains t "%t01 = call i64 @monad_get_field(i64 %t0, i64 0)"
        && check_contains t "%t02 = call i64 @monad_get_field(i64 %t01, i64 0)"
        && check_contains t "call i64 @monad_export_leave(i64 %t02)"
        && check_contains t "ret i64 %tl"

/// The one-layer case reads exactly one field, and the temp it hands over is the
/// FIRST peel's result -- so the two layer counts cannot collapse into each other.
#[test]
def test_shim_raw_io_payload_peels_one_field : Bool :=
    let t : String := shim_text (ExportReturn.export_return_payload 1) in
    check_count t "call i64 @monad_get_field" == 1
        && check_contains t "%t01 = call i64 @monad_get_field(i64 %t0, i64 0)"
        && check_contains t "call i64 @monad_export_leave(i64 %t01)"
        && Bool.not (check_contains t "%t02")

/// `IO Unit`: no field read (there is nothing worth reading) and the returned
/// word is the literal 0 the contract's `unit` promises.
#[test]
def test_shim_unit_returns_zero : Bool :=
    let t : String := shim_text ExportReturn.export_return_unit in
    Bool.not (check_contains t "monad_get_field")
        && check_contains t "call i64 @monad_export_leave(i64 0)"
        && check_contains t "ret i64 0"
