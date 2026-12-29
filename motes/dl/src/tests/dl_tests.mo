/// `motes/dl`'s own tests: the parts that are PURE, plus the fixtures that pin
/// the type-level claims as compiler behaviour.
///
/// WHAT IS NOT HERE, and why: `Dl.mount` runs `dlopen`, so anything touching a
/// real library needs a compiled `.so` and lives in
/// `slow_tests/src/codegen_dl_e2e_tests.mo` instead. Everything below is a
/// decision that can be wrong SILENTLY -- a marshal shape that renders two ways,
/// a refusal that names the wrong thing, a phantom that stops being enforced --
/// which is exactly the kind of thing a unit test is for.
use std::test {}
use std::list {List.any}
use dl::sym {
    Marshal, Marshal.render, Marshal.same, Marshal.marshallable, LookupError,
    LookupError.show, SymSignature, Signature.i64_to_i64, Signature.string_to_i64,
    Signature.unit_to_i64, contract_sig,
}
use contract::shape {SymSig, SymSig.render}

/// The seven marshal shapes `std::dl` has a bridge for all differ from each
/// other. If two rendered the same, `Dl.lookup`'s contract check would accept a
/// symbol looked up with the wrong one -- the exact failure the typed layer
/// exists to prevent, reintroduced through the runtime half.
#[test]
def test_every_marshal_shape_renders_distinctly : Bool :=
    let labels : List String := [
        Marshal.render Marshal.ss0_i,
        Marshal.render Marshal.ss0_s,
        Marshal.render Marshal.ss1_i_i,
        Marshal.render Marshal.ss1_s_i,
        Marshal.render Marshal.ss1_i_v,
        Marshal.render Marshal.ss1_s_v,
        Marshal.render Marshal.ss0_v,
        Marshal.render Marshal.ss2_i_ii,
        Marshal.render Marshal.ss2_s_ii,
        Marshal.render Marshal.ss_unknown,
    ] in
    all_distinct_n 9 labels

/// Nine-or-so labels, all distinct, from ONE read: `List.length` then
/// `all_distinct` would be two uses of one affine binder, and `Shared` cannot
/// carry it (see `motes/dl/src/call.mo`'s header on `Shared.of` losing its
/// phantom). Folding both questions into one walk is the shape that spends the
/// binder once.
#[partial]
def all_distinct_n (n : I64) (xs : List String) : Bool :=
    match xs {
        List.empty => false,
        List.cons head rest =>
            Bool.and (Bool.and (I64.beq (List.length rest) n)
                (Bool.not (List.any (fn (y : String) => String.beq head y) rest)))
                (all_distinct rest),
    }

/// THE `bytes,i64 -> i64` SHAPE, pinned as TEXT. `ply`'s tree-sitter `parse` slot is
/// described with it, and `Dl.mount` compares rendered contracts BYTE FOR BYTE -- so the
/// spelling is the interface, not a detail. `bytes` and not `ptr`: a Monad `String` crosses
/// as `(char*, length)`, and the length is the second word.
#[test]
def test_the_string_and_word_shape_renders_bytes_then_i64 : Bool :=
    String.beq (Marshal.render Marshal.ss2_s_ii) "fn(bytes,i64)->i64"

/// And in a contract line, which is what the shim's own text must echo.
#[test]
def test_the_string_and_word_shape_renders_as_a_contract_export : Bool :=
    String.beq (SymSig.render (contract_sig "ply_ts_parse" "ply_ts_parse" Marshal.ss2_s_ii))
        "ply_ts_parse ply_ts_parse bytes,i64 -> i64"

/// `ss2_s_ii` HAS A BRIDGE, so `Dl.lookup` may hand one out. A shape with a renderer and
/// no bridge is the trap `ss_unknown` exists to name.
#[test]
def test_the_string_and_word_shape_is_marshallable : Bool :=
    Marshal.marshallable Marshal.ss2_s_ii

/// `ss2_s_ii` and `ss2_i_ii` DIFFER, though both are two arguments and an `I64`: the
/// first argument's shape decides which C signature is called, and a lookup that confused
/// them would call `(int64_t, int64_t)` with a `char*`.
#[test]
def test_the_string_and_word_shape_differs_from_two_words : Bool :=
    Bool.not (Marshal.same Marshal.ss2_s_ii Marshal.ss2_i_ii)

/// No label appears twice. O(n²) over eight elements, written out rather than
/// pulled from `std::list`, so this file's dependencies stay at what it uses.
#[partial]
def all_distinct (xs : List String) : Bool := match xs {
    List.empty => true,
    List.cons x rest => Bool.and (Bool.not (List.any (fn (y : String) => String.beq x y) rest)) (all_distinct rest),
}

/// The nullary tags are distinguishable structurally, not just by their text.
#[test]
def test_marshal_same_is_structural : Bool :=
    Bool.and (Marshal.same Marshal.ss1_s_i Marshal.ss1_s_i)
        (Bool.not (Marshal.same Marshal.ss1_s_i Marshal.ss1_i_i))

/// `ss_unknown` is the one shape with NO bridge, which is what `Dl.lookup`
/// refuses on rather than handing a caller a symbol it cannot call.
#[test]
def test_only_unknown_is_unmarshallable : Bool :=
    Bool.and (Bool.not (Marshal.marshallable Marshal.ss_unknown))
        (Bool.and (Marshal.marshallable Marshal.ss1_i_i) (Marshal.marshallable Marshal.ss0_v))

/// A descriptor's type-level claim and its runtime shape are ONE value, so they
/// cannot drift apart: this is the property the whole design rests on.
#[test]
def test_a_descriptor_carries_the_shape_its_type_says : Bool :=
    Bool.and (Marshal.same (SymSignature.sig_of Signature.i64_to_i64) Marshal.ss1_i_i)
        (Bool.and (Marshal.same (SymSignature.sig_of Signature.string_to_i64) Marshal.ss1_s_i)
            (Marshal.same (SymSignature.sig_of Signature.unit_to_i64) Marshal.ss0_i))

/// The `contract`-side signature a descriptor produces has the marshal shape the
/// bridge actually performs: `call1_s` passes a `char*`, so the param is
/// `ts_bytes`, not `ts_ptr` and not `ts_i64`.
#[test]
def test_a_string_parameter_is_recorded_as_bytes : Bool :=
    let s : SymSig := contract_sig "f" "m::f" Marshal.ss1_s_i in
    String.beq (SymSig.render s) "f m::f bytes -> i64"

/// A `char*` RETURN is `ts_ptr`, not `ts_bytes`: `Dl.call0_s` hands back a
/// foreign pointer and no length, so recording a `(ptr, len)` pair would claim a
/// marshal the bridge does not perform.
#[test]
def test_a_pointer_return_is_not_recorded_as_bytes : Bool :=
    let s : SymSig := contract_sig "c" "m::c" Marshal.ss0_s in
    String.beq (SymSig.render s) "c m::c -> ptr"

/// A refusal always names something: an empty diagnostic is a bug that reads
/// like a mystery.
#[test]
def test_every_refusal_has_text : Bool :=
    let shown : List String := [
        LookupError.show (LookupError.symbol_missing "no symbol x"),
        LookupError.show LookupError.no_contract,
        LookupError.show (LookupError.signature_mismatch "f" "fn(i64)->i64" "fn(bytes)->i64"),
        LookupError.show (LookupError.unmarshallable "unknown"),
    ] in
    List.any (fn (s : String) => String.is_empty s) shown == false

/// A signature mismatch names BOTH shapes, because "want X, got Y" is the whole
/// value of the message.
#[test]
def test_a_mismatch_names_both_shapes : Bool :=
    let m : String := LookupError.show (LookupError.signature_mismatch "slot" "fn(i64)->i64" "fn(bytes)->i64") in
    Bool.and (String.contains m "slot")
        (Bool.and (String.contains m "fn(i64)->i64") (String.contains m "fn(bytes)->i64"))

/// The `Copy` instance on `Marshal` is what a TWO-SHAPE READ needs, and it is
/// honest because every constructor is nullary. This pins the instance by
/// exercising its one real consumer: `contract_sig` reads a shape once and hands
/// back both the params and the return, so if the instance were wrong (or
/// absent) this def would not compile.
#[test]
def test_a_shape_is_read_once_for_both_halves : Bool :=
    let s : SymSig := contract_sig "slot" "m::slot" Marshal.ss1_s_v in
    String.beq (SymSig.render s) "slot m::slot bytes -> unit"
