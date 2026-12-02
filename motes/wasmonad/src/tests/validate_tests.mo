/// The validator: the security gate. A valid module is accepted; the shapes
/// the oracle rejects (type mismatch, underflow, bad branch depth, immutable
/// global write, a result-less `if` with a result, a bad start type) are
/// rejected.
use std::list {}

use lib::asm {
    wv_section, wv_vec, wv_asm_uleb, wv_asm_sleb, wv_bytes1, wv_functype, wv_body,
    wv_module, wv_cat, wv_bt_i32, wv_bt_i64,
}
use lib::module {wv_decode_module}
use lib::validate {wv_validate_module}

def wv_op (code : I64) : List U8 := wv_bytes1 code

def wv_is_valid (bytes : List U8) : Bool :=
    match wv_decode_module bytes {
        Result.err _ => false,
        Result.ok m =>
            match wv_validate_module m {
                Result.ok _ => true,
                Result.err _ => false,
            },
    }

def wv_is_invalid (bytes : List U8) : Bool :=
    match wv_decode_module bytes {
        Result.err _ => false,
        Result.ok m =>
            match wv_validate_module m {
                Result.ok _ => false,
                Result.err _ => true,
            },
    }

/// A one-function module whose body is `code` (the terminating `end` is
/// added by `wv_body`).
def wv_single (params : List (List U8)) (results : List (List U8)) (code : List U8)
    : List U8 :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype params results]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let body : List U8 := wv_body List.empty code in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    wv_module [type_sec, func_sec, code_sec]

#[test]
def test_simple_function_is_valid : Bool :=
    wv_is_valid (wv_single List.empty [wv_bt_i32] (wv_cat (wv_op 0x41i64) (wv_asm_sleb 42i64)))

#[test]
def test_empty_function_is_valid : Bool :=
    wv_is_valid (wv_single List.empty List.empty List.empty)

#[test]
def test_wrong_result_type_is_invalid : Bool :=
    wv_is_invalid (wv_single List.empty [wv_bt_i32] (wv_cat (wv_op 0x42i64) (wv_asm_sleb 0i64)))

#[test]
def test_stack_underflow_is_invalid : Bool :=
    wv_is_invalid (wv_single List.empty [wv_bt_i32] (wv_op 0x6Ai64))

#[test]
def test_branch_depth_is_invalid : Bool :=
    wv_is_invalid (wv_single List.empty List.empty (wv_cat (wv_op 0x0Ci64) (wv_asm_uleb 5i64)))

#[test]
def test_if_without_else_and_a_result_is_invalid : Bool :=
    // i32.const 1; if (result i32); i32.const 2; end
    let code : List U8 :=
        wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 1i64))
            (wv_cat (wv_op 0x04i64)
                (wv_cat wv_bt_i32
                    (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 2i64)) (wv_op 0x0Bi64)))) in
    wv_is_invalid (wv_single List.empty [wv_bt_i32] code)

#[test]
def test_call_with_missing_args_is_invalid : Bool :=
    // f0 : (i32) -> i32 ; f1 : () -> i32 ; f1 = call 0 with an empty stack
    let type_sec : List U8 :=
        wv_section 1i64
            (wv_vec [wv_functype [wv_bt_i32] [wv_bt_i32], wv_functype List.empty [wv_bt_i32]]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64, wv_asm_uleb 1i64]) in
    let body0 : List U8 := wv_body List.empty (wv_cat (wv_op 0x20i64) (wv_cat (wv_asm_uleb 0i64) List.empty)) in
    let body1 : List U8 := wv_body List.empty (wv_cat (wv_op 0x10i64) (wv_asm_uleb 0i64)) in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body0, body1]) in
    wv_is_invalid (wv_module [type_sec, func_sec, code_sec])

#[test]
def test_global_set_of_an_immutable_global_is_invalid : Bool :=
    // global 0 is immutable; the function writes it
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty List.empty]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let global_entry : List U8 :=
        wv_cat wv_bt_i32
            (wv_cat (wv_bytes1 0i64)
                (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 0i64)) (wv_op 0x0Bi64))) in
    let global_sec : List U8 := wv_section 6i64 (wv_vec [global_entry]) in
    let body : List U8 :=
        wv_body List.empty
            (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 0i64))
                (wv_cat (wv_op 0x24i64) (wv_asm_uleb 0i64))) in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    wv_is_invalid (wv_module [type_sec, func_sec, global_sec, code_sec])

#[test]
def test_start_function_with_results_is_invalid : Bool :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty [wv_bt_i32]]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let start_sec : List U8 := wv_section 8i64 (wv_asm_uleb 0i64) in
    let body : List U8 := wv_body List.empty (wv_cat (wv_op 0x41i64) (wv_asm_sleb 0i64)) in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    wv_is_invalid (wv_module [type_sec, func_sec, start_sec, code_sec])

#[test]
def test_block_with_matching_result_is_valid : Bool :=
    // block (result i32) i32.const 7 end
    let code : List U8 :=
        wv_cat (wv_op 0x02i64)
            (wv_cat wv_bt_i32
                (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 7i64)) (wv_op 0x0Bi64))) in
    wv_is_valid (wv_single List.empty [wv_bt_i32] code)

#[test]
def test_br_if_keeps_the_value : Bool :=
    // block (result i32) i32.const 1; i32.const 0; br_if 0; end
    let code : List U8 :=
        wv_cat (wv_op 0x02i64)
            (wv_cat wv_bt_i32
                (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 1i64))
                    (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 0i64))
                        (wv_cat (wv_cat (wv_op 0x0Di64) (wv_asm_uleb 0i64))
                            (wv_op 0x0Bi64))))) in
    wv_is_valid (wv_single List.empty [wv_bt_i32] code)

#[test]
def test_unreachable_polymorphism_is_valid : Bool :=
    // block (result i32) unreachable end
    let code : List U8 :=
        wv_cat (wv_op 0x02i64)
            (wv_cat wv_bt_i32 (wv_cat (wv_op 0x00i64) (wv_op 0x0Bi64))) in
    wv_is_valid (wv_single List.empty [wv_bt_i32] code)

#[test]
def test_i64_arithmetic_is_valid : Bool :=
    // (i64, i64) -> i64 ; local.get 0; local.get 1; i64.add
    let code : List U8 :=
        wv_cat (wv_cat (wv_op 0x20i64) (wv_asm_uleb 0i64))
            (wv_cat (wv_cat (wv_op 0x20i64) (wv_asm_uleb 1i64)) (wv_op 0x7Ci64)) in
    wv_is_valid (wv_single [wv_bt_i64, wv_bt_i64] [wv_bt_i64] code)
