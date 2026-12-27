/// Execution: arithmetic, if/else, branches, memory load/store, globals and
/// traps, run through the instantiated module.
use std::list {}

use lib::asm {
    wv_section, wv_vec, wv_asm_uleb, wv_asm_sleb, wv_name, wv_bytes1, wv_functype, wv_body,
    wv_module, wv_cat, wv_bt_i32, wv_bt_funcref,
}
use lib::module {wv_decode_module}
use lib::validate {wv_validate_module}
use lib::host {WvHostConfig, wv_host_default}
use lib::store {WvInstance, wv_instantiate}
use lib::exec {WvRunResult, WvRunError, wv_run_export}
use lib::types {WvVal, WvModule}

def wv_op (code : I64) : List U8 := wv_bytes1 code

def wv_boot (bytes : List U8) : Option WvInstance :=
    match wv_decode_module bytes {
        Result.err _ => Option.none,
        Result.ok m0 =>
            let m : WvModule := m0 in
            match wv_validate_module m {
                Result.err _ => Option.none,
                Result.ok _ =>
                    match wv_instantiate wv_host_default m {
                        Result.err _ => Option.none,
                        Result.ok inst => Option.some inst,
                    },
            },
    }

def wv_exported (name : String) : List U8 :=
    wv_cat (wv_name name) (wv_cat (wv_bytes1 0i64) (wv_asm_uleb 0i64))

def wv_run_ok (bytes : List U8) (args : List WvVal) (expect : I64) : Bool :=
    match wv_boot bytes {
        Option.none => false,
        Option.some inst =>
            match wv_run_export inst "f" args 100000i64 {
                Result.err _ => false,
                Result.ok r =>
                    match r {
                        { values, .. } =>
                            match values {
                                List.cons v _ => I64.beq (WvVal.as_i64 v) expect,
                                List.empty => false,
                            },
                    },
            },
    }

/// A nullary function module returning `results`.
def wv_null_module (code : List U8) (results : List (List U8)) : List U8 :=
    let type_sec : List U8 :=
        wv_section 1i64 (wv_vec [wv_functype List.empty results]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let export_sec : List U8 := wv_section 7i64 (wv_vec [wv_exported "f"]) in
    let body : List U8 := wv_body List.empty code in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    wv_module [type_sec, func_sec, export_sec, code_sec]

/// (i32, i32) -> i32 add
def wv_bin_module (code : List U8) (results : List (List U8)) : List U8 :=
    let type_sec : List U8 :=
        wv_section 1i64 (wv_vec [wv_functype [wv_bt_i32, wv_bt_i32] results]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let export_sec : List U8 := wv_section 7i64 (wv_vec [wv_exported "f"]) in
    let body : List U8 := wv_body List.empty code in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    wv_module [type_sec, func_sec, export_sec, code_sec]

#[test]
def test_i32_add : Bool :=
    let code : List U8 :=
        wv_cat (wv_cat (wv_op 0x20i64) (wv_asm_uleb 0i64))
            (wv_cat (wv_cat (wv_op 0x20i64) (wv_asm_uleb 1i64)) (wv_op 0x6Ai64)) in
    wv_run_ok (wv_bin_module code [wv_bt_i32])
        [WvVal.wv_val_i32 2i64, WvVal.wv_val_i32 3i64] 5i64

#[test]
def test_i32_sub_and_mul : Bool :=
    let code : List U8 :=
        wv_cat (wv_cat (wv_op 0x20i64) (wv_asm_uleb 0i64))
            (wv_cat (wv_cat (wv_op 0x20i64) (wv_asm_uleb 1i64)) (wv_op 0x6Ci64)) in
    wv_run_ok (wv_bin_module code [wv_bt_i32])
        [WvVal.wv_val_i32 6i64, WvVal.wv_val_i32 7i64] 42i64

#[test]
def test_i32_div_by_zero_traps : Bool :=
    let code : List U8 :=
        wv_cat (wv_cat (wv_op 0x20i64) (wv_asm_uleb 0i64))
            (wv_cat (wv_cat (wv_op 0x20i64) (wv_asm_uleb 1i64)) (wv_op 0x6Di64)) in
    match wv_boot (wv_bin_module code [wv_bt_i32]) {
        Option.none => false,
        Option.some inst =>
            match wv_run_export inst "f"
                [WvVal.wv_val_i32 1i64, WvVal.wv_val_i32 0i64] 1000i64 {
                Result.err _ => true,
                _ => false,
            },
    }

#[test]
def test_if_else_picks_the_branch : Bool :=
    let code : List U8 :=
        wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 1i64))
            (wv_cat (wv_op 0x04i64)
                (wv_cat wv_bt_i32
                    (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 10i64))
                        (wv_cat (wv_op 0x05i64)
                            (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 20i64))
                                (wv_op 0x0Bi64)))))) in
    wv_run_ok (wv_null_module code [wv_bt_i32]) List.empty 10i64

#[test]
def test_block_with_branch : Bool :=
    // block (result i32) i32.const 7; br 0; i32.const 9; end
    let code : List U8 :=
        wv_cat (wv_op 0x02i64)
            (wv_cat wv_bt_i32
                (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 7i64))
                    (wv_cat (wv_cat (wv_op 0x0Ci64) (wv_asm_uleb 0i64))
                        (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 9i64))
                            (wv_op 0x0Bi64))))) in
    wv_run_ok (wv_null_module code [wv_bt_i32]) List.empty 7i64

#[test]
def test_call_indirect_accepts_structurally_equal_types : Bool :=
    // Two identical () -> i32 types at indices 0 and 1; the elem table holds
    // func 0 (declared type 0), and func 1 calls it through type index 1.
    let type_sec : List U8 :=
        wv_section 1i64
            (wv_vec [wv_functype List.empty [wv_bt_i32],
                wv_functype List.empty [wv_bt_i32]]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64, wv_asm_uleb 0i64]) in
    let table_sec : List U8 :=
        wv_section 4i64 (wv_vec [wv_cat wv_bt_funcref (wv_cat (wv_bytes1 0i64) (wv_asm_uleb 1i64))]) in
    let export_entry : List U8 :=
        wv_cat (wv_name "f") (wv_cat (wv_bytes1 0i64) (wv_asm_uleb 1i64)) in
    let export_sec : List U8 := wv_section 7i64 (wv_vec [export_entry]) in
    let offset : List U8 :=
        wv_cat (wv_op 0x41i64) (wv_cat (wv_asm_sleb 0i64) (wv_op 0x0Bi64)) in
    let elem_entry : List U8 := wv_cat (wv_bytes1 0i64) (wv_cat offset (wv_vec [wv_asm_uleb 0i64])) in
    let elem_sec : List U8 := wv_section 9i64 (wv_vec [elem_entry]) in
    let body0 : List U8 := wv_body List.empty (wv_cat (wv_op 0x41i64) (wv_asm_sleb 7i64)) in
    let body1 : List U8 :=
        wv_body List.empty
            (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 0i64))
                (wv_cat (wv_op 0x11i64) (wv_cat (wv_asm_uleb 1i64) (wv_asm_uleb 0i64)))) in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body0, body1]) in
    let bytes : List U8 :=
        wv_module [type_sec, func_sec, table_sec, export_sec, elem_sec, code_sec] in
    match wv_boot bytes {
        Option.none => false,
        Option.some inst =>
            match wv_run_export inst "f" List.empty 10000i64 {
                Result.err _ => false,
                Result.ok r =>
                    match r {
                        { values, .. } =>
                            match values {
                                List.cons v _ => I64.beq (WvVal.as_i64 v) 7i64,
                                List.empty => false,
                            },
                    },
            },
    }
