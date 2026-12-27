/// Module decoding: magic/version, section order, and the section payloads.
use std::list {}

use lib::asm {
    wv_magic, wv_section, wv_vec, wv_asm_uleb, wv_asm_sleb, wv_name, wv_bytes1, wv_functype,
    wv_body, wv_module, wv_cat, wv_bt_i32, wv_bt_i64,
}
use lib::module {wv_decode_module}
use lib::types {
    WvModule, WvValType, WvFuncType, WvInstr, WvNode, WvCode, WvExport, WvExportKind,
}

def wv_simple_module : List U8 :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty [wv_bt_i32]]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let body : List U8 :=
        wv_body List.empty (wv_cat (wv_op 0x41i64) (wv_asm_sleb 42i64)) in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    wv_module [type_sec, func_sec, code_sec]

def wv_op (code : I64) : List U8 := wv_bytes1 code

def wv_first_type (m : WvModule) : Option WvFuncType :=
    match m {
        { types, .. } =>
            match types {
                List.cons t _ => Option.some t,
                List.empty => Option.none,
            },
    }

def wv_first_body (m : WvModule) : List WvNode :=
    match m {
        { codes, .. } =>
            match codes {
                List.cons c _ =>
                    match c {
                        { body, .. } => body,
                    },
                List.empty => List.empty,
            },
    }

def wv_first_locals (m : WvModule) : List WvValType :=
    match m {
        { codes, .. } =>
            match codes {
                List.cons c _ =>
                    match c {
                        { locals, .. } => locals,
                    },
                List.empty => List.empty,
            },
    }

def wv_node_is_i32_const (n : WvNode) (v : I64) : Bool :=
    match n {
        { instr, .. } =>
            match instr {
                WvInstr.wv_instr_const_i32 x => I64.beq x v,
                _ => false,
            },
    }

def wv_node_is_block (n : WvNode) : Bool :=
    match n {
        { instr, .. } =>
            match instr {
                WvInstr.wv_instr_block _ _ => true,
                _ => false,
            },
    }

def wv_node_block_len (n : WvNode) : I64 :=
    match n {
        { instr, .. } =>
            match instr {
                WvInstr.wv_instr_block _ body => List.length body,
                _ => 0i64 - 1i64,
            },
    }

#[test]
def test_simple_module_decodes : Bool :=
    match wv_decode_module wv_simple_module {
        Result.err _ => false,
        Result.ok m0 =>
            let m : WvModule := m0 in
            I64.beq (List.length (wv_first_body m)) 1i64
                && match wv_first_body m {
                    List.cons n _ => wv_node_is_i32_const n 42i64,
                    List.empty => false,
                },
    }

#[test]
def test_function_type_params_and_results : Bool :=
    let type_sec : List U8 :=
        wv_section 1i64
            (wv_vec [wv_functype [wv_bt_i32, wv_bt_i64] [wv_bt_i64]]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let body : List U8 := wv_body List.empty List.empty in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    match wv_decode_module (wv_module [type_sec, func_sec, code_sec]) {
        Result.err _ => false,
        Result.ok m =>
            match wv_first_type m {
                Option.none => false,
                Option.some t =>
                    match t {
                        { params, results } =>
                            I64.beq (List.length params) 2i64
                                && I64.beq (List.length results) 1i64
                                && match results {
                                    List.cons r _ => WvValType.beq r WvValType.wv_vt_i64,
                                    List.empty => false,
                                },
                    },
            },
    }

#[test]
def test_block_decodes_into_one_node_with_a_nested_body : Bool :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty [wv_bt_i32]]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let block : List U8 :=
        wv_cat (wv_op 0x02i64) (wv_bt_i32) in
    let inner : List U8 := wv_cat (wv_op 0x41i64) (wv_asm_sleb 7i64) in
    let code : List U8 :=
        wv_cat block (wv_cat inner (wv_op 0x0Bi64)) in
    let body : List U8 := wv_body List.empty code in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    match wv_decode_module (wv_module [type_sec, func_sec, code_sec]) {
        Result.err _ => false,
        Result.ok m0 =>
            let m : WvModule := m0 in
            let nodes : List WvNode := wv_first_body m in
            match nodes {
                List.cons n rest =>
                    match rest {
                        List.empty => wv_node_is_block n && I64.beq (wv_node_block_len n) 1i64,
                        List.cons _ _ => false,
                    },
                List.empty => false,
            },
    }

#[test]
def test_locals_are_expanded : Bool :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty List.empty]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let body : List U8 := wv_body [Pair.pair 2i64 wv_bt_i64] List.empty in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    match wv_decode_module (wv_module [type_sec, func_sec, code_sec]) {
        Result.err _ => false,
        Result.ok m0 =>
            let m : WvModule := m0 in
            I64.beq (List.length (wv_first_locals m)) 2i64
                && match wv_first_locals m {
                    List.cons t _ => WvValType.beq t WvValType.wv_vt_i64,
                    List.empty => false,
                },
    }

#[test]
def test_export_decodes : Bool :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty [wv_bt_i32]]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let body : List U8 := wv_body List.empty (wv_cat (wv_op 0x41i64) (wv_asm_sleb 1i64)) in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    let entry : List U8 := wv_cat (wv_name "answer") (wv_cat (wv_bytes1 0i64) (wv_asm_uleb 0i64)) in
    let export_sec : List U8 := wv_section 7i64 (wv_vec [entry]) in
    match wv_decode_module (wv_module [type_sec, func_sec, export_sec, code_sec]) {
        Result.err _ => false,
        Result.ok m =>
            match m {
                { exports, .. } =>
                    match exports {
                        List.cons e _ =>
                            match e {
                                { name, kind } =>
                                    String.beq name "answer"
                                        && match kind {
                                            WvExport.wv_export_func idx => I64.beq idx 0i64,
                                            _ => false,
                                        },
                            },
                        List.empty => false,
                    },
            },
    }

#[test]
def test_bad_magic_is_rejected : Bool :=
    let bad : List U8 := [0u8, 97u8, 115u8, 0u8, 1u8, 0u8, 0u8, 0u8] in
    match wv_decode_module bad {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_truncated_section_is_rejected : Bool :=
    let bytes : List U8 :=
        wv_cat wv_magic (wv_cat (wv_bytes1 1i64) (wv_cat (wv_asm_uleb 10i64) (wv_bytes1 0i64))) in
    match wv_decode_module bytes {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_duplicate_section_is_rejected : Bool :=
    let first : List U8 := wv_section 1i64 (wv_vec List.empty) in
    let second : List U8 := wv_section 1i64 (wv_vec List.empty) in
    match wv_decode_module (wv_module [first, second]) {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_out_of_order_section_is_rejected : Bool :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec List.empty) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec List.empty) in
    match wv_decode_module (wv_module [func_sec, type_sec]) {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_unsupported_opcode_is_rejected : Bool :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty List.empty]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let body : List U8 := wv_body List.empty (wv_op 0x06i64) in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    match wv_decode_module (wv_module [type_sec, func_sec, code_sec]) {
        Result.err _ => true,
        Result.ok _ => false,
    }
