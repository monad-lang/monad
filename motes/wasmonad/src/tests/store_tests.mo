/// Instantiation: memory and data segments, globals, tables and element
/// segments, default-deny import resolution, and out-of-bounds segments as
/// link errors.
use std::list {}

use std::array {Array, Array.get_or, Array.length}

use lib::asm {
    wv_section, wv_vec, wv_asm_uleb, wv_asm_sleb, wv_name, wv_bytes1, wv_functype, wv_body,
    wv_module, wv_cat, wv_bt_i32, wv_bt_funcref,
}
use lib::module {wv_decode_module}
use lib::validate {wv_validate_module}
use lib::host {WvHostConfig, wv_host_default}
use lib::store {WvInstance, wv_instantiate}
use lib::memory {WvMem, wv_mem_load_byte}
use lib::types {WvVal, WvModule}

def wv_op (code : I64) : List U8 := wv_bytes1 code

def wv_offset_zero : List U8 :=
    wv_cat (wv_op 0x41i64) (wv_cat (wv_asm_sleb 0i64) (wv_op 0x0Bi64))

def wv_mem_section (pages : I64) : List U8 :=
    wv_section 5i64 (wv_vec [wv_cat (wv_bytes1 0i64) (wv_asm_uleb pages)])

/// The length of a byte list, handing the list back for further use.
def wv_len_keep (xs : List U8) (acc : I64) : Pair I64 (List U8) :=
    match xs {
        List.empty => Pair.pair acc List.empty,
        List.cons x rest =>
            match wv_len_keep rest (I64.add acc 1i64) {
                Pair.pair n rest2 => Pair.pair n (List.cons x rest2),
            },
    }

def wv_data_section (offset : I64) (bytes : List U8) : List U8 :=
    let expr : List U8 :=
        wv_cat (wv_op 0x41i64) (wv_cat (wv_asm_sleb offset) (wv_op 0x0Bi64)) in
    match wv_len_keep bytes 0i64 {
        Pair.pair n bytes2 =>
            let seg : List U8 :=
                wv_cat (wv_bytes1 0i64)
                    (wv_cat expr (wv_cat (wv_asm_uleb n) bytes2)) in
            wv_section 11i64 (wv_vec [seg]),
    }

/// Validate and instantiate a decoded module; `none` if either stage fails.
def wv_boot_module (cfg : WvHostConfig) (m : WvModule) : Option WvInstance :=
    match wv_validate_module m {
        Result.err _ => Option.none,
        Result.ok _ =>
            match wv_instantiate cfg m {
                Result.err _ => Option.none,
                Result.ok inst => Option.some inst,
            },
    }

/// Decode, validate and instantiate; `none` if any stage fails.
def wv_boot (cfg : WvHostConfig) (bytes : List U8) : Option WvInstance :=
    match wv_decode_module bytes {
        Result.err _ => Option.none,
        Result.ok m0 =>
            let m : WvModule := m0 in
            wv_boot_module cfg m,
    }

def wv_boot_fails (cfg : WvHostConfig) (bytes : List U8) : Bool :=
    match wv_boot cfg bytes {
        Option.none => true,
        Option.some _ => false,
    }

/// Read a memory byte, handing the instance back so the caller can read more.
def wv_mem_byte_own (inst : WvInstance) (addr : I64) : Pair I64 WvInstance :=
    match inst {
        { ctx, table, mem, globals, global_types, exports, start, host } =>
            match mem {
                Option.none =>
                    Pair.pair (0i64 - 1i64)
                        { ctx := ctx, table := table, mem := Option.none, globals := globals,
                            global_types := global_types, exports := exports, start := start,
                            host := host },
                Option.some m =>
                    match wv_mem_load_byte m addr {
                        Pair.pair b m2 =>
                            Pair.pair (U8.to_i64 b)
                                { ctx := ctx, table := table, mem := Option.some m2, globals := globals,
                                    global_types := global_types, exports := exports, start := start,
                                    host := host },
                    },
            },
    }

def wv_mem_byte (inst : WvInstance) (addr : I64) : I64 :=
    match inst {
        { mem, .. } =>
            match mem {
                Option.none => 0i64 - 1i64,
                Option.some m =>
                    match wv_mem_load_byte m addr {
                        Pair.pair b _ => U8.to_i64 b,
                    },
            },
    }

#[test]
def test_memory_and_data_segment : Bool :=
    let bytes : List U8 :=
        wv_module [wv_mem_section 1i64, wv_data_section 0i64 [104u8, 105u8]] in
    match wv_boot wv_host_default bytes {
        Option.none => false,
        Option.some inst =>
            match wv_mem_byte_own inst 0i64 {
                Pair.pair b1 inst2 =>
                    match wv_mem_byte_own inst2 1i64 {
                        Pair.pair b2 _ => I64.beq b1 104i64 && I64.beq b2 105i64,
                    },
            },
    }

#[test]
def test_data_segment_out_of_bounds_is_a_link_error : Bool :=
    let bytes : List U8 :=
        wv_module [wv_mem_section 1i64, wv_data_section 65536i64 [1u8]] in
    wv_boot_fails wv_host_default bytes

#[test]
def test_import_is_denied_by_default_and_allowed_by_the_wasi_config : Bool :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty List.empty]) in
    let import_entry : List U8 :=
        wv_cat (wv_name "wasi_snapshot_preview1")
            (wv_cat (wv_name "fd_write") (wv_cat (wv_bytes1 0i64) (wv_asm_uleb 0i64))) in
    let import_sec : List U8 := wv_section 2i64 (wv_vec [import_entry]) in
    let bytes : List U8 := wv_module [type_sec, import_sec] in
    let wasi : WvHostConfig := WvHostConfig.wv_host_wasi List.empty List.empty 1i64 in
    match wv_decode_module bytes {
        Result.err _ => false,
        Result.ok m0 =>
            let m : WvModule := m0 in
            match wv_boot_module wv_host_default m {
                Option.some _ => false,
                Option.none =>
                    match wv_boot_module wasi m {
                        Option.some _ => true,
                        Option.none => false,
                    },
            },
    }

#[test]
def test_unknown_import_is_a_link_error : Bool :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty List.empty]) in
    let import_entry : List U8 :=
        wv_cat (wv_name "wasi_snapshot_preview1")
            (wv_cat (wv_name "fd_unknown") (wv_cat (wv_bytes1 0i64) (wv_asm_uleb 0i64))) in
    let import_sec : List U8 := wv_section 2i64 (wv_vec [import_entry]) in
    let wasi : WvHostConfig := WvHostConfig.wv_host_wasi List.empty List.empty 1i64 in
    wv_boot_fails wasi (wv_module [type_sec, import_sec])

#[test]
def test_global_initializes_from_its_constant_expression : Bool :=
    let global_entry : List U8 :=
        wv_cat wv_bt_i32
            (wv_cat (wv_bytes1 0i64)
                (wv_cat (wv_cat (wv_op 0x41i64) (wv_asm_sleb 7i64)) (wv_op 0x0Bi64))) in
    let global_sec : List U8 := wv_section 6i64 (wv_vec [global_entry]) in
    let bytes : List U8 := wv_module [global_sec] in
    match wv_boot wv_host_default bytes {
        Option.none => false,
        Option.some inst =>
            match inst {
                { globals, .. } =>
                    match globals {
                        List.cons v _ => I64.beq (WvVal.as_i64 v) 7i64,
                        List.empty => false,
                    },
            },
    }

#[test]
def test_table_and_element_segment : Bool :=
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty List.empty]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let table_sec : List U8 :=
        wv_section 4i64 (wv_vec [wv_cat wv_bt_funcref (wv_cat (wv_bytes1 0i64) (wv_asm_uleb 2i64))]) in
    let elem_entry : List U8 :=
        wv_cat (wv_bytes1 0i64) (wv_cat wv_offset_zero (wv_vec [wv_asm_uleb 0i64])) in
    let elem_sec : List U8 := wv_section 9i64 (wv_vec [elem_entry]) in
    let body : List U8 := wv_body List.empty List.empty in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    let bytes : List U8 :=
        wv_module [type_sec, func_sec, table_sec, elem_sec, code_sec] in
    match wv_boot wv_host_default bytes {
        Option.none => false,
        Option.some inst =>
            match inst {
                { table, .. } =>
                    match table {
                        Option.none => false,
                        Option.some t =>
                            match t {
                                { elems, .. } =>
                                    I64.beq (Array.length elems) 2i64
                                        && I64.beq (Array.get_or elems 0i64 (0i64 - 1i64)) 0i64,
                            },
                    },
            },
    }

#[test]
def test_elem_offset_is_applied : Bool :=
    let offset_one : List U8 :=
        wv_cat (wv_op 0x41i64) (wv_cat (wv_asm_sleb 1i64) (wv_op 0x0Bi64)) in
    let type_sec : List U8 := wv_section 1i64 (wv_vec [wv_functype List.empty List.empty]) in
    let func_sec : List U8 := wv_section 3i64 (wv_vec [wv_asm_uleb 0i64]) in
    let table_sec : List U8 :=
        wv_section 4i64 (wv_vec [wv_cat wv_bt_funcref (wv_cat (wv_bytes1 0i64) (wv_asm_uleb 2i64))]) in
    let elem_entry : List U8 :=
        wv_cat (wv_bytes1 0i64) (wv_cat offset_one (wv_vec [wv_asm_uleb 0i64])) in
    let elem_sec : List U8 := wv_section 9i64 (wv_vec [elem_entry]) in
    let body : List U8 := wv_body List.empty List.empty in
    let code_sec : List U8 := wv_section 10i64 (wv_vec [body]) in
    let bytes : List U8 :=
        wv_module [type_sec, func_sec, table_sec, elem_sec, code_sec] in
    match wv_boot wv_host_default bytes {
        Option.none => false,
        Option.some inst =>
            match inst {
                { table, .. } =>
                    match table {
                        Option.none => false,
                        Option.some t =>
                            match t {
                                { elems, .. } =>
                                    I64.beq (Array.get_or elems 0i64 (0i64 - 2i64)) (0i64 - 1i64)
                                        && I64.beq (Array.get_or elems 1i64 (0i64 - 2i64)) 0i64,
                            },
                    },
            },
    }
