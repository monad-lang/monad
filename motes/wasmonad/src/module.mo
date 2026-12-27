/// Module decoding: a `.wasm` image becomes a `WvModule`, or a decode error
/// naming the section and byte offset.
///
/// Sections are decoded in order into the `WvModule` record. The section
/// *order* rule is a decode error (custom sections may appear anywhere;
/// every other id at most once, in encoding order, with the data-count
/// section ranked between element and code).
use std::list {}

use lib::error {WvDecodeError, wv_decode_error}
use lib::bytes {WvBytes, wv_bytes, wv_take, wv_take_n, wv_take_cursor, WvBytes.is_empty}
use lib::leb {wv_u32}
use lib::instr {
    wv_vec_len, wv_max_vec, wv_decode_valtype, wv_decode_reftype, wv_decode_seq,
}
use lib::types {
    WvValType, WvRefType, WvFuncType, WvLimits, WvTableType, WvMemType, WvGlobalType,
    WvImport, WvImportKind, WvExport, WvExportKind, WvGlobal, WvElem, WvData, WvCode,
    WvModule, WvSeq, WvNode, wv_empty_module,
}

/// The largest element/local/byte vector a single declaration may expand to.
def wv_max_expand : I64 := 100000i64

def wv_expect_empty (b : WvBytes) (what : String) : Result WvDecodeError Unit :=
    match b {
        { rest, pos } =>
            if List.is_empty rest
            then Result.ok Unit.unit
            else Result.err
                (wv_decode_error pos (String.concat "trailing bytes in " what)),
    }

/// A length-prefixed UTF-8 name. Bytes are decoded once and converted with
/// `String.from_list`; `String.get` is O(strlen) compiled, so a name is never
/// scanned byte by byte after decoding.
pub def wv_decode_string (b : WvBytes) : Result WvDecodeError (Pair WvBytes String) :=
    match wv_vec_len b wv_max_vec "name bytes" {
        Result.err e => Result.err e,
        Result.ok len_pr =>
            match len_pr {
                Pair.pair after_len n =>
                    match wv_take_n after_len n {
                        Result.err e => Result.err e,
                        Result.ok bytes_pr =>
                            match bytes_pr {
                                Pair.pair next bytes =>
                                    Result.ok (Pair.pair next (String.from_list bytes)),
                            },
                    },
            },
    }

/// Decode `n` elements with `step`, preserving order.
///
/// `#[partial]`: `n` decrements and the cursor advances, but the cursor is
/// rebuilt by `step`, so no call passes a syntactic subterm. Bounded by `n`.
#[partial]
def wv_vec_go
    {A : Type}
    (b : WvBytes) (n : I64)
    (step : WvBytes -> Result WvDecodeError (Pair WvBytes A))
    (acc : List A)
    : Result WvDecodeError (Pair WvBytes (List A)) :=
    if I64.beq n 0i64 then
        let out : List A := List.reverse acc in
        Result.ok (Pair.pair b out)
    else
        match step b {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next x =>
                        wv_vec_go next (I64.sub n 1i64) step (List.cons x acc),
                },
        }

/// A length-prefixed vector decoded with `step`.
pub def wv_decode_vec
    {A : Type}
    (b : WvBytes) (what : String)
    (step : WvBytes -> Result WvDecodeError (Pair WvBytes A))
    : Result WvDecodeError (Pair WvBytes (List A)) :=
    match wv_vec_len b wv_max_vec what {
        Result.err e => Result.err e,
        Result.ok len_pr =>
            match len_pr {
                Pair.pair after_len n => wv_vec_go after_len n step List.empty,
            },
    }

/// A run-length-encoded local declaration vector, expanded to one entry per
/// local (with a cap, so a hostile count cannot request a huge list).
///
/// `#[partial]`: counters decrement and the cursor advances through rebuilt
/// cursors (`wv_u32`, `wv_decode_valtype`), so no subterm states the descent.
/// Bounded by `n` and `budget`.
#[partial]
def wv_expand_locals
    (b : WvBytes) (n : I64) (budget : I64) (acc : List WvValType)
    : Result WvDecodeError (Pair WvBytes (List WvValType)) :=
    if I64.beq n 0i64 then
        let out : List WvValType := List.reverse acc in
        Result.ok (Pair.pair b out)
    else
        match wv_u32 b {
            Result.err e => Result.err e,
            Result.ok count_pr =>
                match count_pr {
                    Pair.pair after_count raw_count =>
                        let count : I64 := raw_count in
                        match wv_decode_valtype after_count {
                            Result.err e => Result.err e,
                            Result.ok type_pr =>
                                match type_pr {
                                    Pair.pair next t =>
                                        if I64.gt count budget then
                                            Result.err
                                                (wv_decode_error 0i64 "too many locals")
                                        else
                                            wv_expand_locals next (I64.sub n 1i64)
                                                (I64.sub budget count)
                                                (wv_prepend_n count t acc),
                                },
                        },
                },
        }

/// `#[partial]`: a pure I64 counter loop (`n` decrements by subtraction);
/// no syntactic subterm states the descent, and std has no `List.replicate`
/// to replace it with.
#[partial]
def wv_prepend_n (n : I64) (t : WvValType) (acc : List WvValType) : List WvValType :=
    if I64.beq n 0i64 then acc else wv_prepend_n (I64.sub n 1i64) t (List.cons t acc)

def wv_decode_limits (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvLimits) :=
    match wv_take b {
        Result.err e => Result.err e,
        Result.ok flag_pr =>
            match flag_pr {
                Pair.pair after_flag raw =>
                    let flag : I64 := U8.to_i64 raw in
                    if I64.beq flag 0i64 then
                        match wv_u32 after_flag {
                            Result.err e => Result.err e,
                            Result.ok min_pr =>
                                match min_pr {
                                    Pair.pair next min =>
                                        let lim : WvLimits := { min := min, max := Option.none } in
                                        Result.ok (Pair.pair next lim),
                                },
                        }
                    else if I64.beq flag 1i64 then
                        match wv_u32 after_flag {
                            Result.err e => Result.err e,
                            Result.ok min_pr =>
                                match min_pr {
                                    Pair.pair after_min min =>
                                        match wv_u32 after_min {
                                            Result.err e => Result.err e,
                                            Result.ok max_pr =>
                                                match max_pr {
                                                    Pair.pair next max =>
                                                        let lim : WvLimits :=
                                                            { min := min, max := Option.some max } in
                                                        Result.ok (Pair.pair next lim),
                                                },
                                        },
                                },
                        }
                    else
                        Result.err
                            (wv_decode_error 0i64 "shared or invalid memory limits are not supported"),
            },
    }

def wv_decode_table_type (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvTableType) :=
    match wv_decode_reftype b {
        Result.err e => Result.err e,
        Result.ok elem_pr =>
            match elem_pr {
                Pair.pair after_elem elem =>
                    match wv_decode_limits after_elem {
                        Result.err e => Result.err e,
                        Result.ok limits_pr =>
                            match limits_pr {
                                Pair.pair next limits =>
                                    let t : WvTableType := { elem := elem, limits := limits } in
                                    Result.ok (Pair.pair next t),
                            },
                    },
            },
    }

def wv_decode_mem_type (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvMemType) :=
    match wv_decode_limits b {
        Result.err e => Result.err e,
        Result.ok limits_pr =>
            match limits_pr {
                Pair.pair next limits =>
                    let t : WvMemType := { limits := limits } in
                    Result.ok (Pair.pair next t),
            },
    }

def wv_decode_global_type (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvGlobalType) :=
    match wv_decode_valtype b {
        Result.err e => Result.err e,
        Result.ok val_pr =>
            match val_pr {
                Pair.pair after_val val =>
                    match wv_take after_val {
                        Result.err e => Result.err e,
                        Result.ok mut_pr =>
                            match mut_pr {
                                Pair.pair next raw =>
                                    let m : I64 := U8.to_i64 raw in
                                    if I64.beq m 0i64 then
                                        let t : WvGlobalType := { val := val, mutable := false } in
                                        Result.ok (Pair.pair next t)
                                    else if I64.beq m 1i64 then
                                        let t : WvGlobalType := { val := val, mutable := true } in
                                        Result.ok (Pair.pair next t)
                                    else Result.err (wv_decode_error 0i64 "invalid global mutability"),
                            },
                    },
            },
    }

/// One `end`-terminated constant expression.
def wv_decode_const_expr
    (b : WvBytes)
    : Result WvDecodeError (Pair WvBytes (List WvNode)) :=
    match wv_decode_seq b 0i64 List.empty {
        Result.err e => Result.err e,
        Result.ok seq =>
            match seq {
                { rest, nodes, stop } =>
                    if I64.beq stop 0i64
                    then Result.ok (Pair.pair rest nodes)
                    else Result.err (wv_decode_error 0i64 "else in a constant expression"),
            },
    }

def wv_decode_func_type (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvFuncType) :=
    match wv_take b {
        Result.err e => Result.err e,
        Result.ok form_pr =>
            match form_pr {
                Pair.pair after_form raw =>
                    let form : I64 := U8.to_i64 raw in
                    if Bool.not (I64.beq form 0x60i64) then
                        Result.err (wv_decode_error 0i64 "unsupported type form")
                    else
                        match wv_decode_vec after_form "parameter types"
                            (fn (c : WvBytes) => wv_decode_valtype c) {
                            Result.err e => Result.err e,
                            Result.ok params_pr =>
                                match params_pr {
                                    Pair.pair after_params params =>
                                        match wv_decode_vec after_params "result types"
                                            (fn (c : WvBytes) => wv_decode_valtype c) {
                                            Result.err e => Result.err e,
                                            Result.ok results_pr =>
                                                match results_pr {
                                                    Pair.pair next results =>
                                                        let t : WvFuncType :=
                                                            { params := params, results := results } in
                                                        Result.ok (Pair.pair next t),
                                                },
                                        },
                                },
                        },
            },
    }

def wv_decode_import (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvImport) :=
    match wv_decode_string b {
        Result.err e => Result.err e,
        Result.ok mod_pr =>
            match mod_pr {
                Pair.pair after_mod module_name =>
                    match wv_decode_string after_mod {
                        Result.err e => Result.err e,
                        Result.ok field_pr =>
                            match field_pr {
                                Pair.pair after_field field_name =>
                                    match wv_take after_field {
                                        Result.err e => Result.err e,
                                        Result.ok kind_pr =>
                                            match kind_pr {
                                                Pair.pair after_kind raw =>
                                                    let kind_byte : I64 := U8.to_i64 raw in
                                                    wv_decode_import_kind after_kind module_name
                                                        field_name kind_byte,
                                            },
                                    },
                            },
                    },
            },
    }

def wv_decode_import_kind
    (b : WvBytes) (module_name : String) (field_name : String) (kind_byte : I64)
    : Result WvDecodeError (Pair WvBytes WvImport) :=
    if I64.beq kind_byte 0i64 then
        match wv_u32 b {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next type_idx =>
                        wv_import_node next module_name field_name
                            (WvImportKind.wv_import_func type_idx),
                },
        }
    else if I64.beq kind_byte 1i64 then
        match wv_decode_table_type b {
            Result.err e => Result.err e,
            Result.ok t_pr =>
                match t_pr {
                    Pair.pair next t =>
                        wv_import_node next module_name field_name
                            (WvImportKind.wv_import_table t),
                },
        }
    else if I64.beq kind_byte 2i64 then
        match wv_decode_mem_type b {
            Result.err e => Result.err e,
            Result.ok t_pr =>
                match t_pr {
                    Pair.pair next t =>
                        wv_import_node next module_name field_name
                            (WvImportKind.wv_import_memory t),
                },
        }
    else if I64.beq kind_byte 3i64 then
        match wv_decode_global_type b {
            Result.err e => Result.err e,
            Result.ok t_pr =>
                match t_pr {
                    Pair.pair next t =>
                        wv_import_node next module_name field_name
                            (WvImportKind.wv_import_global t),
                },
        }
    else Result.err (wv_decode_error 0i64 "invalid import kind")

def wv_import_node
    (b : WvBytes) (module_name : String) (field_name : String) (kind : WvImportKind)
    : Result WvDecodeError (Pair WvBytes WvImport) :=
    let imp : WvImport :=
        { module_name := module_name, field_name := field_name, kind := kind } in
    Result.ok (Pair.pair b imp)

def wv_decode_export (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvExport) :=
    match wv_decode_string b {
        Result.err e => Result.err e,
        Result.ok name_pr =>
            match name_pr {
                Pair.pair after_name name =>
                    match wv_take after_name {
                        Result.err e => Result.err e,
                        Result.ok kind_pr =>
                            match kind_pr {
                                Pair.pair after_kind raw =>
                                    let kind_byte : I64 := U8.to_i64 raw in
                                    match wv_u32 after_kind {
                                        Result.err e => Result.err e,
                                        Result.ok idx_pr =>
                                            match idx_pr {
                                                Pair.pair next idx =>
                                                    wv_export_node next name kind_byte idx,
                                            },
                                    },
                            },
                    },
            },
    }

def wv_export_node
    (b : WvBytes) (name : String) (kind_byte : I64) (idx : I64)
    : Result WvDecodeError (Pair WvBytes WvExport) :=
    if I64.beq kind_byte 0i64 then
        let e : WvExport := { name := name, kind := WvExportKind.wv_export_func idx } in
        Result.ok (Pair.pair b e)
    else if I64.beq kind_byte 1i64 then
        let e : WvExport := { name := name, kind := WvExportKind.wv_export_table idx } in
        Result.ok (Pair.pair b e)
    else if I64.beq kind_byte 2i64 then
        let e : WvExport := { name := name, kind := WvExportKind.wv_export_memory idx } in
        Result.ok (Pair.pair b e)
    else if I64.beq kind_byte 3i64 then
        let e : WvExport := { name := name, kind := WvExportKind.wv_export_global idx } in
        Result.ok (Pair.pair b e)
    else Result.err (wv_decode_error 0i64 "invalid export kind")

def wv_decode_global (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvGlobal) :=
    match wv_decode_global_type b {
        Result.err e => Result.err e,
        Result.ok type_pr =>
            match type_pr {
                Pair.pair after_type typ =>
                    match wv_decode_const_expr after_type {
                        Result.err e => Result.err e,
                        Result.ok init_pr =>
                            match init_pr {
                                Pair.pair next init =>
                                    let g : WvGlobal := { typ := typ, init := init } in
                                    Result.ok (Pair.pair next g),
                            },
                    },
            },
    }

/// A `funcidx` vector.
def wv_decode_func_indices
    (b : WvBytes)
    : Result WvDecodeError (Pair WvBytes (List I64)) :=
    match wv_vec_len b wv_max_vec "function indices" {
        Result.err e => Result.err e,
        Result.ok len_pr =>
            match len_pr {
                Pair.pair after_len n => wv_decode_indices after_len n List.empty,
            },
    }

/// `#[partial]`: an index vector loop — `n` decrements, the cursor advances
/// through `wv_u32`'s rebuilt cursor, so no subterm states the descent.
/// Bounded by `n` (capped at `wv_max_vec` by the caller).
#[partial]
def wv_decode_indices
    (b : WvBytes) (n : I64) (acc : List I64)
    : Result WvDecodeError (Pair WvBytes (List I64)) :=
    if I64.beq n 0i64 then
        let out : List I64 := List.reverse acc in
        Result.ok (Pair.pair b out)
    else
        match wv_u32 b {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next idx => wv_decode_indices next (I64.sub n 1i64) (List.cons idx acc),
                },
        }

def wv_decode_elem (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvElem) :=
    match wv_u32 b {
        Result.err e => Result.err e,
        Result.ok flag_pr =>
            match flag_pr {
                Pair.pair after_flag raw =>
                    let flag : I64 := raw in
                    if I64.beq flag 0i64 then
                        match wv_decode_const_expr after_flag {
                            Result.err e => Result.err e,
                            Result.ok off_pr =>
                                match off_pr {
                                    Pair.pair after_off offset_expr =>
                                        match wv_decode_func_indices after_off {
                                            Result.err e => Result.err e,
                                            Result.ok funcs_pr =>
                                                match funcs_pr {
                                                    Pair.pair next funcs =>
                                                        let seg : WvElem :=
                                                            { table := 0i64, offset_expr := Option.some offset_expr, funcs := funcs } in
                                                        Result.ok (Pair.pair next seg),
                                                },
                                        },
                                },
                        }
                    else if I64.beq flag 2i64 then
                        match wv_u32 after_flag {
                            Result.err e => Result.err e,
                            Result.ok table_pr =>
                                match table_pr {
                                    Pair.pair after_table table =>
                                        match wv_decode_const_expr after_table {
                                            Result.err e => Result.err e,
                                            Result.ok off_pr =>
                                                match off_pr {
                                                    Pair.pair after_off offset_expr =>
                                                        match wv_decode_elemkind after_off {
                                                            Result.err e => Result.err e,
                                                            Result.ok after_kind =>
                                                                match wv_decode_func_indices after_kind {
                                                                    Result.err e => Result.err e,
                                                                    Result.ok funcs_pr =>
                                                                        match funcs_pr {
                                                                            Pair.pair next funcs =>
                                                                                let seg : WvElem :=
                                                                                    { table := table, offset_expr := Option.some offset_expr, funcs := funcs } in
                                                                                Result.ok (Pair.pair next seg),
                                                                        },
                                                                },
                                                        },
                                                },
                                        },
                                },
                        }
                    else if Bool.or (I64.beq flag 1i64) (I64.beq flag 3i64) then
                        match wv_decode_elemkind after_flag {
                            Result.err e => Result.err e,
                            Result.ok after_kind =>
                                match wv_decode_func_indices after_kind {
                                    Result.err e => Result.err e,
                                    Result.ok funcs_pr =>
                                        match funcs_pr {
                                            Pair.pair next funcs =>
                                                let seg : WvElem :=
                                                    { table := 0i64, offset_expr := Option.none, funcs := funcs } in
                                                Result.ok (Pair.pair next seg),
                                        },
                                },
                        }
                    else
                        Result.err
                            (wv_decode_error 0i64
                                "element segments with expressions are not supported"),
            },
    }

def wv_decode_elemkind (b : WvBytes) : Result WvDecodeError WvBytes :=
    match wv_take b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next raw =>
                    let k : I64 := U8.to_i64 raw in
                    if I64.beq k 0i64 then Result.ok next
                    else Result.err (wv_decode_error 0i64 "invalid element kind"),
            },
    }

def wv_decode_data (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvData) :=
    match wv_u32 b {
        Result.err e => Result.err e,
        Result.ok flag_pr =>
            match flag_pr {
                Pair.pair after_flag raw =>
                    let flag : I64 := raw in
                    if I64.beq flag 0i64 then
                        match wv_decode_const_expr after_flag {
                            Result.err e => Result.err e,
                            Result.ok off_pr =>
                                match off_pr {
                                    Pair.pair after_off offset_expr =>
                                        match wv_decode_data_bytes after_off {
                                            Result.err e => Result.err e,
                                            Result.ok bytes_pr =>
                                                match bytes_pr {
                                                    Pair.pair next bytes =>
                                                        let d : WvData :=
                                                            { memory := 0i64, offset_expr := Option.some offset_expr, bytes := bytes } in
                                                        Result.ok (Pair.pair next d),
                                                },
                                        },
                                },
                        }
                    else if I64.beq flag 1i64 then
                        match wv_decode_data_bytes after_flag {
                            Result.err e => Result.err e,
                            Result.ok bytes_pr =>
                                match bytes_pr {
                                    Pair.pair next bytes =>
                                        let d : WvData :=
                                            { memory := 0i64, offset_expr := Option.none, bytes := bytes } in
                                        Result.ok (Pair.pair next d),
                                },
                        }
                    else if I64.beq flag 2i64 then
                        match wv_u32 after_flag {
                            Result.err e => Result.err e,
                            Result.ok mem_pr =>
                                match mem_pr {
                                    Pair.pair after_mem memory =>
                                        match wv_decode_const_expr after_mem {
                                            Result.err e => Result.err e,
                                            Result.ok off_pr =>
                                                match off_pr {
                                                    Pair.pair after_off offset_expr =>
                                                        match wv_decode_data_bytes after_off {
                                                            Result.err e => Result.err e,
                                                            Result.ok bytes_pr =>
                                                                match bytes_pr {
                                                                    Pair.pair next bytes =>
                                                                        let d : WvData :=
                                                                            { memory := memory, offset_expr := Option.some offset_expr, bytes := bytes } in
                                                                        Result.ok (Pair.pair next d),
                                                                },
                                                        },
                                                },
                                        },
                                },
                        }
                    else Result.err (wv_decode_error 0i64 "invalid data segment flags"),
            },
    }

def wv_decode_data_bytes (b : WvBytes) : Result WvDecodeError (Pair WvBytes (List U8)) :=
    match wv_vec_len b wv_max_vec "data bytes" {
        Result.err e => Result.err e,
        Result.ok len_pr =>
            match len_pr {
                Pair.pair after_len n => wv_take_n after_len n,
            },
    }

def wv_decode_code (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvCode) :=
    match wv_vec_len b wv_max_vec "function body size" {
        Result.err e => Result.err e,
        Result.ok size_pr =>
            match size_pr {
                Pair.pair after_size size =>
                    match wv_take_cursor after_size size {
                        Result.err e => Result.err e,
                        Result.ok cut =>
                            match cut {
                                Pair.pair next body =>
                                    match wv_decode_code_body body {
                                        Result.err e => Result.err e,
                                        Result.ok code => Result.ok (Pair.pair next code),
                                    },
                            },
                    },
            },
    }

def wv_decode_code_body (body : WvBytes) : Result WvDecodeError WvCode :=
    match wv_vec_len body wv_max_expand "local declarations" {
        Result.err e => Result.err e,
        Result.ok n_pr =>
            match n_pr {
                Pair.pair after_n n =>
                    match wv_expand_locals after_n n wv_max_expand List.empty {
                        Result.err e => Result.err e,
                        Result.ok locals_pr =>
                            match locals_pr {
                                Pair.pair after_locals locals =>
                                    match wv_decode_seq after_locals 0i64 List.empty {
                                        Result.err e => Result.err e,
                                        Result.ok seq =>
                                            match seq {
                                                { rest, nodes, stop } =>
                                                    if Bool.not (I64.beq stop 0i64) then
                                                        Result.err
                                                            (wv_decode_error 0i64
                                                                "function body ended at else")
                                                    else
                                                        match wv_expect_empty rest "function body" {
                                                            Result.err e => Result.err e,
                                                            Result.ok _ =>
                                                                let code : WvCode :=
                                                                    { locals := locals, body := nodes } in
                                                                Result.ok code,
                                                        },
                                            },
                                    },
                            },
                    },
            },
    }

/// The encoding rank of a section id, with the data-count exception (id 12
/// sits between element 9 and code 10).
def wv_section_rank (id : I64) : I64 :=
    if I64.beq id 12i64 then 10i64
    else if I64.beq id 10i64 then 11i64
    else if I64.beq id 11i64 then 12i64
    else id

/// Decode one section body into the module.
def wv_decode_section
    (id : I64) (body : WvBytes) (m : WvModule)
    : Result WvDecodeError WvModule :=
    if I64.beq id 1i64 then
        match wv_decode_vec body "types" (fn (c : WvBytes) => wv_decode_func_type c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next ts =>
                        match wv_expect_empty next "type section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with types := ts } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 2i64 then
        match wv_decode_vec body "imports" (fn (c : WvBytes) => wv_decode_import c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next xs =>
                        match wv_expect_empty next "import section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with imports := xs } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 3i64 then
        match wv_decode_vec body "function types" (fn (c : WvBytes) => wv_u32 c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next xs =>
                        match wv_expect_empty next "function section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with funcs := xs } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 4i64 then
        match wv_decode_vec body "tables" (fn (c : WvBytes) => wv_decode_table_type c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next xs =>
                        match wv_expect_empty next "table section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with tables := xs } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 5i64 then
        match wv_decode_vec body "memories" (fn (c : WvBytes) => wv_decode_mem_type c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next xs =>
                        match wv_expect_empty next "memory section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with mems := xs } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 6i64 then
        match wv_decode_vec body "globals" (fn (c : WvBytes) => wv_decode_global c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next xs =>
                        match wv_expect_empty next "global section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with globals := xs } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 7i64 then
        match wv_decode_vec body "exports" (fn (c : WvBytes) => wv_decode_export c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next xs =>
                        match wv_expect_empty next "export section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with exports := xs } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 8i64 then
        match wv_u32 body {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next idx =>
                        match wv_expect_empty next "start section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with start := Option.some idx } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 9i64 then
        match wv_decode_vec body "element segments" (fn (c : WvBytes) => wv_decode_elem c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next xs =>
                        match wv_expect_empty next "element section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with elems := xs } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 10i64 then
        match wv_decode_vec body "function bodies" (fn (c : WvBytes) => wv_decode_code c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next xs =>
                        match wv_expect_empty next "code section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with codes := xs } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 11i64 then
        match wv_decode_vec body "data segments" (fn (c : WvBytes) => wv_decode_data c) {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next xs =>
                        match wv_expect_empty next "data section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with datas := xs } in
                                Result.ok m2,
                        },
                },
        }
    else if I64.beq id 12i64 then
        match wv_u32 body {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next n =>
                        match wv_expect_empty next "data count section" {
                            Result.err e => Result.err e,
                            Result.ok _ =>
                                let m2 : WvModule := { m with data_count := Option.some n } in
                                Result.ok m2,
                        },
                },
        }
    else Result.err (wv_decode_error 0i64 "unknown section id")

/// Decode every section after the header.
///
/// `#[partial]`: the section loop advances through cursors rebuilt by the
/// section decoders, so no call passes a syntactic subterm. The descent is
/// real — every iteration consumes a whole section, so the input shrinks —
/// but the cursor abstraction hides it.
#[partial]
def wv_decode_sections
    (b : WvBytes) (last_rank : I64) (m : WvModule)
    : Result WvDecodeError WvModule :=
    match b {
        { rest, pos } =>
            if List.is_empty rest then Result.ok m
            else
                let cur : WvBytes := { rest := rest, pos := pos } in
                match wv_take cur {
                    Result.err e => Result.err e,
                    Result.ok id_pr =>
                        match id_pr {
                            Pair.pair after_id raw =>
                                let id : I64 := U8.to_i64 raw in
                                if I64.beq id 0i64 then
                                    match wv_u32 after_id {
                                        Result.err e => Result.err e,
                                        Result.ok size_pr =>
                                            match size_pr {
                                                Pair.pair after_size size =>
                                                    match wv_take_cursor after_size size {
                                                        Result.err e => Result.err e,
                                                        Result.ok cut =>
                                                            match cut {
                                                                Pair.pair next _ =>
                                                                    wv_decode_sections next last_rank m,
                                                            },
                                                    },
                                            },
                                    }
                                else if I64.gt id 12i64 then
                                    Result.err
                                        (wv_decode_error pos
                                            (String.concat "unknown section id " (I64.to_string id)))
                                else
                                    let rank : I64 := wv_section_rank id in
                                    if Bool.not (I64.gt rank last_rank) then
                                        Result.err
                                            (wv_decode_error pos "section out of order or duplicated")
                                    else
                                        match wv_u32 after_id {
                                            Result.err e => Result.err e,
                                            Result.ok size_pr =>
                                                match size_pr {
                                                    Pair.pair after_size size =>
                                                        match wv_take_cursor after_size size {
                                                            Result.err e => Result.err e,
                                                            Result.ok cut =>
                                                                match cut {
                                                                    Pair.pair next body =>
                                                                        match wv_decode_section id body m {
                                                                            Result.err e => Result.err e,
                                                                            Result.ok m2 =>
                                                                                wv_decode_sections next rank m2,
                                                                        },
                                                                },
                                                        },
                                                },
                                        },
                        },
                },
    }

/// The module entry point: header, then sections.
pub def wv_decode_module (bytes : List U8) : Result WvDecodeError WvModule :=
    match wv_take_n (wv_bytes bytes) 8i64 {
        Result.err e => Result.err e,
        Result.ok header_pr =>
            match header_pr {
                Pair.pair next header =>
                    if wv_header_ok header then
                        wv_decode_sections next 0i64 wv_empty_module
                    else Result.err (wv_decode_error 0i64 "not a WebAssembly module"),
            },
    }

def wv_header_ok (header : List U8) : Bool :=
    match header {
        List.cons b0 r0 =>
            match r0 {
                List.cons b1 r1 =>
                    match r1 {
                        List.cons b2 r2 =>
                            match r2 {
                                List.cons b3 r3 =>
                                    match r3 {
                                        List.cons b4 r4 =>
                                            match r4 {
                                                List.cons b5 r5 =>
                                                    match r5 {
                                                        List.cons b6 r6 =>
                                                            match r6 {
                                                                List.cons b7 _ =>
                                                                    I64.beq (U8.to_i64 b0) 0i64
                                                                        && I64.beq (U8.to_i64 b1) 97i64
                                                                        && I64.beq (U8.to_i64 b2) 115i64
                                                                        && I64.beq (U8.to_i64 b3) 109i64
                                                                        && I64.beq (U8.to_i64 b4) 1i64
                                                                        && I64.beq (U8.to_i64 b5) 0i64
                                                                        && I64.beq (U8.to_i64 b6) 0i64
                                                                        && I64.beq (U8.to_i64 b7) 0i64,
                                                                List.empty => false,
                                                            },
                                                        List.empty => false,
                                                    },
                                                List.empty => false,
                                            },
                                        List.empty => false,
                                    },
                                List.empty => false,
                            },
                        List.empty => false,
                    },
                List.empty => false,
            },
        List.empty => false,
    }
