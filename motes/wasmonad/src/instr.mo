/// Instruction decoding: bytes to the structured `WvNode` tree.
///
/// wasm control flow is structured, so a function body becomes nested
/// `List WvNode` bodies rather than a flat array with a pc. That is both the
/// natural shape and the only O(n) one here: every `Array` comes from
/// `Array.from_list`, which is quadratic (`std/src/array.mo`).
///
/// `end` and `else` are delimiters consumed by `wv_decode_seq`, never nodes.
/// The opcode dispatch is an `if`/`else` chain on the byte: integer literal
/// patterns do not parse in `match` in this language.
use std::list {}

use lib::error {WvDecodeError, wv_decode_error}
use lib::bytes {WvBytes, wv_take, wv_take_n, wv_pos}
use lib::leb {wv_u32, wv_s32, wv_s64, wv_s33}
use lib::types {
    WvValType, WvRefType, WvBlockType, WvInstr, WvNode, WvSeq,
}

/// How deeply `block`/`loop`/`if` may nest in one body. A hostile module is
/// rejected at decode, before validation or execution sees it.
def wv_max_nesting : I64 := 1024i64

/// The largest vector length any section/index vector may declare. A hostile
/// length must not become an allocation.
def wv_max_vec : I64 := 1000000i64

/// A decode error at the cursor's position. Consumes the cursor, so it is
/// only used where no advanced cursor is returned alongside the error.
def wv_at_msg (b : WvBytes) (msg : String) : WvDecodeError :=
    match b {
        { pos, .. } => wv_decode_error pos msg,
    }

pub def wv_node (at : I64) (instr : WvInstr) : WvNode :=
    let n : WvNode := { at := at, instr := instr } in n

/// A vector length, with a cap. `what` names the vector in the diagnostic.
pub def wv_vec_len
    (b : WvBytes) (max : I64) (what : String)
    : Result WvDecodeError (Pair WvBytes I64) :=
    match wv_u32 b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next n =>
                    let len : I64 := n in
                    match next {
                        { rest, pos } =>
                            let cur : WvBytes := { rest := rest, pos := pos } in
                            if I64.gt len max then
                                Result.err
                                    (wv_decode_error pos (String.concat "too many " what))
                            else Result.ok (Pair.pair cur len),
                    },
            },
    }

pub def wv_decode_valtype (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvValType) :=
    match wv_take b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next raw =>
                    let op : I64 := U8.to_i64 raw in
                    if I64.beq op 0x7Fi64 then Result.ok (Pair.pair next WvValType.wv_vt_i32)
                    else if I64.beq op 0x7Ei64 then Result.ok (Pair.pair next WvValType.wv_vt_i64)
                    else if I64.beq op 0x7Di64 then Result.ok (Pair.pair next WvValType.wv_vt_f32)
                    else if I64.beq op 0x7Ci64 then Result.ok (Pair.pair next WvValType.wv_vt_f64)
                    else if I64.beq op 0x70i64 then Result.ok (Pair.pair next WvValType.wv_vt_funcref)
                    else if I64.beq op 0x6Fi64 then Result.ok (Pair.pair next WvValType.wv_vt_externref)
                    else
                        Result.err
                            (wv_at_msg next "invalid value type"),
            },
    }

pub def wv_decode_reftype (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvRefType) :=
    match wv_take b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next raw =>
                    let op : I64 := U8.to_i64 raw in
                    if I64.beq op 0x70i64 then Result.ok (Pair.pair next WvRefType.wv_ref_funcref)
                    else if I64.beq op 0x6Fi64 then Result.ok (Pair.pair next WvRefType.wv_ref_externref)
                    else
                        Result.err
                            (wv_at_msg next "invalid reference type"),
            },
    }

/// A block type: `s33` where -64 is empty, -1..-4 and -16/-17 are valtypes,
/// and a non-negative value is a type index (multivalue).
pub def wv_decode_blocktype (b : WvBytes) : Result WvDecodeError (Pair WvBytes WvBlockType) :=
    match wv_s33 b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next v =>
                    let bt : I64 := v in
                    if I64.beq bt (0i64 - 64i64) then
                        Result.ok (Pair.pair next WvBlockType.wv_bt_empty)
                    else if I64.beq bt (0i64 - 1i64) then
                        Result.ok (Pair.pair next (WvBlockType.wv_bt_val WvValType.wv_vt_i32))
                    else if I64.beq bt (0i64 - 2i64) then
                        Result.ok (Pair.pair next (WvBlockType.wv_bt_val WvValType.wv_vt_i64))
                    else if I64.beq bt (0i64 - 3i64) then
                        Result.ok (Pair.pair next (WvBlockType.wv_bt_val WvValType.wv_vt_f32))
                    else if I64.beq bt (0i64 - 4i64) then
                        Result.ok (Pair.pair next (WvBlockType.wv_bt_val WvValType.wv_vt_f64))
                    else if I64.beq bt (0i64 - 16i64) then
                        Result.ok (Pair.pair next (WvBlockType.wv_bt_val WvValType.wv_vt_funcref))
                    else if I64.beq bt (0i64 - 17i64) then
                        Result.ok (Pair.pair next (WvBlockType.wv_bt_val WvValType.wv_vt_externref))
                    else if I64.lt bt 0i64 then
                        Result.err (wv_at_msg next "invalid block type")
                    else Result.ok (Pair.pair next (WvBlockType.wv_bt_type bt)),
            },
    }

/// A memory-access immediate: alignment (log2 bytes) and offset.
def wv_decode_memarg
    (b : WvBytes)
    : Result WvDecodeError (Pair WvBytes (Pair I64 I64)) :=
    match wv_u32 b {
        Result.err e => Result.err e,
        Result.ok align_pr =>
            match align_pr {
                Pair.pair after_align align =>
                    match wv_u32 after_align {
                        Result.err e => Result.err e,
                        Result.ok off_pr =>
                            match off_pr {
                                Pair.pair next offset =>
                                    Result.ok (Pair.pair next (Pair.pair align offset)),
                            },
                    },
            },
    }

def wv_le_u32_fold (bs : List U8) (i : I64) (acc : U32) : U32 :=
    match bs {
        List.empty => acc,
        List.cons x rest =>
            let sh : U32 := I64.to_u32 (I64.mul i 8i64) in
            wv_le_u32_fold rest (I64.add i 1i64) (U32.or acc (U32.shl (U8.to_u32 x) sh)),
    }

def wv_le_u64_fold (bs : List U8) (i : I64) (acc : U64) : U64 :=
    match bs {
        List.empty => acc,
        List.cons x rest =>
            let sh : U64 := I64.to_u64 (I64.mul i 8i64) in
            wv_le_u64_fold rest (I64.add i 1i64)
                (U64.or acc (U64.shl (I64.to_u64 (U8.to_i64 x)) sh)),
    }

pub def wv_read_f32_bits (b : WvBytes) : Result WvDecodeError (Pair WvBytes U32) :=
    match wv_take_n b 4i64 {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next bs => Result.ok (Pair.pair next (wv_le_u32_fold bs 0i64 0u32)),
            },
    }

pub def wv_read_f64_bits (b : WvBytes) : Result WvDecodeError (Pair WvBytes I64) :=
    match wv_take_n b 8i64 {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next bs =>
                    Result.ok (Pair.pair next (U64.to_i64 (wv_le_u64_fold bs 0i64 0u64))),
            },
    }

/// One instruction at `at`, with the cursor after its immediates.
///
/// `#[partial]`: the decode cycle (`wv_decode_seq` -> this -> `wv_decode_block`
/// -> `wv_decode_seq`) threads a rebuilt cursor, so no call passes a syntactic
/// subterm of a parameter. The descent is real — every cycle step consumes at
/// least one byte and `wv_decode_seq` caps nesting at `wv_max_nesting` — but
/// no subterm states it, so this is the exemption rather than a false measure.
#[partial]
pub def wv_decode_op
    (b : WvBytes) (op : I64) (at : I64) (depth : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    if I64.beq op 0x00i64 then
        Result.ok (Pair.pair b (wv_node at WvInstr.wv_instr_unreachable))
    else if I64.beq op 0x01i64 then
        Result.ok (Pair.pair b (wv_node at WvInstr.wv_instr_nop))
    else if I64.beq op 0x02i64 then wv_decode_block b at depth 0i64
    else if I64.beq op 0x03i64 then wv_decode_block b at depth 1i64
    else if I64.beq op 0x04i64 then wv_decode_block b at depth 2i64
    else if I64.beq op 0x0Ci64 then wv_decode_idx_op b at 0i64
    else if I64.beq op 0x0Di64 then wv_decode_idx_op b at 1i64
    else if I64.beq op 0x0Ei64 then wv_decode_br_table b at
    else if I64.beq op 0x0Fi64 then
        Result.ok (Pair.pair b (wv_node at WvInstr.wv_instr_return))
    else if I64.beq op 0x10i64 then wv_decode_idx_op b at 2i64
    else if I64.beq op 0x11i64 then wv_decode_call_indirect b at
    else if I64.beq op 0x1Ai64 then
        Result.ok (Pair.pair b (wv_node at WvInstr.wv_instr_drop))
    else if I64.beq op 0x1Bi64 then
        Result.ok (Pair.pair b (wv_node at WvInstr.wv_instr_select))
    else if I64.beq op 0x1Ci64 then wv_decode_select_typed b at
    else if I64.beq op 0x20i64 then wv_decode_idx_op b at 3i64
    else if I64.beq op 0x21i64 then wv_decode_idx_op b at 4i64
    else if I64.beq op 0x22i64 then wv_decode_idx_op b at 5i64
    else if I64.beq op 0x23i64 then wv_decode_idx_op b at 6i64
    else if I64.beq op 0x24i64 then wv_decode_idx_op b at 7i64
    else if I64.beq op 0x25i64 then wv_decode_idx_op b at 8i64
    else if I64.beq op 0x26i64 then wv_decode_idx_op b at 9i64
    else if I64.beq op 0x3Fi64 then wv_decode_mem_op b at 0i64
    else if I64.beq op 0x40i64 then wv_decode_mem_op b at 1i64
    else if I64.beq op 0x41i64 then wv_decode_const_i32 b at
    else if I64.beq op 0x42i64 then wv_decode_const_i64 b at
    else if I64.beq op 0x43i64 then wv_decode_const_f32 b at
    else if I64.beq op 0x44i64 then wv_decode_const_f64 b at
    else if Bool.and (Bool.not (I64.lt op 0x28i64)) (Bool.not (I64.gt op 0x3Ei64)) then
        wv_decode_load_store b op at
    else if Bool.and (Bool.not (I64.lt op 0x45i64)) (Bool.not (I64.gt op 0xC4i64)) then
        Result.ok (Pair.pair b (wv_node at (WvInstr.wv_instr_numeric op)))
    else if I64.beq op 0xD0i64 then wv_decode_ref_null b at
    else if I64.beq op 0xD1i64 then
        Result.ok (Pair.pair b (wv_node at WvInstr.wv_instr_ref_is_null))
    else if I64.beq op 0xD2i64 then wv_decode_idx_op b at 10i64
    else if I64.beq op 0xFCi64 then wv_decode_fc b at
    else
        Result.err
            (wv_decode_error at (String.concat "unsupported opcode " (I64.to_string op)))

/// The index-immediate operations, selected by a small tag. This keeps one
/// match shape rather than a dozen near-identical blocks.
def wv_decode_idx_op
    (b : WvBytes) (at : I64) (which : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_u32 b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next x =>
                    if I64.beq which 0i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_br x)))
                    else if I64.beq which 1i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_br_if x)))
                    else if I64.beq which 2i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_call x)))
                    else if I64.beq which 3i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_local_get x)))
                    else if I64.beq which 4i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_local_set x)))
                    else if I64.beq which 5i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_local_tee x)))
                    else if I64.beq which 6i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_global_get x)))
                    else if I64.beq which 7i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_global_set x)))
                    else if I64.beq which 8i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_table_get x)))
                    else if I64.beq which 9i64 then
                        Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_table_set x)))
                    else Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_ref_func x))),
            },
    }

def wv_decode_br_table (b : WvBytes) (at : I64) : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_vec_len b wv_max_vec "br_table labels" {
        Result.err e => Result.err e,
        Result.ok len_pr =>
            match len_pr {
                Pair.pair after_len n =>
                    match wv_decode_labels after_len n List.empty {
                        Result.err e => Result.err e,
                        Result.ok labels_pr =>
                            match labels_pr {
                                Pair.pair after_labels targets =>
                                    match wv_u32 after_labels {
                                        Result.err e => Result.err e,
                                        Result.ok def_pr =>
                                            match def_pr {
                                                Pair.pair next default_depth =>
                                                    Result.ok
                                                        (Pair.pair next
                                                            (wv_node at
                                                                (WvInstr.wv_instr_br_table targets default_depth))),
                                            },
                                    },
                            },
                    },
            },
    }

/// `#[partial]`: the loop decrements `n` and advances the cursor, but the
/// cursor is rebuilt by `wv_u32`, so no call passes a syntactic subterm.
#[partial]
def wv_decode_labels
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
                    Pair.pair next x => wv_decode_labels next (I64.sub n 1i64) (List.cons x acc),
                },
        }

def wv_decode_call_indirect
    (b : WvBytes) (at : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_u32 b {
        Result.err e => Result.err e,
        Result.ok ty_pr =>
            match ty_pr {
                Pair.pair after_ty type_idx =>
                    match wv_u32 after_ty {
                        Result.err e => Result.err e,
                        Result.ok tab_pr =>
                            match tab_pr {
                                Pair.pair next table_idx =>
                                    Result.ok
                                        (Pair.pair next
                                            (wv_node at
                                                (WvInstr.wv_instr_call_indirect type_idx table_idx))),
                            },
                    },
            },
    }

def wv_decode_select_typed
    (b : WvBytes) (at : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_vec_len b wv_max_vec "select types" {
        Result.err e => Result.err e,
        Result.ok len_pr =>
            match len_pr {
                Pair.pair after_len n =>
                    match wv_decode_valtypes after_len n List.empty {
                        Result.err e => Result.err e,
                        Result.ok types_pr =>
                            match types_pr {
                                Pair.pair next types =>
                                    Result.ok
                                        (Pair.pair next
                                            (wv_node at (WvInstr.wv_instr_select_typed types))),
                            },
                    },
            },
    }

/// `#[partial]`: same shape as `wv_decode_labels` — `n` decrements and the
/// cursor advances, but through a rebuilt cursor no subterm states it.
#[partial]
def wv_decode_valtypes
    (b : WvBytes) (n : I64) (acc : List WvValType)
    : Result WvDecodeError (Pair WvBytes (List WvValType)) :=
    if I64.beq n 0i64 then
        let out : List WvValType := List.reverse acc in
        Result.ok (Pair.pair b out)
    else
        match wv_decode_valtype b {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next t => wv_decode_valtypes next (I64.sub n 1i64) (List.cons t acc),
                },
        }

/// `memory.size`/`memory.grow`: the memidx byte must be 0 (one memory).
def wv_decode_mem_op
    (b : WvBytes) (at : I64) (which : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_take b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next raw =>
                    let idx : I64 := U8.to_i64 raw in
                    if I64.beq idx 0i64 then
                        if I64.beq which 0i64 then
                            Result.ok (Pair.pair next (wv_node at WvInstr.wv_instr_memory_size))
                        else Result.ok (Pair.pair next (wv_node at WvInstr.wv_instr_memory_grow))
                    else
                        Result.err
                            (wv_at_msg next
                                "multiple memories are not supported"),
            },
    }

def wv_decode_const_i32 (b : WvBytes) (at : I64) : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_s32 b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next v =>
                    Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_const_i32 v))),
            },
    }

def wv_decode_const_i64 (b : WvBytes) (at : I64) : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_s64 b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next v =>
                    Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_const_i64 v))),
            },
    }

def wv_decode_const_f32 (b : WvBytes) (at : I64) : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_read_f32_bits b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next bits =>
                    Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_const_f32 bits))),
            },
    }

def wv_decode_const_f64 (b : WvBytes) (at : I64) : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_read_f64_bits b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next bits =>
                    Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_const_f64 bits))),
            },
    }

def wv_decode_load_store
    (b : WvBytes) (op : I64) (at : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_decode_memarg b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next m =>
                    match m {
                        Pair.pair align offset =>
                            if I64.lt op 0x36i64 then
                                Result.ok
                                    (Pair.pair next (wv_node at (WvInstr.wv_instr_load op align offset)))
                            else
                                Result.ok
                                    (Pair.pair next (wv_node at (WvInstr.wv_instr_store op align offset))),
                    },
            },
    }

def wv_decode_ref_null (b : WvBytes) (at : I64) : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_decode_reftype b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next t =>
                    Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_ref_null t))),
            },
    }

/// The `0xFC` family: saturating truncation, bulk memory and table ops.
def wv_decode_fc (b : WvBytes) (at : I64) : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_u32 b {
        Result.err e => Result.err e,
        Result.ok sub_pr =>
            match sub_pr {
                Pair.pair after_sub sub =>
                    let sub_op : I64 := sub in
                    if I64.gt sub_op 7i64 then
                        if I64.beq sub_op 8i64 then wv_decode_fc_one after_sub at sub_op
                        else if I64.beq sub_op 9i64 then wv_decode_fc_one after_sub at sub_op
                        else if I64.beq sub_op 10i64 then wv_decode_fc_zero after_sub at sub_op 2i64
                        else if I64.beq sub_op 11i64 then wv_decode_fc_zero after_sub at sub_op 1i64
                        else if I64.beq sub_op 12i64 then wv_decode_fc_two after_sub at sub_op
                        else if I64.beq sub_op 13i64 then wv_decode_fc_one after_sub at sub_op
                        else if I64.beq sub_op 14i64 then wv_decode_fc_two after_sub at sub_op
                        else if I64.beq sub_op 15i64 then wv_decode_fc_one after_sub at sub_op
                        else if I64.beq sub_op 16i64 then wv_decode_fc_one after_sub at sub_op
                        else if I64.beq sub_op 17i64 then wv_decode_fc_one after_sub at sub_op
                        else
                            Result.err
                                (wv_decode_error at
                                    (String.concat "unsupported 0xFC opcode " (I64.to_string sub_op)))
                    else Result.ok (Pair.pair after_sub (wv_node at (WvInstr.wv_instr_prefix_fc sub_op 0i64 0i64))),
            },
    }

def wv_decode_fc_one
    (b : WvBytes) (at : I64) (sub : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_u32 b {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next a =>
                    Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_prefix_fc sub a 0i64))),
            },
    }

def wv_decode_fc_two
    (b : WvBytes) (at : I64) (sub : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_u32 b {
        Result.err e => Result.err e,
        Result.ok a_pr =>
            match a_pr {
                Pair.pair after_a a =>
                    match wv_u32 after_a {
                        Result.err e => Result.err e,
                        Result.ok b_pr =>
                            match b_pr {
                                Pair.pair next bb =>
                                    Result.ok
                                        (Pair.pair next
                                            (wv_node at (WvInstr.wv_instr_prefix_fc sub a bb))),
                            },
                    },
            },
    }

def wv_decode_fc_zero
    (b : WvBytes) (at : I64) (sub : I64) (reserved : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_decode_fc_zero_go b reserved {
        Result.err e => Result.err e,
        Result.ok next =>
            Result.ok (Pair.pair next (wv_node at (WvInstr.wv_instr_prefix_fc sub 0i64 0i64))),
    }

/// `#[partial]`: the reserved-zero walk decrements `n` over a rebuilt cursor;
/// the descent is real (bounded by `n`) but not a syntactic subterm.
#[partial]
def wv_decode_fc_zero_go
    (b : WvBytes) (n : I64)
    : Result WvDecodeError WvBytes :=
    if I64.beq n 0i64 then Result.ok b
    else
        match wv_take b {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair next raw =>
                        let byte : U8 := raw in
                        if I64.beq (U8.to_i64 byte) 0i64
                        then wv_decode_fc_zero_go next (I64.sub n 1i64)
                        else
                            Result.err
                                (wv_at_msg next
                                    "expected a zero memory index"),
                },
        }

/// Decode a `block`/`loop`/`if`: its block type, then its body (and, for an
/// `if`, the else body when the decoder stopped at `else`).
///
/// `#[partial]`: a member of the decode cycle (see `wv_decode_op`); the
/// cursor it hands to `wv_decode_seq` is rebuilt, so no subterm states the
/// descent.
#[partial]
def wv_decode_block
    (b : WvBytes) (at : I64) (depth : I64) (kind : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    match wv_decode_blocktype b {
        Result.err e => Result.err e,
        Result.ok bt_pr =>
            match bt_pr {
                Pair.pair after_bt bt =>
                    match wv_decode_seq after_bt (I64.add depth 1i64) List.empty {
                        Result.err e => Result.err e,
                        Result.ok seq1 =>
                            match seq1 {
                                { rest, nodes, stop } =>
                                    if I64.beq kind 2i64 then
                                        wv_decode_if_tail rest at depth bt nodes stop
                                    else if I64.beq stop 0i64 then
                                        if I64.beq kind 1i64 then
                                            Result.ok
                                                (Pair.pair rest
                                                    (wv_node at (WvInstr.wv_instr_loop bt nodes)))
                                        else
                                            Result.ok
                                                (Pair.pair rest
                                                    (wv_node at (WvInstr.wv_instr_block bt nodes)))
                                    else
                                        Result.err
                                            (wv_at_msg rest
                                                "else outside an if"),
                            },
                    },
            },
    }

/// `#[partial]`: the else-tail half of the decode cycle (see `wv_decode_op`).
#[partial]
def wv_decode_if_tail
    (b : WvBytes) (at : I64) (depth : I64) (bt : WvBlockType)
    (then_nodes : List WvNode) (stop0 : I64)
    : Result WvDecodeError (Pair WvBytes WvNode) :=
    if I64.beq stop0 1i64 then
        match wv_decode_seq b (I64.add depth 1i64) List.empty {
            Result.err e => Result.err e,
            Result.ok seq2 =>
                match seq2 {
                    { rest, nodes, stop } =>
                        if I64.beq stop 0i64 then
                            Result.ok
                                (Pair.pair rest
                                    (wv_node at (WvInstr.wv_instr_if bt then_nodes nodes)))
                        else Result.err (wv_at_msg rest "else without a matching end"),
                },
        }
    else
        let empty : List WvNode := List.empty in
        Result.ok (Pair.pair b (wv_node at (WvInstr.wv_instr_if bt then_nodes empty)))

/// Decode a sequence until its terminating `end` (stop 0) or `else` (stop 1),
/// which is consumed.
///
/// `#[partial]`: the decode cycle's driver (see `wv_decode_op`). Each
/// iteration consumes at least one byte and nesting is capped, but the
/// cursor it recurs on is rebuilt by `wv_decode_op`, so no subterm states
/// the descent.
#[partial]
pub def wv_decode_seq
    (b : WvBytes) (depth : I64) (acc : List WvNode)
    : Result WvDecodeError WvSeq :=
    if I64.gt depth wv_max_nesting then
        Result.err
            (wv_at_msg b "blocks nest too deeply")
    else
        match wv_pos b {
            Pair.pair cur at =>
                match wv_take cur {
                    Result.err e => Result.err e,
                    Result.ok pr =>
                        match pr {
                            Pair.pair next raw =>
                                let op : I64 := U8.to_i64 raw in
                                if I64.beq op 0x0Bi64 then
                                    let seq : WvSeq :=
                                        { rest := next, nodes := List.reverse acc, stop := 0i64 } in
                                    Result.ok seq
                                else if I64.beq op 0x05i64 then
                                    let seq : WvSeq :=
                                        { rest := next, nodes := List.reverse acc, stop := 1i64 } in
                                    Result.ok seq
                                else
                                    match wv_decode_op next op at depth {
                                        Result.err e => Result.err e,
                                        Result.ok op_pr =>
                                            match op_pr {
                                                Pair.pair rest node =>
                                                    wv_decode_seq rest depth (List.cons node acc),
                                            },
                                    },
                        },
                },
        }
