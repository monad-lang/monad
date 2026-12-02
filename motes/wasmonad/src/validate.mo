/// The static validator: the security gate.
///
/// wasm's guarantee is "a VALIDATED module cannot escape its sandbox", so
/// this runs before anything executes and everything downstream may assume
/// well-typed input. It is the spec's type-checking algorithm adapted to the
/// structured tree: an operand stack of `Option WvValType` (None = the
/// unknown value synthesized in unreachable code), a control-frame stack that
/// doubles as the label stack, and a per-frame `unreachable` flag.
///
/// Function index space, global index space and the type list include the
/// imports first, then the module's own definitions.
use std::list {}

use lib::error {WvValidateError, wv_validate_error}
use lib::types {
    WvValType, WvRefType, WvFuncType, WvLimits, WvTableType, WvMemType, WvGlobalType,
    WvImport, WvImportKind, WvExport, WvExportKind, WvGlobal, WvElem, WvData, WvCode, WvModule,
    WvBlockType, WvInstr, WvNode,
}

// ── Context ─────────────────────────────────────────────────────────

pub struct WvCtx {
    types : List WvFuncType,
    /// Type index per function, imports first then defined.
    func_types : List I64,
    /// Globals, imports first then defined.
    globals : List WvGlobalType,
    tables : List WvRefType,
    n_mems : I64,
    n_elems : I64,
    n_data : I64,
    data_count : Option I64,
    /// Imported globals, for constant-expression `global.get` (immutable
    /// imported globals only in the MVP).
    n_imported_globals : I64,
}

// ── Validation state ────────────────────────────────────────────────

pub struct WvVFrame {
    /// The block's result types, checked at its `end`.
    results : List WvValType,
    /// The types a branch to this label carries (results for block/if/
    /// function, params for loop).
    label_types : List WvValType,
    /// Operand-stack height at entry, after the block's params were popped.
    base : I64,
    unreachable : Bool,
}

pub struct WvVState {
    /// Top of the operand stack at the head. `None` is an unknown value.
    vals : List (Option WvValType),
    height : I64,
    /// Innermost frame first; also the label stack (depth 0 = innermost).
    frames : List WvVFrame,
}

// ── Small helpers ───────────────────────────────────────────────────

#[terminating]
pub def wv_vnth {A : Type} (xs : List A) (i : I64) : Option A :=
    if I64.lt i 0i64 then Option.none
    else
        match xs {
            List.empty => Option.none,
            List.cons x rest =>
                if I64.beq i 0i64 then Option.some x else wv_vnth rest (I64.sub i 1i64),
        }

#[terminating]
def wv_list_len_from (xs : List A) (n : I64) : I64 :=
    match xs {
        List.empty => n,
        List.cons _ rest => wv_list_len_from rest (I64.add n 1i64),
    }

def wv_len (xs : List A) : I64 := wv_list_len_from xs 0i64

#[terminating]
def wv_vdrop (n : I64) (xs : List A) : List A :=
    if Bool.not (I64.gt n 0i64) then xs
    else
        match xs {
            List.empty => List.empty,
            List.cons _ rest => wv_vdrop (I64.sub n 1i64) rest,
        }

#[terminating]
def wv_v_push_known_list (ts : List WvValType) (vals : List (Option WvValType))
    : List (Option WvValType) :=
    match ts {
        List.empty => vals,
        List.cons t rest => wv_v_push_known_list rest (List.cons (Option.some t) vals),
    }

def wv_valtype_eq_list (a : List WvValType) (b : List WvValType) : Bool :=
    if Bool.not (I64.beq (wv_len a) (wv_len b)) then false
    else wv_valtype_eq_list_go a b

#[terminating]
def wv_valtype_eq_list_go (a : List WvValType) (b : List WvValType) : Bool :=
    match a {
        List.empty =>
            match b {
                List.empty => true,
                List.cons _ _ => false,
            },
        List.cons x rest =>
            match b {
                List.empty => false,
                List.cons y rest_b =>
                    WvValType.beq x y && wv_valtype_eq_list_go rest rest_b,
            },
    }

def wv_is_ref (t : WvValType) : Bool :=
    match t {
        WvValType.wv_vt_funcref => true,
        WvValType.wv_vt_externref => true,
        _ => false,
    }

def wv_ref_valtype (r : WvRefType) : WvValType :=
    match r {
        WvRefType.wv_ref_funcref => WvValType.wv_vt_funcref,
        WvRefType.wv_ref_externref => WvValType.wv_vt_externref,
    }

// ── Operand-stack operations ────────────────────────────────────────

def wv_current_frame (st : WvVState) : Option WvVFrame :=
    match st {
        { frames, .. } =>
            match frames {
                List.cons f _ => Option.some f,
                List.empty => Option.none,
            },
    }

/// Pop one value. In an unreachable frame at its base height, the pop is
/// satisfied by an unknown value without consuming anything.
def wv_v_pop
    (st : WvVState) (fi : I64) (at : I64)
    : Result WvValidateError (Pair WvVState (Option WvValType)) :=
    match st {
        { vals, height, frames } =>
            match frames {
                List.empty => Result.err (wv_validate_error fi at "operand stack has no frame"),
                List.cons f rest =>
                    match f {
                        { results, label_types, base, unreachable } =>
                            if Bool.and unreachable (I64.beq height base) then
                                let st2 : WvVState :=
                                    { vals := vals, height := height, frames := frames } in
                                Result.ok (Pair.pair st2 Option.none)
                            else if I64.beq height base then
                                Result.err (wv_validate_error fi at "operand stack underflow")
                            else
                                match vals {
                                    List.empty =>
                                        Result.err (wv_validate_error fi at "operand stack underflow"),
                                    List.cons v more =>
                                        let st2 : WvVState :=
                                            { vals := more, height := I64.sub height 1i64, frames := frames } in
                                        Result.ok (Pair.pair st2 v),
                                },
                    },
            },
    }

def wv_v_pop_expect
    (st : WvVState) (fi : I64) (at : I64) (t : WvValType)
    : Result WvValidateError WvVState :=
    match wv_v_pop st fi at {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair st2 got =>
                    match got {
                        Option.none => Result.ok st2,
                        Option.some actual =>
                            if WvValType.beq actual t then Result.ok st2
                            else Result.err (wv_validate_error fi at "type mismatch"),
                    },
            },
    }

#[terminating]
def wv_v_pop_list
    (st : WvVState) (fi : I64) (at : I64) (ts : List WvValType)
    : Result WvValidateError WvVState :=
    match ts {
        List.empty => Result.ok st,
        List.cons t rest =>
            match wv_v_pop_expect st fi at t {
                Result.err e => Result.err e,
                Result.ok st2 => wv_v_pop_list st2 fi at rest,
            },
    }

def wv_v_push_opt (st : WvVState) (v : Option WvValType) : WvVState :=
    match st {
        { vals, height, frames } =>
            let st2 : WvVState :=
                { vals := List.cons v vals, height := I64.add height 1i64, frames := frames } in
            st2,
    }

def wv_v_push (st : WvVState) (t : WvValType) : WvVState :=
    wv_v_push_opt st (Option.some t)

#[terminating]
def wv_v_push_all (st : WvVState) (ts : List WvValType) : WvVState :=
    match ts {
        List.empty => st,
        List.cons t rest => wv_v_push_all (wv_v_push st t) rest,
    }

def wv_v_apply
    (st : WvVState) (fi : I64) (at : I64) (ins : List WvValType) (outs : List WvValType)
    : Result WvValidateError WvVState :=
    match wv_v_pop_list st fi at ins {
        Result.err e => Result.err e,
        Result.ok st2 => Result.ok (wv_v_push_all st2 outs),
    }

def wv_v_set_unreachable (st : WvVState) : WvVState :=
    match st {
        { vals, height, frames } =>
            match frames {
                List.empty => st,
                List.cons f rest =>
                    match f {
                        { results, label_types, base, unreachable } =>
                            let f2 : WvVFrame :=
                                { results := results, label_types := label_types, base := base, unreachable := true } in
                            let st2 : WvVState :=
                                { vals := wv_vdrop (I64.sub height base) vals, height := base, frames := List.cons f2 rest } in
                            st2,
                    },
            },
    }

/// Enter a block: record its base, push its params, push its frame.
def wv_v_enter
    (st : WvVState) (params : List WvValType) (results : List WvValType)
    (label_types : List WvValType)
    : WvVState :=
    match st {
        { vals, height, frames } =>
            let f : WvVFrame :=
                { results := results, label_types := label_types, base := height, unreachable := false } in
            let st2 : WvVState :=
                { vals := wv_v_push_known_list params vals,
                    height := I64.add height (wv_len params),
                    frames := List.cons f frames } in
            st2,
    }

/// Leave a block: check its results, require the frame's height, pop the
/// frame and push the results onto the enclosing stack.
def wv_v_exit (st : WvVState) (fi : I64) (at : I64)
    : Result WvValidateError WvVState :=
    match st {
        { vals, height, frames } =>
            match frames {
                List.empty => Result.err (wv_validate_error fi at "no frame to exit"),
                List.cons f rest =>
                    match f {
                        { results, label_types, base, unreachable } =>
                            match wv_v_pop_list st fi at (List.reverse results) {
                                Result.err e => Result.err e,
                                Result.ok st2 =>
                                    match st2 {
                                        { vals, height, frames } =>
                                            if Bool.not (I64.beq height base) then
                                                Result.err
                                                    (wv_validate_error fi at
                                                        "block leaves the wrong number of values")
                                            else
                                                match frames {
                                                    List.cons _ outer =>
                                                        let st3 : WvVState :=
                                                            { vals := wv_v_push_known_list results vals,
                                                                height := I64.add height (wv_len results),
                                                                frames := outer } in
                                                        Result.ok st3,
                                                    List.empty =>
                                                        Result.err (wv_validate_error fi at "no frame to exit"),
                                                },
                                    },
                            },
                    },
            },
    }

// ── Static signatures ───────────────────────────────────────────────

/// `(inputs in pop order, outputs)` for a numeric opcode, or none when the
/// opcode is not a numeric instruction.
/// A binary numeric signature: two of `a`, one `r`.
def wv_num_bin (a : WvValType) (r : WvValType)
    : Option (Pair (List WvValType) (List WvValType)) :=
    Option.some (Pair.pair [a, a] [r])

/// A unary numeric signature: one of `a`, one `r`.
def wv_num_un (a : WvValType) (r : WvValType)
    : Option (Pair (List WvValType) (List WvValType)) :=
    Option.some (Pair.pair [a] [r])

pub def wv_numeric_sig (op : I64) : Option (Pair (List WvValType) (List WvValType)) :=
    let i32t : WvValType := WvValType.wv_vt_i32 in
    let i64t : WvValType := WvValType.wv_vt_i64 in
    let f32t : WvValType := WvValType.wv_vt_f32 in
    let f64t : WvValType := WvValType.wv_vt_f64 in
    if Bool.and (I64.beq op 0x45i64) false then Option.none
    else if I64.beq op 0x45i64 then wv_num_un i32t i32t
    else if Bool.and (Bool.not (I64.lt op 0x46i64)) (Bool.not (I64.gt op 0x4Fi64)) then
        Option.some (Pair.pair [i32t, i32t] [i32t])
    else if I64.beq op 0x50i64 then wv_num_un i64t i32t
    else if Bool.and (Bool.not (I64.lt op 0x51i64)) (Bool.not (I64.gt op 0x5Ai64)) then
        Option.some (Pair.pair [i64t, i64t] [i32t])
    else if Bool.and (Bool.not (I64.lt op 0x5Bi64)) (Bool.not (I64.gt op 0x60i64)) then
        Option.some (Pair.pair [f32t, f32t] [i32t])
    else if Bool.and (Bool.not (I64.lt op 0x61i64)) (Bool.not (I64.gt op 0x66i64)) then
        Option.some (Pair.pair [f64t, f64t] [i32t])
    else if Bool.and (Bool.not (I64.lt op 0x67i64)) (Bool.not (I64.gt op 0x69i64)) then wv_num_un i32t i32t
    else if Bool.and (Bool.not (I64.lt op 0x6Ai64)) (Bool.not (I64.gt op 0x78i64)) then wv_num_bin i32t i32t
    else if Bool.and (Bool.not (I64.lt op 0x79i64)) (Bool.not (I64.gt op 0x7Bi64)) then wv_num_un i64t i64t
    else if Bool.and (Bool.not (I64.lt op 0x7Ci64)) (Bool.not (I64.gt op 0x8Ai64)) then wv_num_bin i64t i64t
    else if Bool.and (Bool.not (I64.lt op 0x8Bi64)) (Bool.not (I64.gt op 0x91i64)) then wv_num_un f32t f32t
    else if Bool.and (Bool.not (I64.lt op 0x92i64)) (Bool.not (I64.gt op 0x98i64)) then wv_num_bin f32t f32t
    else if Bool.and (Bool.not (I64.lt op 0x99i64)) (Bool.not (I64.gt op 0x9Fi64)) then wv_num_un f64t f64t
    else if Bool.and (Bool.not (I64.lt op 0xA0i64)) (Bool.not (I64.gt op 0xA6i64)) then wv_num_bin f64t f64t
    else if I64.beq op 0xA7i64 then wv_num_un i64t i32t
    else if Bool.and (Bool.not (I64.lt op 0xA8i64)) (Bool.not (I64.gt op 0xA9i64)) then wv_num_un f32t i32t
    else if Bool.and (Bool.not (I64.lt op 0xAAi64)) (Bool.not (I64.gt op 0xABi64)) then wv_num_un f64t i32t
    else if Bool.and (Bool.not (I64.lt op 0xACi64)) (Bool.not (I64.gt op 0xADi64)) then wv_num_un i32t i64t
    else if Bool.and (Bool.not (I64.lt op 0xAEi64)) (Bool.not (I64.gt op 0xAFi64)) then wv_num_un f32t i64t
    else if Bool.and (Bool.not (I64.lt op 0xB0i64)) (Bool.not (I64.gt op 0xB1i64)) then wv_num_un f64t i64t
    else if Bool.and (Bool.not (I64.lt op 0xB2i64)) (Bool.not (I64.gt op 0xB3i64)) then wv_num_un i32t f32t
    else if Bool.and (Bool.not (I64.lt op 0xB4i64)) (Bool.not (I64.gt op 0xB5i64)) then wv_num_un i64t f32t
    else if I64.beq op 0xB6i64 then wv_num_un f64t f32t
    else if Bool.and (Bool.not (I64.lt op 0xB7i64)) (Bool.not (I64.gt op 0xB8i64)) then wv_num_un i32t f64t
    else if Bool.and (Bool.not (I64.lt op 0xB9i64)) (Bool.not (I64.gt op 0xBAi64)) then wv_num_un i64t f64t
    else if I64.beq op 0xBBi64 then wv_num_un f32t f64t
    else if I64.beq op 0xBCi64 then wv_num_un f32t i32t
    else if I64.beq op 0xBDi64 then wv_num_un f64t i64t
    else if I64.beq op 0xBEi64 then wv_num_un i32t f32t
    else if I64.beq op 0xBFi64 then wv_num_un i64t f64t
    else if Bool.and (Bool.not (I64.lt op 0xC0i64)) (Bool.not (I64.gt op 0xC1i64)) then wv_num_un i32t i32t
    else if Bool.and (Bool.not (I64.lt op 0xC2i64)) (Bool.not (I64.gt op 0xC4i64)) then wv_num_un i64t i64t
    else Option.none

/// The result type of a load opcode (0x28..0x35).
def wv_load_type (op : I64) : WvValType :=
    if I64.beq op 0x28i64 then WvValType.wv_vt_i32
    else if I64.beq op 0x29i64 then WvValType.wv_vt_i64
    else if I64.beq op 0x2Ai64 then WvValType.wv_vt_f32
    else if I64.beq op 0x2Bi64 then WvValType.wv_vt_f64
    else if Bool.not (I64.gt op 0x2Fi64) then WvValType.wv_vt_i32
    else WvValType.wv_vt_i64

/// The value type a store opcode stores (0x36..0x3E).
def wv_store_type (op : I64) : WvValType :=
    if I64.beq op 0x36i64 then WvValType.wv_vt_i32
    else if I64.beq op 0x37i64 then WvValType.wv_vt_i64
    else if I64.beq op 0x38i64 then WvValType.wv_vt_f32
    else if I64.beq op 0x39i64 then WvValType.wv_vt_f64
    else if Bool.not (I64.gt op 0x3Bi64) then WvValType.wv_vt_i32
    else WvValType.wv_vt_i64

/// The natural alignment's log2 for a load/store opcode (the spec requires
/// `align <= natural`).
def wv_natural_align (op : I64) : I64 :=
    if Bool.or (I64.beq op 0x2Ci64) (Bool.or (I64.beq op 0x2Di64)
        (Bool.or (I64.beq op 0x30i64) (Bool.or (I64.beq op 0x31i64)
            (Bool.or (I64.beq op 0x3Ai64) (I64.beq op 0x3Ci64))))) then 0i64
    else if Bool.or (I64.beq op 0x2Ei64) (Bool.or (I64.beq op 0x2Fi64)
        (Bool.or (I64.beq op 0x32i64) (Bool.or (I64.beq op 0x33i64)
            (Bool.or (I64.beq op 0x3Bi64) (I64.beq op 0x3Di64))))) then 1i64
    else if Bool.or (I64.beq op 0x34i64) (Bool.or (I64.beq op 0x35i64)
        (I64.beq op 0x3Ei64)) then 2i64
    else if Bool.or (I64.beq op 0x28i64) (Bool.or (I64.beq op 0x2Ai64)
        (Bool.or (I64.beq op 0x36i64) (I64.beq op 0x38i64))) then 2i64
    else 3i64

// ── Per-instruction checking ────────────────────────────────────────

#[terminating]
def wv_check_seq
    (ctx : WvCtx) (fi : I64) (locals : List WvValType) (results : List WvValType)
    (nodes : List WvNode) (st : WvVState)
    : Result WvValidateError WvVState :=
    match nodes {
        List.empty => Result.ok st,
        List.cons node rest =>
            match wv_check_instr ctx fi locals results node st {
                Result.err e => Result.err e,
                Result.ok st2 => wv_check_seq ctx fi locals results rest st2,
            },
    }

def wv_block_types
    (ctx : WvCtx) (bt : WvBlockType) (fi : I64) (at : I64)
    : Result WvValidateError (Pair (List WvValType) (List WvValType)) :=
    match bt {
        WvBlockType.wv_bt_empty => Result.ok (Pair.pair List.empty List.empty),
        WvBlockType.wv_bt_val t => Result.ok (Pair.pair List.empty [t]),
        WvBlockType.wv_bt_type idx =>
            match wv_vnth ctx.types idx {
                Option.none => Result.err (wv_validate_error fi at "block type index out of range"),
                Option.some functype =>
                    match functype {
                        { params, results } => Result.ok (Pair.pair params results),
                    },
            },
    }

#[terminating]
def wv_check_instr
    (ctx : WvCtx) (fi : I64) (locals : List WvValType) (results : List WvValType)
    (node : WvNode) (st : WvVState)
    : Result WvValidateError WvVState :=
    match node {
        { at, instr } => wv_check_instr_at ctx fi locals results at instr st,
    }

#[terminating]
def wv_check_instr_at
    (ctx : WvCtx) (fi : I64) (locals : List WvValType) (results : List WvValType)
    (at : I64) (instr : WvInstr) (st : WvVState)
    : Result WvValidateError WvVState :=
    match instr {
        WvInstr.wv_instr_unreachable => Result.ok (wv_v_set_unreachable st),
        WvInstr.wv_instr_nop => Result.ok st,
        WvInstr.wv_instr_block bt body => wv_check_block ctx fi locals results at bt body st,
        WvInstr.wv_instr_loop bt body => wv_check_loop ctx fi locals results at bt body st,
        WvInstr.wv_instr_if bt then_body else_body =>
            wv_check_if ctx fi locals results at bt then_body else_body st,
        WvInstr.wv_instr_br depth => wv_check_br ctx fi at depth st,
        WvInstr.wv_instr_br_if depth => wv_check_br_if ctx fi at depth st,
        WvInstr.wv_instr_br_table targets default_depth =>
            wv_check_br_table ctx fi at targets default_depth st,
        WvInstr.wv_instr_return =>
            match wv_v_pop_list st fi at (List.reverse results) {
                Result.err e => Result.err e,
                Result.ok st2 => Result.ok (wv_v_set_unreachable st2),
            },
        WvInstr.wv_instr_call idx => wv_check_call ctx fi at idx st,
        WvInstr.wv_instr_call_indirect type_idx table_idx =>
            wv_check_call_indirect ctx fi at type_idx table_idx st,
        WvInstr.wv_instr_drop => wv_check_drop fi at st,
        WvInstr.wv_instr_select => wv_check_select fi at st,
        WvInstr.wv_instr_select_typed ts => wv_check_select_typed fi at ts st,
        WvInstr.wv_instr_local_get idx => wv_check_local_get fi at locals idx st,
        WvInstr.wv_instr_local_set idx => wv_check_local_set fi at locals idx st,
        WvInstr.wv_instr_local_tee idx => wv_check_local_tee fi at locals idx st,
        WvInstr.wv_instr_global_get idx => wv_check_global_get ctx fi at idx st,
        WvInstr.wv_instr_global_set idx => wv_check_global_set ctx fi at idx st,
        WvInstr.wv_instr_table_get table => wv_check_table_get ctx fi at table st,
        WvInstr.wv_instr_table_set table => wv_check_table_set ctx fi at table st,
        WvInstr.wv_instr_const_i32 _ => Result.ok (wv_v_push st WvValType.wv_vt_i32),
        WvInstr.wv_instr_const_i64 _ => Result.ok (wv_v_push st WvValType.wv_vt_i64),
        WvInstr.wv_instr_const_f32 _ => Result.ok (wv_v_push st WvValType.wv_vt_f32),
        WvInstr.wv_instr_const_f64 _ => Result.ok (wv_v_push st WvValType.wv_vt_f64),
        WvInstr.wv_instr_load op align offset => wv_check_load ctx fi at op align offset st,
        WvInstr.wv_instr_store op align offset => wv_check_store ctx fi at op align offset st,
        WvInstr.wv_instr_memory_size => wv_check_memory_size ctx fi at st,
        WvInstr.wv_instr_memory_grow => wv_check_memory_grow ctx fi at st,
        WvInstr.wv_instr_prefix_fc sub a b => wv_check_fc ctx fi at sub a b st,
        WvInstr.wv_instr_ref_null r => Result.ok (wv_v_push st (wv_ref_valtype r)),
        WvInstr.wv_instr_ref_is_null => wv_check_ref_is_null fi at st,
        WvInstr.wv_instr_ref_func idx =>
            if Option.is_none (wv_vnth ctx.func_types idx) then
                Result.err (wv_validate_error fi at "function index out of range")
            else Result.ok (wv_v_push st WvValType.wv_vt_funcref),
        WvInstr.wv_instr_numeric op =>
            match wv_numeric_sig op {
                Option.none => Result.err (wv_validate_error fi at "unknown numeric opcode"),
                Option.some sig =>
                    match sig {
                        Pair.pair ins outs => wv_v_apply st fi at ins outs,
                    },
            }
    }

def wv_check_block
    (ctx : WvCtx) (fi : I64) (locals : List WvValType) (results : List WvValType)
    (at : I64) (bt : WvBlockType) (body : List WvNode) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_block_types ctx bt fi at {
        Result.err e => Result.err e,
        Result.ok types =>
            match types {
                Pair.pair params outs =>
                    match wv_v_pop_list st fi at (List.reverse params) {
                        Result.err e => Result.err e,
                        Result.ok after_params =>
                            let entered : WvVState := wv_v_enter after_params params outs outs in
                            match wv_check_seq ctx fi locals results body entered {
                                Result.err e => Result.err e,
                                Result.ok body_out => wv_v_exit body_out fi at,
                            },
                    },
            },
    }

def wv_check_loop
    (ctx : WvCtx) (fi : I64) (locals : List WvValType) (results : List WvValType)
    (at : I64) (bt : WvBlockType) (body : List WvNode) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_block_types ctx bt fi at {
        Result.err e => Result.err e,
        Result.ok types =>
            match types {
                Pair.pair params outs =>
                    match wv_v_pop_list st fi at (List.reverse params) {
                        Result.err e => Result.err e,
                        Result.ok after_params =>
                            let entered : WvVState := wv_v_enter after_params params outs params in
                            match wv_check_seq ctx fi locals results body entered {
                                Result.err e => Result.err e,
                                Result.ok body_out => wv_v_exit body_out fi at,
                            },
                    },
            },
    }

def wv_check_if
    (ctx : WvCtx) (fi : I64) (locals : List WvValType) (results : List WvValType)
    (at : I64) (bt : WvBlockType) (then_body : List WvNode) (else_body : List WvNode)
    (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_v_pop_expect st fi at WvValType.wv_vt_i32 {
        Result.err e => Result.err e,
        Result.ok after_cond =>
            match wv_block_types ctx bt fi at {
                Result.err e => Result.err e,
                Result.ok types =>
                    match types {
                        Pair.pair params outs =>
                            match wv_v_pop_list after_cond fi at (List.reverse params) {
                                Result.err e => Result.err e,
                                Result.ok after_params =>
                                    let entered : WvVState := wv_v_enter after_params params outs outs in
                                    match wv_check_seq ctx fi locals results then_body entered {
                                        Result.err e => Result.err e,
                                        Result.ok then_out =>
                                            match wv_v_exit then_out fi at {
                                                Result.err e => Result.err e,
                                                Result.ok after_then =>
                                                    match wv_v_pop_list after_then fi at (List.reverse outs) {
                                                        Result.err e => Result.err e,
                                                        Result.ok back_to_entry =>
                                                            let entered2 : WvVState :=
                                                                wv_v_enter back_to_entry params outs outs in
                                                            match wv_check_seq ctx fi locals results else_body entered2 {
                                                                Result.err e => Result.err e,
                                                                Result.ok else_out => wv_v_exit else_out fi at,
                                                            },
                                                    },
                                            },
                                    },
                            },
                    },
            },
    }

def wv_check_br
    (ctx : WvCtx) (fi : I64) (at : I64) (depth : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match st {
        { frames, .. } =>
            match wv_vnth frames depth {
                Option.none => Result.err (wv_validate_error fi at "branch depth out of range"),
                Option.some frame =>
                    match frame {
                        { label_types, .. } =>
                            match wv_v_pop_list st fi at (List.reverse label_types) {
                                Result.err e => Result.err e,
                                Result.ok st2 => Result.ok (wv_v_set_unreachable st2),
                            },
                    },
            },
    }

def wv_check_br_if
    (ctx : WvCtx) (fi : I64) (at : I64) (depth : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_v_pop_expect st fi at WvValType.wv_vt_i32 {
        Result.err e => Result.err e,
        Result.ok after_cond =>
            match after_cond {
                { frames, .. } =>
                    match wv_vnth frames depth {
                        Option.none => Result.err (wv_validate_error fi at "branch depth out of range"),
                        Option.some frame =>
                            match frame {
                                { label_types, .. } =>
                                    match wv_v_pop_list after_cond fi at (List.reverse label_types) {
                                        Result.err e => Result.err e,
                                        Result.ok st2 =>
                                            Result.ok (wv_v_push_all st2 label_types),
                                    },
                            },
                    },
            },
    }

def wv_check_br_table
    (ctx : WvCtx) (fi : I64) (at : I64) (targets : List I64) (default_depth : I64)
    (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_v_pop_expect st fi at WvValType.wv_vt_i32 {
        Result.err e => Result.err e,
        Result.ok after_index =>
            match after_index {
                { frames, .. } =>
                    match wv_vnth frames default_depth {
                        Option.none =>
                            Result.err (wv_validate_error fi at "branch depth out of range"),
                        Option.some default_frame =>
                            match default_frame {
                                { label_types, .. } =>
                                    match wv_check_br_table_targets frames label_types targets at fi {
                                        Result.err e => Result.err e,
                                        Result.ok _ =>
                                            match wv_v_pop_list after_index fi at
                                                (List.reverse label_types) {
                                                Result.err e => Result.err e,
                                                Result.ok st2 =>
                                                    Result.ok (wv_v_set_unreachable st2),
                                            },
                                    },
                            },
                    },
            },
    }

#[terminating]
def wv_check_br_table_targets
    (frames : List WvVFrame) (default_types : List WvValType)
    (targets : List I64) (at : I64) (fi : I64)
    : Result WvValidateError Unit :=
    match targets {
        List.empty => Result.ok Unit.unit,
        List.cons d rest =>
            match wv_vnth frames d {
                Option.none =>
                    Result.err (wv_validate_error fi at "br_table depth out of range"),
                Option.some frame =>
                    match frame {
                        { label_types, .. } =>
                            if wv_valtype_eq_list label_types default_types then
                                wv_check_br_table_targets frames default_types rest at fi
                            else
                                Result.err
                                    (wv_validate_error fi at
                                        "br_table targets have different arities"),
                    },
            },
    }

def wv_func_type (ctx : WvCtx) (idx : I64) : Option WvFuncType :=
    match wv_vnth ctx.func_types idx {
        Option.none => Option.none,
        Option.some type_idx =>
            match wv_vnth ctx.types type_idx {
                Option.none => Option.none,
                Option.some functype => Option.some functype,
            },
    }

def wv_check_call
    (ctx : WvCtx) (fi : I64) (at : I64) (idx : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_func_type ctx idx {
        Option.none => Result.err (wv_validate_error fi at "function index out of range"),
        Option.some functype =>
            match functype {
                { params, results } =>
                    wv_v_apply st fi at (List.reverse params) results,
            },
    }

def wv_check_call_indirect
    (ctx : WvCtx) (fi : I64) (at : I64) (type_idx : I64) (table_idx : I64)
    (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_vnth ctx.types type_idx {
        Option.none => Result.err (wv_validate_error fi at "type index out of range"),
        Option.some functype =>
            match wv_vnth ctx.tables table_idx {
                Option.none => Result.err (wv_validate_error fi at "table index out of range"),
                Option.some elem_type =>
                    if Bool.not (wv_is_ref (wv_ref_valtype elem_type)) then
                        Result.err (wv_validate_error fi at "call_indirect on a non-funcref table")
                    else
                        match functype {
                            { params, results } =>
                                match wv_v_pop_expect st fi at WvValType.wv_vt_i32 {
                                    Result.err e => Result.err e,
                                    Result.ok st2 =>
                                        wv_v_apply st2 fi at (List.reverse params) results,
                                },
                        },
            },
    }

def wv_check_drop (fi : I64) (at : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_v_pop st fi at {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair st2 _ => Result.ok st2,
            },
    }

def wv_check_select (fi : I64) (at : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_v_pop_expect st fi at WvValType.wv_vt_i32 {
        Result.err e => Result.err e,
        Result.ok after_cond =>
            match wv_v_pop after_cond fi at {
                Result.err e => Result.err e,
                Result.ok p1 =>
                    match p1 {
                        Pair.pair s1 t1 =>
                            match wv_v_pop s1 fi at {
                                Result.err e => Result.err e,
                                Result.ok p2 =>
                                    match p2 {
                                        Pair.pair s2 t2 =>
                                            match wv_select_type fi at t1 t2 {
                                                Result.err e => Result.err e,
                                                Result.ok out => Result.ok (wv_v_push_opt s2 out),
                                            },
                                    },
                            },
                    },
            },
    }

def wv_select_type
    (fi : I64) (at : I64)
    (t1 : Option WvValType) (t2 : Option WvValType)
    : Result WvValidateError (Option WvValType) :=
    match t1 {
        Option.some a =>
            match t2 {
                Option.some b =>
                    if WvValType.beq a b then
                        if wv_is_ref a then
                            Result.err (wv_validate_error fi at "select of a reference type")
                        else Result.ok (Option.some a)
                    else Result.err (wv_validate_error fi at "select operands differ in type"),
                Option.none => Result.ok (Option.some a),
            },
        Option.none =>
            match t2 {
                Option.some b => Result.ok (Option.some b),
                Option.none => Result.ok Option.none,
            },
    }

def wv_check_select_typed
    (fi : I64) (at : I64) (ts : List WvValType) (st : WvVState)
    : Result WvValidateError WvVState :=
    if Bool.not (I64.beq (wv_len ts) 1i64) then
        Result.err (wv_validate_error fi at "typed select needs exactly one type")
    else
        match ts {
            List.cons t _ =>
                match wv_v_pop_expect st fi at WvValType.wv_vt_i32 {
                    Result.err e => Result.err e,
                    Result.ok s1 =>
                        match wv_v_pop_expect s1 fi at t {
                            Result.err e => Result.err e,
                            Result.ok s2 =>
                                match wv_v_pop_expect s2 fi at t {
                                    Result.err e => Result.err e,
                                    Result.ok s3 => Result.ok (wv_v_push s3 t),
                                },
                        },
                },
            List.empty => Result.err (wv_validate_error fi at "typed select needs a type"),
        }

def wv_check_local_get
    (fi : I64) (at : I64) (locals : List WvValType) (idx : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_vnth locals idx {
        Option.none => Result.err (wv_validate_error fi at "local index out of range"),
        Option.some t => Result.ok (wv_v_push st t),
    }

def wv_check_local_set
    (fi : I64) (at : I64) (locals : List WvValType) (idx : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_vnth locals idx {
        Option.none => Result.err (wv_validate_error fi at "local index out of range"),
        Option.some t => wv_v_pop_expect st fi at t,
    }

def wv_check_local_tee
    (fi : I64) (at : I64) (locals : List WvValType) (idx : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_vnth locals idx {
        Option.none => Result.err (wv_validate_error fi at "local index out of range"),
        Option.some t =>
            match wv_v_pop_expect st fi at t {
                Result.err e => Result.err e,
                Result.ok st2 => Result.ok (wv_v_push st2 t),
            },
    }

def wv_check_global_get
    (ctx : WvCtx) (fi : I64) (at : I64) (idx : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_vnth ctx.globals idx {
        Option.none => Result.err (wv_validate_error fi at "global index out of range"),
        Option.some g =>
            match g {
                { val, mutable } =>
                    let _m : Bool := mutable in
                    Result.ok (wv_v_push st val),
            },
    }

def wv_check_global_set
    (ctx : WvCtx) (fi : I64) (at : I64) (idx : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_vnth ctx.globals idx {
        Option.none => Result.err (wv_validate_error fi at "global index out of range"),
        Option.some g =>
            match g {
                { val, mutable } =>
                    if mutable then wv_v_pop_expect st fi at val
                    else Result.err (wv_validate_error fi at "global is immutable"),
            },
    }

def wv_check_table_get
    (ctx : WvCtx) (fi : I64) (at : I64) (table : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_vnth ctx.tables table {
        Option.none => Result.err (wv_validate_error fi at "table index out of range"),
        Option.some elem =>
            match wv_v_pop_expect st fi at WvValType.wv_vt_i32 {
                Result.err e => Result.err e,
                Result.ok st2 => Result.ok (wv_v_push st2 (wv_ref_valtype elem)),
            },
    }

def wv_check_table_set
    (ctx : WvCtx) (fi : I64) (at : I64) (table : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_vnth ctx.tables table {
        Option.none => Result.err (wv_validate_error fi at "table index out of range"),
        Option.some elem =>
            match wv_v_pop_expect st fi at (wv_ref_valtype elem) {
                Result.err e => Result.err e,
                Result.ok st2 => wv_v_pop_expect st2 fi at WvValType.wv_vt_i32,
            },
    }

def wv_check_load
    (ctx : WvCtx) (fi : I64) (at : I64) (op : I64) (align : I64) (offset : I64)
    (st : WvVState)
    : Result WvValidateError WvVState :=
    if Bool.not (I64.gt ctx.n_mems 0i64) then
        Result.err (wv_validate_error fi at "load with no memory")
    else if I64.gt align (wv_natural_align op) then
        Result.err (wv_validate_error fi at "alignment exceeds the natural alignment")
    else
        match wv_v_pop_expect st fi at WvValType.wv_vt_i32 {
            Result.err e => Result.err e,
            Result.ok st2 => Result.ok (wv_v_push st2 (wv_load_type op)),
        }

def wv_check_store
    (ctx : WvCtx) (fi : I64) (at : I64) (op : I64) (align : I64) (offset : I64)
    (st : WvVState)
    : Result WvValidateError WvVState :=
    if Bool.not (I64.gt ctx.n_mems 0i64) then
        Result.err (wv_validate_error fi at "store with no memory")
    else if I64.gt align (wv_natural_align op) then
        Result.err (wv_validate_error fi at "alignment exceeds the natural alignment")
    else
        match wv_v_pop_expect st fi at (wv_store_type op) {
            Result.err e => Result.err e,
            Result.ok st2 => wv_v_pop_expect st2 fi at WvValType.wv_vt_i32,
        }

def wv_check_memory_size
    (ctx : WvCtx) (fi : I64) (at : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    if Bool.not (I64.gt ctx.n_mems 0i64) then
        Result.err (wv_validate_error fi at "memory.size with no memory")
    else Result.ok (wv_v_push st WvValType.wv_vt_i32)

def wv_check_memory_grow
    (ctx : WvCtx) (fi : I64) (at : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    if Bool.not (I64.gt ctx.n_mems 0i64) then
        Result.err (wv_validate_error fi at "memory.grow with no memory")
    else wv_v_apply st fi at [WvValType.wv_vt_i32] [WvValType.wv_vt_i32]

def wv_check_ref_is_null
    (fi : I64) (at : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    match wv_v_pop st fi at {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair st2 got =>
                    match got {
                        Option.none => Result.ok (wv_v_push st2 WvValType.wv_vt_i32),
                        Option.some t =>
                            if wv_is_ref t then Result.ok (wv_v_push st2 WvValType.wv_vt_i32)
                            else Result.err (wv_validate_error fi at "ref.is_null on a non-reference"),
                    },
            },
    }

/// The `0xFC` family. Saturating truncation is 0..7; the rest are bulk
/// memory and table operations with their indices.
def wv_check_fc
    (ctx : WvCtx) (fi : I64) (at : I64) (sub : I64) (a : I64) (b : I64) (st : WvVState)
    : Result WvValidateError WvVState :=
    if I64.beq sub 0i64 then wv_v_apply st fi at [WvValType.wv_vt_f32] [WvValType.wv_vt_i32]
    else if I64.beq sub 1i64 then wv_v_apply st fi at [WvValType.wv_vt_f32] [WvValType.wv_vt_i32]
    else if I64.beq sub 2i64 then wv_v_apply st fi at [WvValType.wv_vt_f64] [WvValType.wv_vt_i32]
    else if I64.beq sub 3i64 then wv_v_apply st fi at [WvValType.wv_vt_f64] [WvValType.wv_vt_i32]
    else if I64.beq sub 4i64 then wv_v_apply st fi at [WvValType.wv_vt_f32] [WvValType.wv_vt_i64]
    else if I64.beq sub 5i64 then wv_v_apply st fi at [WvValType.wv_vt_f32] [WvValType.wv_vt_i64]
    else if I64.beq sub 6i64 then wv_v_apply st fi at [WvValType.wv_vt_f64] [WvValType.wv_vt_i64]
    else if I64.beq sub 7i64 then wv_v_apply st fi at [WvValType.wv_vt_f64] [WvValType.wv_vt_i64]
    else if I64.beq sub 8i64 then
        if Bool.not (wv_data_index_ok ctx a) then
            Result.err (wv_validate_error fi at "data segment index out of range")
        else if Bool.not (I64.gt ctx.n_mems 0i64) then
            Result.err (wv_validate_error fi at "memory.init with no memory")
        else wv_v_apply st fi at
            [WvValType.wv_vt_i32, WvValType.wv_vt_i32, WvValType.wv_vt_i32] List.empty
    else if I64.beq sub 9i64 then
        if wv_data_index_ok ctx a then Result.ok st
        else Result.err (wv_validate_error fi at "data segment index out of range")
    else if I64.beq sub 10i64 then
        if Bool.not (I64.gt ctx.n_mems 0i64) then
            Result.err (wv_validate_error fi at "memory.copy with no memory")
        else wv_v_apply st fi at
            [WvValType.wv_vt_i32, WvValType.wv_vt_i32, WvValType.wv_vt_i32] List.empty
    else if I64.beq sub 11i64 then
        if Bool.not (I64.gt ctx.n_mems 0i64) then
            Result.err (wv_validate_error fi at "memory.fill with no memory")
        else wv_v_apply st fi at
            [WvValType.wv_vt_i32, WvValType.wv_vt_i32, WvValType.wv_vt_i32] List.empty
    else if I64.beq sub 12i64 then
        if Bool.not (I64.lt a ctx.n_elems) then
            Result.err (wv_validate_error fi at "element segment index out of range")
        else if Bool.not (I64.lt b (wv_len ctx.tables)) then
            Result.err (wv_validate_error fi at "table index out of range")
        else wv_v_apply st fi at
            [WvValType.wv_vt_i32, WvValType.wv_vt_i32, WvValType.wv_vt_i32] List.empty
    else if I64.beq sub 13i64 then
        if I64.lt a ctx.n_elems then Result.ok st
        else Result.err (wv_validate_error fi at "element segment index out of range")
    else if I64.beq sub 14i64 then
        if Bool.and (I64.lt a (wv_len ctx.tables)) (I64.lt b (wv_len ctx.tables)) then
            wv_v_apply st fi at
                [WvValType.wv_vt_i32, WvValType.wv_vt_i32, WvValType.wv_vt_i32] List.empty
        else Result.err (wv_validate_error fi at "table index out of range")
    else if I64.beq sub 15i64 then
        match wv_vnth ctx.tables a {
            Option.none => Result.err (wv_validate_error fi at "table index out of range"),
            Option.some elem =>
                wv_v_apply st fi at
                    [wv_ref_valtype elem, WvValType.wv_vt_i32] [WvValType.wv_vt_i32],
        }
    else if I64.beq sub 16i64 then
        if I64.lt a (wv_len ctx.tables) then Result.ok (wv_v_push st WvValType.wv_vt_i32)
        else Result.err (wv_validate_error fi at "table index out of range")
    else if I64.beq sub 17i64 then
        match wv_vnth ctx.tables a {
            Option.none => Result.err (wv_validate_error fi at "table index out of range"),
            Option.some elem =>
                wv_v_apply st fi at
                    [WvValType.wv_vt_i32, wv_ref_valtype elem, WvValType.wv_vt_i32] List.empty,
        }
    else Result.err (wv_validate_error fi at "unknown 0xFC opcode")

def wv_data_index_ok (ctx : WvCtx) (idx : I64) : Bool :=
    match ctx.data_count {
        Option.none => false,
        Option.some n => I64.lt idx n,
    }

// ── Function and module validation ──────────────────────────────────

def wv_validate_func
    (ctx : WvCtx) (index : I64) (functype : WvFuncType) (code : WvCode)
    : Result WvValidateError Unit :=
    match functype {
        { params, results } =>
            match code {
                { locals, body } =>
                    let all_locals : List WvValType := List.append params locals in
                    let frame : WvVFrame :=
                        { results := results, label_types := results, base := 0i64, unreachable := false } in
                    let initial : WvVState :=
                        { vals := List.empty, height := 0i64, frames := [frame] } in
                    match wv_check_seq ctx index all_locals results body initial {
                        Result.err e => Result.err e,
                        Result.ok st =>
                            match wv_v_pop_list st index 0i64 (List.reverse results) {
                                Result.err e => Result.err e,
                                Result.ok st2 =>
                                    match st2 {
                                        { height, .. } =>
                                            if I64.beq height 0i64 then Result.ok Unit.unit
                                            else
                                                Result.err
                                                    (wv_validate_error index 0i64
                                                        "function leaves extra values"),
                                    },
                            },
                    },
            },
    }

/// Imported type indices, in order.
#[terminating]
def wv_import_func_types (imports : List WvImport) (acc : List I64) : List I64 :=
    match imports {
        List.empty => List.reverse acc,
        List.cons imp rest =>
            match imp {
                { kind, .. } =>
                    match kind {
                        WvImportKind.wv_import_func idx =>
                            wv_import_func_types rest (List.cons idx acc),
                        _ => wv_import_func_types rest acc,
                    },
            },
    }

#[terminating]
def wv_import_global_types (imports : List WvImport) (acc : List WvGlobalType)
    : List WvGlobalType :=
    match imports {
        List.empty => List.reverse acc,
        List.cons imp rest =>
            match imp {
                { kind, .. } =>
                    match kind {
                        WvImportKind.wv_import_global g =>
                            wv_import_global_types rest (List.cons g acc),
                        _ => wv_import_global_types rest acc,
                    },
            },
    }

#[terminating]
def wv_import_table_types (imports : List WvImport) (acc : List WvTableType)
    : List WvTableType :=
    match imports {
        List.empty => List.reverse acc,
        List.cons imp rest =>
            match imp {
                { kind, .. } =>
                    match kind {
                        WvImportKind.wv_import_table t =>
                            wv_import_table_types rest (List.cons t acc),
                        _ => wv_import_table_types rest acc,
                    },
            },
    }

#[terminating]
def wv_import_mem_count (imports : List WvImport) (n : I64) : I64 :=
    match imports {
        List.empty => n,
        List.cons imp rest =>
            match imp {
                { kind, .. } =>
                    match kind {
                        WvImportKind.wv_import_memory _ => wv_import_mem_count rest (I64.add n 1i64),
                        _ => wv_import_mem_count rest n,
                    },
            },
    }

#[terminating]
def wv_global_types_of (globals : List WvGlobal) (acc : List WvGlobalType) : List WvGlobalType :=
    match globals {
        List.empty => List.reverse acc,
        List.cons g rest =>
            match g {
                { typ, .. } => wv_global_types_of rest (List.cons typ acc),
            },
    }

def wv_table_elem_types (tables : List WvTableType) : List WvRefType :=
    wv_table_elem_types_go tables List.empty

#[terminating]
def wv_table_elem_types_go (tables : List WvTableType) (acc : List WvRefType) : List WvRefType :=
    match tables {
        List.empty => List.reverse acc,
        List.cons t rest =>
            match t {
                { elem, .. } => wv_table_elem_types_go rest (List.cons elem acc),
            },
    }

def wv_limits_ok (limits : WvLimits) (max_allowed : I64) : Bool :=
    match limits {
        { min, max } =>
            if Bool.not (I64.lt min 0i64) && Bool.not (I64.gt min max_allowed) then
                match max {
                    Option.none => true,
                    Option.some m =>
                        Bool.not (I64.lt m min) && Bool.not (I64.gt m max_allowed),
                }
            else false,
    }

/// A constant expression must be exactly one constant instruction producing
/// `t` (with the extended-const arithmetic allowed on i32/i64).
#[terminating]
def wv_const_expr_ok
    (expr : List WvNode) (t : WvValType) (ctx : WvCtx) (fi : I64) (at : I64)
    : Result WvValidateError Unit :=
    match expr {
        List.cons n _ =>
            match n {
                { at, instr } =>
                    match instr {
                        WvInstr.wv_instr_const_i32 _ =>
                            wv_const_type_ok t WvValType.wv_vt_i32 fi at,
                        WvInstr.wv_instr_const_i64 _ =>
                            wv_const_type_ok t WvValType.wv_vt_i64 fi at,
                        WvInstr.wv_instr_const_f32 _ =>
                            wv_const_type_ok t WvValType.wv_vt_f32 fi at,
                        WvInstr.wv_instr_const_f64 _ =>
                            wv_const_type_ok t WvValType.wv_vt_f64 fi at,
                        WvInstr.wv_instr_global_get idx =>
                            match wv_vnth ctx.globals idx {
                                Option.none =>
                                    Result.err (wv_validate_error fi at "global index out of range"),
                                Option.some g =>
                                    match g {
                                        { val, mutable } =>
                                            if mutable then
                                                Result.err
                                                    (wv_validate_error fi at
                                                        "constant expression reads a mutable global")
                                            else if Bool.not (I64.lt idx ctx.n_imported_globals) then
                                                Result.err
                                                    (wv_validate_error fi at
                                                        "constant expression reads a non-imported global")
                                            else wv_const_type_ok t val fi at,
                                    },
                            },
                        WvInstr.wv_instr_ref_null r =>
                            wv_const_type_ok t (wv_ref_valtype r) fi at,
                        WvInstr.wv_instr_ref_func _ =>
                            wv_const_type_ok t WvValType.wv_vt_funcref fi at,
                        _ =>
                            Result.err
                                (wv_validate_error fi at "not a constant instruction"),
                    },
            },
        _ =>
            Result.err
                (wv_validate_error fi at "constant expression must be a single instruction"),
    }

def wv_const_type_ok
    (expected : WvValType) (actual : WvValType) (fi : I64) (at : I64)
    : Result WvValidateError Unit :=
    if WvValType.beq expected actual then Result.ok Unit.unit
    else Result.err (wv_validate_error fi at "constant expression has the wrong type")

/// Validate a whole module. `func = -1` in an error names a module rule.
pub def wv_validate_module (m : WvModule) : Result WvValidateError Unit :=
    match m {
        { types, imports, funcs, tables, mems, globals, exports, start, elems, datas, codes, data_count } =>
            let table_types : List WvTableType :=
                List.append (wv_import_table_types imports List.empty) tables in
            let ctx : WvCtx :=
                { types := types,
                    func_types := List.append (wv_import_func_types imports List.empty) funcs,
                    globals := List.append (wv_import_global_types imports List.empty)
                        (wv_global_types_of globals List.empty),
                    tables := wv_table_elem_types table_types,
                    n_mems := I64.add (wv_import_mem_count imports 0i64) (wv_len mems),
                    n_elems := wv_len elems,
                    n_data := wv_len datas,
                    data_count := data_count,
                    n_imported_globals := wv_len (wv_import_global_types imports List.empty) } in
            match wv_check_mem_limits mems {
                Result.err e => Result.err e,
                Result.ok _ =>
                    match wv_check_data_count data_count datas {
                        Result.err e => Result.err e,
                        Result.ok _ =>
                            match wv_check_globals ctx globals {
                                Result.err e => Result.err e,
                                Result.ok _ =>
                                    match wv_check_imports ctx imports {
                                        Result.err e => Result.err e,
                                        Result.ok _ =>
                                            match wv_check_exports ctx exports {
                                                Result.err e => Result.err e,
                                                Result.ok _ =>
                                                    match wv_check_start ctx start {
                                                        Result.err e => Result.err e,
                                                        Result.ok _ => wv_check_code ctx funcs codes,
                                                    },
                                            },
                                    },
                            },
                    },
            },
    }

#[terminating]
def wv_check_mem_limits (mems : List WvMemType) : Result WvValidateError Unit :=
    match mems {
        List.empty => Result.ok Unit.unit,
        List.cons m rest =>
            match m {
                { limits } =>
                    if wv_limits_ok limits 65536i64 then wv_check_mem_limits rest
                    else
                        Result.err
                            (wv_validate_error (0i64 - 1i64) 0i64
                                "memory limits are out of range"),
            },
    }

def wv_check_data_count
    (data_count : Option I64) (datas : List WvData)
    : Result WvValidateError Unit :=
    match data_count {
        Option.none => Result.ok Unit.unit,
        Option.some n =>
            if I64.beq n (wv_len datas) then Result.ok Unit.unit
            else
                Result.err
                    (wv_validate_error (0i64 - 1i64) 0i64
                        "data count does not match the data section"),
    }

def wv_check_globals (ctx : WvCtx) (globals : List WvGlobal) : Result WvValidateError Unit :=
    wv_check_globals_go ctx globals

#[terminating]
def wv_check_globals_go (ctx : WvCtx) (globals : List WvGlobal) : Result WvValidateError Unit :=
    match globals {
        List.empty => Result.ok Unit.unit,
        List.cons g rest =>
            match g {
                { typ, init } =>
                    match typ {
                        { val, mutable } =>
                            let _m : Bool := mutable in
                            match wv_const_expr_ok init val ctx (0i64 - 1i64) 0i64 {
                                Result.err e => Result.err e,
                                Result.ok _ => wv_check_globals_go ctx rest,
                            },
                    },
            },
    }

def wv_check_imports
    (ctx : WvCtx) (imports : List WvImport)
    : Result WvValidateError Unit :=
    wv_check_imports_go ctx imports

#[terminating]
def wv_check_imports_go (ctx : WvCtx) (imports : List WvImport) : Result WvValidateError Unit :=
    match imports {
        List.empty => Result.ok Unit.unit,
        List.cons imp rest =>
            match imp {
                { kind, .. } =>
                    match kind {
                        WvImportKind.wv_import_func idx =>
                            if Option.is_none (wv_vnth ctx.types idx) then
                                Result.err
                                    (wv_validate_error (0i64 - 1i64) 0i64
                                        "import function type index out of range")
                            else wv_check_imports_go ctx rest,
                        WvImportKind.wv_import_global _ => wv_check_imports_go ctx rest,
                        WvImportKind.wv_import_table t =>
                            match t {
                                { limits, .. } =>
                                    if wv_limits_ok limits 4294967295i64 then
                                        wv_check_imports_go ctx rest
                                    else
                                        Result.err
                                            (wv_validate_error (0i64 - 1i64) 0i64
                                                "import table limits are out of range"),
                            },
                        WvImportKind.wv_import_memory mem =>
                            match mem {
                                { limits } =>
                                    if wv_limits_ok limits 65536i64 then
                                        wv_check_imports_go ctx rest
                                    else
                                        Result.err
                                            (wv_validate_error (0i64 - 1i64) 0i64
                                                "import memory limits are out of range"),
                            },
                    },
            },
    }

def wv_check_exports (ctx : WvCtx) (exports : List WvExport) : Result WvValidateError Unit :=
    wv_check_exports_go ctx exports

#[terminating]
def wv_check_exports_go (ctx : WvCtx) (exports : List WvExport) : Result WvValidateError Unit :=
    match exports {
        List.empty => Result.ok Unit.unit,
        List.cons e rest =>
            match e {
                { kind, .. } =>
                    let ok : Bool :=
                        match kind {
                            WvExportKind.wv_export_func idx =>
                                Bool.not (Option.is_none (wv_vnth ctx.func_types idx)),
                            WvExportKind.wv_export_table idx =>
                                I64.lt idx (wv_len ctx.tables),
                            WvExportKind.wv_export_memory idx =>
                                I64.lt idx ctx.n_mems,
                            WvExportKind.wv_export_global idx =>
                                Bool.not (Option.is_none (wv_vnth ctx.globals idx)),
                        } in
                    if ok then wv_check_exports_go ctx rest
                    else
                        Result.err
                            (wv_validate_error (0i64 - 1i64) 0i64
                                "export index out of range"),
            },
    }

def wv_check_start (ctx : WvCtx) (start : Option I64) : Result WvValidateError Unit :=
    match start {
        Option.none => Result.ok Unit.unit,
        Option.some idx =>
            match wv_func_type ctx idx {
                Option.none =>
                    Result.err
                        (wv_validate_error (0i64 - 1i64) 0i64 "start function index out of range"),
                Option.some functype =>
                    match functype {
                        { params, results } =>
                            if Bool.and (I64.beq (wv_len params) 0i64) (I64.beq (wv_len results) 0i64)
                            then Result.ok Unit.unit
                            else
                                Result.err
                                    (wv_validate_error (0i64 - 1i64) 0i64
                                        "start function must have type [] -> []"),
                    },
            },
    }

def wv_check_code
    (ctx : WvCtx) (funcs : List I64) (codes : List WvCode)
    : Result WvValidateError Unit :=
    if Bool.not (I64.beq (wv_len funcs) (wv_len codes)) then
        Result.err
            (wv_validate_error (0i64 - 1i64) 0i64
                "function and code section lengths differ")
    else wv_check_code_go ctx funcs codes 0i64

#[terminating]
def wv_check_code_go
    (ctx : WvCtx) (funcs : List I64) (codes : List WvCode) (index : I64)
    : Result WvValidateError Unit :=
    match funcs {
        List.empty => Result.ok Unit.unit,
        List.cons type_idx rest_funcs =>
            match codes {
                List.empty =>
                    Result.err
                        (wv_validate_error (0i64 - 1i64) 0i64
                            "function and code section lengths differ"),
                List.cons code rest_codes =>
                    match wv_vnth ctx.types type_idx {
                        Option.none =>
                            Result.err
                                (wv_validate_error index 0i64
                                    "function type index out of range"),
                        Option.some functype =>
                            match wv_validate_func ctx index functype code {
                                Result.err e => Result.err e,
                                Result.ok _ =>
                                    wv_check_code_go ctx rest_funcs rest_codes (I64.add index 1i64),
                            },
                    },
            },
    }
