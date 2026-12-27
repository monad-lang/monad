/// The module's static vocabulary: value types, function signatures, limits,
/// and the section payloads the decoder produces.
///
/// Names are `Wv`-prefixed because codegen names are global across the whole
/// program: a second `FuncType` in any loaded mote would break the compiled
/// tests while `monad check` passed (the regex plan's Review #11).
use std::list {}

use lib::bytes {WvBytes}

/// A wasm value type. `funcref`/`externref` are reference types (reference
/// types are on by default in LLVM 21's wasm32 output).
pub type WvValType {
    wv_vt_i32,
    wv_vt_i64,
    wv_vt_f32,
    wv_vt_f64,
    wv_vt_funcref,
    wv_vt_externref,
}

pub instance Copy WvValType {
    def copy (t : WvValType) : Pair WvValType WvValType := Pair.pair t t
}

pub def WvValType.beq (a : WvValType) (b : WvValType) : Bool :=
    match a {
        WvValType.wv_vt_i32 => match b { WvValType.wv_vt_i32 => true, _ => false },
        WvValType.wv_vt_i64 => match b { WvValType.wv_vt_i64 => true, _ => false },
        WvValType.wv_vt_f32 => match b { WvValType.wv_vt_f32 => true, _ => false },
        WvValType.wv_vt_f64 => match b { WvValType.wv_vt_f64 => true, _ => false },
        WvValType.wv_vt_funcref => match b { WvValType.wv_vt_funcref => true, _ => false },
        WvValType.wv_vt_externref => match b { WvValType.wv_vt_externref => true, _ => false },
    }

/// A reference type, for tables and `ref.null`.
pub type WvRefType {
    wv_ref_funcref,
    wv_ref_externref,
}

pub instance Copy WvRefType {
    def copy (t : WvRefType) : Pair WvRefType WvRefType := Pair.pair t t
}

pub def WvRefType.beq (a : WvRefType) (b : WvRefType) : Bool :=
    match a {
        WvRefType.wv_ref_funcref => match b { WvRefType.wv_ref_funcref => true, _ => false },
        WvRefType.wv_ref_externref => match b { WvRefType.wv_ref_externref => true, _ => false },
    }

/// A function signature: parameters and results.
pub struct WvFuncType {
    params : List WvValType,
    results : List WvValType,
}

// A signature is immutable and every operation returns a fresh value, so
// duplicating one is a pointer copy with no observable alias -- the same
// argument init/src/bigint.mo makes for BigNat. The validator reads a block's
// signature several times (pop the params, enter the frame, check the
// results), which is exactly the shape this instance licenses.
pub instance Copy WvFuncType {
    def copy (ft : WvFuncType) : Pair WvFuncType WvFuncType := Pair.pair ft ft
}

/// Structural equality of two type lists (the validator's and
/// `call_indirect`'s notion of a signature).
pub def wv_valtype_list_eq (a : List WvValType) (b : List WvValType) : Bool :=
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
                    Bool.and (WvValType.beq x y) (wv_valtype_list_eq rest rest_b),
            },
    }

pub def wv_functype_eq (a : WvFuncType) (b : WvFuncType) : Bool :=
    match a {
        { params, results } =>
            match b {
                { params := params_b, results := results_b } =>
                    Bool.and (wv_valtype_list_eq params params_b)
                        (wv_valtype_list_eq results results_b),
            },
    }

/// Resizable limits for a memory (pages) or table (elements).
pub struct WvLimits {
    min : I64,
    max : Option I64,
}

pub struct WvTableType {
    elem : WvRefType,
    limits : WvLimits,
}

pub struct WvMemType {
    limits : WvLimits,
}

pub struct WvGlobalType {
    val : WvValType,
    mutable : Bool,
}

/// One import's descriptor. `module_name`/`field_name` live on `WvImport`.
pub type WvImportKind {
    wv_import_func (type_idx : I64),
    wv_import_table (table : WvTableType),
    wv_import_memory (memory : WvMemType),
    wv_import_global (global : WvGlobalType),
}

pub struct WvImport {
    module_name : String,
    field_name : String,
    kind : WvImportKind,
}

pub type WvExportKind {
    wv_export_func (idx : I64),
    wv_export_table (idx : I64),
    wv_export_memory (idx : I64),
    wv_export_global (idx : I64),
}

pub struct WvExport {
    name : String,
    kind : WvExportKind,
}

pub struct WvGlobal {
    typ : WvGlobalType,
    /// The initializer: a constant expression terminated by `end`.
    init : List WvNode,
}

pub struct WvElem {
    /// The table the segment writes (active segments only).
    table : I64,
    /// The offset constant expression, or `none` for a passive segment.
    offset_expr : Option (List WvNode),
    funcs : List I64,
}

pub struct WvData {
    /// The memory the segment writes (active segments only).
    memory : I64,
    offset_expr : Option (List WvNode),
    bytes : List U8,
}

/// A decoded function body: the declared locals (params come from the type)
/// and the structured instruction tree.
pub struct WvCode {
    locals : List WvValType,
    body : List WvNode,
}

/// A decoded module. Sections are kept in their decoded order, not flattened
/// into per-index tables; later phases resolve indices against these lists.
pub struct WvModule {
    types : List WvFuncType,
    imports : List WvImport,
    funcs : List I64,
    tables : List WvTableType,
    mems : List WvMemType,
    globals : List WvGlobal,
    exports : List WvExport,
    start : Option I64,
    elems : List WvElem,
    datas : List WvData,
    codes : List WvCode,
    data_count : Option I64,
}

// A decoded module is immutable data (section lists and descriptors -- no
// linear handles), so sharing one is a pointer copy with no observable
// alias -- the BigNat argument. The runner validates a module and then
// instantiates the same value, which is what this licenses.
pub instance Copy WvModule {
    def copy (m : WvModule) : Pair WvModule WvModule := Pair.pair m m
}

/// A block type: empty, a single value type, or a type index (multivalue;
/// LLVM emits these for functions returning several values).
pub type WvBlockType {
    wv_bt_empty,
    wv_bt_val (t : WvValType),
    wv_bt_type (idx : I64),
}

/// One instruction in the structured tree. `end` and `else` are decoder
/// delimiters, never nodes; a `block`/`loop`/`if` holds its bodies directly,
/// so execution and validation never need a pc or a jump table.
///
/// Numeric instructions carry their opcode byte (`wv_instr_numeric`); the
/// executor and validator classify by opcode range. Keeping one variant for
/// the whole numeric block is deliberate: the decoder stays a byte-to-node
/// dispatch, and the two consumers switch once each.
pub type WvInstr {
    wv_instr_unreachable,
    wv_instr_nop,
    wv_instr_block (bt : WvBlockType) (body : List WvNode),
    wv_instr_loop (bt : WvBlockType) (body : List WvNode),
    wv_instr_if (bt : WvBlockType) (then_body : List WvNode) (else_body : List WvNode),
    wv_instr_br (depth : I64),
    wv_instr_br_if (depth : I64),
    wv_instr_br_table (targets : List I64) (default_depth : I64),
    wv_instr_return,
    wv_instr_call (func : I64),
    wv_instr_call_indirect (type_idx : I64) (table_idx : I64),
    wv_instr_drop,
    wv_instr_select,
    wv_instr_select_typed (types : List WvValType),
    wv_instr_local_get (idx : I64),
    wv_instr_local_set (idx : I64),
    wv_instr_local_tee (idx : I64),
    wv_instr_global_get (idx : I64),
    wv_instr_global_set (idx : I64),
    wv_instr_table_get (table : I64),
    wv_instr_table_set (table : I64),
    wv_instr_const_i32 (v : I64),
    wv_instr_const_i64 (v : I64),
    wv_instr_const_f32 (bits : U32),
    wv_instr_const_f64 (bits : I64),
    wv_instr_load (op : I64) (align : I64) (offset : I64),
    wv_instr_store (op : I64) (align : I64) (offset : I64),
    wv_instr_memory_size,
    wv_instr_memory_grow,
    /// The `0xFC` prefix family: `sub` is the sub-opcode, `a`/`b` its
    /// immediates (segment/table indices, or 0).
    wv_instr_prefix_fc (sub : I64) (a : I64) (b : I64),
    wv_instr_ref_null (t : WvRefType),
    wv_instr_ref_is_null,
    wv_instr_ref_func (func : I64),
    /// One numeric instruction (opcodes 0x45..0xC4): integer and float
    /// arithmetic/comparison/conversion, including sign extension.
    wv_instr_numeric (op : I64),
}

/// A runtime value. Integer lanes are kept sign-extended in an `I64` (wasm's
/// i32 is a 32-bit ring and Monad's `I32` surface has no bitwise ops); float
/// lanes hold the raw IEEE bit pattern so no float native is needed and NaN
/// payloads stay exact. `-1` is the null reference.
pub type WvVal {
    wv_val_i32 (v : I64),
    wv_val_i64 (v : I64),
    wv_val_f32 (bits : U32),
    wv_val_f64 (bits : I64),
    wv_val_funcref (idx : I64),
    wv_val_externref (idx : I64),
}

// A lane is immutable and every operation returns a fresh value, so
// duplicating one is a pointer copy with no observable alias -- the same
// argument init/src/bigint.mo makes for BigNat. Lookups that hand a lane
// back alongside the list it came from rely on this.
pub instance Copy WvVal {
    def copy (v : WvVal) : Pair WvVal WvVal := Pair.pair v v
}

pub def WvVal.type_of (v : WvVal) : WvValType :=
    match v {
        WvVal.wv_val_i32 _ => WvValType.wv_vt_i32,
        WvVal.wv_val_i64 _ => WvValType.wv_vt_i64,
        WvVal.wv_val_f32 _ => WvValType.wv_vt_f32,
        WvVal.wv_val_f64 _ => WvValType.wv_vt_f64,
        WvVal.wv_val_funcref _ => WvValType.wv_vt_funcref,
        WvVal.wv_val_externref _ => WvValType.wv_vt_externref,
    }

pub def WvVal.as_i64 (v : WvVal) : I64 :=
    match v {
        WvVal.wv_val_i32 x => x,
        WvVal.wv_val_i64 x => x,
        WvVal.wv_val_f32 _ => 0i64,
        WvVal.wv_val_f64 _ => 0i64,
        WvVal.wv_val_funcref idx => idx,
        WvVal.wv_val_externref idx => idx,
    }

/// The zero value of a type (the initial content of a table slot that is not
/// written, and the default a host call may return).
pub def wv_zero_val (t : WvValType) : WvVal :=
    match t {
        WvValType.wv_vt_i32 => WvVal.wv_val_i32 0i64,
        WvValType.wv_vt_i64 => WvVal.wv_val_i64 0i64,
        WvValType.wv_vt_f32 => WvVal.wv_val_f32 0u32,
        WvValType.wv_vt_f64 => WvVal.wv_val_f64 0i64,
        WvValType.wv_vt_funcref => WvVal.wv_val_funcref (0i64 - 1i64),
        WvValType.wv_vt_externref => WvVal.wv_val_externref (0i64 - 1i64),
    }

/// An instruction with its absolute byte offset, for diagnostics.
pub struct WvNode {
    at : I64,
    instr : WvInstr,
}

/// What a sequence decoder returned: the cursor after the terminating
/// `end`/`else`, the nodes in order, and which delimiter stopped it
/// (0 = `end`, 1 = `else`).
pub struct WvSeq {
    rest : WvBytes,
    nodes : List WvNode,
    stop : I64,
}

/// The empty module every decoder starts from; each section replaces one
/// field.
pub def wv_empty_module : WvModule :=
    let m : WvModule := {
        types := List.empty,
        imports := List.empty,
        funcs := List.empty,
        tables := List.empty,
        mems := List.empty,
        globals := List.empty,
        exports := List.empty,
        start := Option.none,
        elems := List.empty,
        datas := List.empty,
        codes := List.empty,
        data_count := Option.none,
    } in m
