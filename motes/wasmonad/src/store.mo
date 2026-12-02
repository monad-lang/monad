/// The store and instantiation: a validated module becomes a runnable
/// instance, or a link error naming the module, field and reason.
use std::list {}

use std::array {Array, Array.new, Array.set, Array.length, Array.get_or, Array.from_list}

use lib::error {WvLinkError, wv_link_error}
use lib::types {
    WvValType, WvRefType, WvFuncType, WvTableType, WvMemType, WvGlobalType, WvImport, WvImportKind,
    WvExport, WvExportKind, WvGlobal, WvElem, WvData, WvCode, WvModule, WvVal, WvNode,
    WvInstr, wv_functype_eq,
}
use lib::memory {
    WvMem, wv_mem_new, wv_mem_init, wv_mem_in_bounds,
}
use lib::host {WvHostConfig, wv_host_known}

/// A function in the store: a defined body or a resolved host import.
pub type WvFuncKind {
    wv_func_defined (type_idx : I64) (locals : List WvValType) (body : List WvNode),
    wv_func_host (type_idx : I64) (module_name : String) (field_name : String),
}

pub struct WvFunc {
    kind : WvFuncKind,
}

/// A table of function indices; `-1` is the null reference.
pub struct WvTable {
    elem : WvRefType,
    elems : Array I64,
    max : Option I64,
}

// ── Call/type tables ────────────────────────────────────────────────

/// Precomputed call and type tables, built once per instantiation. The
/// module's `List`s cost an O(index) walk per call (`wv_nth`); these arrays
/// make a call, a block-arity lookup and a `call_indirect` signature check
/// O(1).
pub struct WvCallCtx {
    types : Array WvFuncType,
    funcs : Array WvFunc,
    type_params : Array I64,
    type_results : Array I64,
    type_canon : Array I64,
    func_type_ids : Array I64,
    func_canon : Array I64,
    func_params : Array I64,
    func_results : Array I64,
}

/// Params/results are per type index; `type_canon` is the structural-equal
/// class of each type; `func_*` are the same tables read through each
/// function's declared type index.
pub instance Copy WvCallCtx {
    def copy (c : WvCallCtx) : Pair WvCallCtx WvCallCtx := Pair.pair c c
}

pub def wv_empty_functype : WvFuncType :=
    let t : WvFuncType := { params := List.empty, results := List.empty } in
    t

/// The `Array.get_or` fallback for an out-of-range function index. The
/// validator rules this out; a module that reaches it traps at the host
/// boundary rather than panicking.
pub def wv_invalid_func : WvFunc :=
    let f : WvFunc := { kind := WvFuncKind.wv_func_host (0i64 - 1i64) "" "" } in
    f

#[terminating]
def wv_type_params_go (xs : List WvFuncType) (i : I64) (acc : Array I64)
    : Array I64 :=
    match xs {
        List.empty => acc,
        List.cons ft rest =>
            match ft {
                { params, .. } =>
                    wv_type_params_go rest (I64.add i 1i64)
                        (Array.set acc i (List.length params)),
            },
    }

#[terminating]
def wv_type_results_go (xs : List WvFuncType) (i : I64) (acc : Array I64)
    : Array I64 :=
    match xs {
        List.empty => acc,
        List.cons ft rest =>
            match ft {
                { results, .. } =>
                    wv_type_results_go rest (I64.add i 1i64)
                        (Array.set acc i (List.length results)),
            },
    }

#[terminating]
def wv_canon_find (ta : Array WvFuncType) (ft : WvFuncType) (i : I64) (j : I64)
    : I64 :=
    if I64.lt j i then
        let other : WvFuncType := Array.get_or ta j wv_empty_functype in
        if wv_functype_eq ft other then j
        else wv_canon_find ta ft i (I64.add j 1i64)
    else i

#[terminating]
def wv_canon_go (ta : Array WvFuncType) (n : I64) (i : I64) (acc : Array I64)
    : Array I64 :=
    if I64.lt i n then
        let ft : WvFuncType := Array.get_or ta i wv_empty_functype in
        let j : I64 := wv_canon_find ta ft i 0i64 in
        wv_canon_go ta n (I64.add i 1i64) (Array.set acc i j)
    else acc

#[terminating]
def wv_func_ids_go (fs : List WvFunc) (i : I64) (acc : Array I64) : Array I64 :=
    match fs {
        List.empty => acc,
        List.cons f rest =>
            match f {
                { kind } =>
                    match kind {
                        WvFuncKind.wv_func_defined type_idx _ _ =>
                            wv_func_ids_go rest (I64.add i 1i64)
                                (Array.set acc i type_idx),
                        WvFuncKind.wv_func_host type_idx _ _ =>
                            wv_func_ids_go rest (I64.add i 1i64)
                                (Array.set acc i type_idx),
                    },
            },
    }

/// `acc[i] = table[ids[i]]` -- fold a per-type table through the per-function
/// type index.
#[terminating]
def wv_project
    (ids : Array I64) (table : Array I64) (n : I64) (i : I64) (acc : Array I64)
    : Array I64 :=
    if I64.lt i n then
        let id : I64 := Array.get_or ids i 0i64 in
        wv_project ids table n (I64.add i 1i64)
            (Array.set acc i (Array.get_or table id 0i64))
    else acc

pub def wv_ctx_build (types : List WvFuncType) (funcs : List WvFunc) : WvCallCtx :=
    let ta : Array WvFuncType := Array.from_list types in
    let fa : Array WvFunc := Array.from_list funcs in
    let nt : I64 := Array.length ta in
    let nf : I64 := Array.length fa in
    let zt : Array I64 := Array.new nt 0i64 in
    let zf : Array I64 := Array.new nf 0i64 in
    let tparams : Array I64 := wv_type_params_go types 0i64 zt in
    let tresults : Array I64 := wv_type_results_go types 0i64 zt in
    let tcanon : Array I64 := wv_canon_go ta nt 0i64 zt in
    let ids : Array I64 := wv_func_ids_go funcs 0i64 zf in
    let ctx : WvCallCtx :=
        { types := ta,
            funcs := fa,
            type_params := tparams,
            type_results := tresults,
            type_canon := tcanon,
            func_type_ids := ids,
            func_canon := wv_project ids tcanon nf 0i64 zf,
            func_params := wv_project ids tparams nf 0i64 zf,
            func_results := wv_project ids tresults nf 0i64 zf } in
    ctx

/// An instantiated module. Phase 3-5 support at most one memory and one
/// table (the validator permits counts; `instantiate` rejects more).
pub struct WvInstance {
    ctx : WvCallCtx,
    table : Option WvTable,
    mem : Option WvMem,
    globals : List WvVal,
    global_types : List WvGlobalType,
    exports : List WvExport,
    start : Option I64,
    host : WvHostConfig,
}

// ── Import resolution ───────────────────────────────────────────────

#[terminating]
def wv_resolve_imports
    (cfg : WvHostConfig) (imports : List WvImport) (acc : List WvFunc)
    : Result WvLinkError (List WvFunc) :=
    match imports {
        List.empty => Result.ok (List.reverse acc),
        List.cons imp rest =>
            match imp {
                { module_name, field_name, kind } =>
                    match kind {
                        WvImportKind.wv_import_func type_idx =>
                            if wv_host_known cfg module_name field_name then
                                let f : WvFunc :=
                                    { kind := WvFuncKind.wv_func_host type_idx module_name field_name } in
                                wv_resolve_imports cfg rest (List.cons f acc)
                            else
                                Result.err
                                    (wv_link_error module_name field_name
                                        "the host config does not provide this import"),
                        _ =>
                            Result.err
                                (wv_link_error module_name field_name
                                    "only function imports are supported"),
                    },
            },
    }

#[terminating]
def wv_defined_funcs
    (type_indices : List I64) (codes : List WvCode) (acc : List WvFunc)
    : List WvFunc :=
    match type_indices {
        List.empty => List.reverse acc,
        List.cons type_idx rest =>
            match codes {
                List.empty => List.reverse acc,
                List.cons code rest_codes =>
                    match code {
                        { locals, body } =>
                            let f : WvFunc :=
                                { kind := WvFuncKind.wv_func_defined type_idx locals body } in
                            wv_defined_funcs rest rest_codes (List.cons f acc),
                    },
            },
    }

// ── Tables ──────────────────────────────────────────────────────────

def wv_table_new (t : WvTableType) : WvTable :=
    match t {
        { elem, limits } =>
            match limits {
                { min, max } =>
                    let a : Array I64 := Array.new min (0i64 - 1i64) in
                    let tbl : WvTable := { elem := elem, elems := a, max := max } in
                    tbl,
            },
    }

pub def WvTable.size (t : WvTable) : I64 := Array.length t.elems

#[terminating]
def wv_table_init_go
    (elems : Array I64) (dst : I64) (funcs : List I64)
    : Array I64 :=
    match funcs {
        List.empty => elems,
        List.cons f rest =>
            wv_table_init_go (Array.set elems dst f) (I64.add dst 1i64) rest,
    }

// ── Constant expressions ────────────────────────────────────────────

/// Evaluate a validated constant expression to a value.
pub def wv_const_val (expr : List WvNode) : Result WvLinkError WvVal :=
    match expr {
        List.cons n _ =>
            match n {
                { instr, .. } =>
                    match instr {
                        WvInstr.wv_instr_const_i32 v => Result.ok (WvVal.wv_val_i32 v),
                        WvInstr.wv_instr_const_i64 v => Result.ok (WvVal.wv_val_i64 v),
                        WvInstr.wv_instr_const_f32 bits => Result.ok (WvVal.wv_val_f32 bits),
                        WvInstr.wv_instr_const_f64 bits => Result.ok (WvVal.wv_val_f64 bits),
                        WvInstr.wv_instr_ref_null r =>
                            match r {
                                WvRefType.wv_ref_funcref =>
                                    Result.ok (WvVal.wv_val_funcref (0i64 - 1i64)),
                                WvRefType.wv_ref_externref =>
                                    Result.ok (WvVal.wv_val_externref (0i64 - 1i64)),
                            },
                        WvInstr.wv_instr_ref_func idx => Result.ok (WvVal.wv_val_funcref idx),
                        _ =>
                            Result.err
                                (wv_link_error "" "" "unsupported constant expression"),
                    },
            },
        List.empty =>
            Result.err (wv_link_error "" "" "empty constant expression"),
    }

#[terminating]
def wv_globals_init
    (globals : List WvGlobal) (acc : List WvVal)
    : Result WvLinkError (List WvVal) :=
    match globals {
        List.empty => Result.ok (List.reverse acc),
        List.cons g rest =>
            match g {
                { init, .. } =>
                    match wv_const_val init {
                        Result.err e => Result.err e,
                        Result.ok v => wv_globals_init rest (List.cons v acc),
                    },
            },
    }

// ── Data and element segments ───────────────────────────────────────

#[terminating]
def wv_apply_data
    (mem : WvMem) (datas : List WvData)
    : Result WvLinkError WvMem :=
    match datas {
        List.empty => Result.ok mem,
        List.cons d rest =>
            match d {
                { memory, offset_expr, bytes } =>
                    let _m : I64 := memory in
                    match offset_expr {
                        Option.none => wv_apply_data mem rest,
                        Option.some expr =>
                            match wv_const_val expr {
                                Result.err e => Result.err e,
                                Result.ok v =>
                                    let dst : I64 := WvVal.as_i64 v in
                                    let len : I64 := List.length bytes in
                                    if wv_mem_in_bounds mem dst len then
                                        wv_apply_data (wv_mem_init mem dst bytes) rest
                                    else
                                        Result.err
                                            (wv_link_error "env" "memory"
                                                "data segment does not fit the memory"),
                            },
                    },
            },
    }

#[terminating]
def wv_apply_elems
    (tbl0 : WvTable) (elems : List WvElem)
    : Result WvLinkError WvTable :=
    match elems {
        List.empty => Result.ok tbl0,
        List.cons e rest =>
            match e {
                { table, offset_expr, funcs } =>
                    let _t : I64 := table in
                    match offset_expr {
                        Option.none => wv_apply_elems tbl0 rest,
                        Option.some expr =>
                            match wv_const_val expr {
                                Result.err err => Result.err err,
                                Result.ok v =>
                                    match tbl0 {
                                        { elem, elems, max } =>
                                            let dst : I64 := WvVal.as_i64 v in
                                            let len : I64 := List.length funcs in
                                            let size : I64 := Array.length elems in
                                            if Bool.and (Bool.not (I64.lt dst 0i64))
                                                (Bool.not (I64.gt dst (I64.sub size len))) then
                                                let tbl : WvTable :=
                                                    { elem := elem,
                                                        elems := wv_table_init_go elems dst funcs,
                                                        max := max } in
                                                wv_apply_elems tbl rest
                                            else
                                                Result.err
                                                    (wv_link_error "env" "table"
                                                        "element segment does not fit the table"),
                                    },
                            },
                    },
            },
    }

// ── Instantiation ───────────────────────────────────────────────────

/// Instantiate a validated module against `cfg`. The declared `start`
/// function (if any) is returned for the caller to run (it needs the
/// executor, and instantiation itself is pure).
pub def wv_instantiate (cfg : WvHostConfig) (m : WvModule)
    : Result WvLinkError WvInstance :=
    match m {
        { types, imports, funcs, tables, mems, globals, exports, start, elems, datas, codes, .. } =>
            let n_tables : I64 := List.length tables in
            let n_mems : I64 := List.length mems in
            if I64.gt n_tables 1i64 then
                Result.err (wv_link_error "env" "table" "multiple tables are not supported")
            else if I64.gt n_mems 1i64 then
                Result.err (wv_link_error "env" "memory" "multiple memories are not supported")
            else
                match wv_resolve_imports cfg imports List.empty {
                    Result.err e => Result.err e,
                    Result.ok imported_funcs =>
                        let defined : List WvFunc :=
                            wv_defined_funcs funcs codes List.empty in
                        let all_funcs : List WvFunc :=
                            List.append imported_funcs defined in
                        match wv_globals_init globals List.empty {
                            Result.err e => Result.err e,
                            Result.ok global_vals =>
                                let global_types : List WvGlobalType :=
                                    wv_global_types globals List.empty in
                                match wv_alloc_mem mems {
                                    Result.err e => Result.err e,
                                    Result.ok mem_opt =>
                                        match wv_alloc_table tables {
                                            Result.err e => Result.err e,
                                            Result.ok table_opt =>
                                                match wv_init_mem mem_opt datas {
                                                    Result.err e => Result.err e,
                                                    Result.ok mem_opt2 =>
                                                        match wv_init_table table_opt elems {
                                                            Result.err e => Result.err e,
                                                            Result.ok table_opt2 =>
                                                                let ctx : WvCallCtx :=
                                                                    wv_ctx_build types all_funcs in
                                                                let inst : WvInstance :=
                                                                    { ctx := ctx,
                                                                        table := table_opt2,
                                                                        mem := mem_opt2,
                                                                        globals := global_vals,
                                                                        global_types := global_types,
                                                                        exports := exports,
                                                                        start := start,
                                                                        host := cfg } in
                                                                Result.ok inst,
                                                        },
                                                },
                                        },
                                },
                        },
                },
    }

def wv_alloc_mem (mems : List WvMemType) : Result WvLinkError (Option WvMem) :=
    match mems {
        List.empty => Result.ok Option.none,
        List.cons mt rest =>
            match rest {
                List.empty =>
                    match mt {
                        { limits } =>
                            match limits {
                                { min, max } =>
                                    Result.ok (Option.some (wv_mem_new min max)),
                            },
                    },
                List.cons _ _ =>
                    Result.err (wv_link_error "env" "memory" "multiple memories are not supported"),
            },
    }

def wv_alloc_table (tables : List WvTableType) : Result WvLinkError (Option WvTable) :=
    match tables {
        List.empty => Result.ok Option.none,
        List.cons tt rest =>
            match rest {
                List.empty => Result.ok (Option.some (wv_table_new tt)),
                List.cons _ _ =>
                    Result.err (wv_link_error "env" "table" "multiple tables are not supported"),
            },
    }

def wv_init_mem (mem : Option WvMem) (datas : List WvData) : Result WvLinkError (Option WvMem) :=
    match mem {
        Option.none =>
            if I64.beq (List.length datas) 0i64 then Result.ok Option.none
            else Result.err (wv_link_error "env" "memory" "data segment with no memory"),
        Option.some mm =>
            match wv_apply_data mm datas {
                Result.err e => Result.err e,
                Result.ok mm2 => Result.ok (Option.some mm2),
            },
    }

def wv_init_table (table : Option WvTable) (elems : List WvElem) : Result WvLinkError (Option WvTable) :=
    match table {
        Option.none =>
            if I64.beq (List.length elems) 0i64 then Result.ok Option.none
            else Result.err (wv_link_error "env" "table" "element segment with no table"),
        Option.some t =>
            match wv_apply_elems t elems {
                Result.err e => Result.err e,
                Result.ok t2 => Result.ok (Option.some t2),
            },
    }

#[terminating]
def wv_global_types (globals : List WvGlobal) (acc : List WvGlobalType) : List WvGlobalType :=
    match globals {
        List.empty => List.reverse acc,
        List.cons g rest =>
            match g {
                { typ, .. } => wv_global_types rest (List.cons typ acc),
            },
    }

// ── Export lookup ───────────────────────────────────────────────────

#[terminating]
pub def wv_export_func (wanted : String) (exports : List WvExport)
    : Option I64 :=
    match exports {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                { name, kind } =>
                    match kind {
                        WvExportKind.wv_export_func idx =>
                            if String.beq wanted name then Option.some idx
                            else wv_export_func wanted rest,
                        _ => wv_export_func wanted rest,
                    },
            },
    }

/// Accessors for the runner/exec, which live in another module: dot access
/// on a struct defined here is not resolved by the codegen front end.
pub def WvCallCtx.type_params_at (c : WvCallCtx) (i : I64) : I64 :=
    Array.get_or c.type_params i 0i64

pub def WvCallCtx.type_results_at (c : WvCallCtx) (i : I64) : I64 :=
    Array.get_or c.type_results i 0i64

pub def WvCallCtx.func_params_at (c : WvCallCtx) (i : I64) : I64 :=
    Array.get_or c.func_params i 0i64

pub def WvCallCtx.func_results_at (c : WvCallCtx) (i : I64) : I64 :=
    Array.get_or c.func_results i 0i64

pub def WvCallCtx.func_canon_at (c : WvCallCtx) (i : I64) : I64 :=
    Array.get_or c.func_canon i (0i64 - 1i64)

pub def WvCallCtx.type_canon_at (c : WvCallCtx) (i : I64) : I64 :=
    Array.get_or c.type_canon i (0i64 - 1i64)

pub def WvCallCtx.func_type_id_at (c : WvCallCtx) (i : I64) : I64 :=
    Array.get_or c.func_type_ids i (0i64 - 1i64)

pub def WvCallCtx.func_at (c : WvCallCtx) (i : I64) : WvFunc :=
    Array.get_or c.funcs i wv_invalid_func

pub def WvCallCtx.type_at (c : WvCallCtx) (i : I64) : WvFuncType :=
    Array.get_or c.types i wv_empty_functype
