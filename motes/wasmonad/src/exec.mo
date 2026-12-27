/// The executor: the structured tree walked recursively, with a branch-depth
/// signal instead of a pc, and a fuel budget. Pure: host effects are buffered
/// in `WvHostModel`, so the binary performs the real I/O once.
///
/// Values are `WvVal` lanes; i32 lanes are kept sign-extended in an `I64`
/// (wasm's i32 is a 32-bit ring and Monad's `I32` surface is too thin for
/// `i32.and`). The validator guarantees the operand types, so a stack
/// underflow here is an interpreter bug, not a trap; it is reported as an
/// unsupported-instruction trap rather than a panic.
use std::list {}

use std::array {Array, Array.get_or, Array.length}

use lib::error {WvTrap}
use lib::types {
    WvVal, WvValType, WvFuncType, WvInstr, WvNode, WvBlockType, WvRefType, WvExport, WvExportKind,
    wv_zero_val, wv_functype_eq,
}
use lib::memory {
    WvMem, wv_mem_in_bounds_own, wv_mem_load, wv_mem_store, wv_mem_load_byte,
    wv_mem_store_byte, wv_mem_copy, wv_mem_fill, wv_mem_grow, WvMem.page_count,
}
use lib::store {
    WvFunc, WvFuncKind, WvTable, WvInstance, WvCallCtx, wv_export_func,
    wv_invalid_func, wv_empty_functype, WvCallCtx.func_at, WvCallCtx.type_at,
    WvCallCtx.type_params_at, WvCallCtx.type_results_at, WvCallCtx.func_params_at,
    WvCallCtx.func_results_at, WvCallCtx.func_canon_at, WvCallCtx.type_canon_at,
    WvCallCtx.func_type_id_at,
}
use lib::host {WvHostModel, wv_host_model}

pub struct WvExec {
    stack : List WvVal,
    locals : List WvVal,
    globals : List WvVal,
    mem : Option WvMem,
    table : Option WvTable,
    ctx : WvCallCtx,
    host : WvHostModel,
    fuel : I64,
    depth : I64,
    trail : List I64,
}

/// A snapshot of the operand stack at a block's entry. Stacks are persistent
/// (every push/pop returns a fresh list), so sharing a snapshot is a pointer
/// copy with no observable alias -- the same argument init/src/bigint.mo
/// makes for BigNat. Block entry reads the stack twice (to derive the entry
/// snapshot and to build the body's state), which is what this licenses.
struct WvStackSnap {
    vals : List WvVal,
}

instance Copy WvStackSnap {
    def copy (s : WvStackSnap) : Pair WvStackSnap WvStackSnap := Pair.pair s s
}

/// A loop's static structure: block type and body. Immutable, so Copy (see
/// WvStackSnap); the run loop reads the body to execute it and hands the
/// whole bundle to the next iteration.
struct WvLoopSig {
    bt : WvBlockType,
    body : List WvNode,
}

instance Copy WvLoopSig {
    def copy (l : WvLoopSig) : Pair WvLoopSig WvLoopSig := Pair.pair l l
}

pub type WvOutcome {
    wv_out_next (st : WvExec),
    wv_out_br (depth : I64) (st : WvExec),
    wv_out_ret (st : WvExec),
    wv_out_trap (trap : WvTrap) (st : WvExec),
    wv_out_exit (code : I64) (st : WvExec),
    wv_out_fuel (st : WvExec),
}

def wv_max_call_depth : I64 := 200i64

// ── List/value helpers ──────────────────────────────────────────────

pub def wv_drop {A : Type} (xs : List A) (n : I64) : List A :=
    if Bool.not (I64.gt n 0i64) then xs
    else
        match xs {
            List.empty => List.empty,
            List.cons _ rest => wv_drop rest (I64.sub n 1i64),
        }

def wv_take_prefix {A : Type} (xs : List A) (n : I64) : List A :=
    if Bool.not (I64.gt n 0i64) then List.empty
    else
        match xs {
            List.empty => List.empty,
            List.cons x rest => List.cons x (wv_take_prefix rest (I64.sub n 1i64)),
        }

/// The length of a list, handing the list back so the caller can keep using
/// it (the affine rule counts a plain `List.length` as a consume).
def wv_len_own {A : Type} (xs : List A) (acc : I64) : Pair I64 (List A) :=
    match xs {
        List.empty => Pair.pair acc List.empty,
        List.cons x rest =>
            match wv_len_own rest (I64.add acc 1i64) {
                Pair.pair n rest2 => Pair.pair n (List.cons x rest2),
            },
    }

pub def wv_nth {A : Type} (xs : List A) (i : I64) : Option A :=
    if I64.lt i 0i64 then Option.none
    else
        match xs {
            List.empty => Option.none,
            List.cons x rest =>
                if I64.beq i 0i64 then Option.some x else wv_nth rest (I64.sub i 1i64),
        }

/// `wv_nth` without the `Option` box, for the hot local/global reads. The
/// validator proves the index is in range; `d` is only a fallback.
def wv_nth_or {A : Type} (xs : List A) (i : I64) (d : A) : A :=
    if I64.lt i 0i64 then d
    else
        match xs {
            List.empty => d,
            List.cons x rest =>
                if I64.beq i 0i64 then x else wv_nth_or rest (I64.sub i 1i64) d,
        }

def wv_set_nth {A : Type} (xs : List A) (i : I64) (v : A) : List A :=
    match xs {
        List.empty => List.empty,
        List.cons x rest =>
            if I64.beq i 0i64 then List.cons v rest
            else List.cons x (wv_set_nth rest (I64.sub i 1i64) v),
    }

// ── State construction ──────────────────────────────────────────────

/// The single rebuild point for the execution state: ten fields in, one
/// WvExec out. Each operation destructures the state once, computes from
/// the fields, and rebuilds here -- so no state binder is referenced twice
/// (the affine rule) and each operation traverses the struct once.
def wv_mk_exec (stack : List WvVal) (locals : List WvVal) (globals : List WvVal)
    (mem : Option WvMem) (table : Option WvTable) (ctx : WvCallCtx) (host : WvHostModel)
    (fuel : I64) (depth : I64) (trail : List I64) : WvExec :=
    { stack := stack, locals := locals, globals := globals, mem := mem, table := table,
        ctx := ctx, host := host, fuel := fuel, depth := depth, trail := trail }

def wv_push (st : WvExec) (v : WvVal) : WvExec :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            wv_mk_exec (List.cons v stack) locals globals mem table ctx host fuel depth trail,
    }

def wv_push_all (vs : List WvVal) (st : WvExec) : WvExec :=
    match vs {
        List.empty => st,
        List.cons v rest => wv_push_all rest (wv_push st v),
    }

/// Pop one value. On error the state is handed back inside the error, so
/// callers never reference their input state twice (the affine rule).
def wv_pop (st : WvExec) : Result (Pair WvTrap WvExec) (Pair WvExec WvVal) :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.empty =>
                    Result.err
                        (Pair.pair WvTrap.wv_trap_unsupported
                            (wv_mk_exec stack locals globals mem table ctx host fuel depth trail)),
                List.cons v rest =>
                    Result.ok
                        (Pair.pair
                            (wv_mk_exec rest locals globals mem table ctx host fuel depth trail) v),
            },
    }

// `#[partial]`: a countdown over the opaque execution state -- no subterm
// states the descent. Every call site passes a small constant (3).
#[partial]
def wv_pop_n (st : WvExec) (n : I64) (acc : List WvVal)
    : Result (Pair WvTrap WvExec) (Pair WvExec (List WvVal)) :=
    if Bool.not (I64.gt n 0i64) then Result.ok (Pair.pair st acc)
    else
        match wv_pop st {
            Result.err e => Result.err e,
            Result.ok pr =>
                match pr {
                    Pair.pair st2 v => wv_pop_n st2 (I64.sub n 1i64) (List.cons v acc),
                },
        }

def wv_trap (t : WvTrap) (st : WvExec) : WvOutcome := WvOutcome.wv_out_trap t st

// ── Integer lane helpers ────────────────────────────────────────────

def wv_sext32 (x : I64) : I64 := I64.shr (I64.shl x 32i64) 32i64

def wv_zext32 (x : I64) : I64 := I64.and x 0xFFFFFFFFi64

def wv_make_i32 (x : I64) : WvVal := WvVal.wv_val_i32 (wv_sext32 x)

def wv_make_i64 (x : I64) : WvVal := WvVal.wv_val_i64 x

def wv_as_i64 (v : WvVal) : I64 := WvVal.as_i64 v

def wv_shift_count (n : I64) (mask : I64) : I64 := I64.and n mask

def wv_i64_min : I64 := I64.shl 1i64 63i64

// ── Trapping integer division ───────────────────────────────────────

// ── Execution ───────────────────────────────────────────────────────

pub def wv_eval_seq (nodes : List WvNode) (st : WvExec) : WvOutcome :=
    match nodes {
        List.empty => WvOutcome.wv_out_next st,
        List.cons n rest =>
            match wv_step n st {
                WvOutcome.wv_out_next st2 => wv_eval_seq rest st2,
                WvOutcome.wv_out_br d s => WvOutcome.wv_out_br d s,
                WvOutcome.wv_out_ret s => WvOutcome.wv_out_ret s,
                WvOutcome.wv_out_trap t s => WvOutcome.wv_out_trap t s,
                WvOutcome.wv_out_exit c s => WvOutcome.wv_out_exit c s,
                WvOutcome.wv_out_fuel s => WvOutcome.wv_out_fuel s,
            },
    }

def wv_step (n : WvNode) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            if I64.lt fuel 1i64 then
                WvOutcome.wv_out_fuel
                    (wv_mk_exec stack locals globals mem table ctx host fuel depth trail)
            else
                let st1 : WvExec :=
                    wv_mk_exec stack locals globals mem table ctx host (I64.sub fuel 1i64) depth trail in
                match n {
                    { at, instr } => wv_exec_instr at instr st1,
                },
    }

// `#[partial]`: the walk alternates through eval_seq/step and the
// block/loop/if runners, so no single def is structurally recursive on its
// own. Every cycle executes instructions and wv_step decrements fuel per
// instruction, so the run is bounded by the caller's fuel.
#[partial]
def wv_exec_instr (at : I64) (instr : WvInstr) (st : WvExec) : WvOutcome :=
    match instr {
        WvInstr.wv_instr_unreachable =>
            match st {
                { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
                    wv_trap (WvTrap.wv_trap_unreachable_at at trail)
                        (wv_mk_exec stack locals globals mem table ctx host fuel depth trail),
            },
        WvInstr.wv_instr_nop => WvOutcome.wv_out_next st,
        WvInstr.wv_instr_block bt body => wv_run_block bt body st,
        WvInstr.wv_instr_loop bt body =>
            let lp : WvLoopSig := { bt := bt, body := body } in
            wv_run_loop lp st,
        WvInstr.wv_instr_if bt then_body else_body => wv_run_if bt then_body else_body st,
        WvInstr.wv_instr_br d => WvOutcome.wv_out_br d st,
        WvInstr.wv_instr_br_if d => wv_br_if d st,
        WvInstr.wv_instr_br_table targets default_depth => wv_br_table targets default_depth st,
        WvInstr.wv_instr_return => WvOutcome.wv_out_ret st,
        WvInstr.wv_instr_call idx => wv_call idx st,
        WvInstr.wv_instr_call_indirect type_idx table_idx => wv_call_indirect type_idx table_idx st,
        WvInstr.wv_instr_drop => wv_drop_one st,
        WvInstr.wv_instr_select => wv_select st,
        WvInstr.wv_instr_select_typed _ => wv_select st,
        WvInstr.wv_instr_local_get idx => wv_local_get idx st,
        WvInstr.wv_instr_local_set idx => wv_local_set idx st,
        WvInstr.wv_instr_local_tee idx => wv_local_tee idx st,
        WvInstr.wv_instr_global_get idx => wv_global_get idx st,
        WvInstr.wv_instr_global_set idx => wv_global_set idx st,
        WvInstr.wv_instr_table_get table => wv_table_get table st,
        WvInstr.wv_instr_table_set table => wv_table_set table st,
        WvInstr.wv_instr_const_i32 v => WvOutcome.wv_out_next (wv_push st (wv_make_i32 v)),
        WvInstr.wv_instr_const_i64 v => WvOutcome.wv_out_next (wv_push st (wv_make_i64 v)),
        WvInstr.wv_instr_const_f32 bits => WvOutcome.wv_out_next (wv_push st (WvVal.wv_val_f32 bits)),
        WvInstr.wv_instr_const_f64 bits => WvOutcome.wv_out_next (wv_push st (WvVal.wv_val_f64 bits)),
        WvInstr.wv_instr_load op align offset => wv_load op offset st,
        WvInstr.wv_instr_store op align offset => wv_store op offset st,
        WvInstr.wv_instr_memory_size => wv_memory_size st,
        WvInstr.wv_instr_memory_grow => wv_memory_grow st,
        WvInstr.wv_instr_prefix_fc sub a b => wv_fc sub a b st,
        WvInstr.wv_instr_ref_null r =>
            WvOutcome.wv_out_next
                (wv_push st (match r {
                    WvRefType.wv_ref_funcref => WvVal.wv_val_funcref (0i64 - 1i64),
                    WvRefType.wv_ref_externref => WvVal.wv_val_externref (0i64 - 1i64),
                })),
        WvInstr.wv_instr_ref_is_null => wv_ref_is_null st,
        WvInstr.wv_instr_ref_func idx =>
            WvOutcome.wv_out_next (wv_push st (WvVal.wv_val_funcref idx)),
        WvInstr.wv_instr_numeric op => wv_numeric op st
    }

// ── Control flow ────────────────────────────────────────────────────

def wv_block_arity (ctx : WvCallCtx) (bt : WvBlockType)
    : Pair I64 I64 :=
    match bt {
        WvBlockType.wv_bt_empty => Pair.pair 0i64 0i64,
        WvBlockType.wv_bt_val _ => Pair.pair 0i64 1i64,
        WvBlockType.wv_bt_type idx =>
            Pair.pair (WvCallCtx.type_params_at ctx idx)
                (WvCallCtx.type_results_at ctx idx),
    }

def wv_run_block (bt : WvBlockType) (body : List WvNode) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            let snap : WvStackSnap := { vals := stack } in
            match wv_block_arity ctx bt {
                Pair.pair pl0 rl0 =>
                    let params_len : I64 := pl0 in
                    let results_len : I64 := rl0 in
                    let entry : List WvVal := wv_drop snap.vals params_len in
                    match wv_eval_seq body
                        (wv_mk_exec snap.vals locals globals mem table ctx host fuel depth trail) {
                        WvOutcome.wv_out_next s => WvOutcome.wv_out_next s,
                        WvOutcome.wv_out_br d s =>
                            if I64.beq d 0i64 then
                                match s {
                                    { stack := result_stack, locals := l2, globals := g2, mem := m2,
                                        table := t2, ctx := c2, host := h2, fuel := f2, depth := d2,
                                        trail := tr2 } =>
                                        let taken : List WvVal := wv_take_prefix result_stack results_len in
                                        WvOutcome.wv_out_next
                                            (wv_mk_exec (List.append taken entry) l2 g2 m2 t2 c2 h2 f2 d2 tr2),
                                }
                            else WvOutcome.wv_out_br (I64.sub d 1i64) s,
                        WvOutcome.wv_out_ret s => WvOutcome.wv_out_ret s,
                        WvOutcome.wv_out_trap t s => WvOutcome.wv_out_trap t s,
                        WvOutcome.wv_out_exit c s => WvOutcome.wv_out_exit c s,
                        WvOutcome.wv_out_fuel s => WvOutcome.wv_out_fuel s,
                    },
            },
    }

// `#[partial]`: a wasm loop branches back to its own start, so the recursion
// rests on the control flow, not on a subterm. Every iteration executes
// instructions, and wv_step decrements the fuel budget per instruction, so
// the run is bounded by the caller's fuel.
//
// Shape constraint (codegen/src/tco.mo): the self-call must sit in the
// if-then block, NOT inside a nested match -- the self-hosted TCO pass
// rewrites a self-call into a loop only when pruning its merge phi leaves
// at least one incoming pair, and a one-arm match's merge has exactly one.
// Without the rewrite each `br 0` iteration grows the native stack by one
// frame and a long-running loop (bench spin(500000)) overflows it.
#[partial]
def wv_run_loop (lp : WvLoopSig) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            let snap : WvStackSnap := { vals := stack } in
            match wv_block_arity ctx lp.bt {
                Pair.pair pl0 _ =>
                    let params_len : I64 := pl0 in
                    let entry : List WvVal := wv_drop snap.vals params_len in
                    match wv_eval_seq lp.body
                        (wv_mk_exec snap.vals locals globals mem table ctx host fuel depth trail) {
                        WvOutcome.wv_out_next s => WvOutcome.wv_out_next s,
                        WvOutcome.wv_out_br d s =>
                            match s {
                                { stack := result_stack, locals := l2, globals := g2, mem := m2,
                                    table := t2, ctx := c2, host := h2, fuel := f2, depth := d2,
                                    trail := tr2 } =>
                                    if I64.beq d 0i64 then
                                        let taken : List WvVal := wv_take_prefix result_stack params_len in
                                        wv_run_loop lp
                                            (wv_mk_exec (List.append taken entry) l2 g2 m2 t2 c2 h2 f2 d2 tr2)
                                    else
                                        WvOutcome.wv_out_br (I64.sub d 1i64)
                                            (wv_mk_exec result_stack l2 g2 m2 t2 c2 h2 f2 d2 tr2),
                            },
                        WvOutcome.wv_out_ret s => WvOutcome.wv_out_ret s,
                        WvOutcome.wv_out_trap t s => WvOutcome.wv_out_trap t s,
                        WvOutcome.wv_out_exit c s => WvOutcome.wv_out_exit c s,
                        WvOutcome.wv_out_fuel s => WvOutcome.wv_out_fuel s,
                    },
            },
    }

// `#[partial]`: part of the instruction-walk cycle -- see wv_exec_instr.
#[partial]
def wv_run_if
    (bt : WvBlockType) (then_body : List WvNode) (else_body : List WvNode)
    (st : WvExec)
    : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons cond rest =>
                    let s2 : WvExec :=
                        wv_mk_exec rest locals globals mem table ctx host fuel depth trail in
                    if Bool.not (I64.beq (wv_as_i64 cond) 0i64) then
                        wv_run_block bt then_body s2
                    else wv_run_block bt else_body s2,
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_drop_one (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons _ rest =>
                    WvOutcome.wv_out_next
                        (wv_mk_exec rest locals globals mem table ctx host fuel depth trail),
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_br_if (d : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons cond rest =>
                    let s2 : WvExec :=
                        wv_mk_exec rest locals globals mem table ctx host fuel depth trail in
                    if Bool.not (I64.beq (wv_as_i64 cond) 0i64) then
                        WvOutcome.wv_out_br d s2
                    else WvOutcome.wv_out_next s2,
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_br_target (targets : List I64) (default_depth : I64) (idx : I64) : I64 :=
    match targets {
        List.empty => default_depth,
        List.cons t rest =>
            if I64.beq idx 0i64 then t else wv_br_target rest default_depth (I64.sub idx 1i64),
    }

def wv_br_table (targets : List I64) (default_depth : I64) (st : WvExec) : WvOutcome :=
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok pr =>
            match pr {
                Pair.pair s2 idx =>
                    let d : I64 := wv_br_target targets default_depth (wv_zext32 (wv_as_i64 idx)) in
                    WvOutcome.wv_out_br d s2,
            },
    }

// ── Locals, globals, select ─────────────────────────────────────────

def wv_local_get (idx : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            let v : WvVal := wv_nth_or locals idx (WvVal.wv_val_i32 0i64) in
            WvOutcome.wv_out_next
                (wv_mk_exec (List.cons v stack) locals globals mem table ctx host fuel depth trail),
    }

def wv_local_set (idx : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons v rest =>
                    WvOutcome.wv_out_next
                        (wv_mk_exec rest (wv_set_nth locals idx v) globals mem table ctx host fuel depth trail),
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_local_tee (idx : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
                List.cons v rest =>
                    WvOutcome.wv_out_next
                        (wv_mk_exec (List.cons v rest) (wv_set_nth locals idx v) globals mem table
                            ctx host fuel depth trail),
            },
    }

def wv_global_get (idx : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            let v : WvVal := wv_nth_or globals idx (WvVal.wv_val_i32 0i64) in
            WvOutcome.wv_out_next
                (wv_mk_exec (List.cons v stack) locals globals mem table ctx host fuel depth trail),
    }

def wv_global_set (idx : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons v rest =>
                    WvOutcome.wv_out_next
                        (wv_mk_exec rest locals (wv_set_nth globals idx v) mem table ctx host fuel depth trail),
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_select (st : WvExec) : WvOutcome :=
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok p1 =>
            match p1 {
                Pair.pair s1 cond =>
                    match wv_pop s1 {
                        Result.err ep =>
                            match ep {
                                Pair.pair e s1b => wv_trap e s1b,
                            },
                        Result.ok p2 =>
                            match p2 {
                                Pair.pair s2 b =>
                                    match wv_pop s2 {
                                        Result.err ep =>
                                            match ep {
                                                Pair.pair e s2b => wv_trap e s2b,
                                            },
                                        Result.ok p3 =>
                                            match p3 {
                                                Pair.pair s3 a =>
                                                    if Bool.not (I64.beq (wv_as_i64 cond) 0i64) then
                                                        WvOutcome.wv_out_next (wv_push s3 a)
                                                    else WvOutcome.wv_out_next (wv_push s3 b),
                                            },
                                    },
                            },
                    },
            },
    }

// ── Calls ───────────────────────────────────────────────────────────

/// The caller's return frame: exactly the fields `wv_absorb` reads back
/// (stack, locals, ctx, depth, trail). The mutable machine state (globals,
/// memory, table, host, fuel) lives solely in the callee during a call, so
/// the linear memory handle is never duplicated between two live states.
struct WvCallFrame {
    stack : List WvVal,
    locals : List WvVal,
    ctx : WvCallCtx,
    depth : I64,
    trail : List I64,
}

// A frame is immutable snapshot data (no linear handles), so sharing it is
// a pointer copy with no observable alias -- the BigNat argument.
instance Copy WvCallFrame {
    def copy (f : WvCallFrame) : Pair WvCallFrame WvCallFrame := Pair.pair f f
}

def wv_pop_args (ts : List WvValType) (st : WvExec) (acc : List WvVal)
    : Result (Pair WvTrap WvExec) (Pair WvExec (List WvVal)) :=
    match ts {
        List.empty => Result.ok (Pair.pair st acc),
        List.cons _ rest =>
            match wv_pop st {
                Result.err e => Result.err e,
                Result.ok pr =>
                    match pr {
                        Pair.pair st2 v => wv_pop_args rest st2 (List.cons v acc),
                    },
            },
    }

// `#[partial]`: the call cycle (call -> call_kind -> after_call -> eval_seq
// -> step -> exec_instr -> call) rests on wasm control flow, not on a
// subterm. It is bounded by the fuel budget (decremented per instruction)
// and by wv_max_call_depth.
#[partial]
def wv_call (idx : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            let f : WvFunc := WvCallCtx.func_at ctx idx in
            match f {
                { kind } =>
                    wv_call_kind idx kind ctx
                        (wv_mk_exec stack locals globals mem table ctx host fuel depth trail),
            },
    }

#[partial]
def wv_call_kind (idx : I64) (kind : WvFuncKind) (ctx : WvCallCtx) (st : WvExec) : WvOutcome :=
    match kind {
        WvFuncKind.wv_func_defined type_idx locals body =>
            let results_len : I64 := WvCallCtx.func_results_at ctx idx in
            let ft : WvFuncType := WvCallCtx.type_at ctx type_idx in
            match wv_pop_args ft.params st List.empty {
                Result.err ep =>
                    match ep {
                        Pair.pair e st2 => wv_trap e st2,
                    },
                Result.ok pr =>
                    match pr {
                        Pair.pair caller args =>
                            match caller {
                                { stack, locals := clocals, globals, mem, table, ctx := cctx, host,
                                    fuel, depth, trail } =>
                                    if Bool.not (I64.lt depth wv_max_call_depth) then
                                        wv_trap WvTrap.wv_trap_call_depth
                                            (wv_mk_exec stack clocals globals mem table cctx host fuel
                                                depth trail)
                                    else
                                        let frame : WvCallFrame :=
                                            { stack := stack, locals := clocals, ctx := cctx,
                                                depth := depth, trail := trail } in
                                        let callee_locals : List WvVal :=
                                            List.append args (wv_declared_locals locals) in
                                        let callee : WvExec :=
                                            wv_mk_exec List.empty callee_locals globals mem table
                                                frame.ctx host fuel (I64.add frame.depth 1i64)
                                                (List.cons idx frame.trail) in
                                        wv_after_call callee body results_len frame,
                            },
                    },
            },
        WvFuncKind.wv_func_host type_idx module_name field_name =>
            let ft : WvFuncType := WvCallCtx.type_at ctx type_idx in
            match wv_pop_args ft.params st List.empty {
                Result.err ep =>
                    match ep {
                        Pair.pair e st2 => wv_trap e st2,
                    },
                Result.ok pr =>
                    match pr {
                        Pair.pair s2 args => wv_host_apply module_name field_name args s2,
                    },
            },
    }

/// The zero values for a function's declared locals (the args are already
/// in `callee_locals` ahead of them).
def wv_declared_locals (declared : List WvValType) : List WvVal :=
    match declared {
        List.empty => List.empty,
        List.cons t rest => List.cons (wv_zero_val t) (wv_declared_locals rest),
    }

def wv_after_call
    (callee : WvExec) (body : List WvNode) (results_len : I64) (frame : WvCallFrame)
    : WvOutcome :=
    match wv_eval_seq body callee {
        WvOutcome.wv_out_next s => WvOutcome.wv_out_next (wv_return_to_caller s results_len frame),
        WvOutcome.wv_out_ret s => WvOutcome.wv_out_next (wv_return_to_caller s results_len frame),
        WvOutcome.wv_out_br _ s => WvOutcome.wv_out_next (wv_return_to_caller s results_len frame),
        WvOutcome.wv_out_trap t s => WvOutcome.wv_out_trap t (wv_absorb s frame),
        WvOutcome.wv_out_exit code s => WvOutcome.wv_out_exit code (wv_absorb s frame),
        WvOutcome.wv_out_fuel s => WvOutcome.wv_out_fuel (wv_absorb s frame),
    }

/// Carry the callee's mutable machine state back into the caller's frame.
def wv_absorb (callee : WvExec) (frame : WvCallFrame) : WvExec :=
    match callee {
        { globals, mem, table, host, fuel, .. } =>
            match frame {
                { stack, locals, ctx, depth, trail } =>
                    wv_mk_exec stack locals globals mem table ctx host fuel depth trail,
            },
    }

/// Merge the callee's machine state into the caller's frame and push the
/// call's results onto the caller's stack.
def wv_return_to_caller (callee : WvExec) (results_len : I64) (frame : WvCallFrame) : WvExec :=
    match callee {
        { stack, globals, mem, table, host, fuel, .. } =>
            match frame {
                { stack := c_stack, locals, ctx, depth, trail } =>
                    let results : List WvVal := List.reverse (wv_take_prefix stack results_len) in
                    wv_push_all results
                        (wv_mk_exec c_stack locals globals mem table ctx host fuel depth trail),
            },
    }

// `#[partial]`: part of the call cycle -- see wv_call.
#[partial]
def wv_call_indirect (type_idx : I64) (table_idx : I64) (st : WvExec) : WvOutcome :=
    let _t : I64 := table_idx in
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok pr =>
            match pr {
                Pair.pair s2 idxv =>
                    match s2 {
                        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
                            match table {
                                Option.none =>
                                    wv_trap WvTrap.wv_trap_undefined_element
                                        (wv_mk_exec stack locals globals mem Option.none ctx host fuel
                                            depth trail),
                                Option.some tbl0 =>
                                    let tbl : WvTable := tbl0 in
                                    let elems : Array I64 := tbl.elems in
                                    let s3 : WvExec :=
                                        wv_mk_exec stack locals globals mem (Option.some tbl) ctx host
                                            fuel depth trail in
                                    let i : I64 := wv_zext32 (wv_as_i64 idxv) in
                                    if Bool.not (I64.lt i (Array.length elems)) then
                                        wv_trap WvTrap.wv_trap_undefined_element s3
                                    else
                                        let f : I64 := Array.get_or elems i (0i64 - 1i64) in
                                        if I64.lt f 0i64 then
                                            wv_trap WvTrap.wv_trap_undefined_element s3
                                        else wv_call_type_checked f type_idx s3,
                            },
                    },
            },
    }

// `#[partial]`: part of the call cycle -- see wv_call.
#[partial]
def wv_call_type_checked (f : I64) (type_idx : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            let actual : I64 := WvCallCtx.func_canon_at ctx f in
            let expected : I64 := WvCallCtx.type_canon_at ctx type_idx in
            let st2 : WvExec :=
                wv_mk_exec stack locals globals mem table ctx host fuel depth trail in
            if I64.beq actual expected then wv_call f st2
            else
                let declared : I64 := WvCallCtx.func_type_id_at ctx f in
                wv_trap (WvTrap.wv_trap_indirect_at declared type_idx f) st2,
    }

// ── Memory ──────────────────────────────────────────────────────────

def wv_effective_addr (addr : WvVal) (offset : I64) : I64 :=
    I64.add (wv_zext32 (wv_as_i64 addr)) offset

def wv_load (op : I64) (offset : I64) (st : WvExec) : WvOutcome :=
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok pr =>
            match pr {
                Pair.pair s2 addr =>
                    match s2 {
                        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
                            match mem {
                                Option.none =>
                                    wv_trap WvTrap.wv_trap_oob
                                        (wv_mk_exec stack locals globals Option.none table ctx host fuel
                                            depth trail),
                                Option.some m =>
                                    let ea : I64 := wv_effective_addr addr offset in
                                    match wv_load_size op {
                                        Pair.pair len0 signed =>
                                            let len : I64 := len0 in
                                            let _s : Bool := signed in
                                            match wv_mem_in_bounds_own m ea len {
                                                Pair.pair inb m2 =>
                                                    if Bool.not inb then
                                                        wv_trap WvTrap.wv_trap_oob
                                                            (wv_mk_exec stack locals globals
                                                                (Option.some m2) table ctx host fuel depth trail)
                                                    else
                                                        match wv_mem_load m2 ea len {
                                                            Pair.pair raw m3 =>
                                                                let value : WvVal :=
                                                                    wv_load_value op raw len in
                                                                WvOutcome.wv_out_next
                                                                    (wv_mk_exec (List.cons value stack)
                                                                        locals globals (Option.some m3) table
                                                                        ctx host fuel depth trail),
                                                        },
                                            },
                                    },
                            },
                    },
            },
    }

def wv_load_size (op : I64) : Pair I64 Bool :=
    if I64.beq op 0x28i64 then Pair.pair 4i64 false
    else if I64.beq op 0x29i64 then Pair.pair 8i64 false
    else if I64.beq op 0x2Ai64 then Pair.pair 4i64 false
    else if I64.beq op 0x2Bi64 then Pair.pair 8i64 false
    else if I64.beq op 0x2Ci64 then Pair.pair 1i64 true
    else if I64.beq op 0x2Di64 then Pair.pair 1i64 false
    else if I64.beq op 0x2Ei64 then Pair.pair 2i64 true
    else if I64.beq op 0x2Fi64 then Pair.pair 2i64 false
    else if I64.beq op 0x30i64 then Pair.pair 1i64 true
    else if I64.beq op 0x31i64 then Pair.pair 1i64 false
    else if I64.beq op 0x32i64 then Pair.pair 2i64 true
    else if I64.beq op 0x33i64 then Pair.pair 2i64 false
    else if I64.beq op 0x34i64 then Pair.pair 4i64 true
    else Pair.pair 4i64 false

def wv_sign_extend (raw : I64) (len : I64) : I64 :=
    if I64.beq len 1i64 then wv_sext8 raw
    else if I64.beq len 2i64 then wv_sext16 raw
    else if I64.beq len 4i64 then wv_sext32 raw
    else raw

/// The value a load produces, by opcode: i64/f32/f64 results and the
/// sign-extending partial loads, not just an i32 lane.
def wv_load_value (op : I64) (raw : I64) (len : I64) : WvVal :=
    if I64.beq op 0x2Ai64 then WvVal.wv_val_f32 (I64.to_u32 raw)
    else if I64.beq op 0x2Bi64 then WvVal.wv_val_f64 raw
    else if I64.beq op 0x29i64 then wv_make_i64 raw
    else if Bool.and (Bool.not (I64.lt op 0x30i64)) (Bool.not (I64.gt op 0x35i64)) then
        if Bool.or (I64.beq op 0x30i64) (Bool.or (I64.beq op 0x32i64) (I64.beq op 0x34i64)) then
            wv_make_i64 (wv_sign_extend raw len)
        else wv_make_i64 raw
    else if Bool.or (I64.beq op 0x2Ci64) (I64.beq op 0x2Ei64) then
        wv_make_i32 (wv_sign_extend raw len)
    else wv_make_i32 raw

def wv_sext8 (x : I64) : I64 := I64.shr (I64.shl x 56i64) 56i64

def wv_sext16 (x : I64) : I64 := I64.shr (I64.shl x 48i64) 48i64

def wv_store (op : I64) (offset : I64) (st : WvExec) : WvOutcome :=
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok p1 =>
            match p1 {
                Pair.pair s1 value =>
                    match wv_pop s1 {
                        Result.err ep =>
                            match ep {
                                Pair.pair e s1b => wv_trap e s1b,
                            },
                        Result.ok p2 =>
                            match p2 {
                                Pair.pair s2 addr =>
                                    match s2 {
                                        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
                                            match mem {
                                                Option.none =>
                                                    wv_trap WvTrap.wv_trap_oob
                                                        (wv_mk_exec stack locals globals Option.none table
                                                            ctx host fuel depth trail),
                                                Option.some m =>
                                                    let ea : I64 := wv_effective_addr addr offset in
                                                    let len : I64 := wv_store_size op in
                                                    let raw : I64 :=
                                                        match value {
                                                            WvVal.wv_val_f32 bits => U32.to_i64 bits,
                                                            WvVal.wv_val_f64 bits => bits,
                                                            WvVal.wv_val_i32 x => x,
                                                            WvVal.wv_val_i64 x => x,
                                                            WvVal.wv_val_funcref x => x,
                                                            WvVal.wv_val_externref x => x,
                                                        } in
                                                    match wv_mem_in_bounds_own m ea len {
                                                        Pair.pair inb m2 =>
                                                            if Bool.not inb then
                                                                wv_trap WvTrap.wv_trap_oob
                                                                    (wv_mk_exec stack locals globals
                                                                        (Option.some m2) table ctx host fuel
                                                                        depth trail)
                                                            else
                                                                let m3 : WvMem := wv_mem_store m2 ea len raw in
                                                                WvOutcome.wv_out_next
                                                                    (wv_mk_exec stack locals globals
                                                                        (Option.some m3) table ctx host fuel
                                                                        depth trail),
                                                    },
                                            },
                                    },
                            },
                    },
            },
    }

def wv_store_size (op : I64) : I64 :=
    if I64.beq op 0x36i64 then 4i64
    else if I64.beq op 0x37i64 then 8i64
    else if I64.beq op 0x38i64 then 4i64
    else if I64.beq op 0x39i64 then 8i64
    else if I64.beq op 0x3Ai64 then 1i64
    else if I64.beq op 0x3Bi64 then 2i64
    else if I64.beq op 0x3Ci64 then 1i64
    else if I64.beq op 0x3Di64 then 2i64
    else 4i64

def wv_memory_size (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match mem {
                Option.none =>
                    wv_trap WvTrap.wv_trap_oob
                        (wv_mk_exec stack locals globals Option.none table ctx host fuel depth trail),
                Option.some m =>
                    match m {
                        { buf, page_count, max_pages } =>
                            let m2 : WvMem :=
                                { buf := buf, page_count := page_count, max_pages := max_pages } in
                            WvOutcome.wv_out_next
                                (wv_mk_exec (List.cons (wv_make_i32 page_count) stack) locals globals
                                    (Option.some m2) table ctx host fuel depth trail),
                    },
            },
    }

def wv_memory_grow (st : WvExec) : WvOutcome :=
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok pr =>
            match pr {
                Pair.pair s2 delta =>
                    match s2 {
                        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
                            match mem {
                                Option.none =>
                                    wv_trap WvTrap.wv_trap_oob
                                        (wv_mk_exec stack locals globals Option.none table ctx host fuel
                                            depth trail),
                                Option.some m =>
                                    match wv_mem_grow m (wv_zext32 (wv_as_i64 delta)) {
                                        Pair.pair m2 old =>
                                            WvOutcome.wv_out_next
                                                (wv_mk_exec (List.cons (wv_make_i32 old) stack) locals
                                                    globals (Option.some m2) table ctx host fuel depth trail),
                                    },
                            },
                    },
            },
    }

// ── 0xFC family ─────────────────────────────────────────────────────

def wv_fc (sub : I64) (a : I64) (b : I64) (st : WvExec) : WvOutcome :=
    if I64.beq sub 10i64 then wv_memory_copy st
    else if I64.beq sub 11i64 then wv_memory_fill st
    else
        let _a : I64 := a in
        let _b : I64 := b in
        wv_trap WvTrap.wv_trap_unsupported st

def wv_memory_copy (st : WvExec) : WvOutcome :=
    match wv_pop_n st 3i64 List.empty {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok pr =>
            match pr {
                Pair.pair s2 rev =>
                    match rev {
                        List.cons dst_v r1 =>
                            match r1 {
                                List.cons src_v r2 =>
                                    match r2 {
                                        List.cons len_v _ => wv_do_memory_copy s2 dst_v src_v len_v,
                                        List.empty => wv_trap WvTrap.wv_trap_unsupported s2,
                                    },
                                List.empty => wv_trap WvTrap.wv_trap_unsupported s2,
                            },
                        List.empty => wv_trap WvTrap.wv_trap_unsupported s2,
                    },
            },
    }

def wv_do_memory_copy (s2 : WvExec) (dst_v : WvVal) (src_v : WvVal) (len_v : WvVal)
    : WvOutcome :=
    match s2 {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match mem {
                Option.none =>
                    wv_trap WvTrap.wv_trap_oob
                        (wv_mk_exec stack locals globals Option.none table ctx host fuel depth trail),
                Option.some m =>
                    let len : I64 := wv_zext32 (wv_as_i64 len_v) in
                    let src : I64 := wv_zext32 (wv_as_i64 src_v) in
                    let dst : I64 := wv_zext32 (wv_as_i64 dst_v) in
                    match wv_mem_in_bounds_own m src len {
                        Pair.pair inb1 m2 =>
                            if Bool.not inb1 then
                                wv_trap WvTrap.wv_trap_oob
                                    (wv_mk_exec stack locals globals (Option.some m2) table ctx host fuel
                                        depth trail)
                            else
                                match wv_mem_in_bounds_own m2 dst len {
                                    Pair.pair inb2 m3 =>
                                        if Bool.not inb2 then
                                            wv_trap WvTrap.wv_trap_oob
                                                (wv_mk_exec stack locals globals (Option.some m3) table ctx
                                                    host fuel depth trail)
                                        else
                                            let m4 : WvMem := wv_mem_copy m3 dst src len in
                                            WvOutcome.wv_out_next
                                                (wv_mk_exec stack locals globals (Option.some m4) table ctx
                                                    host fuel depth trail),
                                },
                    },
            },
    }

def wv_memory_fill (st : WvExec) : WvOutcome :=
    match wv_pop_n st 3i64 List.empty {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok pr =>
            match pr {
                Pair.pair s2 rev =>
                    match rev {
                        List.cons dst_v r1 =>
                            match r1 {
                                List.cons val_v r2 =>
                                    match r2 {
                                        List.cons len_v _ => wv_do_memory_fill s2 dst_v val_v len_v,
                                        List.empty => wv_trap WvTrap.wv_trap_unsupported s2,
                                    },
                                List.empty => wv_trap WvTrap.wv_trap_unsupported s2,
                            },
                        List.empty => wv_trap WvTrap.wv_trap_unsupported s2,
                    },
            },
    }

def wv_do_memory_fill (s2 : WvExec) (dst_v : WvVal) (val_v : WvVal) (len_v : WvVal)
    : WvOutcome :=
    match s2 {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match mem {
                Option.none =>
                    wv_trap WvTrap.wv_trap_oob
                        (wv_mk_exec stack locals globals Option.none table ctx host fuel depth trail),
                Option.some m =>
                    let len : I64 := wv_zext32 (wv_as_i64 len_v) in
                    let dst : I64 := wv_zext32 (wv_as_i64 dst_v) in
                    match wv_mem_in_bounds_own m dst len {
                        Pair.pair inb m2 =>
                            if Bool.not inb then
                                wv_trap WvTrap.wv_trap_oob
                                    (wv_mk_exec stack locals globals (Option.some m2) table ctx host fuel
                                        depth trail)
                            else
                                let m3 : WvMem := wv_mem_fill m2 dst (wv_as_i64 val_v) len in
                                WvOutcome.wv_out_next
                                    (wv_mk_exec stack locals globals (Option.some m3) table ctx host fuel
                                        depth trail),
                    },
            },
    }

// ── Refs and tables ─────────────────────────────────────────────────

def wv_ref_is_null (st : WvExec) : WvOutcome :=
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok pr =>
            match pr {
                Pair.pair s2 v =>
                    let null : Bool :=
                        match v {
                            WvVal.wv_val_funcref idx => I64.lt idx 0i64,
                            WvVal.wv_val_externref idx => I64.lt idx 0i64,
                            _ => false,
                        } in
                    WvOutcome.wv_out_next
                        (wv_push s2 (wv_make_i32 (if null then 1i64 else 0i64))),
            },
    }

def wv_table_get (table_idx : I64) (st : WvExec) : WvOutcome :=
    let _t : I64 := table_idx in
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok pr =>
            match pr {
                Pair.pair s2 idxv =>
                    match s2 {
                        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
                            match table {
                                Option.none =>
                                    wv_trap WvTrap.wv_trap_oob
                                        (wv_mk_exec stack locals globals mem Option.none ctx host fuel
                                            depth trail),
                                Option.some tbl0 =>
                                    let tbl : WvTable := tbl0 in
                                    let elems : Array I64 := tbl.elems in
                                    let s3 : WvExec :=
                                        wv_mk_exec stack locals globals mem (Option.some tbl) ctx host
                                            fuel depth trail in
                                    let i : I64 := wv_zext32 (wv_as_i64 idxv) in
                                    if Bool.and (Bool.not (I64.lt i 0i64))
                                        (I64.lt i (Array.length elems)) then
                                        WvOutcome.wv_out_next
                                            (wv_push s3 (WvVal.wv_val_funcref
                                                (Array.get_or elems i (0i64 - 1i64))))
                                    else wv_trap WvTrap.wv_trap_oob s3,
                            },
                    },
            },
    }

def wv_table_set (table_idx : I64) (st : WvExec) : WvOutcome :=
    let _t : I64 := table_idx in
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok p1 =>
            match p1 {
                Pair.pair s1 v =>
                    match wv_pop s1 {
                        Result.err ep =>
                            match ep {
                                Pair.pair e s1b => wv_trap e s1b,
                            },
                        Result.ok p2 =>
                            match p2 {
                                Pair.pair s2 idxv =>
                                    match s2 {
                                        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
                                            match table {
                                                Option.none =>
                                                    wv_trap WvTrap.wv_trap_oob
                                                        (wv_mk_exec stack locals globals mem Option.none ctx
                                                            host fuel depth trail),
                                                Option.some tbl0 =>
                                                    let tbl : WvTable := tbl0 in
                                                    let elems : Array I64 := tbl.elems in
                                                    let i : I64 := wv_zext32 (wv_as_i64 idxv) in
                                                    if Bool.and (Bool.not (I64.lt i 0i64))
                                                        (I64.lt i (Array.length elems)) then
                                                        let tbl2 : WvTable :=
                                                            { elem := tbl.elem,
                                                                elems := Array.set elems i (wv_as_i64 v),
                                                                max := tbl.max } in
                                                        WvOutcome.wv_out_next
                                                            (wv_mk_exec stack locals globals mem
                                                                (Option.some tbl2) ctx host fuel depth trail)
                                                    else
                                                        wv_trap WvTrap.wv_trap_oob
                                                            (wv_mk_exec stack locals globals mem
                                                                (Option.some tbl) ctx host fuel depth trail),
                                            },
                                    },
                            },
                    },
            },
    }

// ── Numeric ─────────────────────────────────────────────────────────

def wv_numeric (op : I64) (st : WvExec) : WvOutcome :=
    if I64.beq op 0x45i64 then wv_test_i32 st
    else if Bool.and (Bool.not (I64.lt op 0x46i64)) (Bool.not (I64.gt op 0x4Fi64)) then
        wv_relop op st
    else if I64.beq op 0x50i64 then wv_test_i64 st
    else if Bool.and (Bool.not (I64.lt op 0x51i64)) (Bool.not (I64.gt op 0x5Ai64)) then
        wv_relop_i64 op st
    else if Bool.and (Bool.not (I64.lt op 0x67i64)) (Bool.not (I64.gt op 0x69i64)) then
        wv_unop_i32 op st
    else if Bool.and (Bool.not (I64.lt op 0x6Ai64)) (Bool.not (I64.gt op 0x78i64)) then
        wv_binop_i32 op st
    else if Bool.and (Bool.not (I64.lt op 0x79i64)) (Bool.not (I64.gt op 0x7Bi64)) then
        wv_unop_i64 op st
    else if Bool.and (Bool.not (I64.lt op 0x7Ci64)) (Bool.not (I64.gt op 0x8Ai64)) then
        wv_binop_i64 op st
    else if I64.beq op 0xA7i64 then wv_wrap_i64 st
    else if Bool.and (Bool.not (I64.lt op 0xACi64)) (Bool.not (I64.gt op 0xADi64)) then
        wv_extend_i32 op st
    else if Bool.and (Bool.not (I64.lt op 0xC0i64)) (Bool.not (I64.gt op 0xC1i64)) then
        wv_signext_i32 op st
    else if Bool.and (Bool.not (I64.lt op 0xC2i64)) (Bool.not (I64.gt op 0xC4i64)) then
        wv_signext_i64 op st
    else wv_trap WvTrap.wv_trap_unsupported st

def wv_test_i32 (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons a rest =>
                    let av : I64 := wv_as_i64 a in
                    let v : I64 :=
                        if I64.beq (wv_zext32 av) 0i64 then 1i64 else 0i64 in
                    WvOutcome.wv_out_next
                        (wv_mk_exec (List.cons (wv_make_i32 v) rest) locals globals mem table ctx host
                            fuel depth trail),
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_test_i64 (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons a rest =>
                    let av : I64 := wv_as_i64 a in
                    let v : I64 := if I64.beq av 0i64 then 1i64 else 0i64 in
                    WvOutcome.wv_out_next
                        (wv_mk_exec (List.cons (wv_make_i32 v) rest) locals globals mem table ctx host
                            fuel depth trail),
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_apply1
    (st : WvExec) (f : I64 -> I64) (make : I64 -> WvVal)
    : WvOutcome :=
    match wv_pop st {
        Result.err ep =>
            match ep {
                Pair.pair e st2 => wv_trap e st2,
            },
        Result.ok pr =>
            match pr {
                Pair.pair s2 v => WvOutcome.wv_out_next (wv_push s2 (make (f (wv_as_i64 v)))),
            },
    }

def wv_cmp (a : I64) (b : I64) (c : Bool) : I64 := if c then 1i64 else 0i64

def wv_relop (op : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons b more =>
                    match more {
                        List.cons a rest =>
                            let av : I64 := wv_as_i64 a in
                            let bv : I64 := wv_as_i64 b in
                            let v : I64 := wv_rel_i32 op av bv in
                            WvOutcome.wv_out_next
                                (wv_mk_exec (List.cons (wv_make_i32 v) rest) locals globals mem table ctx
                                    host fuel depth trail),
                        List.empty =>
                            wv_trap WvTrap.wv_trap_unsupported
                                (wv_mk_exec (List.cons b List.empty) locals globals mem table ctx host fuel
                                    depth trail),
                    },
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_relop_i64 (op : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons b more =>
                    match more {
                        List.cons a rest =>
                            let av : I64 := wv_as_i64 a in
                            let bv : I64 := wv_as_i64 b in
                            let v : I64 := wv_rel_i64 op av bv in
                            WvOutcome.wv_out_next
                                (wv_mk_exec (List.cons (wv_make_i32 v) rest) locals globals mem table ctx
                                    host fuel depth trail),
                        List.empty =>
                            wv_trap WvTrap.wv_trap_unsupported
                                (wv_mk_exec (List.cons b List.empty) locals globals mem table ctx host fuel
                                    depth trail),
                    },
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_rel_i32 (op : I64) (a : I64) (b : I64) : I64 :=
    let x : I64 := wv_sext32 a in
    let y : I64 := wv_sext32 b in
    let ux : I64 := wv_zext32 a in
    let uy : I64 := wv_zext32 b in
    if I64.beq op 0x46i64 then wv_cmp x y (I64.beq x y)
    else if I64.beq op 0x47i64 then wv_cmp x y (Bool.not (I64.beq x y))
    else if I64.beq op 0x48i64 then wv_cmp x y (I64.lt x y)
    else if I64.beq op 0x49i64 then wv_cmp x y (I64.lt ux uy)
    else if I64.beq op 0x4Ai64 then wv_cmp x y (I64.gt x y)
    else if I64.beq op 0x4Bi64 then wv_cmp x y (I64.gt ux uy)
    else if I64.beq op 0x4Ci64 then wv_cmp x y (Bool.not (I64.gt x y))
    else if I64.beq op 0x4Di64 then wv_cmp x y (Bool.not (I64.gt ux uy))
    else if I64.beq op 0x4Ei64 then wv_cmp x y (Bool.not (I64.lt x y))
    else wv_cmp x y (Bool.not (I64.lt ux uy))

def wv_rel_i64 (op : I64) (a : I64) (b : I64) : I64 :=
    let ua : U64 := I64.to_u64 a in
    let ub : U64 := I64.to_u64 b in
    if I64.beq op 0x51i64 then wv_cmp a b (I64.beq a b)
    else if I64.beq op 0x52i64 then wv_cmp a b (Bool.not (I64.beq a b))
    else if I64.beq op 0x53i64 then wv_cmp a b (I64.lt a b)
    else if I64.beq op 0x54i64 then wv_cmp a b (U64.lt ua ub)
    else if I64.beq op 0x55i64 then wv_cmp a b (I64.gt a b)
    else if I64.beq op 0x56i64 then wv_cmp a b (U64.gt ua ub)
    else if I64.beq op 0x57i64 then wv_cmp a b (Bool.not (I64.gt a b))
    else if I64.beq op 0x58i64 then wv_cmp a b (Bool.not (U64.gt ua ub))
    else if I64.beq op 0x59i64 then wv_cmp a b (Bool.not (I64.lt a b))
    else wv_cmp a b (Bool.not (U64.lt ua ub))

def wv_unop_i32 (op : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons a rest =>
                    let av : I64 := wv_as_i64 a in
                    let v : I64 := wv_un_i32 op av in
                    WvOutcome.wv_out_next
                        (wv_mk_exec (List.cons (wv_make_i32 v) rest) locals globals mem table ctx host fuel
                            depth trail),
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_unop_i64 (op : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons a rest =>
                    let av : I64 := wv_as_i64 a in
                    let v : I64 := wv_un_i64 op av in
                    WvOutcome.wv_out_next
                        (wv_mk_exec (List.cons (wv_make_i64 v) rest) locals globals mem table ctx host fuel
                            depth trail),
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

// `#[partial]`: a bit-counter loop over an I64 -- the index is a computed
// counter, so no subterm states the descent. Bounded by `limit` (32 or 64).
#[partial]
def wv_count_bits (x : I64) (limit : I64) (bit : I64) (acc : I64) (i : I64) : I64 :=
    if Bool.not (I64.lt i limit) then acc
    else
        let on : Bool := Bool.not (I64.beq (I64.and (I64.shr x i) (I64.shl 1i64 bit)) 0i64) in
        wv_count_bits x limit bit (if on then I64.add acc 1i64 else acc) (I64.add i 1i64)

def wv_un_i32 (op : I64) (a : I64) : I64 :=
    let x : I64 := wv_zext32 a in
    if I64.beq op 0x67i64 then wv_clz x 32i64 31i64 0i64
    else if I64.beq op 0x68i64 then wv_ctz x 32i64 0i64
    else wv_count_bits x 32i64 0i64 0i64 0i64

def wv_un_i64 (op : I64) (a : I64) : I64 :=
    if I64.beq op 0x79i64 then wv_clz a 64i64 63i64 0i64
    else if I64.beq op 0x7Ai64 then wv_ctz a 64i64 0i64
    else wv_count_bits a 64i64 0i64 0i64 0i64

// `#[partial]`: counts down an I64 index -- a computed counter, no subterm
// states the descent. Bounded by `width` (32 or 64).
#[partial]
def wv_clz (x : I64) (width : I64) (i : I64) (acc : I64) : I64 :=
    if I64.lt i 0i64 then width
    else if Bool.not (I64.beq (I64.and (I64.shr x i) 1i64) 0i64) then
        I64.sub (I64.sub width 1i64) i
    else wv_clz x width (I64.sub i 1i64) acc

// `#[partial]`: counts up an I64 index -- see wv_clz.
#[partial]
def wv_ctz (x : I64) (width : I64) (i : I64) : I64 :=
    if Bool.not (I64.lt i width) then width
    else if Bool.not (I64.beq (I64.and (I64.shr x i) 1i64) 0i64) then i
    else wv_ctz x width (I64.add i 1i64)

def wv_binop_i32 (op : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons b more =>
                    match more {
                        List.cons a rest =>
                            let av : I64 := wv_as_i64 a in
                            let bv : I64 := wv_as_i64 b in
                            match wv_bin_i32 op av bv {
                                Result.ok v =>
                                    WvOutcome.wv_out_next
                                        (wv_mk_exec (List.cons (wv_make_i32 v) rest) locals globals mem table
                                            ctx host fuel depth trail),
                                Result.err e =>
                                    wv_trap e
                                        (wv_mk_exec (List.cons b (List.cons a rest)) locals globals mem table
                                            ctx host fuel depth trail),
                            },
                        List.empty =>
                            wv_trap WvTrap.wv_trap_unsupported
                                (wv_mk_exec (List.cons b List.empty) locals globals mem table ctx host fuel
                                    depth trail),
                    },
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_binop_i64 (op : I64) (st : WvExec) : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match stack {
                List.cons b more =>
                    match more {
                        List.cons a rest =>
                            let av : I64 := wv_as_i64 a in
                            let bv : I64 := wv_as_i64 b in
                            match wv_bin_i64 op av bv {
                                Result.ok v =>
                                    WvOutcome.wv_out_next
                                        (wv_mk_exec (List.cons (wv_make_i64 v) rest) locals globals mem table
                                            ctx host fuel depth trail),
                                Result.err e =>
                                    wv_trap e
                                        (wv_mk_exec (List.cons b (List.cons a rest)) locals globals mem table
                                            ctx host fuel depth trail),
                            },
                        List.empty =>
                            wv_trap WvTrap.wv_trap_unsupported
                                (wv_mk_exec (List.cons b List.empty) locals globals mem table ctx host fuel
                                    depth trail),
                    },
                List.empty =>
                    wv_trap WvTrap.wv_trap_unsupported
                        (wv_mk_exec List.empty locals globals mem table ctx host fuel depth trail),
            },
    }

def wv_bin_i32 (op : I64) (a : I64) (b : I64) : Result WvTrap I64 :=
    if I64.beq op 0x6Ai64 then Result.ok (I64.add a b)
    else if I64.beq op 0x6Bi64 then Result.ok (I64.sub a b)
    else if I64.beq op 0x6Ci64 then Result.ok (I64.mul a b)
    else if I64.beq op 0x6Di64 then wv_div_s32 a b
    else if I64.beq op 0x6Ei64 then wv_div_u32 a b
    else if I64.beq op 0x6Fi64 then wv_rem_s32 a b
    else if I64.beq op 0x70i64 then wv_rem_u32 a b
    else if I64.beq op 0x71i64 then Result.ok (I64.and a b)
    else if I64.beq op 0x72i64 then Result.ok (I64.or a b)
    else if I64.beq op 0x73i64 then Result.ok (I64.xor a b)
    else if I64.beq op 0x74i64 then Result.ok (I64.shl a (wv_shift_count b 31i64))
    else if I64.beq op 0x75i64 then Result.ok (I64.shr (wv_sext32 a) (wv_shift_count b 31i64))
    else if I64.beq op 0x76i64 then Result.ok (I64.shr (wv_zext32 a) (wv_shift_count b 31i64))
    else if I64.beq op 0x77i64 then Result.ok (wv_rotl32 a b)
    else Result.ok (wv_rotr32 a b)

def wv_i32_min : I64 := 0i64 - 2147483648i64

def wv_div_s32 (a : I64) (b : I64) : Result WvTrap I64 :=
    let x : I64 := wv_sext32 a in
    let y : I64 := wv_sext32 b in
    if I64.beq y 0i64 then Result.err WvTrap.wv_trap_div_zero
    else if Bool.and (I64.beq x wv_i32_min) (I64.beq y (0i64 - 1i64)) then
        Result.err WvTrap.wv_trap_int_overflow
    else Result.ok (wv_sext32 (I64.div x y))

def wv_div_u32 (a : I64) (b : I64) : Result WvTrap I64 :=
    if I64.beq (wv_zext32 b) 0i64 then Result.err WvTrap.wv_trap_div_zero
    else Result.ok (wv_sext32 (I64.div (wv_zext32 a) (wv_zext32 b)))

def wv_rem_s32 (a : I64) (b : I64) : Result WvTrap I64 :=
    let x : I64 := wv_sext32 a in
    let y : I64 := wv_sext32 b in
    if I64.beq y 0i64 then Result.err WvTrap.wv_trap_div_zero
    else if Bool.and (I64.beq x wv_i32_min) (I64.beq y (0i64 - 1i64)) then
        Result.ok 0i64
    else Result.ok (wv_sext32 (I64.rem x y))

def wv_rem_u32 (a : I64) (b : I64) : Result WvTrap I64 :=
    if I64.beq (wv_zext32 b) 0i64 then Result.err WvTrap.wv_trap_div_zero
    else Result.ok (wv_sext32 (I64.rem (wv_zext32 a) (wv_zext32 b)))

def wv_div_s64 (a : I64) (b : I64) : Result WvTrap I64 :=
    if I64.beq b 0i64 then Result.err WvTrap.wv_trap_div_zero
    else if Bool.and (I64.beq a wv_i64_min) (I64.beq b (0i64 - 1i64)) then
        Result.err WvTrap.wv_trap_int_overflow
    else Result.ok (I64.div a b)

def wv_div_u64 (a : I64) (b : I64) : Result WvTrap I64 :=
    if I64.beq b 0i64 then Result.err WvTrap.wv_trap_div_zero
    else Result.ok (U64.to_i64 (U64.div (I64.to_u64 a) (I64.to_u64 b)))

def wv_rem_s64 (a : I64) (b : I64) : Result WvTrap I64 :=
    if I64.beq b 0i64 then Result.err WvTrap.wv_trap_div_zero
    else if Bool.and (I64.beq a wv_i64_min) (I64.beq b (0i64 - 1i64)) then
        Result.ok 0i64
    else Result.ok (I64.rem a b)

def wv_rem_u64 (a : I64) (b : I64) : Result WvTrap I64 :=
    if I64.beq b 0i64 then Result.err WvTrap.wv_trap_div_zero
    else Result.ok (U64.to_i64 (U64.mod (I64.to_u64 a) (I64.to_u64 b)))

def wv_rotl32 (a : I64) (b : I64) : I64 :=
    let n : I64 := wv_shift_count b 31i64 in
    let x : I64 := wv_zext32 a in
    I64.or (I64.shl x n) (I64.shr x (I64.sub 32i64 n))

def wv_rotr32 (a : I64) (b : I64) : I64 :=
    let n : I64 := wv_shift_count b 31i64 in
    let x : I64 := wv_zext32 a in
    I64.or (I64.shr x n) (I64.shl x (I64.sub 32i64 n))

def wv_bin_i64 (op : I64) (a : I64) (b : I64) : Result WvTrap I64 :=
    if I64.beq op 0x7Ci64 then Result.ok (I64.add a b)
    else if I64.beq op 0x7Di64 then Result.ok (I64.sub a b)
    else if I64.beq op 0x7Ei64 then Result.ok (I64.mul a b)
    else if I64.beq op 0x7Fi64 then wv_div_s64 a b
    else if I64.beq op 0x80i64 then wv_div_u64 a b
    else if I64.beq op 0x81i64 then wv_rem_s64 a b
    else if I64.beq op 0x82i64 then wv_rem_u64 a b
    else if I64.beq op 0x83i64 then Result.ok (I64.and a b)
    else if I64.beq op 0x84i64 then Result.ok (I64.or a b)
    else if I64.beq op 0x85i64 then Result.ok (I64.xor a b)
    else if I64.beq op 0x86i64 then Result.ok (I64.shl a (wv_shift_count b 63i64))
    else if I64.beq op 0x87i64 then Result.ok (I64.shr a (wv_shift_count b 63i64))
    else if I64.beq op 0x88i64 then
        Result.ok (U64.to_i64 (U64.shr (I64.to_u64 a) (I64.to_u64 (wv_shift_count b 63i64))))
    else if I64.beq op 0x89i64 then Result.ok (wv_rotl64 a b)
    else Result.ok (wv_rotr64 a b)

/// Unsigned division is performed on non-negative I64 payloads: masking to
/// 63 bits would be wrong, so reuse `U64.div` and convert back.
def wv_u64_of (x : I64) : I64 := U64.to_i64 (I64.to_u64 x)

def wv_rotl64 (a : I64) (b : I64) : I64 :=
    let n : I64 := wv_shift_count b 63i64 in
    let x : U64 := I64.to_u64 a in
    U64.to_i64
        (U64.or (U64.shl x (I64.to_u64 n))
            (U64.shr x (I64.to_u64 (I64.sub 64i64 n))))

def wv_rotr64 (a : I64) (b : I64) : I64 :=
    let n : I64 := wv_shift_count b 63i64 in
    let x : U64 := I64.to_u64 a in
    U64.to_i64
        (U64.or (U64.shr x (I64.to_u64 n))
            (U64.shl x (I64.to_u64 (I64.sub 64i64 n))))

def wv_wrap_i64 (st : WvExec) : WvOutcome :=
    wv_apply1 st (fn (a : I64) => a) wv_make_i32

def wv_extend_i32 (op : I64) (st : WvExec) : WvOutcome :=
    if I64.beq op 0xACi64 then
        wv_apply1 st (fn (a : I64) => wv_sext32 a) wv_make_i64
    else wv_apply1 st (fn (a : I64) => wv_zext32 a) wv_make_i64

def wv_signext_i32 (op : I64) (st : WvExec) : WvOutcome :=
    wv_apply1 st
        (fn (a : I64) => if I64.beq op 0xC0i64 then wv_sext8 a else wv_sext16 a)
        wv_make_i32

def wv_signext_i64 (op : I64) (st : WvExec) : WvOutcome :=
    wv_apply1 st
        (fn (a : I64) =>
            if I64.beq op 0xC2i64 then wv_sext8 a
            else if I64.beq op 0xC3i64 then wv_sext16 a
            else wv_sext32 a)
        wv_make_i64

// ── Host calls (buffered) ───────────────────────────────────────────

def wv_arg (args : List WvVal) (i : I64) : I64 :=
    match wv_nth args i {
        Option.none => 0i64,
        Option.some v => wv_as_i64 v,
    }

// `#[partial]`: threads the linear memory handle through a byte-counter loop
// the index is a computed I64 counter, so no subterm states the descent.
// Bounded by `n`.
#[partial]
def wv_host_read_bytes (m : WvMem) (ptr : I64) (n : I64) (i : I64) (acc : List U8)
    : Pair WvMem (List U8) :=
    if Bool.not (I64.lt i n) then Pair.pair m (List.reverse acc)
    else
        match wv_mem_load_byte m (I64.add ptr i) {
            Pair.pair b m2 =>
                wv_host_read_bytes m2 ptr n (I64.add i 1i64) (List.cons b acc),
        }

def wv_host_write_bytes (bytes : List U8) (m : WvMem) (ptr : I64) (i : I64) : WvMem :=
    match bytes {
        List.empty => m,
        List.cons b rest =>
            wv_host_write_bytes rest (wv_mem_store_byte m (I64.add ptr i) b) ptr (I64.add i 1i64),
    }

// `#[partial]`: threads the linear memory handle through an iovec-counter
// loop -- computed I64 counter, no subterm states the descent. Bounded by
// `count`.
#[partial]
def wv_host_gather
    (m : WvMem) (iovs : I64) (count : I64) (i : I64) (acc : List U8)
    : Pair WvMem (List U8) :=
    if Bool.not (I64.lt i count) then Pair.pair m (List.reverse acc)
    else
        match wv_mem_load m (I64.add iovs (I64.mul i 8i64)) 4i64 {
            Pair.pair p m1 =>
                match wv_mem_load m1 (I64.add (I64.add iovs (I64.mul i 8i64)) 4i64) 4i64 {
                    Pair.pair n m2 =>
                        match wv_host_read_bytes m2 p n 0i64 List.empty {
                            Pair.pair m3 bytes =>
                                wv_host_gather m3 iovs count (I64.add i 1i64)
                                    (List.append (List.reverse bytes) acc),
                        },
                },
        }

def wv_host_stdout (host : WvHostModel) (bytes : List U8) : WvHostModel :=
    match host {
        { stdout, stderr, stdin, stdin_pos, clock_ns, random_state, argv } =>
            let h : WvHostModel :=
                { stdout := List.append (List.reverse bytes) stdout, stderr := stderr,
                    stdin := stdin, stdin_pos := stdin_pos, clock_ns := clock_ns,
                    random_state := random_state, argv := argv } in
            h,
    }

def wv_host_stderr (host : WvHostModel) (bytes : List U8) : WvHostModel :=
    match host {
        { stdout, stderr, stdin, stdin_pos, clock_ns, random_state, argv } =>
            let h : WvHostModel :=
                { stdout := stdout, stderr := List.append (List.reverse bytes) stderr,
                    stdin := stdin, stdin_pos := stdin_pos, clock_ns := clock_ns,
                    random_state := random_state, argv := argv } in
            h,
    }

def wv_host_apply
    (module_name : String) (field_name : String) (args : List WvVal) (st : WvExec)
    : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match mem {
                Option.none =>
                    let st2 : WvExec :=
                        wv_mk_exec stack locals globals Option.none table ctx host fuel depth trail in
                    if Bool.and (String.beq module_name "monad")
                        (Bool.or (String.beq field_name "now_ms") (String.beq field_name "read_stdin")) then
                        wv_host_web field_name args st2
                    else wv_trap WvTrap.wv_trap_host_error st2,
                Option.some m =>
                    let st2 : WvExec :=
                        wv_mk_exec stack locals globals (Option.some m) table ctx host fuel depth trail in
                    if String.beq module_name "wasi_snapshot_preview1" then
                        wv_host_wasi field_name args st2
                    else if String.beq module_name "monad" then
                        wv_host_web_m field_name args st2
                    else wv_trap WvTrap.wv_trap_host_error st2,
            },
    }

/// The i-th arg as an i64 lane (0 when missing), handing the list back so
/// the caller can look up further args without referencing it twice.
def wv_arg_own (args : List WvVal) (i : I64) : Pair I64 (List WvVal) :=
    if I64.lt i 0i64 then Pair.pair 0i64 args
    else
        match args {
            List.empty => Pair.pair 0i64 List.empty,
            List.cons v rest =>
                if I64.beq i 0i64 then Pair.pair (wv_as_i64 v) (List.cons v rest)
                else wv_arg_own rest (I64.sub i 1i64),
        }

// Host calls take the state alone and extract the memory handle from it, so
// the linear handle has exactly one owner on every path.
def wv_host_wasi
    (field_name : String) (args : List WvVal) (st : WvExec)
    : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match mem {
                Option.none =>
                    wv_trap WvTrap.wv_trap_host_error
                        (wv_mk_exec stack locals globals Option.none table ctx host fuel depth trail),
                Option.some m =>
                    if String.beq field_name "proc_exit" then
                        WvOutcome.wv_out_exit (wv_arg args 0i64)
                            (wv_mk_exec stack locals globals (Option.some m) table ctx host fuel depth trail)
                    else if String.beq field_name "fd_write" then
                        match wv_arg_own args 0i64 {
                            Pair.pair a0 args2 =>
                                match wv_arg_own args2 1i64 {
                                    Pair.pair a1 args3 =>
                                        match wv_arg_own args3 2i64 {
                                            Pair.pair a2 args4 =>
                                                match wv_arg_own args4 3i64 {
                                                    Pair.pair a3 _ =>
                                                        wv_host_fd_write a0 a1 a2 a3
                                                            (wv_mk_exec stack locals globals (Option.some m)
                                                                table ctx host fuel depth trail),
                                                },
                                        },
                                },
                        }
                    else if String.beq field_name "args_sizes_get" then
                        match wv_arg_own args 0i64 {
                            Pair.pair argc_ptr args2 =>
                                match wv_arg_own args2 1i64 {
                                    Pair.pair size_ptr _ =>
                                        match wv_len_own host.argv 0i64 {
                                            Pair.pair argc argv2 =>
                                                let size : I64 := wv_args_size argv2 in
                                                let m2 : WvMem :=
                                                    wv_mem_store (wv_mem_store m argc_ptr 4i64 argc)
                                                        size_ptr 4i64 size in
                                                WvOutcome.wv_out_next
                                                    (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals
                                                        globals (Option.some m2) table ctx host fuel depth trail),
                                        },
                                },
                        }
                    else if String.beq field_name "environ_sizes_get" then
                        match wv_arg_own args 0i64 {
                            Pair.pair count_ptr args2 =>
                                match wv_arg_own args2 1i64 {
                                    Pair.pair size_ptr _ =>
                                        let m2 : WvMem :=
                                            wv_mem_store (wv_mem_store m count_ptr 4i64 0i64) size_ptr 4i64 0i64 in
                                        WvOutcome.wv_out_next
                                            (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals globals
                                                (Option.some m2) table ctx host fuel depth trail),
                                },
                        }
                    else if String.beq field_name "args_get" then
                        match wv_arg_own args 0i64 {
                            Pair.pair argv_ptr args2 =>
                                match wv_arg_own args2 1i64 {
                                    Pair.pair buf_ptr _ =>
                                        match wv_host_args_get_go host.argv m argv_ptr buf_ptr 0i64 {
                                            Pair.pair m2 _ =>
                                                WvOutcome.wv_out_next
                                                    (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals
                                                        globals (Option.some m2) table ctx host fuel depth trail),
                                        },
                                },
                        }
                    else if String.beq field_name "environ_get" then
                        WvOutcome.wv_out_next
                            (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals globals (Option.some m)
                                table ctx host fuel depth trail)
                    else if String.beq field_name "clock_time_get" then
                        let m2 : WvMem := wv_mem_store m (wv_arg args 2i64) 8i64 host.clock_ns in
                        WvOutcome.wv_out_next
                            (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals globals (Option.some m2)
                                table ctx host fuel depth trail)
                    else if String.beq field_name "random_get" then
                        match wv_arg_own args 0i64 {
                            Pair.pair p args2 =>
                                match wv_arg_own args2 1i64 {
                                    Pair.pair n _ =>
                                        match host {
                                            { stdout, stderr, stdin, stdin_pos, clock_ns, random_state, argv } =>
                                                match wv_host_random m p n random_state 0i64 {
                                                    Pair.pair m2 seed2 =>
                                                        let host2 : WvHostModel :=
                                                            { stdout := stdout, stderr := stderr, stdin := stdin,
                                                                stdin_pos := stdin_pos, clock_ns := clock_ns,
                                                                random_state := seed2, argv := argv } in
                                                        WvOutcome.wv_out_next
                                                            (wv_mk_exec (List.cons (wv_make_i32 0i64) stack)
                                                                locals globals (Option.some m2) table ctx host2
                                                                fuel depth trail),
                                                },
                                        },
                                },
                        }
                    else if String.beq field_name "fd_read" then
                        WvOutcome.wv_out_next
                            (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals globals (Option.some m)
                                table ctx host fuel depth trail)
                    else if Bool.or (String.beq field_name "fd_close")
                        (Bool.or (String.beq field_name "sched_yield") (String.beq field_name "fd_seek")) then
                        WvOutcome.wv_out_next
                            (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals globals (Option.some m)
                                table ctx host fuel depth trail)
                    else if String.beq field_name "fd_fdstat_get" then
                        let m2 : WvMem := wv_mem_store_byte m (wv_arg args 1i64) 2u8 in
                        WvOutcome.wv_out_next
                            (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals globals (Option.some m2)
                                table ctx host fuel depth trail)
                    else
                        wv_trap WvTrap.wv_trap_host_error
                            (wv_mk_exec stack locals globals (Option.some m) table ctx host fuel depth trail),
            },
    }

def wv_host_fd_write
    (fd : I64) (iovs : I64) (count : I64) (nwritten_ptr : I64)
    (st : WvExec)
    : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match mem {
                Option.none =>
                    wv_trap WvTrap.wv_trap_host_error
                        (wv_mk_exec stack locals globals Option.none table ctx host fuel depth trail),
                Option.some m =>
                    match wv_host_gather m iovs count 0i64 List.empty {
                        Pair.pair m2 bytes =>
                            match wv_len_own bytes 0i64 {
                                Pair.pair total bytes2 =>
                                    let m3 : WvMem := wv_mem_store m2 nwritten_ptr 4i64 total in
                                    let host2 : WvHostModel :=
                                        if I64.beq fd 1i64 then wv_host_stdout host bytes2
                                        else if I64.beq fd 2i64 then wv_host_stderr host bytes2
                                        else host in
                                    WvOutcome.wv_out_next
                                        (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals globals
                                            (Option.some m3) table ctx host2 fuel depth trail),
                            },
                    },
            },
    }

def wv_args_size (argv : List String) : I64 :=
    wv_args_size_go argv 0i64

def wv_args_size_go (argv : List String) (acc : I64) : I64 :=
    match argv {
        List.empty => acc,
        List.cons a rest =>
            wv_args_size_go rest (I64.add acc (I64.add (String.length a) 1i64)),
    }

def wv_host_args_get_go
    (argv : List String) (m : WvMem) (argv_ptr : I64) (buf_ptr : I64) (i : I64)
    : Pair WvMem I64 :=
    match argv {
        List.empty => Pair.pair m buf_ptr,
        List.cons a rest =>
            let bytes : List U8 := String.to_list a in
            match wv_len_own bytes 0i64 {
                Pair.pair n0 bytes2 =>
                    let n : I64 := n0 in
                    let m2 : WvMem := wv_host_write_bytes bytes2 m buf_ptr 0i64 in
                    let m3 : WvMem := wv_mem_store_byte m2 (I64.add buf_ptr n) 0u8 in
                    let m4 : WvMem :=
                        wv_mem_store m3 (I64.add argv_ptr (I64.mul i 4i64)) 4i64 buf_ptr in
                    wv_host_args_get_go rest m4 argv_ptr
                        (I64.add buf_ptr (I64.add n 1i64)) (I64.add i 1i64),
            },
    }

// `#[partial]`: threads the linear memory handle through a byte-counter loop
// computed I64 counter, no subterm states the descent. Bounded by `n`.
#[partial]
def wv_host_random (m : WvMem) (ptr : I64) (n : I64) (seed : I64) (i : I64)
    : Pair WvMem I64 :=
    if Bool.not (I64.lt i n) then Pair.pair m seed
    else
        let seed2 : I64 := I64.add (I64.mul seed 6364136223846793005i64) 1442695040888963407i64 in
        let byte : U8 := U32.to_u8 (I64.to_u32 (I64.and (I64.shr seed2 33i64) 255i64)) in
        wv_host_random (wv_mem_store_byte m (I64.add ptr i) byte) ptr n seed2 (I64.add i 1i64)

def wv_host_web (field_name : String) (args : List WvVal) (st : WvExec) : WvOutcome :=
    let _f : String := field_name in
    let _a : List WvVal := args in
    wv_trap WvTrap.wv_trap_host_error st

def wv_host_web_m
    (field_name : String) (args : List WvVal) (st : WvExec)
    : WvOutcome :=
    match st {
        { stack, locals, globals, mem, table, ctx, host, fuel, depth, trail } =>
            match mem {
                Option.none =>
                    wv_trap WvTrap.wv_trap_host_error
                        (wv_mk_exec stack locals globals Option.none table ctx host fuel depth trail),
                Option.some m =>
                    if String.beq field_name "write_stdout" then
                        match wv_arg_own args 0i64 {
                            Pair.pair ptr args2 =>
                                match wv_arg_own args2 1i64 {
                                    Pair.pair n _ =>
                                        match wv_host_read_bytes m ptr n 0i64 List.empty {
                                            Pair.pair m2 bytes =>
                                                WvOutcome.wv_out_next
                                                    (wv_mk_exec stack locals globals (Option.some m2) table
                                                        ctx (wv_host_stdout host bytes) fuel depth trail),
                                        },
                                },
                        }
                    else if String.beq field_name "write_stderr" then
                        match wv_arg_own args 0i64 {
                            Pair.pair ptr args2 =>
                                match wv_arg_own args2 1i64 {
                                    Pair.pair n _ =>
                                        match wv_host_read_bytes m ptr n 0i64 List.empty {
                                            Pair.pair m2 bytes =>
                                                WvOutcome.wv_out_next
                                                    (wv_mk_exec stack locals globals (Option.some m2) table
                                                        ctx (wv_host_stderr host bytes) fuel depth trail),
                                        },
                                },
                        }
                    else if String.beq field_name "read_stdin" then
                        WvOutcome.wv_out_next
                            (wv_mk_exec (List.cons (wv_make_i32 0i64) stack) locals globals (Option.some m)
                                table ctx host fuel depth trail)
                    else if String.beq field_name "now_ms" then
                        WvOutcome.wv_out_next
                            (wv_mk_exec (List.cons (wv_make_i64 host.clock_ns) stack) locals globals
                                (Option.some m) table ctx host fuel depth trail)
                    else
                        wv_trap WvTrap.wv_trap_host_error
                            (wv_mk_exec stack locals globals (Option.some m) table ctx host fuel depth trail),
            },
    }

// ── Runner ──────────────────────────────────────────────────────────

/// Why a call did not produce values. `wv_run_exit` carries a wasm
/// `proc_exit` code (also a normal outcome).
pub type WvRunError {
    wv_run_trap (trap : WvTrap),
    wv_run_fuel,
    wv_run_no_export (name : String),
}

pub struct WvRunResult {
    values : List WvVal,
    exit_code : Option I64,
    host : WvHostModel,
    /// Fuel remaining when the run stopped. `budget - fuel_left` is the exact
    /// number of instructions executed, which is what the bench and a gate
    /// need to size a budget without guessing.
    fuel_left : I64,
}

def wv_result_arity (ctx : WvCallCtx) (idx : I64) : I64 :=
    WvCallCtx.func_results_at ctx idx

pub def wv_run_export
    (inst : WvInstance) (name : String) (args : List WvVal) (fuel : I64)
    : Result WvRunError WvRunResult :=
    match inst {
        { ctx, table, mem, globals, exports, host, .. } =>
            match wv_export_func name exports {
                Option.none => Result.err (WvRunError.wv_run_no_export name),
                Option.some idx0 =>
                    let idx : I64 := idx0 in
                    let st0 : WvExec :=
                        { stack := List.empty,
                            locals := List.empty,
                            globals := globals,
                            mem := mem,
                            table := table,
                            ctx := ctx,
                            host := wv_host_model host,
                            fuel := fuel,
                            depth := 0i64,
                            trail := List.empty } in
                    let st1 : WvExec := wv_push_all args st0 in
                    wv_run_call st1 idx ctx,
            },
    }

def wv_run_finish (s : WvExec) (arity : I64) : Result WvRunError WvRunResult :=
    match s {
        { stack, host, fuel, .. } =>
            let values : List WvVal := List.reverse (wv_take_prefix stack arity) in
            let r : WvRunResult :=
                { values := values, exit_code := Option.none, host := host,
                    fuel_left := fuel } in
            Result.ok r,
    }

/// Call `idx` in a fresh state and map the outcome to a run result.
def wv_run_call (st0 : WvExec) (idx : I64) (ctx : WvCallCtx) : Result WvRunError WvRunResult :=
    let arity : I64 := wv_result_arity ctx idx in
    match wv_call idx st0 {
        WvOutcome.wv_out_next s => wv_run_finish s arity,
        WvOutcome.wv_out_ret s => wv_run_finish s arity,
        WvOutcome.wv_out_br _ s => wv_run_finish s arity,
        WvOutcome.wv_out_exit code s =>
            match s {
                { host := h2, fuel := f2, .. } =>
                    let r : WvRunResult :=
                        { values := List.empty, exit_code := Option.some code,
                            host := h2, fuel_left := f2 } in
                    Result.ok r,
            },
        WvOutcome.wv_out_trap t _ => Result.err (WvRunError.wv_run_trap t),
        WvOutcome.wv_out_fuel _ => Result.err WvRunError.wv_run_fuel,
    }

/// The default entry's function index: the `_start` export, else `main`.
def wv_pick_default (exports : List WvExport) : Option I64 :=
    let idx : I64 := wv_pick_default_go exports (0i64 - 1i64) in
    if I64.lt idx 0i64 then Option.none else Option.some idx

def wv_pick_default_go (exports : List WvExport) (main_idx : I64) : I64 :=
    match exports {
        List.empty => main_idx,
        List.cons e rest =>
            match e {
                { name, kind } =>
                    match kind {
                        WvExportKind.wv_export_func idx =>
                            if String.beq name "_start" then idx
                            else if String.beq name "main" then
                                if I64.lt main_idx 0i64 then wv_pick_default_go rest idx
                                else wv_pick_default_go rest main_idx
                            else wv_pick_default_go rest main_idx,
                        _ => wv_pick_default_go rest main_idx,
                    },
            },
    }

/// Run the default entry: the `_start` export, else `main`, else the start
/// section. The instance is destructured once and the export table walked
/// once, so no binder is referenced twice.
pub def wv_run_entry (inst : WvInstance) (fuel : I64) : Result WvRunError WvRunResult :=
    match inst {
        { ctx, table, mem, globals, exports, start, host, .. } =>
            let st0 : WvExec :=
                { stack := List.empty, locals := List.empty, globals := globals,
                    mem := mem, table := table, ctx := ctx,
                    host := wv_host_model host, fuel := fuel, depth := 0i64,
                    trail := List.empty } in
            match wv_pick_default exports {
                Option.some idx0 =>
                    let idx : I64 := idx0 in
                    wv_run_call st0 idx ctx,
                Option.none =>
                    match start {
                        Option.none => Result.err (WvRunError.wv_run_no_export "_start"),
                        Option.some idx0 =>
                            let idx : I64 := idx0 in
                            wv_run_call st0 idx ctx,
                    },
            },
    }
