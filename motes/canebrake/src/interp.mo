/// The tree interpreter: the oracle (plan §Phase 3).
///
/// ## What this is for
///
/// §4.3 makes this file permanent: the interpreter is the differential oracle
/// that every faster tier is graded against (§6.2, §8.1 law J8), so it is written
/// for correctness that can be READ, not for speed. Environments are lists,
/// values are `CbVal`, and every operation is plainly spelled out.
///
/// ## The state is threaded, not mutated
///
/// `CbRun` carries the store (`heap.mo`) and the step budget, and every
/// evaluation answers a NEW `CbRun`. That is what makes the mote affine-clean
/// under `mode = "error"` with no `[affine]` table: nothing is mutated in place,
/// so no binding is ever used twice.
///
/// ## The evaluation ADTs
///
/// Phase 2's step discipline applies here unchanged, and it is the reason this
/// file has `CbValue`/`CbFlow`/... rather than a `Pair`-heavy generic monad:
///
/// > A step is a NON-GENERIC ADT with flat constructors, matched one level deep,
/// > and its scrutinee is always a NAME.
///
/// `parse.mo`'s header also records two further traps Phase 3 found -- never
/// derive two arguments from one affine value, and never bind a field and then
/// use the whole value again. Both are silent, so the tests pin the ordinary path
/// as well as the new one.
///
/// ## Abrupt completion
///
/// `CbFlow` is the answer to "did this statement complete normally, and if not,
/// why": a `return`, a `break`, a `continue`, or a THROW. JavaScript's semantics
/// want all four to unwind through nested statements, so they are one type
/// rather than four, and `try`/`catch`/`finally` is a match over it. Keeping the
/// throw in the same type as `return` is what makes `finally` run for both.
use std::list {}
use lib::error {
    CbError, CbErrorKind, CbSpan, CbSpan.start, CbSpan.end, CbSpan.zero, cb_error,
}
use lib::value {
    CbVal, cb_bool_of, cb_number, cb_number_of_i64, cb_string, cb_object,
    cb_strict_equals, CbVal.type_of, CbVal.is_callable,
}
use lib::string {CbStr, CbStr.length, cb_str_new, cb_str_empty, cb_units_of_text, cb_text_of_units}
use lib::heap {
    CbStore, CbCell, CbObj, cb_store_empty, cb_store_obj, cb_store_keys, cb_store_size,
    cb_store_parent, cb_heap_object, cb_own, cb_heap_put, cb_heap_delete,
    cb_heap_env, cb_env_own, cb_env_bind, cb_env_declare, cb_env_parent,
}
use lib::coerce {
    cb_truthy, cb_to_number_prim, cb_to_string_prim, cb_number_to_text,
    cb_loose_equals_prim, cb_string_to_number, cb_primitive_or_none,
}
use lib::ast {
    CbExpr, CbExprNode, CbStmt, CbStmtNode, CbPat, CbBindKind, CbBinOp, CbLogicOp,
    CbUnOp, CbUpdateOp, CbAssignOp, CbProp, CbParam, CbCase, CbForHead, CbDeclarator,
    CbScript, CbExpr.span, CbExpr.node, CbStmt.span, CbStmt.node, CbPat.name,
    CbBindKind.name,
}

// ─── the state ───

/// The interpreter's state: the store and what is left of the budget.
///
/// `fuel` is the SAME bound `chunk.mo`'s `cb_step` takes, and it is a HOST bound
/// rather than a script-visible exception: a runaway script must not be able to
/// catch its own fuel exhaustion (§6.1, law J6), which is why exhaustion is
/// `CbFlow.cb_of` rather than a thrown value.
pub struct CbRun {
    store : CbStore,
    fuel : I64,
    /// The `this` value, or `cb_undefined` at top level. A FIELD rather than a
    /// parameter because `this` follows the call stack, and the interpreter's
    /// "call stack" IS the recursion.
    this_ : CbVal,
}

pub instance CbRunCopy : Copy CbRun {
    def copy (r : CbRun) : Pair CbRun CbRun := Pair.pair r r
}

pub def cb_run_init (store : CbStore) (fuel : I64) : CbRun :=
    let r : CbRun := { store := store, fuel := fuel, this_ := CbVal.cb_undefined } in r

pub def CbRun.store (r : CbRun) : CbStore := r.store

pub def CbRun.fuel (r : CbRun) : I64 := r.fuel

pub def CbRun.this_ (r : CbRun) : CbVal := r.this_

/// Replace the store.
pub def CbRun.with_store (r : CbRun) (s : CbStore) : CbRun :=
    let n : CbRun := { store := s, fuel := r.fuel, this_ := r.this_ } in n

/// Replace the `this` value, which a call and a `with`-free method body do.
pub def CbRun.with_this (r : CbRun) (v : CbVal) : CbRun :=
    let n : CbRun := { store := r.store, fuel := r.fuel, this_ := v } in n

/// Spend one step, or answer `none` when the budget is gone. `-1` is unlimited
/// and is only passed by a TRUSTED caller: a finite default is what turns a
/// runaway script into a diagnostic instead of a hang.
pub def CbRun.step (r : CbRun) : Option CbRun :=
    if I64.beq r.fuel -1i64 then Option.some r
    else if I64.gt r.fuel 0i64 then
        let n : CbRun := { store := r.store, fuel := r.fuel - 1i64, this_ := r.this_ } in
        Option.some n
    else Option.none

// ─── the evaluation step types ───

/// An evaluated value, or a failure that unwinds.
///
/// `cb_throw` and `cb_halt` are SEPARATE from `cb_err`: a throw is a JS error the
/// program can catch, an engine error is not, and a fuel stop is neither. Folding
/// them would make `try { null.x } catch (e) {}` either catch an engine bug or
/// miss a `TypeError`.
pub type CbValue {
    cb_value (value : CbVal) (run : CbRun),
    /// `throw v`: catchable.
    cb_throw (value : CbVal) (run : CbRun),
    /// Out of fuel: NOT catchable (§6.1, law J6).
    cb_halt (run : CbRun),
    /// An engine-level failure, which is a bug rather than a program's error.
    cb_broken (err : CbError) (run : CbRun),
}

pub instance Copy CbValue {
    def copy (v : CbValue) : Pair CbValue CbValue := Pair.pair v v
}

/// How a STATEMENT completed.
///
/// Normal completion carries the value of the last expression statement, which is
/// what a REPL or a `$262.evalScript` caller wants and costs nothing here.
pub type CbFlow {
    cb_normal (value : CbVal) (run : CbRun),
    cb_return (value : CbVal) (run : CbRun),
    cb_break (label : Option String) (run : CbRun),
    cb_continue (label : Option String) (run : CbRun),
    cb_thrown (value : CbVal) (run : CbRun),
    cb_stopped (run : CbRun),
    cb_failed (err : CbError) (run : CbRun),
}

pub instance Copy CbFlow {
    def copy (f : CbFlow) : Pair CbFlow CbFlow := Pair.pair f f
}

/// A step over a list. One type per payload, per the step discipline: `List A`
/// cannot be eliminated generically in `monad test`.
pub type CbListStep {
    cb_list_ok (values : List CbVal) (run : CbRun),
    cb_list_throw (value : CbVal) (run : CbRun),
    cb_list_halt (run : CbRun),
    cb_list_broken (err : CbError) (run : CbRun),
}

pub instance Copy CbListStep {
    def copy (s : CbListStep) : Pair CbListStep CbListStep := Pair.pair s s
}

/// A step over a statement list.
pub type CbStmtsStep {
    cb_stmts_ok (run : CbRun) (value : CbVal),
    cb_stmts_flow (flow : CbFlow),
}

pub instance Copy CbStmtsStep {
    def copy (s : CbStmtsStep) : Pair CbStmtsStep CbStmtsStep := Pair.pair s s
}

/// The answer of a whole program.
pub struct CbExit {
    /// The program's completion value.
    value : CbVal,
    store : CbStore,
    /// `none` for a normal completion; `some` for an uncaught throw.
    threw : Option CbVal,
    out_of_fuel : Bool,
}

pub def CbExit.value (e : CbExit) : CbVal := e.value

pub def CbExit.store (e : CbExit) : CbStore := e.store

pub def CbExit.threw (e : CbExit) : Option CbVal := e.threw

pub def CbExit.out_of_fuel (e : CbExit) : Bool := e.out_of_fuel

// ─── environments ───

/// The environment handle of the global scope, created by `cb_interp_script`.
pub def cb_env_global (r : CbRun) : Pair I64 CbRun :=
    let fresh := cb_heap_env r.store -1i64 in
    match fresh {
        Pair.pair id s => Pair.pair id (CbRun.with_store r s),
    }

/// A nested scope whose parent is `parent`.
pub def cb_env_child (r : CbRun) (parent : I64) : Pair I64 CbRun :=
    match cb_heap_env r.store parent {
        Pair.pair id s => Pair.pair id (CbRun.with_store r s),
    }

/// The value bound to `name` in `env` or any enclosing scope.
///
/// Answers `cb_undefined` for a name that is not declared anywhere. The caller
/// decides whether that is an error, because reading an undeclared name throws
/// while assigning one in sloppy mode creates a global -- two different answers
/// for the same lookup.
#[terminating]
pub def cb_lookup (r : CbRun) (env : I64) (name : String) : Option CbCell :=
    cb_lookup_go r.store env name

#[terminating]
def cb_lookup_go (s : CbStore) (env : I64) (name : String) : Option CbCell :=
    if I64.lt env 0i64 then Option.none
    else
        match cb_env_own s env name {
            Option.some c => Option.some c,
            Option.none => cb_lookup_go s (cb_env_parent s env) name,
        }

/// The SAME walk, but distinguishing TDZ from absent, which is what makes
/// `let x = x` a `ReferenceError` rather than reading `undefined`.
pub type CbLookup {
    cb_look_found (value : CbVal),
    /// Declared in this scope but not yet initialised: a TDZ read.
    cb_look_tdz,
    cb_look_missing,
}

pub instance Copy CbLookup {
    def copy (l : CbLookup) : Pair CbLookup CbLookup := Pair.pair l l
}

#[terminating]
pub def cb_lookup_cell (r : CbRun) (env : I64) (name : String) : CbLookup :=
    cb_lookup_cell_go r.store env name

#[terminating]
def cb_lookup_cell_go (s : CbStore) (env : I64) (name : String) : CbLookup :=
    if I64.lt env 0i64 then CbLookup.cb_look_missing
    else
        match cb_env_own s env name {
            Option.some c => cb_cell_answer c,
            Option.none => cb_lookup_cell_go s (cb_env_parent s env) name,
        }

def cb_cell_answer (c : CbCell) : CbLookup :=
    match c {
        CbCell.cb_slot_val v => CbLookup.cb_look_found v,
        CbCell.cb_slot_tdz => CbLookup.cb_look_tdz,
        CbCell.cb_slot_obj o => CbLookup.cb_look_found (cb_object_from o),
    }

/// An object slot seen as a value. An environment binding a `cb_slot_obj` is a
/// scope OBJECT (there is no other way to get one in Phase 3), and its shape id
/// is `0`.
def cb_object_from (o : CbObj) : CbVal := CbVal.cb_obj -1i64 0i64

/// Assign to an EXISTING binding wherever it lives, answering false when the name
/// is declared nowhere (which the caller turns into a sloppy-mode global).
pub def cb_assign_existing (r : CbRun) (env : I64) (name : String) (v : CbVal)
    : Pair Bool CbRun :=
    cb_assign_go r.store r env env name v

/// `s` is the store to READ through and `base` the run whose store is replaced:
/// the walk reads and the write rewinds, and keeping them as separate parameters
/// is what lets the recursive step rebuild one run at the end rather than one per
/// frame.
#[terminating]
def cb_assign_go (s : CbStore) (base : CbRun) (env : I64) (at : I64) (name : String)
    (v : CbVal) : Pair Bool CbRun :=
    if I64.lt at 0i64 then Pair.pair false base
    else
        match cb_env_own s at name {
            Option.some _ =>
                Pair.pair true (CbRun.with_store base (cb_env_bind s at name v)),
            Option.none => cb_assign_go s base env (cb_env_parent s at) name v,
        }
