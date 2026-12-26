/// The tree interpreter: the oracle (plan §Phase 3).
///
/// ## What this is for
///
/// §4.3 makes this file permanent: the interpreter is the differential oracle that
/// every faster tier is graded against (§6.2, §8.1 law J8), so it is written for
/// correctness that can be READ, not for speed. Environments are store handles,
/// values are `CbVal`, and every operation is plainly spelled out.
///
/// ## The state is threaded, not mutated
///
/// `CbRun` carries the realm (and with it the store) and the step budget, and every
/// evaluation answers a NEW `CbRun`. That is what makes the mote affine-clean under
/// `mode = "error"` with no `[affine]` table: nothing is mutated in place, so no
/// binding is ever used twice.
///
/// ## The step discipline
///
/// Phase 2's rule applies here unchanged, and it is why this file has
/// `CbValue`/`CbFlow`/... rather than a `Pair`-heavy generic monad:
///
/// > A step is a NON-GENERIC ADT with flat constructors, matched one level deep,
/// > and its scrutinee is always a NAME.
///
/// `parse.mo`'s header also records two further traps Phase 3 found -- never derive
/// two arguments from one affine value, and never bind a field and then use the
/// whole value again. Both are silent. The rule that follows from them here: **a
/// `match` arm delegates to a def taking its binder as a parameter**, because a
/// parameter may be named again and an arm binder may not.
///
/// ## Why most of this file is `#[partial]`
///
/// 221 defs here are `#[partial]`, which SUPPRESSES the termination check, and that is
/// safe only because the recursion is bounded by the AST's depth rather than by the
/// program's data. `parse.mo` refuses a source whose nesting exceeds `cb_max_nest`
/// (256) with a positioned diagnostic, so a tree reaching the interpreter is at most 256
/// levels deep and every walk over it terminates.
///
/// The bound is on the TREE, not on run time: a loop re-evaluates its body node each
/// iteration, and THAT is what the fuel budget is for (§6.1 -- `while(1)` must exhaust
/// fuel rather than hang). So the two guarantees are complementary and neither is
/// implied by the other: the depth cap bounds recursion depth, the fuel bounds work.
/// `#[terminating]` is used where the recursion is over a LIST rather than the tree
/// (string scans, index folds), which the checker can verify on its own.
///
/// ## Abrupt completion
///
/// `CbFlow` answers "did this statement complete normally, and if not, why": a
/// `return`, a `break`, a `continue`, or a THROW. JavaScript wants all four to
/// unwind through nested statements, so they are one type rather than four, and
/// `try`/`catch`/`finally` is a match over it. Keeping the throw in the same type as
/// `return` is what makes `finally` run for both.
///
/// ## Output is captured, not printed
///
/// `console.log` appends to the store's `out` list (`heap.mo`), and `cb_run_output`
/// hands the text to the host. A builtin therefore needs no `IO` in its type, which
/// is what keeps `cb_interp_script` pure and the differential harness deterministic.
use std::list {List.intercalate}
use lib::error {
    CbError, CbErrorKind, CbSpan, CbSpan.start, CbSpan.end, CbSpan.zero, cb_error,
}
use lib::value {
    CbVal, CbFn, cb_bool_of, cb_number, cb_number_of_i64, cb_string, cb_object,
    cb_strict_equals, cb_fn_of, cb_arrow_of, cb_type_error, cb_to_int32, cb_to_uint32,
    CbVal.type_of, CbVal.is_callable, CbVal.is_nullish, CbVal.is_object, CbVal.is_number,
    CbVal.is_string, CbVal.as_number, CbVal.as_string, CbVal.fn_is_arrow, CbVal.fn_this,
    CbVal.native_key,
}
use lib::string {
    CbStr, CbStr.length, CbStr.unit_at, CbStr.to_units, cb_str_new, cb_str_empty,
    cb_units_of_text, cb_text_of_units, cb_units_of_cp,
}
use lib::heap {
    CbStore, CbCell, CbObj, cb_store_empty, cb_store_obj, cb_store_keys, cb_store_size,
    cb_store_parent, cb_heap_object, cb_own, cb_heap_put, cb_heap_put_cell,
    cb_heap_delete, cb_heap_env, cb_env_own, cb_env_bind, cb_env_declare, cb_env_parent,
    cb_store_say, cb_store_out, cb_store_output_text,
}
use lib::coerce {
    cb_truthy, cb_to_number_prim, cb_to_string_prim, cb_number_to_text,
    cb_loose_equals_prim, cb_string_to_number, cb_primitive_or_none, cb_int_in_radix,
    cb_radix_value, cb_trim_units, cb_parse_float_text,
}
use lib::realm {
    CbRealm, cb_realm_new, CbRealm.store, CbRealm.global, CbRealm.obj_proto,
    CbRealm.arr_proto, CbRealm.str_proto, CbRealm.num_proto, CbRealm.error_proto,
    CbRealm.with_store, cb_get_prop, cb_has_prop, cb_set_prop, cb_array_from,
    cb_array_items, cb_array_length, cb_units_str, cb_text_val, cb_str_text,
    cb_join_text, CbRealm.fn_proto,
}
use lib::ast {
    CbExpr, CbExprNode, CbStmt, CbStmtNode, CbPat, CbBindKind, CbBinOp, CbLogicOp,
    CbUnOp, CbUpdateOp, CbAssignOp, CbProp, CbParam, CbCase, CbForHead, CbDeclarator,
    CbClassElt, CbPatProp, CbPatElem, CbDest, CbDestProp, CbDestElem,
    CbScript, cb_ex, cb_stmt, CbExpr.span, CbExpr.node, CbStmt.span, CbStmt.node, CbPat.names,
    CbBindKind.name,
}

// ─── the state ───

/// The interpreter's state: the realm (and so the store) and what is left of the
/// budget.
///
/// `fuel` is a HOST bound rather than a script-visible exception: a runaway script
/// must not be able to catch its own fuel exhaustion (§6.1, law J6), which is why
/// exhaustion is `CbValue.cb_halt` rather than a thrown value.
pub struct CbRun {
    realm : CbRealm,
    fuel : I64,
    /// The environment a `var` declares into: the nearest FUNCTION body's scope, which
    /// is what makes `{ var x = 1 } x` see `x` outside the block. A field rather than a
    /// parameter because every statement needs it and none of them change it.
    var_env : I64,
    /// The `this` value, or `cb_undefined` at top level. A FIELD rather than a
    /// parameter because `this` follows the call stack, and the interpreter's
    /// "call stack" IS the recursion.
    this_ : CbVal,
}

pub instance Copy CbRun {
    def copy (r : CbRun) : Pair CbRun CbRun := Pair.pair r r
}

pub def cb_run_init (realm : CbRealm) (fuel : I64) : CbRun :=
    let r : CbRun :=
        { realm := realm, fuel := fuel, var_env := -1i64, this_ := CbVal.cb_undefined } in
    r

pub def CbRun.store (r : CbRun) : CbStore := CbRealm.store r.realm

pub def CbRun.realm (r : CbRun) : CbRealm := r.realm

pub def CbRun.fuel (r : CbRun) : I64 := r.fuel

pub def CbRun.this_ (r : CbRun) : CbVal := r.this_

/// Replace the store.
pub def CbRun.var_env (r : CbRun) : I64 := r.var_env

/// Replace the store.
pub def CbRun.with_store (r : CbRun) (s : CbStore) : CbRun :=
    let n : CbRun :=
        { realm := CbRealm.with_store r.realm s, fuel := r.fuel, var_env := r.var_env,
            this_ := r.this_ } in
    n

/// Replace the `var` scope, which entering a function body does.
pub def CbRun.with_var_env (r : CbRun) (v : I64) : CbRun :=
    let n : CbRun :=
        { realm := r.realm, fuel := r.fuel, var_env := v, this_ := r.this_ } in
    n

/// Replace the `this` value, which a call does when it enters a function body.
pub def CbRun.with_this (r : CbRun) (v : CbVal) : CbRun :=
    let n : CbRun :=
        { realm := r.realm, fuel := r.fuel, var_env := r.var_env, this_ := v } in
    n

/// Spend one step, or answer `none` when the budget is gone. `-1` is unlimited and
/// is only passed by a TRUSTED caller: a finite default is what turns a runaway
/// script into a diagnostic instead of a hang.
pub def CbRun.step (r : CbRun) : Option CbRun :=
    if I64.beq r.fuel (-1i64) then Option.some r
    else if I64.gt r.fuel 0i64 then
        let n : CbRun :=
            { realm := r.realm, fuel := r.fuel - 1i64, var_env := r.var_env,
                this_ := r.this_ } in
        Option.some n
    else Option.none

// ─── the evaluation step types ───

/// An evaluated value, or a failure that unwinds.
///
/// `cb_throw` and `cb_halt` are SEPARATE from `cb_broken`: a throw is a JS error
/// the program can catch, an engine error is not, and a fuel stop is neither.
/// Folding them would make `try { null.x } catch (e) {}` either catch an engine bug
/// or miss a `TypeError`.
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
/// what a REPL wants and costs nothing here.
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

/// A step over a list. One type per payload, per the step discipline.
pub type CbListStep {
    cb_list_ok (values : List CbVal) (run : CbRun),
    cb_list_throw (value : CbVal) (run : CbRun),
    cb_list_halt (run : CbRun),
    cb_list_broken (err : CbError) (run : CbRun),
}

pub instance Copy CbListStep {
    def copy (s : CbListStep) : Pair CbListStep CbListStep := Pair.pair s s
}

/// A step over a statement list: either it ran to the end, or a flow escaped.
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
    /// `some (kind, message)` for an engine failure.
    broke : Option String,
    out_of_fuel : Bool,
}

/// A program's answer is read several times (the value, the throw, the fuel flag and the
/// output are four separate questions at the reporting site), so it needs a `Copy`
/// instance. Every field is `Copy` already.
pub instance Copy CbExit {
    def copy (e : CbExit) : Pair CbExit CbExit := Pair.pair e e
}

pub def CbExit.value (e : CbExit) : CbVal := e.value

pub def CbExit.store (e : CbExit) : CbStore := e.store

pub def CbExit.threw (e : CbExit) : Option CbVal := e.threw

pub def CbExit.broke (e : CbExit) : Option String := e.broke

pub def CbExit.out_of_fuel (e : CbExit) : Bool := e.out_of_fuel

/// What `console.log` printed, one line per entry and a newline after each.
pub def CbExit.output (e : CbExit) : String := cb_store_output_text e.store

/// A successful answer.
pub def cb_exit_ok (v : CbVal) (s : CbStore) : CbExit :=
    let e : CbExit :=
        { value := v, store := s, threw := Option.none, broke := Option.none,
            out_of_fuel := false } in
    e

/// An uncaught throw.
pub def cb_exit_threw (v : CbVal) (s : CbStore) : CbExit :=
    let e : CbExit :=
        { value := CbVal.cb_undefined, store := s, threw := Option.some v,
            broke := Option.none, out_of_fuel := false } in
    e

// ─── environments ───

/// The environment handle of the global scope, which the realm already made.
pub def cb_env_global (r : CbRun) : I64 := CbRealm.global r.realm

/// A nested scope whose parent is `parent`.
pub def cb_env_child (r : CbRun) (parent : I64) : Pair I64 CbRun :=
    match cb_heap_env (CbRun.store r) parent {
        Pair.pair id s => Pair.pair id (CbRun.with_store r s),
    }

/// The cell bound to `name` in `env` or any enclosing scope, distinguishing TDZ
/// from absent — which is what makes `let x = x` a `ReferenceError` rather than
/// reading `undefined`.
#[terminating]
pub def cb_lookup (r : CbRun) (env : I64) (name : String) : CbLookup :=
    cb_lookup_go (CbRun.store r) env name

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
def cb_lookup_go (s : CbStore) (env : I64) (name : String) : CbLookup :=
    if I64.lt env 0i64 then CbLookup.cb_look_missing
    else
        match cb_env_own s env name {
            Option.some c => cb_cell_answer c,
            Option.none => cb_lookup_go s (cb_env_parent s env) name,
        }

def cb_cell_answer (c : CbCell) : CbLookup :=
    match c {
        CbCell.cb_slot_val v => CbLookup.cb_look_found v,
        CbCell.cb_slot_tdz => CbLookup.cb_look_tdz,
        CbCell.cb_slot_obj o => CbLookup.cb_look_found (cb_object (-1i64) 0i64),
    }

/// Assign to an EXISTING binding wherever it lives, answering false when the name
/// is declared nowhere (which the caller turns into a sloppy-mode global).
pub def cb_assign_existing (r : CbRun) (env : I64) (name : String) (v : CbVal)
    : Pair Bool CbRun :=
    cb_assign_go (CbRun.store r) r env name v

/// `s` is the store to READ through and `base` the run whose store is replaced:
/// the walk reads and the write rewinds, so the recursion rebuilds one run at the
/// end rather than one per frame.
#[terminating]
def cb_assign_go (s : CbStore) (base : CbRun) (env : I64) (name : String) (v : CbVal)
    : Pair Bool CbRun :=
    if I64.lt env 0i64 then Pair.pair false base
    else
        match cb_env_own s env name {
            Option.some _ => Pair.pair true (CbRun.with_store base (cb_env_bind s env name v)),
            Option.none => cb_assign_go s base (cb_env_parent s env) name v,
        }

/// Declare `name` in `env` (a TDZ slot for a lexical binding, or a plain binding
/// already holding `undefined` for a `var`).
pub def cb_declare (r : CbRun) (env : I64) (name : String) (lexical : Bool) : CbRun :=
    let s : CbStore := CbRun.store r in
    if lexical then CbRun.with_store r (cb_env_declare s env name)
    else CbRun.with_store r (cb_env_bind s env name CbVal.cb_undefined)

// ─── errors ───

/// A `ReferenceError` value: an object whose prototype is the realm's, with
/// `message` set, so a catch block can read `e.message` and `e instanceof Error`.
pub def cb_ref_error (r : CbRun) (message : String) : Pair CbVal CbRun :=
    cb_make_error r 4i64 "ReferenceError" message

/// A `TypeError` value.
pub def cb_type_error_val (r : CbRun) (message : String) : Pair CbVal CbRun :=
    cb_make_error r 1i64 "TypeError" message

/// A `RangeError` value.
pub def cb_range_error_val (r : CbRun) (message : String) : Pair CbVal CbRun :=
    cb_make_error r 2i64 "RangeError" message

/// An engine failure: a bug in this interpreter, reported with a span.
pub def cb_broken_at (r : CbRun) (span : CbSpan) (message : String) : CbValue :=
    CbValue.cb_broken (cb_error CbErrorKind.cb_err_throw span message) r

/// Build an error object. `kind` selects the prototype (`1` TypeError, `2`
/// RangeError, `3` SyntaxError, `4` ReferenceError, else `Error`).
pub def cb_make_error (r : CbRun) (kind : I64) (name : String) (message : String)
    : Pair CbVal CbRun :=
    cb_error_alloc r (CbRealm.error_proto r.realm kind) name message

def cb_error_alloc (r : CbRun) (proto : I64) (name : String) (message : String)
    : Pair CbVal CbRun :=
    match cb_heap_object (CbRun.store r) proto {
        Pair.pair id s1 => cb_error_fill (CbRun.with_store r s1) id name message,
    }

/// The `..._at` split: `id` is a key at both lines and is also answered.
def cb_error_fill (r : CbRun) (id : I64) (name : String) (message : String)
    : Pair CbVal CbRun :=
    let s1 : CbStore := cb_heap_put (CbRun.store r) id "message" (cb_text_val message) in
    let s2 : CbStore := cb_heap_put s1 id "name" (cb_text_val name) in
    Pair.pair (cb_object id 0i64) (CbRun.with_store r s2)

// ─── conversion ───

/// `ToPrimitive` over the store: a primitive is itself, an array joins its
/// elements, and any other object is `[object Object]`.
///
/// A user `valueOf`/`toString` is NOT consulted. That is a deliberate Phase-3
/// limit, recorded in `interp_tests.mo`: §3's object model has no accessors yet, so
/// the only user function that could be found here is one a program assigned, and
/// honouring it would make every `+` a potential call with no way to tell a
/// reentrancy bug from a program's own recursion.
pub def cb_to_primitive (r : CbRun) (v : CbVal) : CbVal :=
    match cb_primitive_or_none v {
        Option.some p => p,
        Option.none => cb_prim_of_obj r v,
    }

def cb_prim_of_obj (r : CbRun) (v : CbVal) : CbVal :=
    match v {
        // An array's `toString` is `join(",")`, and join RECURSES into nested elements.
        // `cb_text_of_array` is that one path, so `String([1,[2,3]])` and
        // `[1,[2,3]].join()` cannot disagree.
        CbVal.cb_obj id shape => cb_text_val (cb_text_of_obj r id shape),
        // A function's string form is its source, which `coerce.mo` shortens.
        CbVal.cb_fn f => cb_text_val (cb_to_string_prim v),
        _ => cb_text_val (cb_to_string_prim v),
    }

def cb_text_of_obj (r : CbRun) (id : I64) (shape : I64) : String :=
    let _sh : I64 := shape in
    cb_text_of_obj_if r (cb_is_array r id) id

/// An array joins; a plain object is its tag.
def cb_text_of_obj_if (r : CbRun) (is_arr : Bool) (id : I64) : String :=
    if is_arr then cb_array_text r id else "[object Object]"

/// An array's text, by `join(",")` over its ELEMENT VALUES.
///
/// The elements come from `cb_array_nested_text`, which for a nested array reads the
/// elements already joined and wraps them in brackets ([1,[2,3]] is `1,2,3`) -- so a
/// nested array's text never re-enters `cb_to_string`, which is what keeps this
/// terminating. `cb_array_text_from` is where a cycle WOULD be, and the spec's answer is
/// the empty string for an element that reaches itself; §5 gives arrays a depth cap and
/// this def has no such input today.
#[terminating]
def cb_array_text (r : CbRun) (id : I64) : String :=
    List.intercalate "," (List.map (fn (v : CbVal) => cb_element_text r v) (cb_array_items (CbRun.store r) id))

/// One element's text: nullish is empty, and an OBJECT is its tag or its joined elements
/// -- never a re-entry into ToString, which is the cycle the termination checker found.
#[terminating]
def cb_element_text (r : CbRun) (v : CbVal) : String :=
    if CbVal.is_nullish v then "" else cb_element_value_text r v

#[terminating]
def cb_element_value_text (r : CbRun) (v : CbVal) : String :=
    match v {
        CbVal.cb_obj id shape => cb_element_obj_text r id shape,
        _ => cb_to_string_prim v,
    }

/// A nested array contributes its own joined text; a non-array object its tag.
#[terminating]
def cb_element_obj_text (r : CbRun) (id : I64) (shape : I64) : String :=
    let _sh : I64 := shape in
    cb_element_obj_text_if r (cb_is_array r id) id

#[terminating]
def cb_element_obj_text_if (r : CbRun) (is_arr : Bool) (id : I64) : String :=
    if is_arr then cb_array_text r id else "[object Object]"

/// Is this handle an array? An array is an object whose prototype is
/// `Array.prototype`, which is the one thing that distinguishes it here.
pub def cb_is_array (r : CbRun) (id : I64) : Bool :=
    I64.beq (cb_store_parent (CbRun.store r) id) (CbRealm.arr_proto r.realm)

/// `ToNumber`, including the object half.
pub def cb_to_number (r : CbRun) (v : CbVal) : F64 :=
    cb_to_number_prim (cb_to_primitive r v)

/// `ToString`, including the object half.
pub def cb_to_string (r : CbRun) (v : CbVal) : String :=
    cb_to_string_prim (cb_to_primitive r v)

/// The property key `v` names: a number formats through `ToString`, which is what
/// makes `a[1]` and `a["1"]` one slot.
pub def cb_to_key (r : CbRun) (v : CbVal) : String := cb_to_string r v

// ─── expression evaluation ───

/// Evaluate `e` in `env`.
///
/// One def per node kind, dispatched by a name scrutinee. The fuel is spent HERE,
/// once per node, which bounds a program by its syntax tree's size rather than by
/// wall-clock time: a loop re-evaluates its body node each iteration, so `while(1)`
/// still runs out.
#[partial]
pub def cb_eval_expr (r : CbRun) (env : I64) (e : CbExpr) : CbValue :=
    match CbRun.step r {
        Option.none => CbValue.cb_halt r,
        Option.some r1 => cb_eval_node r1 env (CbExpr.node e) (CbExpr.span e),
    }

#[partial]
def cb_eval_node (r : CbRun) (env : I64) (n : CbExprNode) (span : CbSpan) : CbValue :=
    match n {
        CbExprNode.ex_ident name => cb_eval_ident r env name,
        CbExprNode.ex_this => CbValue.cb_value r.this_ r,
        CbExprNode.ex_null => CbValue.cb_value CbVal.cb_null r,
        CbExprNode.ex_bool b => CbValue.cb_value (cb_bool_of b) r,
        CbExprNode.ex_num v is_int => CbValue.cb_value (cb_number v) r,
        CbExprNode.ex_str s => CbValue.cb_value (cb_string s) r,
        CbExprNode.ex_regex pattern flags => cb_eval_regex r pattern flags span,
        CbExprNode.ex_array items => cb_eval_array r env items,
        CbExprNode.ex_object props => cb_eval_object r env props,
        CbExprNode.ex_unary op operand => cb_eval_unary r env op operand span,
        CbExprNode.ex_update op prefix target => cb_eval_update r env op prefix target span,
        CbExprNode.ex_binary op lhs rhs => cb_eval_binary r env op lhs rhs span,
        CbExprNode.ex_logical op lhs rhs => cb_eval_logical r env op lhs rhs,
        CbExprNode.ex_cond c t f => cb_eval_cond r env c t f,
        CbExprNode.ex_assign op target value => cb_eval_assign r env op target value span,
        CbExprNode.ex_dest_assign target value => cb_eval_dest_assign r env target value span,
        CbExprNode.ex_seq items => cb_eval_seq r env items,
        CbExprNode.ex_member obj key computed optional =>
            cb_chain_value (cb_eval_member_chain r env obj key computed optional span),
        CbExprNode.ex_call callee args optional =>
            cb_chain_value (cb_eval_call_chain r env callee args optional span),
        CbExprNode.ex_function name params body => cb_eval_function r env name params body,
        CbExprNode.ex_class name elts => cb_eval_class r env name elts,
        CbExprNode.ex_arrow params expr_body block_body =>
            cb_eval_arrow r env params expr_body block_body,
        // `( e )` is transparent to evaluation: the node exists so the PARSER can
        // enforce the `??` mixing rule, and a runtime that treated it as a step
        // would be paying for a parse-time fact.
        CbExprNode.ex_paren value => cb_eval_expr r env value,
        // `...x` only means something inside an argument list or an array literal,
        // and both of those unwrap it themselves.
        CbExprNode.ex_spread value => cb_eval_expr r env value,
        CbExprNode.ex_template tag quasis exprs =>
            cb_eval_template r env tag quasis exprs span,
        CbExprNode.ex_new callee args parens =>
            let _p : Bool := parens in
            cb_eval_new r env callee args span,
    }

/// A name: a binding, or a `ReferenceError`.
def cb_eval_ident (r : CbRun) (env : I64) (name : String) : CbValue :=
    match cb_lookup r env name {
        CbLookup.cb_look_found v => CbValue.cb_value v r,
        CbLookup.cb_look_tdz => cb_throw_error r 4i64 "ReferenceError"
            (String.concat name " is not defined"),
        CbLookup.cb_look_missing => cb_throw_error r 4i64 "ReferenceError"
            (String.concat name " is not defined"),
    }

/// Throw an error object of `kind` with `message`, which a `catch` can bind.
pub def cb_throw_error (r : CbRun) (kind : I64) (name : String) (message : String) : CbValue :=
    match cb_make_error r kind name message {
        Pair.pair v r1 => CbValue.cb_throw v r1,
    }

/// A regex literal: `motes/regex` owns the grammar and this phase has no `RegExp`
/// object, so the literal is a thrown `SyntaxError` with a message that says so.
/// A construct in §3's right-hand column is a positioned diagnostic, never a
/// silent wrong answer.
def cb_eval_regex (r : CbRun) (pattern : String) (flags : String) (span : CbSpan) : CbValue :=
    let _p : String := pattern in
    let _f : String := flags in
    let _s : CbSpan := span in
    cb_throw_error r 3i64 "SyntaxError" "regular expressions are not supported yet"

// ─── literals ───

/// Evaluate a list of expressions, in order.
#[partial]
pub def cb_eval_list (r : CbRun) (env : I64) (items : List CbExpr) : CbListStep :=
    cb_eval_list_step r env items

#[partial]
def cb_eval_list_step (r : CbRun) (env : I64) (items : List CbExpr) : CbListStep :=
    match items {
        List.empty => CbListStep.cb_list_ok List.empty r,
        List.cons e rest => cb_eval_list_one r env e rest,
    }

#[partial]
def cb_eval_list_one (r : CbRun) (env : I64) (e : CbExpr) (rest : List CbExpr) : CbListStep :=
    match cb_eval_expr r env e {
        CbValue.cb_value v r1 => cb_eval_list_rest r1 env v rest,
        CbValue.cb_throw v r1 => CbListStep.cb_list_throw v r1,
        CbValue.cb_halt r1 => CbListStep.cb_list_halt r1,
        CbValue.cb_broken err r1 => CbListStep.cb_list_broken err r1,
    }

#[partial]
def cb_eval_list_rest (r : CbRun) (env : I64) (v : CbVal) (rest : List CbExpr) : CbListStep :=
    match cb_eval_list_step r env rest {
        CbListStep.cb_list_ok vs r1 => CbListStep.cb_list_ok (List.cons v vs) r1,
        CbListStep.cb_list_throw e r1 => CbListStep.cb_list_throw e r1,
        CbListStep.cb_list_halt r1 => CbListStep.cb_list_halt r1,
        CbListStep.cb_list_broken err r1 => CbListStep.cb_list_broken err r1,
    }

/// `[a, b]`: an array object with `0..n-1` and a `length`.
def cb_eval_array_at (r : CbRun) (vs : List CbVal) : CbValue :=
    match cb_array_from (CbRun.store r) vs (CbRealm.arr_proto r.realm) {
        Pair.pair id s1 => CbValue.cb_value (cb_object id 0i64) (CbRun.with_store r s1),
    }

#[partial]
def cb_eval_array (r : CbRun) (env : I64) (items : List CbExpr) : CbValue :=
    match cb_eval_list_step r env items {
        CbListStep.cb_list_ok vs r1 => cb_eval_array_at r1 vs,
        CbListStep.cb_list_throw e r1 => CbValue.cb_throw e r1,
        CbListStep.cb_list_halt r1 => CbValue.cb_halt r1,
        CbListStep.cb_list_broken err r1 => CbValue.cb_broken err r1,
    }

// ─── template literals ───

/// `` `a${x}b${y}c` `` and `` tag`…` ``. The tag (when there is one) is
/// evaluated FIRST, then the substitutions left to right, then either the
/// splice or the call -- which is the spec's order and the order a side-effecting
/// substitution can observe.
#[partial]
def cb_eval_template (r : CbRun) (env : I64) (tag : Option CbExpr) (quasis : List CbStr)
    (exprs : List CbExpr) (span : CbSpan) : CbValue :=
    match tag {
        Option.none => cb_template_eval_exprs r env Option.none quasis exprs span,
        Option.some t => cb_template_eval_tag r env t quasis exprs span,
    }

#[partial]
def cb_template_eval_tag (r : CbRun) (env : I64) (t : CbExpr) (quasis : List CbStr)
    (exprs : List CbExpr) (span : CbSpan) : CbValue :=
    match cb_eval_expr r env t {
        CbValue.cb_value tv r1 =>
            cb_template_eval_exprs r1 env (Option.some tv) quasis exprs span,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_template_eval_exprs (r : CbRun) (env : I64) (tag : Option CbVal) (quasis : List CbStr)
    (exprs : List CbExpr) (span : CbSpan) : CbValue :=
    match cb_eval_list_step r env exprs {
        CbListStep.cb_list_ok vs r1 => cb_template_finish r1 tag quasis vs span,
        CbListStep.cb_list_throw e r1 => CbValue.cb_throw e r1,
        CbListStep.cb_list_halt r1 => CbValue.cb_halt r1,
        CbListStep.cb_list_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_template_finish (r : CbRun) (tag : Option CbVal) (quasis : List CbStr) (vs : List CbVal)
    (span : CbSpan) : CbValue :=
    match tag {
        Option.none =>
            CbValue.cb_value (cb_string (cb_str_new (cb_template_units r quasis vs))) r,
        Option.some tv => cb_template_call r tv quasis vs span,
    }

/// The tagged call: `tag(strings, ...values)`, where `strings` is an array of
/// the cooked quasis. DEVIATION from the spec, recorded rather than hidden: the
/// array is not frozen and carries no `raw` property, because Phase 3 has no
/// property attributes -- the cooked strings are what a realistic tag reads.
#[partial]
def cb_template_call (r : CbRun) (tv : CbVal) (quasis : List CbStr) (vs : List CbVal)
    (span : CbSpan) : CbValue :=
    match cb_array_from (CbRun.store r) (cb_template_str_vals quasis)
        (CbRealm.arr_proto r.realm) {
        Pair.pair id s1 =>
            cb_call_values (CbRun.with_store r s1) tv CbVal.cb_undefined
                (List.cons (cb_object id 0i64) vs) span,
    }

/// The quasis as string VALUES, for the template-strings array.
#[terminating]
def cb_template_str_vals (quasis : List CbStr) : List CbVal :=
    match quasis {
        List.empty => List.empty,
        List.cons q rest => List.cons (cb_string q) (cb_template_str_vals rest),
    }

/// The spliced result as CODE UNITS: quasi0, then each substitution's ToString
/// units followed by the next quasi. Units rather than text, so a lone
/// surrogate in a string value survives -- the text boundary would replace it
/// with U+FFFD.
#[terminating]
def cb_template_units (r : CbRun) (quasis : List CbStr) (vs : List CbVal) : List I64 :=
    match quasis {
        List.empty => List.empty,
        List.cons q rest => List.append (CbStr.to_units q) (cb_template_splice r rest vs),
    }

#[terminating]
def cb_template_splice (r : CbRun) (quasis : List CbStr) (vs : List CbVal) : List I64 :=
    match vs {
        List.empty => cb_template_all_units quasis,
        List.cons v more => cb_template_splice_one r quasis v more,
    }

#[terminating]
def cb_template_splice_one (r : CbRun) (quasis : List CbStr) (v : CbVal) (more : List CbVal)
    : List I64 :=
    match quasis {
        List.empty => cb_units_of_val r v,
        List.cons q rest =>
            List.append (cb_units_of_val r v)
                (List.append (CbStr.to_units q) (cb_template_splice r rest more)),
    }

/// Any quasis left when the values run out. The parser builds n+1 quasis for n
/// values, so this is only reachable on a list-length bug, and appending what
/// remains is the graceful answer.
#[terminating]
def cb_template_all_units (quasis : List CbStr) : List I64 :=
    match quasis {
        List.empty => List.empty,
        List.cons q rest => List.append (CbStr.to_units q) (cb_template_all_units rest),
    }

/// A value's ToString as CODE UNITS: a string value contributes its own units
/// (a lone surrogate survives), and anything else crosses the text boundary
/// once.
def cb_units_of_val (r : CbRun) (v : CbVal) : List I64 :=
    match v {
        CbVal.cb_str s => CbStr.to_units s,
        _ => cb_units_of_text (cb_to_string r v),
    }

/// `{ a: 1, b }`: an ordinary object with `Object.prototype` as its prototype.
///
/// The last value is the object, so a `{}` literal is an empty object rather than
/// `undefined`.
#[partial]
def cb_eval_object (r : CbRun) (env : I64) (props : List CbProp) : CbValue :=
    match cb_heap_object (CbRun.store r) (CbRealm.obj_proto r.realm) {
        Pair.pair id s1 => cb_eval_props (CbRun.with_store r s1) env id props,
    }

#[partial]
def cb_eval_props (r : CbRun) (env : I64) (id : I64) (props : List CbProp) : CbValue :=
    match props {
        List.empty => CbValue.cb_value (cb_object id 0i64) r,
        List.cons p rest => cb_eval_prop r env id p rest,
    }

#[partial]
def cb_eval_prop (r : CbRun) (env : I64) (id : I64) (p : CbProp) (rest : List CbProp) : CbValue :=
    match cb_eval_expr r env p.value {
        CbValue.cb_value v r1 => cb_eval_prop_key r1 env id v p rest,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// The key of a property, then the write. A computed key (`{ [k]: v }`) is
/// evaluated; a plain one is already its own name.
#[partial]
def cb_eval_prop_key (r : CbRun) (env : I64) (id : I64) (v : CbVal) (p : CbProp)
    (rest : List CbProp) : CbValue :=
    match p.key {
        Option.some k => cb_eval_props (cb_obj_put r id k v) env id rest,
        Option.none => cb_eval_prop_computed r env id v p rest,
    }

#[partial]
def cb_eval_prop_computed (r : CbRun) (env : I64) (id : I64) (v : CbVal) (p : CbProp)
    (rest : List CbProp) : CbValue :=
    match p.key_expr {
        Option.some ke => cb_eval_prop_key_expr r env id v ke rest,
        // Neither a name nor an expression: a shape the parser cannot build, so
        // this arm is unreachable and answers the last value rather than guessing.
        Option.none => cb_eval_props r env id rest,
    }

#[partial]
def cb_eval_prop_key_expr (r : CbRun) (env : I64) (id : I64) (v : CbVal) (ke : CbExpr)
    (rest : List CbProp) : CbValue :=
    match cb_eval_expr r env ke {
        CbValue.cb_value kv r1 =>
            cb_eval_props (cb_obj_put r1 id (cb_to_key r1 kv) v) env id rest,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

def cb_obj_put (r : CbRun) (id : I64) (k : String) (v : CbVal) : CbRun :=
    CbRun.with_store r (cb_set_prop (CbRun.store r) id k v)

// ─── functions ───

/// A user function's value, born with its `.prototype` object: a fresh object
/// whose own prototype is `Object.prototype` and whose `constructor` property
/// points back at the function. §3 deferred the constructor surface; `new` is
/// what makes the prototype reachable, so it is allocated here, at the one
/// place every user function is created (declarations, hoisting, expressions).
/// Answers the value and the run carrying the two store writes.
def cb_fn_with_proto (r : CbRun) (name : String) (params : List CbParam) (body : List CbStmt)
    (env : I64) : Pair CbVal CbRun :=
    match cb_heap_object (CbRun.store r) (CbRealm.obj_proto r.realm) {
        Pair.pair pid s1 => cb_fn_with_proto_at r name params body env pid s1,
    }

/// The `_at` half: `pid` is written as the closure's proto field and as the
/// `constructor` property's key, which one arm binder cannot do, so it arrives
/// as a parameter.
def cb_fn_with_proto_at (r : CbRun) (name : String) (params : List CbParam) (body : List CbStmt)
    (env : I64) (pid : I64) (s1 : CbStore) : Pair CbVal CbRun :=
    let r1 : CbRun := CbRun.with_store r s1 in
    let fnv : CbVal := cb_fn_of name params body env pid in
    let s2 : CbStore := cb_heap_put (CbRun.store r1) pid "constructor" fnv in
    Pair.pair fnv (CbRun.with_store r1 s2)

/// A function expression: a closure over `env`.
///
/// A NAMED function expression binds its own name inside its body, which is what
/// makes `var f = function g() { return g; }` work; the binding is installed on an
/// environment the closure itself captures, so the recursion terminates.
def cb_eval_function (r : CbRun) (env : I64) (name : Option String) (params : List CbParam)
    (body : List CbStmt) : CbValue :=
    match name {
        Option.none => cb_eval_fn_anon r env params body,
        Option.some n => cb_eval_named_fn r env n params body,
    }

def cb_eval_fn_anon (r : CbRun) (env : I64) (params : List CbParam) (body : List CbStmt)
    : CbValue :=
    match cb_fn_with_proto r "" params body env {
        Pair.pair fnv r1 => CbValue.cb_value fnv r1,
    }

def cb_eval_named_fn (r : CbRun) (env : I64) (name : String) (params : List CbParam)
    (body : List CbStmt) : CbValue :=
    cb_eval_named_fn_env r env (cb_env_child r env) name params body

def cb_eval_named_fn_env (r0 : CbRun) (env : I64) (child : Pair I64 CbRun) (name : String)
    (params : List CbParam) (body : List CbStmt) : CbValue :=
    match child {
        Pair.pair cid r1 => cb_eval_named_fn_bind r1 cid name params body,
    }

/// The self-binding. The closure is created ONCE and named once as the slot's value
/// and once as the answer, which needs the payload twice: `Shared.of` is the
/// sanctioned route for a `List`, which has no `Copy` instance.
def cb_eval_named_fn_bind (r : CbRun) (cid : I64) (name : String) (params : List CbParam)
    (body : List CbStmt) : CbValue :=
    cb_named_fn_make r cid name (Shared.of params) (Shared.of body)

def cb_named_fn_make (r : CbRun) (cid : I64) (name : String) (params : Shared (List CbParam))
    (body : Shared (List CbStmt)) : CbValue :=
    Shared.read_with (fn p => Shared.read_with (fn b => cb_named_fn_at r cid name p b) body) params

def cb_named_fn_at (r : CbRun) (cid : I64) (name : String) (params : List CbParam)
    (body : List CbStmt) : CbValue :=
    match cb_fn_with_proto r name params body cid {
        Pair.pair fnv r1 => cb_named_fn_store r1 cid name fnv,
    }

def cb_named_fn_store (r : CbRun) (cid : I64) (name : String) (fnv : CbVal) : CbValue :=
    CbValue.cb_value fnv (CbRun.with_store r (cb_env_bind (CbRun.store r) cid name fnv))

/// An arrow: its `this` is the one in scope HERE, not the one at the call.
def cb_eval_arrow (r : CbRun) (env : I64) (params : List CbParam) (expr_body : Option CbExpr)
    (block_body : List CbStmt) : CbValue :=
    match expr_body {
        // `x => x + 1` keeps its expression, wrapped in a body that returns it, so
        // there is exactly one call path and one `return` handler.
        Option.some e => cb_arrow_expr r env params e,
        Option.none => CbValue.cb_value (cb_arrow_of params block_body env r.this_) r,
    }

def cb_arrow_expr (r : CbRun) (env : I64) (params : List CbParam) (e : CbExpr) : CbValue :=
    let body : List CbStmt :=
        List.cons (cb_stmt (CbStmtNode.st_return (Option.some e)) (CbExpr.span e)) List.empty in
    CbValue.cb_value (cb_arrow_of params body env r.this_) r

// ─── new ───

/// `new F(args)`: evaluate the callee, then the arguments, then construct.
#[partial]
def cb_eval_new (r : CbRun) (env : I64) (callee : CbExpr) (args : List CbExpr) (span : CbSpan)
    : CbValue :=
    match cb_eval_expr r env callee {
        CbValue.cb_value f r1 => cb_new_args r1 env f args span,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_new_args (r : CbRun) (env : I64) (f : CbVal) (args : List CbExpr) (span : CbSpan)
    : CbValue :=
    match cb_eval_list_step r env args {
        CbListStep.cb_list_ok vs r1 => cb_new_value r1 f vs span,
        CbListStep.cb_list_throw e r1 => CbValue.cb_throw e r1,
        CbListStep.cb_list_halt r1 => CbValue.cb_halt r1,
        CbListStep.cb_list_broken err r1 => CbValue.cb_broken err r1,
    }

/// Construct from an evaluated callee. Only a function can be constructed at
/// all; anything else is the spec's TypeError.
#[partial]
def cb_new_value (r : CbRun) (f : CbVal) (args : List CbVal) (span : CbSpan) : CbValue :=
    match f {
        CbVal.cb_fn clo => cb_new_fn r clo args span,
        _ => cb_throw_error r 1i64 "TypeError" "value is not a constructor",
    }

#[partial]
def cb_new_fn (r : CbRun) (clo : CbFn) (args : List CbVal) (span : CbSpan) : CbValue :=
    match clo.native {
        Option.some key => cb_new_native r key clo args span,
        Option.none => cb_new_user r clo args span,
    }

/// A builtin constructor: the native call already answers the constructed
/// object (an error, an array, …), which is exactly the spec's object-return
/// override, so `new` dispatches to the same table a call does. Only the
/// constructor keys are constructible; `new Math.floor(1)` is a TypeError.
/// DEVIATION, recorded: `new String(v)` / `new Number(v)` / `new Boolean(v)`
/// answer the PRIMITIVE the call answers, where the spec wraps it in an object.
#[partial]
def cb_new_native (r : CbRun) (key : String) (clo : CbFn) (args : List CbVal) (span : CbSpan)
    : CbValue :=
    if cb_native_is_ctor key then cb_call_native r key CbVal.cb_undefined args span
    else cb_throw_error r 1i64 "TypeError" (String.concat clo.name " is not a constructor")

/// The builtin keys a `new` may dispatch to: the constructors the native table
/// already answers an object for.
def cb_native_is_ctor (key : String) : Bool :=
    if String.beq key "Object" then true
    else if String.beq key "Array" then true
    else if String.beq key "String" then true
    else if String.beq key "Number" then true
    else if String.beq key "Boolean" then true
    else if String.beq key "Error" then true
    else if String.beq key "TypeError" then true
    else if String.beq key "RangeError" then true
    else if String.beq key "SyntaxError" then true
    else String.beq key "ReferenceError"

/// A user function: arrows are not constructible, and neither is anything
/// without a `.prototype` -- a class METHOD, which the spec's MethodDefinition
/// makes without [[Construct]]. Everything else builds the fresh object on
/// `F.prototype`.
#[partial]
def cb_new_user (r : CbRun) (clo : CbFn) (args : List CbVal) (span : CbSpan) : CbValue :=
    if clo.arrow then cb_throw_error r 1i64 "TypeError" "an arrow function is not a constructor"
    else if I64.lt clo.proto 0i64 then
        cb_throw_error r 1i64 "TypeError" (String.concat clo.name " is not a constructor")
    else cb_new_user_alloc r clo args span

#[partial]
def cb_new_user_alloc (r : CbRun) (clo : CbFn) (args : List CbVal) (span : CbSpan) : CbValue :=
    match cb_heap_object (CbRun.store r) clo.proto {
        Pair.pair oid s1 =>
            let r1 : CbRun := CbRun.with_store r s1 in
            cb_new_user_call r1 clo (cb_object oid 0i64) args span,
    }

/// The call, with `this` bound to the fresh object.
#[partial]
def cb_new_user_call (r : CbRun) (clo : CbFn) (fresh : CbVal) (args : List CbVal) (span : CbSpan)
    : CbValue :=
    match cb_call_closure r clo fresh args span {
        CbValue.cb_value v r1 => cb_new_result r1 fresh v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// The constructor's return overrides the fresh object only when it is an
/// object; a primitive return is discarded and the fresh object answers.
def cb_new_result (r : CbRun) (fresh : CbVal) (v : CbVal) : CbValue :=
    match v {
        CbVal.cb_obj _ _ => CbValue.cb_value v r,
        _ => CbValue.cb_value fresh r,
    }

// ─── class ───

/// A class's value: the constructor function, with every method installed on
/// its `.prototype` object. The shape mirrors `cb_eval_function`: the Option
/// is matched FIRST, so each path holds a plain name (or none), and the
/// element list travels as a `Shared` because it is read twice -- once to find
/// the constructor, once to install the methods. The class name, when present,
/// is bound in a child environment that the constructor and every method
/// capture -- the same shape a named function expression uses for its own
/// name, so `class C { m() { return C; } }` works. DEVIATION, recorded: the
/// realm's prototype objects are siblings under one root, so a method read
/// still walks that flat chain.
#[partial]
def cb_eval_class (r : CbRun) (env : I64) (name : Option String) (elts : List CbClassElt) : CbValue :=
    match name {
        Option.none => cb_eval_class_anon r env elts,
        Option.some n => cb_eval_class_named r env n elts,
    }

/// The anonymous path: the constructor is named "" and no inner name is bound.
def cb_eval_class_anon (r : CbRun) (env : I64) (elts : List CbClassElt) : CbValue :=
    match cb_env_child r env {
        Pair.pair cid r1 => cb_class_make r1 cid "" false elts,
    }

/// The named path: the name is bound in the child scope once the constructor
/// exists, exactly what `cb_named_fn_store` does for a function expression.
def cb_eval_class_named (r : CbRun) (env : I64) (name : String) (elts : List CbClassElt) : CbValue :=
    match cb_env_child r env {
        Pair.pair cid r1 => cb_class_make r1 cid name true elts,
    }

/// The shared core. `nameText` is the constructor's `.name` and `bindName` says
/// whether it is also bound in `cid` (the named path); both are `Copy`, so they
/// may be named freely. `elts` is read twice, so it goes through `Shared.of` --
/// the sanctioned route for a `List`, which has no `Copy` instance.
#[partial]
def cb_class_make (r : CbRun) (cid : I64) (nameText : String) (bindName : Bool)
    (elts : List CbClassElt) : CbValue :=
    let shared : Shared (List CbClassElt) := Shared.of elts in
    Shared.read_with (fn es => cb_class_make_ctor r cid nameText bindName shared es) shared

/// The constructor half: find the `constructor` element (or the default empty
/// one) and build the closure, capturing `cid` so the class name is in scope
/// inside the body. Both scrutinees are bound before the match, per the step
/// discipline.
#[partial]
def cb_class_make_ctor (r : CbRun) (cid : I64) (nameText : String) (bindName : Bool)
    (shared : Shared (List CbClassElt)) (es : List CbClassElt) : CbValue :=
    let ctor : Pair (List CbParam) (List CbStmt) := cb_class_ctor es in
    match ctor {
        Pair.pair cparams cbody =>
            cb_class_make_ctor_go r cid nameText bindName shared cparams cbody,
    }

#[partial]
def cb_class_make_ctor_go (r : CbRun) (cid : I64) (nameText : String) (bindName : Bool)
    (shared : Shared (List CbClassElt)) (cparams : List CbParam) (cbody : List CbStmt) : CbValue :=
    let made : Pair CbVal CbRun := cb_fn_with_proto r nameText cparams cbody cid in
    match made {
        Pair.pair ctorVal r1 => cb_class_make_methods r1 cid nameText bindName shared ctorVal,
    }

/// The methods half: bind the inner name if this is the named path, then read
/// the element list a second time and install each method on the constructor's
/// prototype.
#[partial]
def cb_class_make_methods (r : CbRun) (cid : I64) (nameText : String) (bindName : Bool)
    (shared : Shared (List CbClassElt)) (ctorVal : CbVal) : CbValue :=
    let r1 : CbRun := cb_class_bind_name r cid nameText bindName ctorVal in
    Shared.read_with (fn es => cb_class_install_answer r1 cid es ctorVal) shared

/// The inner name binding: the named path binds the class name in the child
/// scope the constructor and the methods capture; the anonymous path binds
/// nothing.
def cb_class_bind_name (r : CbRun) (cid : I64) (nameText : String) (bindName : Bool)
    (ctorVal : CbVal) : CbRun :=
    if bindName then CbRun.with_store r (cb_env_bind (CbRun.store r) cid nameText ctorVal)
    else r

/// The answer: install the methods on the constructor's prototype (the handle
/// is read out of the constructor's payload) and answer the constructor itself.
#[partial]
def cb_class_install_answer (r : CbRun) (cid : I64) (es : List CbClassElt) (ctorVal : CbVal)
    : CbValue :=
    match cb_val_as_fn ctorVal {
        Option.some clo => CbValue.cb_value ctorVal (cb_class_install r cid clo.proto es),
        Option.none => CbValue.cb_value ctorVal r,
    }

/// The constructor's params and body: the `constructor` element if the class
/// has one, else the default empty constructor.
def cb_class_ctor (elts : List CbClassElt) : Pair (List CbParam) (List CbStmt) :=
    match elts {
        List.empty => Pair.pair List.empty List.empty,
        List.cons e rest => cb_class_ctor_step e rest,
    }

#[terminating]
def cb_class_ctor_step (e : CbClassElt) (rest : List CbClassElt) : Pair (List CbParam) (List CbStmt) :=
    match e {
        CbClassElt.cb_elt_ctor p b _ => Pair.pair p b,
        CbClassElt.cb_elt_method _name _params _body _span => cb_class_ctor rest,
    }

/// Install each method element on the prototype handle; constructor elements
/// are skipped (the constructor was already built from them). The walk is
/// structural -- `rest` shrinks at every step -- but the checker cannot see
/// through the three-def helper chain, so the family carries `#[partial]`
/// like the eval cycle around it.
#[partial]
def cb_class_install (r : CbRun) (cid : I64) (proto : I64) (elts : List CbClassElt) : CbRun :=
    match elts {
        List.empty => r,
        List.cons e rest => cb_class_install_one r cid proto e rest,
    }

#[partial]
def cb_class_install_one (r : CbRun) (cid : I64) (proto : I64) (e : CbClassElt)
    (rest : List CbClassElt) : CbRun :=
    match e {
        CbClassElt.cb_elt_ctor _ _ _ => cb_class_install r cid proto rest,
        CbClassElt.cb_elt_method name params body _ =>
            cb_class_install_method r cid proto name params body rest,
    }

/// A method is built WITHOUT a `.prototype` object: the spec's MethodDefinition
/// has no [[Construct]], so `new o.m()` must throw -- which `cb_new_user`
/// answers from the -1 proto handle. `cb_fn_proto_read` already answers
/// `undefined` for `.prototype` on such a function, which is also the spec's
/// answer. This also saves one object allocation per method.
#[partial]
def cb_class_install_method (r : CbRun) (cid : I64) (proto : I64) (name : String)
    (params : List CbParam) (body : List CbStmt) (rest : List CbClassElt) : CbRun :=
    let mval : CbVal := cb_fn_of name params body cid -1i64 in
    cb_class_install (CbRun.with_store r (cb_heap_put (CbRun.store r) proto name mval))
        cid proto rest

/// A class DECLARATION: evaluate the constructor, then bind the name. The
/// hoisting pass already declared the TDZ slot, so this is the initialisation,
/// exactly what a `let` with an initialiser does.
#[partial]
def cb_exec_class (r : CbRun) (env : I64) (name : String) (elts : List CbClassElt) : CbFlow :=
    match cb_eval_class r env (Option.some name) elts {
        CbValue.cb_value v r1 =>
            CbFlow.cb_normal CbVal.cb_undefined (cb_bind_one_name r1 env name v true),
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

// ─── unary, update, binary ───

#[partial]
def cb_eval_unary (r : CbRun) (env : I64) (op : CbUnOp) (operand : CbExpr) (span : CbSpan)
    : CbValue :=
    match op {
        CbUnOp.cb_un_typeof => cb_eval_typeof r env operand,
        CbUnOp.cb_un_void => cb_eval_void r env operand,
        CbUnOp.cb_un_delete => cb_eval_delete r env operand span,
        CbUnOp.cb_un_not => cb_eval_not r env operand,
        CbUnOp.cb_un_neg => cb_eval_neg r env operand,
        CbUnOp.cb_un_plus => cb_eval_plus r env operand,
        CbUnOp.cb_un_bitnot => cb_eval_bitnot r env operand,
    }

/// `typeof x` does NOT throw on an undeclared name, which is the one place a
/// missing binding is observable without an error and the reason this def exists
/// rather than evaluating the operand first.
#[partial]
def cb_eval_typeof (r : CbRun) (env : I64) (operand : CbExpr) : CbValue :=
    match CbExpr.node operand {
        CbExprNode.ex_ident name => cb_typeof_ident r env name,
        _ => cb_typeof_value r env operand,
    }

#[partial]
def cb_typeof_ident (r : CbRun) (env : I64) (name : String) : CbValue :=
    match cb_lookup r env name {
        CbLookup.cb_look_missing => CbValue.cb_value (cb_text_val "undefined") r,
        _ => cb_typeof_value r env (cb_ident_expr name)
    }

/// A name as an expression node, for the two places that need to re-enter the
/// ordinary path.
def cb_ident_expr (name : String) : CbExpr :=
    cb_ex (CbExprNode.ex_ident name) (CbSpan.zero 0i64)

def cb_typeof_value (r : CbRun) (env : I64) (operand : CbExpr) : CbValue :=
    match cb_eval_expr r env operand {
        CbValue.cb_value v r1 => CbValue.cb_value (cb_text_val (CbVal.type_of v)) r1,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

def cb_eval_void (r : CbRun) (env : I64) (operand : CbExpr) : CbValue :=
    match cb_eval_expr r env operand {
        CbValue.cb_value _ r1 => CbValue.cb_value CbVal.cb_undefined r1,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

def cb_eval_not (r : CbRun) (env : I64) (operand : CbExpr) : CbValue :=
    match cb_eval_expr r env operand {
        CbValue.cb_value v r1 => CbValue.cb_value (cb_bool_of (Bool.not (cb_truthy v))) r1,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

def cb_eval_neg (r : CbRun) (env : I64) (operand : CbExpr) : CbValue :=
    match cb_eval_expr r env operand {
        CbValue.cb_value v r1 => CbValue.cb_value (cb_number (F64.neg (cb_to_number r1 v))) r1,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

def cb_eval_plus (r : CbRun) (env : I64) (operand : CbExpr) : CbValue :=
    match cb_eval_expr r env operand {
        CbValue.cb_value v r1 => CbValue.cb_value (cb_number (cb_to_number r1 v)) r1,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

def cb_eval_bitnot (r : CbRun) (env : I64) (operand : CbExpr) : CbValue :=
    match cb_eval_expr r env operand {
        CbValue.cb_value v r1 =>
            CbValue.cb_value (cb_number_of_i64 (I64.not (cb_to_int32 (cb_to_number r1 v)))) r1,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// `delete a.b`: the answer is a Bool, and deleting a name is a syntax error in
/// strict code and a `false` here.
#[partial]
def cb_eval_delete (r : CbRun) (env : I64) (operand : CbExpr) (span : CbSpan) : CbValue :=
    let n := CbExpr.node operand in
    match n {
        CbExprNode.ex_member obj key computed optional =>
            cb_delete_member r env obj key computed optional span,
        _ => CbValue.cb_value (cb_bool_of false) r,
    }

/// `delete a?.b` short-circuits to `true` when the chain does -- the spec's
/// rule that deleting through a short-circuited optional chain succeeds --
/// so the receiver is chain-evaluated here rather than plainly evaluated.
#[partial]
def cb_delete_member (r : CbRun) (env : I64) (obj : CbExpr) (key : CbExpr) (computed : Bool)
    (optional : Bool) (span : CbSpan) : CbValue :=
    let _s : CbSpan := span in
    let c := cb_eval_chain r env obj in
    cb_delete_member_of r env c key computed optional

#[partial]
def cb_delete_member_of (r : CbRun) (env : I64) (c : CbChain) (key : CbExpr) (computed : Bool)
    (optional : Bool) : CbValue :=
    match c {
        { v, broken } => cb_delete_member_step r env v broken key computed optional,
    }

#[partial]
def cb_delete_member_step (r : CbRun) (env : I64) (ov : CbValue) (broken : Bool) (key : CbExpr)
    (computed : Bool) (optional : Bool) : CbValue :=
    if broken then cb_delete_broken ov
    else cb_delete_member_recv r env ov key computed optional

/// A short-circuited delete answers TRUE -- the spec's rule for
/// `delete a?.b` when `a` is nullish -- carrying the run the chain threaded so
/// earlier store updates are not lost.
def cb_delete_broken (v : CbValue) : CbValue :=
    match v {
        CbValue.cb_value _ r => CbValue.cb_value (cb_bool_of true) r,
        CbValue.cb_throw e r => CbValue.cb_throw e r,
        CbValue.cb_halt r => CbValue.cb_halt r,
        CbValue.cb_broken err r => CbValue.cb_broken err r,
    }

#[partial]
def cb_delete_member_recv (r : CbRun) (env : I64) (ov : CbValue) (key : CbExpr) (computed : Bool)
    (optional : Bool) : CbValue :=
    match ov {
        CbValue.cb_value v r1 =>
            if Bool.and optional (CbVal.is_nullish v) then CbValue.cb_value (cb_bool_of true) r1
            else cb_delete_key r1 env v key computed,
        _ => ov,
    }

/// `delete o.name` / `delete o[k]`. The `computed` flag decides, as in
/// `cb_member_read`: deciding from the key's node makes `delete o[k]` delete the
/// property literally named `k`.
#[partial]
def cb_delete_key (r : CbRun) (env : I64) (ov : CbVal) (key : CbExpr) (computed : Bool)
    : CbValue :=
    if computed then cb_delete_computed r env ov key else cb_delete_static r ov key

#[partial]
def cb_delete_static (r : CbRun) (ov : CbVal) (key : CbExpr) : CbValue :=
    match CbExpr.node key {
        CbExprNode.ex_ident name => cb_delete_answer (cb_delete_prop r ov name),
        _ => CbValue.cb_value (cb_bool_of false) r,
    }

def cb_delete_computed (r : CbRun) (env : I64) (ov : CbVal) (key : CbExpr) : CbValue :=
    match cb_eval_expr r env key {
        CbValue.cb_value kv r1 => cb_delete_answer (cb_delete_prop r1 ov (cb_to_key r1 kv)),
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// The answer of a `delete`: a Bool, with the store the removal produced.
def cb_delete_answer (p : Pair Bool CbRun) : CbValue :=
    match p {
        Pair.pair ok r => CbValue.cb_value (cb_bool_of ok) r,
    }

/// Delete `name` through `ov`, answering whether the receiver was an object (which
/// is what `delete (1).x` must answer: `false`, not a throw, in sloppy mode).
def cb_delete_prop (r : CbRun) (ov : CbVal) (name : String) : Pair Bool CbRun :=
    match ov {
        CbVal.cb_obj id shape => cb_delete_at r id shape name,
        _ => Pair.pair false r,
    }

/// The `..._at` split: an arm binder may not be read again after it is answered.
def cb_delete_at (r : CbRun) (id : I64) (shape : I64) (name : String) : Pair Bool CbRun :=
    let _sh : I64 := shape in
    Pair.pair true (CbRun.with_store r (cb_heap_delete (CbRun.store r) id name))

// ─── ++ and -- ───

/// `++x` / `x++`: read, add one, write back, answer the new (prefix) or old
/// (postfix) value.
#[partial]
def cb_eval_update (r : CbRun) (env : I64) (op : CbUpdateOp) (prefix : Bool) (target : CbExpr)
    (span : CbSpan) : CbValue :=
    match CbExpr.node target {
        CbExprNode.ex_ident name => cb_update_name r env op prefix name,
        // The parser rejects an optional chain as an update target, so the
        // flag is unreachable here; it is bound to keep the match total.
        CbExprNode.ex_member obj key computed _ =>
            cb_update_member r env op prefix obj key computed span,
        _ => cb_broken_at r span "`++` on something that is not a reference",
    }

/// The new value: `ToNumber` then ±1.
def cb_update_value (op : CbUpdateOp) (old : F64) : F64 :=
    match op {
        CbUpdateOp.cb_update_inc => old + 1.0,
        CbUpdateOp.cb_update_dec => old - 1.0,
    }

def cb_update_name (r : CbRun) (env : I64) (op : CbUpdateOp) (prefix : Bool) (name : String)
    : CbValue :=
    match cb_lookup r env name {
        CbLookup.cb_look_found v => cb_update_name_write r env op prefix name (cb_to_number r v),
        CbLookup.cb_look_tdz =>
            cb_throw_error r 4i64 "ReferenceError"
                (String.concat name " is not defined"),
        CbLookup.cb_look_missing =>
            cb_throw_error r 4i64 "ReferenceError"
                (String.concat name " is not defined"),
    }

def cb_update_name_write (r : CbRun) (env : I64) (op : CbUpdateOp) (prefix : Bool)
    (name : String) (old : F64) : CbValue :=
    let next : F64 := cb_update_value op old in
    match cb_assign_existing r env name (cb_number next) {
        Pair.pair _ r1 => CbValue.cb_value (cb_number (cb_update_answer prefix old next)) r1,
    }

/// A prefix update answers the new value; a postfix one answers the old.
def cb_update_answer (prefix : Bool) (old : F64) (next : F64) : F64 :=
    if prefix then next else old

/// `a.b++`: evaluate the receiver and the key ONCE, then write through both.
#[partial]
def cb_update_member (r : CbRun) (env : I64) (op : CbUpdateOp) (prefix : Bool) (obj : CbExpr)
    (key : CbExpr) (computed : Bool) (span : CbSpan) : CbValue :=
    match cb_eval_member_parts r env obj key computed span {
        CbValue.cb_value ov r1 => cb_update_member_key r1 env op prefix ov key computed,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// `o.name++` / `o[k]++`. `computed` decides, as in `cb_member_read`.
#[partial]
def cb_update_member_key (r : CbRun) (env : I64) (op : CbUpdateOp) (prefix : Bool) (ov : CbVal)
    (key : CbExpr) (computed : Bool) : CbValue :=
    if computed then cb_update_member_computed r env ov op prefix key
    else cb_update_member_static r ov op prefix key

#[partial]
def cb_update_member_static (r : CbRun) (ov : CbVal) (op : CbUpdateOp) (prefix : Bool)
    (key : CbExpr) : CbValue :=
    match CbExpr.node key {
        CbExprNode.ex_ident name => cb_update_member_write r ov op prefix name,
        _ => CbValue.cb_value CbVal.cb_undefined r,
    }

def cb_update_member_computed (r : CbRun) (env : I64) (ov : CbVal) (op : CbUpdateOp)
    (prefix : Bool) (key : CbExpr) : CbValue :=
    match cb_eval_expr r env key {
        CbValue.cb_value kv r1 => cb_update_member_write r1 ov op prefix (cb_to_key r1 kv),
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

def cb_update_member_write (r : CbRun) (ov : CbVal) (op : CbUpdateOp) (prefix : Bool)
    (name : String) : CbValue :=
    cb_update_member_at r ov op prefix name

/// The receiver handle of a value that is known to be an object.
def cb_handle_of_obj (v : CbVal) : I64 :=
    match v {
        CbVal.cb_obj id shape => cb_handle_keep id shape,
        _ => -1i64,
    }

def cb_handle_keep (id : I64) (shape : I64) : I64 :=
    let _sh : I64 := shape in
    id

def cb_update_member_at (r : CbRun) (ov : CbVal) (op : CbUpdateOp) (prefix : Bool)
    (name : String) : CbValue :=
    cb_update_member_do r ov op prefix name (cb_to_number r (cb_member_get r ov name))

/// The read, then the write. Split so the old value is a parameter: a def whose body
/// reads a value and then writes through the same receiver would name `ov` twice in
/// the write's argument list and once in the read's.
def cb_update_member_do (r : CbRun) (ov : CbVal) (op : CbUpdateOp) (prefix : Bool)
    (name : String) (old : F64) : CbValue :=
    match cb_set_member r ov name (cb_number (cb_update_value op old)) {
        CbValue.cb_value _ r1 =>
            CbValue.cb_value (cb_number (cb_update_answer prefix old (cb_update_value op old))) r1,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// `ov.name` through the store.
def cb_member_get (r : CbRun) (ov : CbVal) (name : String) : CbVal :=
    cb_get_prop (CbRun.store r) (cb_handle_of_obj ov) name

// ─── binary operators ───

#[partial]
def cb_eval_binary (r : CbRun) (env : I64) (op : CbBinOp) (lhs : CbExpr) (rhs : CbExpr)
    (span : CbSpan) : CbValue :=
    match cb_eval_expr r env lhs {
        CbValue.cb_value a r1 => cb_eval_binary_rhs r1 env op a rhs span,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_eval_binary_rhs (r : CbRun) (env : I64) (op : CbBinOp) (a : CbVal) (rhs : CbExpr)
    (span : CbSpan) : CbValue :=
    match cb_eval_expr r env rhs {
        CbValue.cb_value b r1 => cb_binop r1 op a b span,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// One binary operator over two evaluated values.
///
/// One def per operator rather than a table of `F64 -> F64 -> F64` values: a
/// parenthesised unit argument (`f ()`) in a `match` arm's expression position is a
/// shape this parser mis-reads (`expected '('` at the NEXT line), which cost an hour
/// to find because the message points at the arm's head rather than at the argument.
#[partial]
pub def cb_binop (r : CbRun) (bop : CbBinOp) (a : CbVal) (b : CbVal) (span : CbSpan) : CbValue :=
    match bop {
        CbBinOp.cb_bin_add => cb_binop_add r a b,
        CbBinOp.cb_bin_sub => cb_binop_sub r a b,
        CbBinOp.cb_bin_mul => cb_binop_mul r a b,
        CbBinOp.cb_bin_div => cb_binop_div r a b,
        CbBinOp.cb_bin_mod => cb_binop_mod r a b,
        CbBinOp.cb_bin_exp => cb_binop_exp r a b,
        CbBinOp.cb_bin_shl => cb_binop_shift r a b 0i64,
        CbBinOp.cb_bin_shr => cb_binop_shift r a b 1i64,
        CbBinOp.cb_bin_ushr => cb_binop_shift r a b 2i64,
        CbBinOp.cb_bin_and => cb_binop_bit r a b 0i64,
        CbBinOp.cb_bin_or => cb_binop_bit r a b 1i64,
        CbBinOp.cb_bin_xor => cb_binop_bit r a b 2i64,
        CbBinOp.cb_bin_eq => cb_binop_eq r a b true,
        CbBinOp.cb_bin_ne => cb_binop_eq r a b false,
        CbBinOp.cb_bin_strict_eq => cb_binop_strict_eq r a b true,
        CbBinOp.cb_bin_strict_ne => cb_binop_strict_eq r a b false,
        CbBinOp.cb_bin_lt => cb_binop_rel r a b 0i64,
        CbBinOp.cb_bin_gt => cb_binop_rel r a b 1i64,
        CbBinOp.cb_bin_le => cb_binop_rel r a b 2i64,
        CbBinOp.cb_bin_ge => cb_binop_rel r a b 3i64,
        CbBinOp.cb_bin_in => cb_binop_in r a b,
        CbBinOp.cb_bin_instanceof => cb_binop_instanceof r a b,
    }

/// `+`: string concatenation when EITHER side is a string after `ToPrimitive`, and
/// numeric addition otherwise. The single most surprising rule in the language, and
/// the reason `cb_to_primitive` exists.
def cb_binop_add (r : CbRun) (a : CbVal) (b : CbVal) : CbValue :=
    cb_binop_add_of r (cb_to_primitive r a) (cb_to_primitive r b)

def cb_binop_add_of (r : CbRun) (pa : CbVal) (pb : CbVal) : CbValue :=
    if Bool.or (CbVal.is_string pa) (CbVal.is_string pb) then
        CbValue.cb_value
            (cb_text_val (String.concat (cb_to_string_prim pa) (cb_to_string_prim pb))) r
    else CbValue.cb_value (cb_number (cb_to_number_prim pa + cb_to_number_prim pb)) r

def cb_binop_sub (r : CbRun) (a : CbVal) (b : CbVal) : CbValue :=
    CbValue.cb_value (cb_number (cb_to_number r a - cb_to_number r b)) r

def cb_binop_mul (r : CbRun) (a : CbVal) (b : CbVal) : CbValue :=
    CbValue.cb_value (cb_number (cb_to_number r a * cb_to_number r b)) r

def cb_binop_div (r : CbRun) (a : CbVal) (b : CbVal) : CbValue :=
    CbValue.cb_value (cb_number (cb_to_number r a / cb_to_number r b)) r

/// `%`: the remainder with the SIGN of the dividend, which is `fmod` and not
/// floor-modulo (`-1 % 3` is `-1`, not `2`).
def cb_binop_mod (r : CbRun) (a : CbVal) (b : CbVal) : CbValue :=
    CbValue.cb_value (cb_number (cb_f64_mod (cb_to_number r a) (cb_to_number r b))) r

pub def cb_f64_mod (x : F64) (y : F64) : F64 :=
    cb_f64_mod_go x y (F64.is_zero y) (F64.is_finite x)

def cb_f64_mod_go (x : F64) (y : F64) (y_zero : Bool) (x_finite : Bool) : F64 :=
    if y_zero then F64.nan
    else if Bool.not x_finite then F64.nan
    else x - (F64.trunc (x / y) * y)

/// `**`: `F64.pow_f64`, which is the one power that takes a float exponent.
def cb_binop_exp (r : CbRun) (a : CbVal) (b : CbVal) : CbValue :=
    CbValue.cb_value (cb_number (F64.pow_f64 (cb_to_number r a) (cb_to_number r b))) r

/// `<<`, `>>`, `>>>`. `kind` is `0` left, `1` signed right, `2` unsigned right.
def cb_binop_shift (r : CbRun) (a : CbVal) (b : CbVal) (kind : I64) : CbValue :=
    CbValue.cb_value
        (cb_number_of_i64 (cb_shift_value kind (cb_to_int32 (cb_to_number r a))
            (I64.and (cb_to_uint32 (cb_to_number r b)) 31i64))) r

/// The shift itself. A LEFT shift is re-reduced to 32 bits because `I64.shl` is a
/// full-width shift: `1 << 31` must be `-2147483648`, and `1 << 32` must be `1`.
def cb_shift_value (kind : I64) (x : I64) (n : I64) : I64 :=
    if I64.beq kind 0i64 then cb_to_int32_f (I64.shl x n)
    else if I64.beq kind 1i64 then I64.shr x n
    else I64.and (I64.shr (I64.and x 4294967295i64) n) 4294967295i64

/// The low 32 bits of `x` read back as signed.
pub def cb_to_int32_f (x : I64) : I64 :=
    cb_int32_reduce (I64.and x 4294967295i64)

def cb_int32_reduce (low : I64) : I64 :=
    if I64.gt low 2147483647i64 then I64.sub low 4294967296i64 else low

/// `&`, `|`, `^`. `kind` is `0` and, `1` or, `2` xor.
def cb_binop_bit (r : CbRun) (a : CbVal) (b : CbVal) (kind : I64) : CbValue :=
    CbValue.cb_value
        (cb_number_of_i64 (cb_bit_value kind (cb_to_int32 (cb_to_number r a))
            (cb_to_int32 (cb_to_number r b)))) r

def cb_bit_value (kind : I64) (x : I64) (y : I64) : I64 :=
    if I64.beq kind 0i64 then I64.and x y
    else if I64.beq kind 1i64 then I64.or x y
    else I64.xor x y

/// `==` and `!=`. Loose equality DOES convert an object to a primitive first, which
/// is why the object half lives here rather than in `coerce.mo`.
def cb_binop_eq (r : CbRun) (a : CbVal) (b : CbVal) (want : Bool) : CbValue :=
    CbValue.cb_value (cb_bool_of (cb_want want (cb_loose_equals_full r a b))) r

/// `===` and `!==`: no conversion at all.
def cb_binop_strict_eq (r : CbRun) (a : CbVal) (b : CbVal) (want : Bool) : CbValue :=
    CbValue.cb_value (cb_bool_of (cb_want want (cb_strict_equals a b))) r

def cb_want (want : Bool) (ok : Bool) : Bool :=
    if want then ok else Bool.not ok

/// Loose equality with `ToPrimitive` on either object side.
pub def cb_loose_equals_full (r : CbRun) (a : CbVal) (b : CbVal) : Bool :=
    cb_loose_equals_prim (cb_to_primitive r a) (cb_to_primitive r b)

/// `<`, `>`, `<=`, `>=`. `kind` is `0` lt, `1` gt, `2` le, `3` ge.
///
/// Both sides go through `ToPrimitive`, and if both are strings the comparison is
/// UTF-16 code-unit order, which is NOT byte order above U+007F.
def cb_binop_rel (r : CbRun) (a : CbVal) (b : CbVal) (kind : I64) : CbValue :=
    CbValue.cb_value (cb_bool_of (cb_rel_value r (cb_to_primitive r a) (cb_to_primitive r b) kind)) r

def cb_rel_value (r : CbRun) (pa : CbVal) (pb : CbVal) (kind : I64) : Bool :=
    cb_rel_value_go r pa pb kind (Bool.and (CbVal.is_string pa) (CbVal.is_string pb))

def cb_rel_value_go (r : CbRun) (pa : CbVal) (pb : CbVal) (kind : I64) (both_strings : Bool)
    : Bool :=
    if both_strings then cb_rel_string pa pb kind
    else cb_rel_number (cb_to_number_prim pa) (cb_to_number_prim pb) kind

/// A string comparison in code-unit order, never a `String` one: a UTF-8 byte
/// comparison and a UTF-16 unit comparison disagree above U+007F.
def cb_rel_string (a : CbVal) (b : CbVal) (kind : I64) : Bool :=
    match a {
        CbVal.cb_str sa => cb_rel_string_b sa b kind,
        _ => false,
    }

def cb_rel_string_b (sa : CbStr) (b : CbVal) (kind : I64) : Bool :=
    match b {
        CbVal.cb_str sb => cb_rel_units (CbStr.to_units sa) (CbStr.to_units sb) kind,
        _ => false,
    }

/// Lexicographic comparison: a prefix sorts before what extends it, which is what
/// makes `"ab" < "abc"` true.
#[terminating]
def cb_rel_units (xs : List I64) (ys : List I64) (kind : I64) : Bool :=
    match xs {
        List.empty => cb_rel_empty_xs ys kind,
        List.cons x rest => cb_rel_cons x rest ys kind,
    }

def cb_rel_empty_xs (ys : List I64) (kind : I64) : Bool :=
    match ys {
        List.empty => cb_rel_answer 0i64 kind,
        List.cons _ _ => cb_rel_answer (-1i64) kind,
    }

#[terminating]
def cb_rel_cons (x : I64) (rest : List I64) (ys : List I64) (kind : I64) : Bool :=
    match ys {
        List.empty => cb_rel_answer 1i64 kind,
        List.cons y more => cb_rel_units_step x y rest more kind,
    }

#[partial]
def cb_rel_units_step (x : I64) (y : I64) (rest : List I64) (more : List I64) (kind : I64)
    : Bool :=
    cb_rel_units_step_if x y rest more kind (I64.beq x y)

#[partial]
def cb_rel_units_step_if (x : I64) (y : I64) (rest : List I64) (more : List I64) (kind : I64)
    (same : Bool) : Bool :=
    if same then cb_rel_units rest more kind
    else cb_rel_answer (if I64.lt x y then -1i64 else 1i64) kind

/// A three-way comparison turned into the requested predicate.
pub def cb_rel_answer (cmp : I64) (kind : I64) : Bool :=
    if I64.beq kind 0i64 then I64.lt cmp 0i64
    else if I64.beq kind 1i64 then I64.gt cmp 0i64
    else if I64.beq kind 2i64 then Bool.not (I64.gt cmp 0i64)
    else Bool.not (I64.lt cmp 0i64)

/// `NaN` satisfies NONE of the four comparisons, which is why this is not a
/// three-way compare.
def cb_rel_number (x : F64) (y : F64) (kind : I64) : Bool :=
    cb_rel_number_go x y kind (Bool.or (F64.is_nan x) (F64.is_nan y))

def cb_rel_number_go (x : F64) (y : F64) (kind : I64) (nan : Bool) : Bool :=
    if nan then false
    else if I64.beq kind 0i64 then x < y
    else if I64.beq kind 1i64 then x > y
    else if I64.beq kind 2i64 then Bool.not (x > y)
    else Bool.not (x < y)

/// `k in o`: `o` must be an object and the key is a STRING after `ToString`.
def cb_binop_in (r : CbRun) (a : CbVal) (b : CbVal) : CbValue :=
    match b {
        CbVal.cb_obj id shape => cb_in_answer r (cb_handle_keep id shape) a,
        _ => cb_throw_error r 1i64 "TypeError" "cannot use `in` on a primitive",
    }

def cb_in_answer (r : CbRun) (id : I64) (a : CbVal) : CbValue :=
    CbValue.cb_value (cb_bool_of (cb_has_prop (CbRun.store r) id (cb_to_key r a))) r

/// `a instanceof F`: is `F.prototype` on `a`'s chain?
def cb_binop_instanceof (r : CbRun) (a : CbVal) (b : CbVal) : CbValue :=
    match b {
        CbVal.cb_fn f => cb_instanceof_fn r a f,
        _ => cb_throw_error r 1i64 "TypeError"
            "the right-hand side of `instanceof` is not callable",
    }

def cb_instanceof_fn (r : CbRun) (a : CbVal) (f : CbFn) : CbValue :=
    match a {
        CbVal.cb_obj id shape =>
            cb_instanceof_obj r (cb_handle_keep id shape) (cb_proto_of_fn r f),
        _ => CbValue.cb_value (cb_bool_of false) r,
    }

/// The prototype handle `instanceof` walks the chain for: the function's own
/// `.prototype` object when it has one (every user function since `new`
/// landed), else the builtin name's realm handle -- the §3-deferred
/// constructor surface, unchanged.
def cb_proto_of_fn (r : CbRun) (f : CbFn) : I64 :=
    if I64.lt f.proto 0i64 then cb_proto_for r f.name else f.proto

def cb_instanceof_obj (r : CbRun) (id : I64) (target : I64) : CbValue :=
    CbValue.cb_value (cb_bool_of (cb_on_chain (CbRun.store r) id target 0i64)) r

/// Does the chain from `id` reach `target`?
#[terminating]
def cb_on_chain (s : CbStore) (id : I64) (target : I64) (depth : I64) : Bool :=
    if I64.lt id 0i64 then false
    else if I64.gt depth 64i64 then false
    else cb_on_chain_step s id target depth (I64.beq id target)

#[partial]
def cb_on_chain_step (s : CbStore) (id : I64) (target : I64) (depth : I64) (hit : Bool) : Bool :=
    if hit then true else cb_on_chain s (cb_store_parent s id) target (depth + 1i64)

/// The prototype a constructor name stands for.
///
/// A builtin's `prototype` property is not installed yet (§3 defers the constructor
/// surface), so the realm's own handle is the answer. A user function's answer is
/// `-1`: it has no instances, which is the honest Phase-3 result rather than a chain
/// that accidentally matches.
pub def cb_proto_for (r : CbRun) (name : String) : I64 :=
    if String.beq name "Object" then CbRealm.obj_proto r.realm
    else if String.beq name "Array" then CbRealm.arr_proto r.realm
    else if String.beq name "Error" then CbRealm.err_proto r.realm
    else if String.beq name "TypeError" then CbRealm.error_proto r.realm 1i64
    else if String.beq name "RangeError" then CbRealm.error_proto r.realm 2i64
    else if String.beq name "SyntaxError" then CbRealm.error_proto r.realm 3i64
    else if String.beq name "ReferenceError" then CbRealm.error_proto r.realm 4i64
    else -1i64

// ─── short-circuit operators ───

#[partial]
def cb_eval_logical (r : CbRun) (env : I64) (op : CbLogicOp) (lhs : CbExpr) (rhs : CbExpr)
    : CbValue :=
    match cb_eval_expr r env lhs {
        CbValue.cb_value a r1 => cb_logical_rhs r1 env op a rhs,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// The right operand is evaluated ONLY when the left one does not decide the
/// answer, which is the one thing `&&`/`||`/`??` do that a binary operator does not.
#[partial]
def cb_logical_rhs (r : CbRun) (env : I64) (op : CbLogicOp) (a : CbVal) (rhs : CbExpr)
    : CbValue :=
    if cb_logical_short op a then CbValue.cb_value a r
    else cb_eval_expr r env rhs

/// Does `a` decide the answer `op` asked for?
def cb_logical_short (op : CbLogicOp) (a : CbVal) : Bool :=
    match op {
        CbLogicOp.cb_logic_and => Bool.not (cb_truthy a),
        CbLogicOp.cb_logic_or => cb_truthy a,
        // `??` asks only about nullishness, so `0 ?? 1` is `0`.
        CbLogicOp.cb_logic_nullish => Bool.not (CbVal.is_nullish a),
    }

// ─── conditional, sequence ───

#[partial]
def cb_eval_cond (r : CbRun) (env : I64) (c : CbExpr) (t : CbExpr) (f : CbExpr) : CbValue :=
    match cb_eval_expr r env c {
        CbValue.cb_value v r1 =>
            (if cb_truthy v then cb_eval_expr r1 env t else cb_eval_expr r1 env f),
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// `a, b`: every item but the last is evaluated for its effects.
#[partial]
def cb_eval_seq (r : CbRun) (env : I64) (items : List CbExpr) : CbValue :=
    match items {
        List.empty => CbValue.cb_value CbVal.cb_undefined r,
        List.cons e rest => cb_eval_seq_step r env e rest,
    }

#[partial]
def cb_eval_seq_step (r : CbRun) (env : I64) (e : CbExpr) (rest : List CbExpr) : CbValue :=
    // `List` is not `Copy`, so the test and the pass-on each get their own
    // name for the same immutable list.
    match Clone.clone rest {
        Pair.pair r_check r_pass =>
            match r_check {
                // The LAST element's value is the sequence's answer --
                // `(a, b)` is `b`. This used to discard every element
                // including the last, so any sequence answered `undefined`;
                // the VM's differential caught it.
                List.empty => cb_eval_expr r env e,
                List.cons _ _ => cb_eval_seq_discard r env e r_pass,
            },
    }

#[partial]
def cb_eval_seq_discard (r : CbRun) (env : I64) (e : CbExpr) (rest : List CbExpr) : CbValue :=
    match cb_eval_expr r env e {
        CbValue.cb_value _ r1 => cb_eval_seq r1 env rest,
        CbValue.cb_throw v r1 => CbValue.cb_throw v r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

// ─── member access ───

// ─── optional chaining: the short-circuit flag ───

/// The answer to evaluating a chain RECEIVER: the value, and whether an
/// earlier `?.` in the SAME chain already short-circuited it. Only member and
/// call nodes propagate the flag; anything else -- a parenthesised group
/// included, because the spec ends a chain at parentheses -- answers false.
/// A throw, halt or engine break is never a short-circuit: it propagates as
/// itself with the flag false. A struct, per the style rule for
/// single-constructor types: named-field construction and field patterns.
pub struct CbChain {
    /// The value so far; `undefined` once the chain short-circuited.
    v : CbValue,
    /// Whether an earlier `?.` in the SAME chain already short-circuited.
    broken : Bool,
}

/// Build a chain answer. The struct literal lives in this def -- with a
/// declared return type -- rather than at the call sites, because a bare
/// struct literal in argument or return position is the shape that
/// miscompiles self-hosted.
def cb_chain_of (val : CbValue) (broken : Bool) : CbChain := { v := val, broken := broken }

/// The value a chain answer carries, discarding the flag. This is the arm a
/// NON-chain position uses -- a statement expression, an argument, a binary
/// operand -- where the chain has ended and `undefined` is simply the value.
def cb_chain_value (c : CbChain) : CbValue :=
    match c {
        { v, .. } => v,
    }

/// Evaluate an expression as a chain receiver: member and call nodes keep
/// the flag, everything else is an ordinary evaluation with no short-circuit.
#[partial]
def cb_eval_chain (r : CbRun) (env : I64) (e : CbExpr) : CbChain :=
    let n := CbExpr.node e in
    match n {
        CbExprNode.ex_member obj key computed optional =>
            cb_eval_member_chain r env obj key computed optional (CbExpr.span e),
        CbExprNode.ex_call callee args optional =>
            cb_eval_call_chain r env callee args optional (CbExpr.span e),
        _ => cb_chain_of (cb_eval_expr r env e) false,
    }

/// `undefined` carrying the run a broken chain already threaded, so store
/// updates made before the short-circuit are not lost.
def cb_chain_undefined (v : CbValue) : CbValue :=
    match v {
        CbValue.cb_value _ r => CbValue.cb_value CbVal.cb_undefined r,
        CbValue.cb_throw e r => CbValue.cb_throw e r,
        CbValue.cb_halt r => CbValue.cb_halt r,
        CbValue.cb_broken err r => CbValue.cb_broken err r,
    }

/// `a.b` / `a[b]` / `a?.b` / `a?.[k]` as a chain step. The receiver is
/// chain-evaluated, so a short-circuit inside it propagates outward without
/// evaluating this node's key; a nullish receiver under `?.` short-circuits
/// here; anything else reads through the ordinary path, which still throws
/// a TypeError for a nullish receiver WITHOUT `?.`.
#[partial]
def cb_eval_member_chain (r : CbRun) (env : I64) (obj : CbExpr) (key : CbExpr) (computed : Bool)
    (optional : Bool) (span : CbSpan) : CbChain :=
    let c := cb_eval_chain r env obj in
    cb_member_chain_of r env c key computed optional span

#[partial]
def cb_member_chain_of (r : CbRun) (env : I64) (c : CbChain) (key : CbExpr) (computed : Bool)
    (optional : Bool) (span : CbSpan) : CbChain :=
    match c {
        { v, broken } =>
            cb_member_chain_step r env v broken key computed optional span,
    }

#[partial]
def cb_member_chain_step (r : CbRun) (env : I64) (ov : CbValue) (broken : Bool) (key : CbExpr)
    (computed : Bool) (optional : Bool) (span : CbSpan) : CbChain :=
    if broken then cb_chain_of (cb_chain_undefined ov) true
    else cb_member_chain_read r env ov key computed optional span

#[partial]
def cb_member_chain_read (r : CbRun) (env : I64) (ov : CbValue) (key : CbExpr) (computed : Bool)
    (optional : Bool) (span : CbSpan) : CbChain :=
    let _s : CbSpan := span in
    match ov {
        CbValue.cb_value v r1 =>
            if Bool.and optional (CbVal.is_nullish v) then
                cb_chain_of (CbValue.cb_value CbVal.cb_undefined r1) true
            else cb_chain_of (cb_member_read r1 env v key computed) false,
        _ => cb_chain_of ov false,
    }

/// `f(...)` / `o.m(...)` / `f?.(...)` / `o?.m(...)` as a chain step. The
/// callee's SHAPE is inspected before evaluation, as the plain call path
/// does, because a method call must keep its receiver as `this`:
///
/// - a member callee chain-evaluates its RECEIVER (so `a?.b.c()` propagates
///   a short-circuit from `a?.b` through `.c` and the call), short-circuits
///   on a nullish receiver under the member's own `?.`, reads the method,
///   and short-circuits on a nullish method under the CALL's `?.`;
/// - a parenthesised callee ends the chain -- `(a?.b)()` evaluates the group
///   as an ordinary expression (short-circuit discarded) and calls the
///   result, which is the spec's rule that parentheses break a chain;
/// - anything else chain-evaluates the callee and short-circuits on a
///   nullish callee under `?.`.
#[partial]
def cb_eval_call_chain (r : CbRun) (env : I64) (callee : CbExpr) (args : List CbExpr)
    (optional : Bool) (span : CbSpan) : CbChain :=
    let n := CbExpr.node callee in
    match n {
        CbExprNode.ex_member obj key computed m_opt =>
            cb_call_method_chain r env obj key computed m_opt args optional span,
        CbExprNode.ex_paren inner =>
            cb_chain_of (cb_eval_call r env inner args span) false,
        _ => cb_call_plain_chain r env callee args optional span,
    }

#[partial]
def cb_call_method_chain (r : CbRun) (env : I64) (obj : CbExpr) (key : CbExpr) (computed : Bool)
    (m_opt : Bool) (args : List CbExpr) (c_opt : Bool) (span : CbSpan) : CbChain :=
    let c := cb_eval_chain r env obj in
    cb_call_method_chain_of r env c key computed m_opt args c_opt span

#[partial]
def cb_call_method_chain_of (r : CbRun) (env : I64) (c : CbChain) (key : CbExpr) (computed : Bool)
    (m_opt : Bool) (args : List CbExpr) (c_opt : Bool) (span : CbSpan) : CbChain :=
    match c {
        { v, broken } =>
            cb_call_method_chain_step r env v broken key computed m_opt args c_opt span,
    }

#[partial]
def cb_call_method_chain_step (r : CbRun) (env : I64) (ov : CbValue) (broken : Bool) (key : CbExpr)
    (computed : Bool) (m_opt : Bool) (args : List CbExpr) (c_opt : Bool) (span : CbSpan) : CbChain :=
    if broken then cb_chain_of (cb_chain_undefined ov) true
    else cb_call_method_chain_recv r env ov key computed m_opt args c_opt span

#[partial]
def cb_call_method_chain_recv (r : CbRun) (env : I64) (ov : CbValue) (key : CbExpr)
    (computed : Bool) (m_opt : Bool) (args : List CbExpr) (c_opt : Bool) (span : CbSpan) : CbChain :=
    match ov {
        CbValue.cb_value v r1 =>
            if Bool.and m_opt (CbVal.is_nullish v) then
                cb_chain_of (CbValue.cb_value CbVal.cb_undefined r1) true
            else cb_call_method_chain_read r1 env v key computed args c_opt span,
        _ => cb_chain_of ov false,
    }

/// The method read, then the call's own optional check on the READ value:
/// `o.m?.()` short-circuits when `o.m` is nullish, while `o?.m()` already
/// short-circuited at the receiver.
#[partial]
def cb_call_method_chain_read (r : CbRun) (env : I64) (ov : CbVal) (key : CbExpr)
    (computed : Bool) (args : List CbExpr) (c_opt : Bool) (span : CbSpan) : CbChain :=
    match cb_member_read r env ov key computed {
        CbValue.cb_value f r1 =>
            if Bool.and c_opt (CbVal.is_nullish f) then
                cb_chain_of (CbValue.cb_value CbVal.cb_undefined r1) true
            else cb_chain_of (cb_call_args r1 env f ov args span) false,
        CbValue.cb_throw e r1 => cb_chain_of (CbValue.cb_throw e r1) false,
        CbValue.cb_halt r1 => cb_chain_of (CbValue.cb_halt r1) false,
        CbValue.cb_broken err r1 => cb_chain_of (CbValue.cb_broken err r1) false,
    }

/// A non-member callee: chain-evaluate it (so `f()()` propagates a
/// short-circuit from the inner call), then the optional check, then the
/// ordinary plain call with `this` undefined.
#[partial]
def cb_call_plain_chain (r : CbRun) (env : I64) (callee : CbExpr) (args : List CbExpr)
    (optional : Bool) (span : CbSpan) : CbChain :=
    let c := cb_eval_chain r env callee in
    cb_call_plain_chain_of r env c args optional span

#[partial]
def cb_call_plain_chain_of (r : CbRun) (env : I64) (c : CbChain) (args : List CbExpr)
    (optional : Bool) (span : CbSpan) : CbChain :=
    match c {
        { v, broken } => cb_call_plain_chain_step r env v broken args optional span,
    }

#[partial]
def cb_call_plain_chain_step (r : CbRun) (env : I64) (cv : CbValue) (broken : Bool)
    (args : List CbExpr) (optional : Bool) (span : CbSpan) : CbChain :=
    if broken then cb_chain_of (cb_chain_undefined cv) true
    else cb_call_plain_chain_val r env cv args optional span

#[partial]
def cb_call_plain_chain_val (r : CbRun) (env : I64) (cv : CbValue) (args : List CbExpr)
    (optional : Bool) (span : CbSpan) : CbChain :=
    match cv {
        CbValue.cb_value f r1 =>
            if Bool.and optional (CbVal.is_nullish f) then
                cb_chain_of (CbValue.cb_value CbVal.cb_undefined r1) true
            else cb_chain_of (cb_call_args r1 env f CbVal.cb_undefined args span) false,
        _ => cb_chain_of cv false,
    }

/// The receiver alone. A member's KEY is evaluated after the receiver, which is what
/// makes `a[b()]` call `b` once and after `a`'s own side effects.
#[partial]
def cb_eval_member_parts (r : CbRun) (env : I64) (obj : CbExpr) (key : CbExpr) (computed : Bool)
    (span : CbSpan) : CbValue :=
    let _c : Bool := computed in
    let _s : CbSpan := span in
    cb_eval_expr r env obj

/// The key, then the read.
///
/// `computed` decides, and it must come from the AST: `a.b` names a property, while
/// `a[b]` evaluates `b` and uses its `ToString` as the key. Deciding from the key's
/// NODE instead -- which is what this did, ignoring `computed` -- reads `o[k]` as the
/// property literally named `k`, so `var k = "x"; o[k]` answered `undefined`. The two
/// forms are the same AST constructor with a flag precisely because `a[b]` with `b` an
/// identifier is not `a.b`.
#[partial]
def cb_member_read (r : CbRun) (env : I64) (ov : CbVal) (key : CbExpr) (computed : Bool)
    : CbValue :=
    if computed then cb_member_read_computed r env ov key
    else cb_member_read_by_name r ov key

/// `a.name`: the key is the name the AST already carries.
#[partial]
def cb_member_read_by_name (r : CbRun) (ov : CbVal) (key : CbExpr) : CbValue :=
    match CbExpr.node key {
        CbExprNode.ex_ident name => cb_member_read_name r ov name,
        // Unreachable for a well-formed parse: the non-computed form is only built
        // from a property name, which is an identifier. Answering `undefined` keeps
        // this total without an `Option` at every member read.
        _ => CbValue.cb_value CbVal.cb_undefined r,
    }

/// `a[b]`: the KEY expression is evaluated in the same environment as the receiver,
/// and `ToString`ed, which is what makes `a[1]` and `a["1"]` one slot.
def cb_member_read_computed (r : CbRun) (env : I64) (ov : CbVal) (key : CbExpr) : CbValue :=
    match cb_eval_expr r env key {
        CbValue.cb_value kv r1 => cb_member_read_computed_at r1 ov kv,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

pub def cb_member_read_name (r : CbRun) (ov : CbVal) (name : String) : CbValue :=
    match ov {
        CbVal.cb_obj id shape => cb_member_read_obj r id shape name,
        CbVal.cb_null => cb_throw_error r 1i64 "TypeError"
            "cannot read a property of null",
        CbVal.cb_undefined => cb_throw_error r 1i64 "TypeError"
            "cannot read a property of undefined",
        CbVal.cb_str s => CbValue.cb_value (cb_string_prop r s name) r,
        CbVal.cb_number n => CbValue.cb_value (cb_number_prop r n name) r,
        CbVal.cb_bool _ => CbValue.cb_value CbVal.cb_undefined r,
        CbVal.cb_fn f => cb_member_read_fn r f name,
    }

/// An object's property, through the prototype chain.
def cb_member_read_obj (r : CbRun) (id : I64) (shape : I64) (name : String) : CbValue :=
    cb_member_read_at r id shape name

def cb_member_read_at (r : CbRun) (id : I64) (shape : I64) (name : String) : CbValue :=
    let _sh : I64 := shape in
    CbValue.cb_value (cb_get_prop (CbRun.store r) id name) r

/// A string's property.
///
/// `length` and an INDEX are the two own ones; everything else — `charAt`, `slice`,
/// `toUpperCase` — comes off `String.prototype`, which is what makes a method call on a
/// primitive work at all. The order matters: an index test first would claim `charAt`
/// for `cb_string_index`'s canonical-integer check and answer `undefined`.
def cb_string_prop (r : CbRun) (s : CbStr) (name : String) : CbVal :=
    if String.beq name "length" then cb_number_of_i64 (CbStr.length s)
    else if cb_is_canonical_index name then cb_string_index s name
    else cb_get_prop (CbRun.store r) (CbRealm.str_proto r.realm) name

/// Is `name` a canonical non-negative integer (which a string index must be)?
pub def cb_is_canonical_index (name : String) : Bool :=
    Bool.not (I64.beq (cb_parse_index name 9007199254740991i64) (-1i64))

/// `"abc"[1]` is `"b"`, and out of range is `undefined`. Only a CANONICAL index
/// counts: `"abc"["01"]` is `undefined`, which is what `ToString(1) === "1"` implies.
def cb_string_index (s : CbStr) (name : String) : CbVal :=
    cb_index_value s (cb_parse_index name (CbStr.length s))

/// A canonical non-negative integer below `n`, or `-1`.
///
/// One def for a string INDEX (`n` is the string's length) and for a bare "is this a
/// canonical index at all" test (`n` is the largest safe integer). A leading `0` is
/// canonical only when it is the WHOLE name (`"01"` is not an index), which is what the
/// `acc` parameter tracks.
#[terminating]
def cb_parse_index (name : String) (n : I64) : I64 :=
    cb_index_go (String.to_list name) 0i64 n

/// `acc` is the value so far and `n` the bound. A non-digit is `-1`, and a value at or
/// above `n` is `-1`, which is what makes an out-of-range index answer `undefined`.
/// The fold, with the canonical-index rule applied as the FIRST digit is read.
///
/// A canonical index is `0` alone, or a digit `1`-`9` followed by any digits: `"01"`,
/// `"007"` and `"00"` are all ordinary property names, not indices. Testing the folded
/// VALUE cannot express that (it rejects `"00"`, whose value is also 0, while accepting
/// `"01"`, whose value is 1), so the first character decides and the rest are scanned.
#[terminating]
def cb_index_go (bytes : List U8) (acc : I64) (n : I64) : I64 :=
    let _a : I64 := acc in
    match bytes {
        List.empty => -1i64,
        List.cons b rest => cb_index_first (U8.to_i64 b) rest n,
    }

/// The first character: a lone `0` is index 0, `1`-`9` starts a number, and `0` followed
/// by anything is not an index at all.
#[terminating]
def cb_index_first (d : I64) (rest : List U8) (n : I64) : I64 :=
    if I64.beq d 48i64 then cb_index_after_zero rest n
    else if cb_index_is_digit d then cb_index_scan rest n (I64.sub d 48i64)
    else -1i64

/// A leading `0` is canonical only when nothing follows it.
#[terminating]
def cb_index_after_zero (rest : List U8) (n : I64) : I64 :=
    match rest {
        List.empty => cb_index_finish 0i64 n,
        List.cons _ _ => -1i64,
    }

/// The remaining digits, folding into `acc` (which starts as the FIRST digit's value).
/// A value at or above `n` is out of range, which is what makes `"abc"[3]` `undefined`.
#[terminating]
def cb_index_scan (bytes : List U8) (n : I64) (acc : I64) : I64 :=
    match bytes {
        List.empty => cb_index_finish acc n,
        List.cons b rest => cb_index_scan_step (U8.to_i64 b) rest n acc,
    }

#[terminating]
def cb_index_scan_step (d : I64) (rest : List U8) (n : I64) (acc : I64) : I64 :=
    cb_index_scan_take rest n (cb_index_fold acc d) (cb_index_is_digit d)

/// A non-digit ends the scan with `-1`; a digit continues from the folded value.
#[terminating]
def cb_index_scan_take (rest : List U8) (n : I64) (folded : I64) (ok : Bool) : I64 :=
    if ok then cb_index_scan rest n folded else -1i64

/// Is `d` an ASCII digit's code unit?
def cb_index_is_digit (d : I64) : Bool :=
    Bool.and (I64.lt 47i64 d) (I64.lt d 58i64)

/// `acc * 10 + (d - '0')`, bounded so a hostile name cannot overflow.
def cb_index_fold (acc : I64) (d : I64) : I64 :=
    cb_index_bound (I64.add (I64.mul acc 10i64) (I64.sub d 48i64))

def cb_index_bound (v : I64) : I64 :=
    if I64.gt v 9007199254740991i64 then -1i64 else v

/// The value, or `-1` when it is out of range for a string of length `n`.
def cb_index_finish (acc : I64) (n : I64) : I64 :=
    if I64.lt acc 0i64 then -1i64
    else if Bool.not (I64.lt acc n) then -1i64
    else acc

def cb_index_value (s : CbStr) (i : I64) : CbVal :=
    if I64.lt i 0i64 then CbVal.cb_undefined
    else
        match CbStr.unit_at s i {
            Option.some u => cb_string (cb_str_new (List.cons u List.empty)),
            Option.none => CbVal.cb_undefined,
        }

/// A number's property: only `Number.prototype`'s methods, reached through the
/// realm, so `(1).toFixed(2)` works and `(1).foo` is `undefined`.
def cb_number_prop (r : CbRun) (n : F64) (name : String) : CbVal :=
    cb_get_prop (CbRun.store r) (CbRealm.num_proto r.realm) name

/// A function's property: `.name`, `.length`, and otherwise whatever a program put
/// there. A closure is a value rather than a handle, so no user property can be set
/// on one; §3 defers that with the rest of the constructor surface.
def cb_member_read_fn (r : CbRun) (f : CbFn) (name : String) : CbValue :=
    cb_member_read_fn_at r f name

def cb_member_read_fn_at (r : CbRun) (f : CbFn) (name : String) : CbValue :=
    cb_member_read_fn_own r f name

/// `.name`, `.length`, `.prototype`, then whatever `Function.prototype` has.
///
/// The prototype step is what makes `typeof f.call` a function and `typeof f.toString` a
/// function for a user function: they are inherited, not own, and without the walk every
/// such read answered `undefined`. A closure is a value rather than a handle, so no USER
/// property can be set on one; §3 defers that with the rest of the constructor surface.
def cb_member_read_fn_own (r : CbRun) (f : CbFn) (name : String) : CbValue :=
    if String.beq name "name" then CbValue.cb_value (cb_text_val f.name) r
    else if String.beq name "length" then
        CbValue.cb_value (cb_number_of_i64 (cb_param_count f.params)) r
    else if String.beq name "prototype" then cb_fn_proto_read r f
    else CbValue.cb_value (cb_get_prop (CbRun.store r) (CbRealm.fn_proto r.realm) name) r

/// `.prototype`: the object `new` prototypes the fresh object on. An arrow has
/// none and a builtin's constructor surface is still §3-deferred, so both read
/// `undefined` -- which is also what the fall-through answered before `new`
/// existed, so no read changes meaning.
def cb_fn_proto_read (r : CbRun) (f : CbFn) : CbValue :=
    if I64.lt f.proto 0i64 then CbValue.cb_value CbVal.cb_undefined r
    else CbValue.cb_value (cb_object f.proto 0i64) r

/// A function's `length`: the number of parameters BEFORE the first one with a
/// default or a rest marker, which is what the spec counts --
/// `function f(a, b = 1, ...c) {}` has length 1, not 3.
def cb_param_count (params : List CbParam) : I64 := cb_param_count_go params 0i64

#[terminating]
def cb_param_count_go (params : List CbParam) (n : I64) : I64 :=
    match params {
        List.empty => n,
        List.cons p rest => cb_param_count_step p rest n,
    }

/// One parameter's contribution: a default or a rest marker ENDS the count.
#[terminating]
def cb_param_count_step (p : CbParam) (rest : List CbParam) (n : I64) : I64 :=
    if p.rest then n
    else
        match p.default {
            Option.some _ => n,
            Option.none => cb_param_count_go rest (n + 1i64),
        }

/// `a[b]`: the key is `ToString`ed, which is what makes `a[1]` and `a["1"]` one
/// slot.
pub def cb_member_read_computed_at (r : CbRun) (ov : CbVal) (kv : CbVal) : CbValue :=
    cb_member_read_name r ov (cb_to_key r kv)

/// `a.name = v`, answering the value written. A write to a primitive is a silent
/// no-op in sloppy mode, which is what `(1).x = 2` does.
pub def cb_set_member (r : CbRun) (ov : CbVal) (name : String) (v : CbVal) : CbValue :=
    match ov {
        CbVal.cb_obj id shape => cb_set_member_at r id shape name v,
        CbVal.cb_str s => cb_set_member_string r s v,
        CbVal.cb_number n => cb_set_member_number r n v,
        CbVal.cb_null => cb_throw_error r 1i64 "TypeError"
            "cannot set a property of null",
        CbVal.cb_undefined => cb_throw_error r 1i64 "TypeError"
            "cannot set a property of undefined",
        _ => CbValue.cb_value v r,
    }

def cb_set_member_at (r : CbRun) (id : I64) (shape : I64) (name : String) (v : CbVal)
    : CbValue :=
    let _sh : I64 := shape in
    CbValue.cb_value v (CbRun.with_store r (cb_set_prop (CbRun.store r) id name v))

/// `"abc".x = 1` is a no-op, but `"abc".length` is not writable either, so the
/// answer is still the value: sloppy mode never throws here.
def cb_set_member_string (r : CbRun) (s : CbStr) (v : CbVal) : CbValue :=
    let _s : CbStr := s in
    CbValue.cb_value v r

def cb_set_member_number (r : CbRun) (n : F64) (v : CbVal) : CbValue :=
    let _n : F64 := n in
    CbValue.cb_value v r

// ─── assignment ───

/// `x = v` and the fifteen compound forms.
///
/// A compound assignment READS the target, applies the operator, and writes back, so
/// the receiver and key of a member target are evaluated exactly once.
#[partial]
def cb_eval_assign (r : CbRun) (env : I64) (op : CbAssignOp) (target : CbExpr) (value : CbExpr)
    (span : CbSpan) : CbValue :=
    match CbExpr.node target {
        CbExprNode.ex_ident name => cb_assign_name r env op name value span,
        // The parser rejects an optional chain as an assignment target, so
        // the flag is unreachable here; it is bound to keep the match total.
        CbExprNode.ex_member obj key computed _ =>
            cb_assign_member r env op obj key computed value span,
        _ => cb_broken_at r span "assignment to something that is not a reference",
    }

/// A name assignment. In sloppy mode an undeclared name is created on the GLOBAL
/// object, which is what `x = 1` at top level does and what makes `y` visible to a
/// later statement with no declaration at all.
#[partial]
def cb_assign_name (r : CbRun) (env : I64) (op : CbAssignOp) (name : String) (value : CbExpr)
    (span : CbSpan) : CbValue :=
    let _s : CbSpan := span in
    match op {
        CbAssignOp.cb_assign_set => cb_assign_name_set r env name value,
        _ => cb_assign_name_compound r env op name value,
    }

def cb_assign_name_set (r : CbRun) (env : I64) (name : String) (value : CbExpr) : CbValue :=
    match cb_eval_expr r env value {
        CbValue.cb_value v r1 => cb_assign_name_write r1 env name v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

def cb_assign_name_write (r : CbRun) (env : I64) (name : String) (v : CbVal) : CbValue :=
    match cb_assign_existing r env name v {
        Pair.pair true r1 => CbValue.cb_value v r1,
        Pair.pair false r1 => cb_assign_global r1 name v,
    }

/// An undeclared name: create it on the global object, which is where a sloppy
/// assignment puts it. A `const` cannot be assigned, but there is no way to tell
/// here: the cell holds the value and the kind, not the mutability, and §3 defers
/// property attributes. That is recorded as a Phase-3 limit.
def cb_assign_global (r : CbRun) (name : String) (v : CbVal) : CbValue :=
    cb_assign_global_at r name v (cb_env_global r)

def cb_assign_global_at (r : CbRun) (name : String) (v : CbVal) (g : I64) : CbValue :=
    CbValue.cb_value v (CbRun.with_store r (cb_env_bind (CbRun.store r) g name v))

/// `x op= v`: read, combine, write.
#[partial]
def cb_assign_name_compound (r : CbRun) (env : I64) (op : CbAssignOp) (name : String)
    (value : CbExpr) : CbValue :=
    match cb_lookup r env name {
        CbLookup.cb_look_found old => cb_assign_name_combine r env op name old value,
        CbLookup.cb_look_tdz => cb_throw_error r 4i64 "ReferenceError"
            (String.concat name " is not defined"),
        CbLookup.cb_look_missing => cb_throw_error r 4i64 "ReferenceError"
            (String.concat name " is not defined"),
    }

def cb_assign_name_combine (r : CbRun) (env : I64) (op : CbAssignOp) (name : String)
    (old : CbVal) (value : CbExpr) : CbValue :=
    match cb_eval_expr r env value {
        CbValue.cb_value v r1 => cb_assign_name_combined r1 env op name old v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// The right operand is evaluated, then combined and written. The write happens
/// FIRST (an undeclared name becomes global), and `cb_assign_answer_name` then
/// decides what the expression's value is.
def cb_assign_name_combined (r : CbRun) (env : I64) (op : CbAssignOp) (name : String)
    (old : CbVal) (v : CbVal) : CbValue :=
    cb_assign_answer_name r env op name old v (cb_name_declared r env name)

/// The compound step. A LOGICAL assignment (`&&=`, `||=`, `??=`) decides from the
/// old value whether to evaluate the right side's write at all, which is why the two
/// families are separate: `x ||= f()` must not call `f` when `x` is truthy.
#[partial]
def cb_assign_answer_name (r : CbRun) (env : I64) (op : CbAssignOp) (name : String)
    (old : CbVal) (v : CbVal) (found : Bool) : CbValue :=
    match op {
        CbAssignOp.cb_assign_andand => cb_assign_logic_name r env name old v found 0i64,
        CbAssignOp.cb_assign_oror => cb_assign_logic_name r env name old v found 1i64,
        CbAssignOp.cb_assign_nullish => cb_assign_logic_name r env name old v found 2i64,
        _ => cb_assign_arith_name r env op name old v found,
    }

/// Whether a name is declared in scope, which a compound assignment needs BEFORE it
/// writes (a write creates the binding, so the question cannot be asked afterwards).
def cb_name_declared (r : CbRun) (env : I64) (name : String) : Bool :=
    match cb_lookup r env name {
        CbLookup.cb_look_found _ => true,
        CbLookup.cb_look_tdz => true,
        CbLookup.cb_look_missing => false,
    }

/// The arithmetic compounds: the new value comes from `cb_compound_value`, and the
/// write happens whether or not the name was found (an undeclared one becomes
/// global).
#[partial]
def cb_assign_arith_name (r : CbRun) (env : I64) (op : CbAssignOp) (name : String)
    (old : CbVal) (v : CbVal) (found : Bool) : CbValue :=
    match cb_compound_value r op old v {
        Option.some nv => cb_assign_finish_name r env name nv found,
        // A `cb_assign_set` reaches here only from a compound path, which cannot
        // happen; answering the right operand is the safe reading.
        Option.none => cb_assign_finish_name r env name v found,
    }

/// The result of combining `old` with `v` through `op`, or `none` for a logical
/// assignment (which has no arithmetic value).
#[partial]
def cb_compound_value (r : CbRun) (op : CbAssignOp) (old : CbVal) (v : CbVal) : Option CbVal :=
    match op {
        CbAssignOp.cb_assign_set => Option.some v,
        CbAssignOp.cb_assign_add => cb_compound_bin r CbBinOp.cb_bin_add old v,
        CbAssignOp.cb_assign_sub => cb_compound_bin r CbBinOp.cb_bin_sub old v,
        CbAssignOp.cb_assign_mul => cb_compound_bin r CbBinOp.cb_bin_mul old v,
        CbAssignOp.cb_assign_div => cb_compound_bin r CbBinOp.cb_bin_div old v,
        CbAssignOp.cb_assign_mod => cb_compound_bin r CbBinOp.cb_bin_mod old v,
        CbAssignOp.cb_assign_exp => cb_compound_bin r CbBinOp.cb_bin_exp old v,
        CbAssignOp.cb_assign_shl => cb_compound_bin r CbBinOp.cb_bin_shl old v,
        CbAssignOp.cb_assign_shr => cb_compound_bin r CbBinOp.cb_bin_shr old v,
        CbAssignOp.cb_assign_ushr => cb_compound_bin r CbBinOp.cb_bin_ushr old v,
        CbAssignOp.cb_assign_and => cb_compound_bin r CbBinOp.cb_bin_and old v,
        CbAssignOp.cb_assign_or => cb_compound_bin r CbBinOp.cb_bin_or old v,
        CbAssignOp.cb_assign_xor => cb_compound_bin r CbBinOp.cb_bin_xor old v,
        CbAssignOp.cb_assign_andand => Option.none,
        CbAssignOp.cb_assign_oror => Option.none,
        CbAssignOp.cb_assign_nullish => Option.none,
    }

/// One binary operator applied for a compound assignment, through the SAME `cb_binop`
/// the expression path uses. That is deliberate: two spellings of `+=` would be two
/// chances to disagree with `+`.
#[partial]
def cb_compound_bin (r : CbRun) (bop : CbBinOp) (old : CbVal) (v : CbVal) : Option CbVal :=
    cb_compound_bin_answer (cb_binop r bop old v (CbSpan.zero 0i64))

/// A binary operator's answer seen as "a value or nothing". A throw is `none`, which
/// no operator a compound assignment carries can produce: every one of them converts.
def cb_compound_bin_answer (v : CbValue) : Option CbVal :=
    match v {
        CbValue.cb_value nv _ => Option.some nv,
        CbValue.cb_throw _ _ => Option.none,
        CbValue.cb_halt _ => Option.none,
        CbValue.cb_broken _ _ => Option.none,
    }

/// A logical assignment (`&&=`, `||=`, `??=`): write only when the old value does not
/// decide. `kind` is `0` and, `1` or, `2` nullish.
def cb_assign_logic_name (r : CbRun) (env : I64) (name : String) (old : CbVal) (v : CbVal)
    (found : Bool) (kind : I64) : CbValue :=
    cb_assign_logic_at r env name old v found kind

/// Does the OLD value decide the answer, so the write is skipped?
def cb_logic_skip (kind : I64) (old : CbVal) : Bool :=
    if I64.beq kind 0i64 then Bool.not (cb_truthy old)
    else if I64.beq kind 1i64 then cb_truthy old
    else Bool.not (CbVal.is_nullish old)

#[partial]
def cb_assign_logic_at (r : CbRun) (env : I64) (name : String) (old : CbVal) (v : CbVal)
    (found : Bool) (kind : I64) : CbValue :=
    cb_assign_finish_name r env name (cb_logic_pick kind old v) found

/// What the expression evaluates to: the old value when it decided, else the right
/// operand.
def cb_logic_pick (kind : I64) (old : CbVal) (v : CbVal) : CbVal :=
    if cb_logic_skip kind old then old else v

/// Write `nv` (if a name was found) and answer it.
def cb_assign_finish_name (r : CbRun) (env : I64) (name : String) (nv : CbVal) (found : Bool)
    : CbValue :=
    if found then cb_assign_found r env name nv
    else cb_assign_global r name nv

def cb_assign_found (r : CbRun) (env : I64) (name : String) (nv : CbVal) : CbValue :=
    match cb_assign_existing r env name nv {
        Pair.pair _ r1 => CbValue.cb_value nv r1,
    }

// ─── member assignment ───

/// `a.b = v` / `a[b] op= v`: the receiver and the key are evaluated ONCE, then the
/// read (for a compound) and the write both go through them.
#[partial]
def cb_assign_member (r : CbRun) (env : I64) (op : CbAssignOp) (obj : CbExpr) (key : CbExpr)
    (computed : Bool) (value : CbExpr) (span : CbSpan) : CbValue :=
    match cb_eval_member_parts r env obj key computed span {
        CbValue.cb_value ov r1 => cb_assign_member_key r1 env op ov key computed value,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// `o.name = v` / `o[k] = v`. `computed` decides, as in `cb_member_read`; deciding
/// from the key's node made `o[k] = 1` write the property literally named `k`.
#[partial]
def cb_assign_member_key (r : CbRun) (env : I64) (op : CbAssignOp) (ov : CbVal) (key : CbExpr)
    (computed : Bool) (value : CbExpr) : CbValue :=
    if computed then cb_assign_member_computed r env op ov key value
    else cb_assign_member_static r env op ov key value

#[partial]
def cb_assign_member_static (r : CbRun) (env : I64) (op : CbAssignOp) (ov : CbVal)
    (key : CbExpr) (value : CbExpr) : CbValue :=
    match CbExpr.node key {
        CbExprNode.ex_ident name => cb_assign_member_named r env op ov name value,
        _ => cb_assign_member_computed r env op ov key value,
    }

#[partial]
def cb_assign_member_computed (r : CbRun) (env : I64) (op : CbAssignOp) (ov : CbVal)
    (key : CbExpr) (value : CbExpr) : CbValue :=
    match cb_eval_expr r env key {
        CbValue.cb_value kv r1 => cb_assign_member_named r1 env op ov (cb_to_key r1 kv) value,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_assign_member_named (r : CbRun) (env : I64) (op : CbAssignOp) (ov : CbVal) (name : String)
    (value : CbExpr) : CbValue :=
    match op {
        CbAssignOp.cb_assign_set => cb_assign_member_set r env ov name value,
        _ => cb_assign_member_compound r env op ov name value,
    }

#[partial]
def cb_assign_member_set (r : CbRun) (env : I64) (ov : CbVal) (name : String) (value : CbExpr)
    : CbValue :=
    match cb_eval_expr r env value {
        CbValue.cb_value v r1 => cb_set_member r1 ov name v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_assign_member_compound (r : CbRun) (env : I64) (op : CbAssignOp) (ov : CbVal)
    (name : String) (value : CbExpr) : CbValue :=
    match cb_eval_expr r env value {
        CbValue.cb_value v r1 => cb_assign_member_combine r1 env op ov name v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// The read, then the combined write.
#[partial]
def cb_assign_member_combine (r : CbRun) (env : I64) (op : CbAssignOp) (ov : CbVal)
    (name : String) (v : CbVal) : CbValue :=
    cb_assign_member_combine_of r env op ov name v (cb_member_get r ov name)

def cb_assign_member_combine_of (r : CbRun) (env : I64) (op : CbAssignOp) (ov : CbVal)
    (name : String) (v : CbVal) (old : CbVal) : CbValue :=
    let _e : I64 := env in
    match cb_compound_value r op old v {
        Option.some nv => cb_set_member r ov name nv,
        Option.none => cb_assign_member_logic r ov name old v op,
    }

/// A logical member assignment: write only when the old value does not decide.
def cb_assign_member_logic (r : CbRun) (ov : CbVal) (name : String) (old : CbVal) (v : CbVal)
    (op : CbAssignOp) : CbValue :=
    cb_assign_member_logic_at r ov name old v (cb_logic_kind_of op)

/// Which logical operator a compound assignment is: `0` and, `1` or, `2` nullish.
def cb_logic_kind_of (op : CbAssignOp) : I64 :=
    cb_logic_kind_dispatch op (Bool.and (Bool.not (cb_is_andand op)) (Bool.not (cb_is_oror op)))

def cb_is_andand (op : CbAssignOp) : Bool :=
    match op {
        CbAssignOp.cb_assign_andand => true,
        _ => false,
    }

def cb_is_oror (op : CbAssignOp) : Bool :=
    match op {
        CbAssignOp.cb_assign_oror => true,
        _ => false,
    }

def cb_logic_kind_dispatch (op : CbAssignOp) (other : Bool) : I64 :=
    if other then 2i64 else cb_logic_kind_andor op

def cb_logic_kind_andor (op : CbAssignOp) : I64 :=
    if cb_is_andand op then 0i64 else 1i64

def cb_assign_member_logic_at (r : CbRun) (ov : CbVal) (name : String) (old : CbVal)
    (v : CbVal) (kind : I64) : CbValue :=
    cb_assign_member_logic_go r ov name old v kind (cb_logic_skip kind old)

def cb_assign_member_logic_go (r : CbRun) (ov : CbVal) (name : String) (old : CbVal)
    (v : CbVal) (kind : I64) (skip : Bool) : CbValue :=
    cb_assign_member_logic_pick r ov name old v kind skip

def cb_assign_member_logic_pick (r : CbRun) (ov : CbVal) (name : String) (old : CbVal)
    (v : CbVal) (kind : I64) (skip : Bool) : CbValue :=
    if skip then CbValue.cb_value old r else cb_set_member r ov name v

// ─── calls ───

/// `f(a, b)` and `o.m(a)`.
///
/// A member callee is special: its receiver becomes `this`, and it is evaluated once.
/// That is the only place `this` is set by a call site, which is why the callee's
/// SHAPE is inspected here rather than after evaluation.
#[partial]
def cb_eval_call (r : CbRun) (env : I64) (callee : CbExpr) (args : List CbExpr)
    (span : CbSpan) : CbValue :=
    match CbExpr.node callee {
        // The optional flag is deliberately IGNORED on this path: cb_eval_call
        // is reached only through a parenthesised callee, and parentheses END
        // an optional chain -- `(a?.b)()` evaluates the group as an ordinary
        // expression (a short-circuit inside it becomes plain `undefined`)
        // and then calls the result. The chain-aware path is cb_eval_call_chain.
        CbExprNode.ex_member obj key computed _ =>
            cb_call_method r env obj key computed args span,
        CbExprNode.ex_paren inner => cb_call_paren r env inner args span,
        _ => cb_call_plain r env callee args span,
    }

/// A parenthesised callee: `(o.m)(a)` keeps `o` as the receiver in JavaScript (the
/// grouping does not change the reference), so this unwraps rather than clearing it.
#[partial]
def cb_call_paren (r : CbRun) (env : I64) (inner : CbExpr) (args : List CbExpr) (span : CbSpan)
    : CbValue :=
    cb_eval_call r env inner args span

/// `f(...)`: the receiver is `undefined`, which a non-strict function turns into the
/// global object.
#[partial]
def cb_call_plain (r : CbRun) (env : I64) (callee : CbExpr) (args : List CbExpr) (span : CbSpan)
    : CbValue :=
    cb_call_plain_of r env (cb_eval_expr r env callee) callee args span

#[partial]
def cb_call_plain_of (r : CbRun) (env : I64) (step : CbValue) (callee : CbExpr) (args : List CbExpr)
    (span : CbSpan) : CbValue :=
    match step {
        CbValue.cb_value f r1 => cb_call_args r1 env f CbVal.cb_undefined args span,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// `o.m(...)`: evaluate `o`, then the key, then the arguments, and pass `o` as
/// `this`. A method read off a PRIMITIVE (`"a".toUpperCase()`) keeps the primitive
/// as `this`, which is what `String.prototype`'s methods need.
#[partial]
def cb_call_method (r : CbRun) (env : I64) (obj : CbExpr) (key : CbExpr) (computed : Bool)
    (args : List CbExpr) (span : CbSpan) : CbValue :=
    match cb_eval_expr r env obj {
        CbValue.cb_value ov r1 => cb_call_method_key r1 env ov key computed args span,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_call_method_key (r : CbRun) (env : I64) (ov : CbVal) (key : CbExpr) (computed : Bool)
    (args : List CbExpr) (span : CbSpan) : CbValue :=
    let _s : CbSpan := span in
    if computed then cb_call_method_computed r env ov key args span
    else cb_call_method_static r env ov key args span

/// `o.name(...)`: the key is already a name. Reading `computed` from the AST rather
/// than guessing from the key's node is what keeps `o[k]()` a computed call.
#[partial]
def cb_call_method_static (r : CbRun) (env : I64) (ov : CbVal) (key : CbExpr)
    (args : List CbExpr) (span : CbSpan) : CbValue :=
    match CbExpr.node key {
        CbExprNode.ex_ident name => cb_call_method_named r env ov name args span,
        _ => cb_call_method_computed r env ov key args span,
    }

#[partial]
def cb_call_method_computed (r : CbRun) (env : I64) (ov : CbVal) (key : CbExpr) (args : List CbExpr)
    (span : CbSpan) : CbValue :=
    let _s : CbSpan := span in
    match cb_eval_expr r env key {
        CbValue.cb_value kv r1 => cb_call_method_named r1 env ov (cb_to_key r1 kv) args span,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_call_method_named (r : CbRun) (env : I64) (ov : CbVal) (name : String) (args : List CbExpr)
    (span : CbSpan) : CbValue :=
    let _s : CbSpan := span in
    match cb_member_read_name r ov name {
        CbValue.cb_value f r1 => cb_call_args r1 env f ov args span,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// The arguments, in order, then the call.
#[partial]
def cb_call_args (r : CbRun) (env : I64) (f : CbVal) (this_ : CbVal) (args : List CbExpr)
    (span : CbSpan) : CbValue :=
    match cb_eval_list_step r env args {
        CbListStep.cb_list_ok vs r1 => cb_call_values r1 f this_ vs span,
        CbListStep.cb_list_throw e r1 => CbValue.cb_throw e r1,
        CbListStep.cb_list_halt r1 => CbValue.cb_halt r1,
        CbListStep.cb_list_broken err r1 => CbValue.cb_broken err r1,
    }

/// Call an evaluated function with evaluated arguments.
#[partial]
pub def cb_call_values (r : CbRun) (f : CbVal) (this_ : CbVal) (args : List CbVal) (span : CbSpan)
    : CbValue :=
    match CbVal.native_key f {
        Option.some key => cb_call_native r key this_ args span,
        Option.none => cb_call_user r f this_ args span,
    }

/// `TypeError` for a value that is not callable, which is what `(1)()` is.
def cb_call_not_callable (r : CbRun) (span : CbSpan) : CbValue :=
    let _s : CbSpan := span in
    cb_throw_error r 1i64 "TypeError" "value is not a function"

/// A user function: a fresh environment whose parent is the closure's, the
/// parameters bound in it, then the body.
#[partial]
def cb_call_user (r : CbRun) (f : CbVal) (this_ : CbVal) (args : List CbVal) (span : CbSpan)
    : CbValue :=
    match cb_val_as_fn f {
        Option.some clo => cb_call_closure r clo this_ args span,
        Option.none => cb_call_not_callable r span,
    }

/// The closure payload, or `none`. A `match` on the VALUE cannot be written here
/// because the arm's binder would be read twice; `CbVal.as_fn` answers an `Option`
/// whose payload is a parameter downstream.
pub def cb_val_as_fn (v : CbVal) : Option CbFn :=
    match v {
        CbVal.cb_fn clo => Option.some clo,
        _ => Option.none,
    }

#[partial]
def cb_call_closure (r : CbRun) (clo : CbFn) (this_ : CbVal) (args : List CbVal) (span : CbSpan)
    : CbValue :=
    let _s : CbSpan := span in
    cb_call_closure_at r clo this_ args (cb_env_child r clo.env) (cb_this_of clo this_)

/// An arrow ignores the call's `this`; anything else takes it, and turns `undefined`
/// into the global object (sloppy mode's own rule, and the reason a plain call's
/// `this` is not `undefined` inside the body).
pub def cb_this_of (clo : CbFn) (given : CbVal) : CbVal :=
    cb_this_of_go clo given (clo.arrow)

def cb_this_of_go (clo : CbFn) (given : CbVal) (is_arrow : Bool) : CbVal :=
    if is_arrow then clo.this_ else given

#[partial]
def cb_call_closure_at (r : CbRun) (clo : CbFn) (this_ : CbVal) (args : List CbVal)
    (child : Pair I64 CbRun) (body_this : CbVal) : CbValue :=
    let _t : CbVal := this_ in
    match child {
        Pair.pair cid r1 =>
            cb_call_closure_parts r1 clo cid body_this (Shared.of args),
    }

/// The closure arrives as a PARAMETER so its fields are readable one at a time: a
/// struct cannot be destructured twice, and `params` and `body` are both needed.
#[partial]
def cb_call_closure_parts (r : CbRun) (clo : CbFn) (cid : I64) (body_this : CbVal)
    (args : Shared (List CbVal)) : CbValue :=
    Shared.read_with (fn a => cb_call_bind_params r clo.params a cid body_this clo) args

#[partial]
def cb_call_bind_params (r : CbRun) (params : List CbParam) (args : List CbVal) (cid : I64)
    (body_this : CbVal) (clo : CbFn) : CbValue :=
    match cb_bind_step r cid params args {
        CbStmtsStep.cb_stmts_ok r1 _ => cb_call_run_body r1 cid body_this clo,
        CbStmtsStep.cb_stmts_flow flow => cb_flow_to_value flow,
    }

/// A body's flow: a `return` becomes the call's value. A `break`/`continue` that
/// escaped a function body is impossible (the parser rejects it), so it answers
/// `undefined` rather than guessing.
#[partial]
def cb_return_to_value (flow : CbFlow) : CbValue :=
    match flow {
        CbFlow.cb_return value run => CbValue.cb_value value run,
        CbFlow.cb_normal value run => CbValue.cb_value value run,
        CbFlow.cb_break label run => CbValue.cb_value CbVal.cb_undefined run,
        CbFlow.cb_continue label run => CbValue.cb_value CbVal.cb_undefined run,
        CbFlow.cb_thrown value run => CbValue.cb_throw value run,
        CbFlow.cb_stopped run => CbValue.cb_halt run,
        CbFlow.cb_failed err run => CbValue.cb_broken err run,
    }

/// A flow from the parameter binding is a throw (a default initialiser can throw).
#[partial]
def cb_flow_to_value (flow : CbFlow) : CbValue :=
    cb_return_to_value flow

/// A body's flow turned into the call's answer: `undefined` for a normal completion,
/// the returned value for a `return`.
#[partial]
def cb_call_run_body (r : CbRun) (cid : I64) (body_this : CbVal) (clo : CbFn) : CbValue :=
    cb_call_body_of r clo.body cid body_this

/// A function body: hoist `var`s and function declarations into `cid`, then run it.
///
/// The hoist is not optional. §10.2.11 hoists per function body, so a call BEFORE a
/// nested declaration (`function g() { return h(); function h() { return 7; } }`) works
/// in JavaScript; skipping it bound `h` only when the declaration's statement ran, so
/// the program above threw `TypeError: not a function`. Parameters are already bound in
/// `cid` and hoisting only ever REBINDS, so a name that is both a parameter and a `var`
/// keeps its argument.
#[partial]
def cb_call_body_of (r : CbRun) (body : List CbStmt) (cid : I64) (body_this : CbVal) : CbValue :=
    let shared : Shared (List CbStmt) := Shared.of body in
    let caller : I64 := r.var_env in
    Shared.read_with (fn b =>
        cb_call_body_hoisted (cb_hoist_body r cid b) b cid body_this caller) shared

/// The hoisted body: one `Shared.read_with` hands the list to the hoist pass and the walk
/// each, without a `Copy` on `List`.
#[partial]
def cb_call_body_hoisted (r : CbRun) (body : List CbStmt) (cid : I64) (body_this : CbVal)
    (caller : I64) : CbValue :=
    cb_body_restore (cb_body_value (cb_exec_stmts
        (CbRun.with_var_env (CbRun.with_this r body_this) cid) cid body)) caller

/// The call's answer, with the CALLER's `var_env` restored.
///
/// A call sets `var_env` to its own `cid` so the body's `var`s land in the callee's
/// scope. Returning without restoring it leaves the field naming a scope that belongs to
/// a finished call, and the next top-level `var` — `var b = mk()` — binds THERE instead of
/// at the top level; the binding is then invisible, and `b()` reports "value is not a
/// function". The committed tree did not restore either, but it never READ the field
/// (`cb_var_scope` ignored it), so nothing noticed.
#[partial]
def cb_body_restore (v : CbValue) (caller : I64) : CbValue :=
    cb_value_restore v caller

#[partial]
def cb_value_restore (v : CbValue) (caller : I64) : CbValue :=
    match v {
        CbValue.cb_value x run => CbValue.cb_value x (CbRun.with_var_env run caller),
        CbValue.cb_throw e run => CbValue.cb_throw e (CbRun.with_var_env run caller),
        CbValue.cb_halt run => CbValue.cb_halt (CbRun.with_var_env run caller),
        CbValue.cb_broken err run => CbValue.cb_broken err (CbRun.with_var_env run caller),
    }

/// Hoist a function BODY into its own `cid`, not into whatever `var_env` the caller
/// carried.
///
/// `cb_hoist_run` reads `CbRun.var_env`, which is right for a script (the field holds
/// the global environment) and wrong for a call: the caller's `var_env` is the CALLER's
/// scope, so hoisting a callee's `var` there made `function mk() { var n = 0; … }` write
/// its `n` into the global scope. Two closures from two `mk()` calls then shared one slot
/// and the second call overwrote the first's binding.
#[partial]
def cb_hoist_body (r : CbRun) (cid : I64) (body : List CbStmt) : CbRun :=
    cb_hoist_stmts (CbRun.with_var_env r cid) cid body

#[partial]
def cb_body_value (step : CbStmtsStep) : CbValue :=
    match step {
        CbStmtsStep.cb_stmts_ok run _ => CbValue.cb_value CbVal.cb_undefined run,
        CbStmtsStep.cb_stmts_flow flow => cb_return_to_value flow,
    }

/// Bind each parameter to its argument. A missing argument is `undefined`, which is
/// why `function f(a) {}` called with none binds `a` to `undefined` rather than
/// failing.
#[partial]
def cb_bind_step (r : CbRun) (cid : I64) (params : List CbParam) (args : List CbVal) : CbStmtsStep :=
    match params {
        List.empty => CbStmtsStep.cb_stmts_ok r CbVal.cb_undefined,
        List.cons p rest => cb_bind_one r cid p rest args,
    }

#[partial]
def cb_bind_one (r : CbRun) (cid : I64) (p : CbParam) (rest : List CbParam) (args : List CbVal)
    : CbStmtsStep :=
    if p.rest then cb_bind_rest r cid p rest args
    else
        match args {
            List.empty => cb_bind_param r cid p rest CbVal.cb_undefined List.empty,
            List.cons a more => cb_bind_param r cid p rest a more,
        }

/// `...xs`: every REMAINING argument, collected into an array. The rest case is
/// taken before an argument is consumed, because a call with nothing left binds
/// an EMPTY array rather than `[undefined]`.
#[partial]
def cb_bind_rest (r : CbRun) (cid : I64) (p : CbParam) (rest : List CbParam) (args : List CbVal)
    : CbStmtsStep :=
    let made : Pair I64 CbStore := cb_array_from (CbRun.store r) args (CbRealm.arr_proto r.realm) in
    match made {
        Pair.pair id s1 => cb_bind_rest_pat (CbRun.with_store r s1) cid p rest id,
    }

#[partial]
def cb_bind_rest_pat (r : CbRun) (cid : I64) (p : CbParam) (rest : List CbParam) (id : I64) : CbStmtsStep :=
    match p {
        { pat, .. } => cb_bind_plain_pat r cid pat rest (cb_object id 0i64) List.empty,
    }

/// One parameter with its argument (or `undefined`), then the rest of the list. The
/// default initialiser runs only for `undefined`, which is what makes
/// `f(undefined)` take the default while `f(null)` does not.
#[partial]
def cb_bind_param (r : CbRun) (cid : I64) (p : CbParam) (rest : List CbParam) (a : CbVal)
    (more : List CbVal) : CbStmtsStep :=
    match p.default {
        Option.none => cb_bind_plain r cid p rest a more,
        Option.some d => cb_bind_default r cid p rest a more d,
    }

#[partial]
def cb_bind_plain (r : CbRun) (cid : I64) (p : CbParam) (rest : List CbParam) (a : CbVal)
    (more : List CbVal) : CbStmtsStep :=
    match p {
        { pat, .. } => cb_bind_plain_pat r cid pat rest a more,
    }

/// Bind the parameter's PATTERN from the argument, then continue the list. A
/// destructuring parameter binds every name it carries; the flow adapters
/// below are the price of cb_bind_pat answering a bare CbFlow.
#[partial]
def cb_bind_plain_pat (r : CbRun) (cid : I64) (pat : CbPat) (rest : List CbParam) (a : CbVal)
    (more : List CbVal) : CbStmtsStep :=
    match cb_bind_pat r cid false pat a {
        CbFlow.cb_normal _ r1 => cb_bind_step r1 cid rest more,
        CbFlow.cb_return v r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_return v r1),
        CbFlow.cb_break l r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_break l r1),
        CbFlow.cb_continue l r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_continue l r1),
        CbFlow.cb_thrown e r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_thrown e r1),
        CbFlow.cb_stopped r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_stopped r1),
        CbFlow.cb_failed err r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_failed err r1),
    }

#[partial]
def cb_bind_default (r : CbRun) (cid : I64) (p : CbParam) (rest : List CbParam) (a : CbVal)
    (more : List CbVal) (d : CbExpr) : CbStmtsStep :=
    if CbVal.is_undefined a then cb_bind_default_eval r cid p rest more d
    else cb_bind_plain r cid p rest a more

#[partial]
def cb_bind_default_eval (r : CbRun) (cid : I64) (p : CbParam) (rest : List CbParam)
    (more : List CbVal) (d : CbExpr) : CbStmtsStep :=
    match cb_eval_expr r cid d {
        CbValue.cb_value v r1 => cb_bind_plain r1 cid p rest v more,
        CbValue.cb_throw v r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_thrown v r1),
        CbValue.cb_halt r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_stopped r1),
        CbValue.cb_broken err r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_failed err r1),
    }

// ─── native functions ───

/// A builtin, dispatched by the KEY in its payload (`value.mo`'s `CbFn.native`).
///
/// The key is a `String` rather than a function value because `realm.mo` has to name
/// a builtin before this module exists: the realm is built first and the table is
/// read later. A key that is not here is an engine bug, not a program's error, which
/// is why it is `cb_broken`.
#[partial]
pub def cb_call_native (r : CbRun) (key : String) (this_ : CbVal) (args : List CbVal)
    (span : CbSpan) : CbValue :=
    if String.beq key "console.log" then cb_native_log r args
    else if String.beq key "object.toString" then cb_native_obj_to_string r this_
    else if String.beq key "object.valueOf" then CbValue.cb_value this_ r
    else if String.beq key "object.hasOwnProperty" then cb_native_has_own r this_ args
    else if String.beq key "string.charAt" then cb_native_char_at r this_ args
    else if String.beq key "string.slice" then cb_native_string_slice r this_ args
    else if String.beq key "string.indexOf" then cb_native_string_index_of r this_ args
    else if String.beq key "string.toUpperCase" then cb_native_string_upper r this_ args
    else if String.beq key "string.toLowerCase" then cb_native_string_lower r this_ args
    else if String.beq key "string.includes" then cb_native_string_includes r this_ args
    else if String.beq key "string.startsWith" then cb_native_string_starts_with r this_ args
    else if String.beq key "string.endsWith" then cb_native_string_ends_with r this_ args
    else if String.beq key "string.trim" then cb_native_string_trim r this_
    else if String.beq key "string.charCodeAt" then cb_native_char_code_at r this_ args
    else if String.beq key "string.split" then cb_native_string_split r this_ args
    else if String.beq key "string.substring" then cb_native_string_substring r this_ args
    else if String.beq key "array.toString" then cb_native_array_to_string r this_
    else if String.beq key "array.push" then cb_native_array_push r this_ args
    else if String.beq key "array.pop" then cb_native_array_pop r this_
    else if String.beq key "array.join" then cb_native_array_join r this_ args
    else if String.beq key "array.indexOf" then cb_native_array_index_of r this_ args
    else if String.beq key "array.slice" then cb_native_array_slice r this_ args
    else if String.beq key "array.includes" then cb_native_array_includes r this_ args
    else if String.beq key "array.concat" then cb_native_array_concat r this_ args
    else if String.beq key "array.lastIndexOf" then cb_native_array_last_index_of r this_ args
    else if String.beq key "array.reverse" then cb_native_array_reverse r this_
    else if String.beq key "math.floor" then cb_native_math1 r args (cb_f64_floor unit)
    else if String.beq key "math.ceil" then cb_native_math1 r args (cb_f64_ceil unit)
    else if String.beq key "math.round" then cb_native_math1 r args (cb_f64_round unit)
    else if String.beq key "math.abs" then cb_native_math1 r args (cb_f64_abs unit)
    else if String.beq key "math.sqrt" then cb_native_math1 r args (cb_f64_sqrt unit)
    else if String.beq key "math.trunc" then cb_native_math1 r args (cb_f64_trunc unit)
    else if String.beq key "math.sign" then cb_native_math1 r args (cb_f64_sign unit)
    else if String.beq key "math.cbrt" then cb_native_math1 r args (cb_f64_cbrt unit)
    else if String.beq key "math.hypot" then cb_native_hypot r args
    else if String.beq key "math.max" then cb_native_max r args
    else if String.beq key "math.min" then cb_native_min r args
    else if String.beq key "math.pow" then cb_native_pow r args
    else if String.beq key "String" then cb_native_string_ctor r args
    else if String.beq key "Number" then cb_native_number_ctor r args
    else if String.beq key "Boolean" then cb_native_boolean_ctor r args
    else if String.beq key "Object" then cb_native_object_ctor r args
    else if String.beq key "Array" then cb_native_array_ctor r args
    else if String.beq key "parseInt" then cb_native_parse_int r args
    else if String.beq key "parseFloat" then cb_native_parse_float r args
    else if String.beq key "isNaN" then cb_native_is_nan r args
    else if String.beq key "number.toFixed" then cb_native_to_fixed r this_ args
    else if String.beq key "number.toString" then cb_native_number_to_string r this_ args
    else if String.beq key "function.toString" then cb_native_fn_to_string r this_
    else if String.beq key "Error" then cb_native_error_ctor r args 0i64 "Error"
    else if String.beq key "TypeError" then cb_native_error_ctor r args 1i64 "TypeError"
    else if String.beq key "RangeError" then cb_native_error_ctor r args 2i64 "RangeError"
    else if String.beq key "SyntaxError" then cb_native_error_ctor r args 3i64 "SyntaxError"
    else if String.beq key "ReferenceError" then cb_native_error_ctor r args 4i64 "ReferenceError"
    else if String.beq key "Function" then cb_native_unsupported r "Function"
    else cb_broken_native r span key

/// An unbuilt builtin: an engine gap stated as a throw rather than a wrong answer.
def cb_native_unsupported (r : CbRun) (what : String) : CbValue :=
    cb_throw_error r 1i64 "TypeError" (String.concat what " is not supported yet")

def cb_broken_native (r : CbRun) (span : CbSpan) (key : String) : CbValue :=
    cb_broken_at r span (String.concat "unrouted native " key)

// `Math`'s one-argument functions, as values, so `cb_native_math1` needs one argument
// rather than six arms. A `Unit`-to-function def is the same shape `coerce.mo` uses
// for its letter table.

def cb_f64_floor (u : Unit) : F64 -> F64 :=
    match u {
        _ => fn (x : F64) => F64.floor x,
    }

def cb_f64_ceil (u : Unit) : F64 -> F64 :=
    match u {
        _ => fn (x : F64) => F64.ceil x,
    }

def cb_f64_round (u : Unit) : F64 -> F64 :=
    match u {
        _ => fn (x : F64) => F64.round x,
    }

def cb_f64_abs (u : Unit) : F64 -> F64 :=
    match u {
        _ => fn (x : F64) => F64.abs x,
    }

def cb_f64_sqrt (u : Unit) : F64 -> F64 :=
    match u {
        _ => fn (x : F64) => F64.sqrt x,
    }

def cb_f64_trunc (u : Unit) : F64 -> F64 :=
    match u {
        _ => fn (x : F64) => F64.trunc x,
    }

def cb_f64_sign (u : Unit) : F64 -> F64 :=
    match u {
        _ => fn (x : F64) => F64.signum x,
    }

def cb_f64_cbrt (u : Unit) : F64 -> F64 :=
    match u {
        _ => fn (x : F64) => F64.cbrt x,
    }

/// One argument, `ToNumber`, then `f`.
def cb_native_math1 (r : CbRun) (args : List CbVal) (f : F64 -> F64) : CbValue :=
    CbValue.cb_value (cb_number (f (cb_to_number r (cb_arg args 0i64)))) r

/// Argument `i`, or `undefined`. A missing argument is `undefined` rather than an
/// error, which is what JavaScript does for every builtin here.
pub def cb_arg (args : List CbVal) (i : I64) : CbVal :=
    cb_arg_go args i

#[partial]
def cb_arg_go (args : List CbVal) (i : I64) : CbVal :=
    match args {
        List.empty => CbVal.cb_undefined,
        List.cons v rest => cb_arg_step v rest i,
    }

#[partial]
def cb_arg_step (v : CbVal) (rest : List CbVal) (i : I64) : CbVal :=
    if I64.beq i 0i64 then v else cb_arg_go rest (i - 1i64)

/// `console.log`: the arguments joined with a single space, appended to the store's
/// captured output.
def cb_native_log (r : CbRun) (args : List CbVal) : CbValue :=
    CbValue.cb_value CbVal.cb_undefined (CbRun.with_store r (cb_store_say (CbRun.store r)
        (cb_log_text r args List.empty)))

/// The arguments rendered with one space between them.
#[partial]
def cb_log_text (r : CbRun) (args : List CbVal) (acc : List String) : String :=
    match args {
        List.empty => List.intercalate " " (List.reverse acc),
        List.cons v rest => cb_log_text r rest (List.cons (cb_to_string r v) acc),
    }

/// `Object.prototype.toString`: `"[object Object]"` for an object, and
/// `"[object Array]"` for an array.
def cb_native_obj_to_string (r : CbRun) (this_ : CbVal) : CbValue :=
    CbValue.cb_value (cb_text_val (cb_obj_tag r this_)) r

def cb_obj_tag (r : CbRun) (v : CbVal) : String :=
    match v {
        CbVal.cb_obj id shape => cb_obj_tag_at r id shape,
        _ => "[object Object]",
    }

def cb_obj_tag_at (r : CbRun) (id : I64) (shape : I64) : String :=
    let _sh : I64 := shape in
    cb_obj_tag_if (cb_is_array r id)

/// The tag: an array says so, everything else is a plain object.
def cb_obj_tag_if (is_arr : Bool) : String :=
    if is_arr then "[object Array]" else "[object Object]"

/// `Function.prototype.toString`: a source-text spelling of the function.
///
/// The spec returns the function's SOURCE, which this engine does not keep on a closure
/// (the AST is what it has). The value is therefore a shape-preserving placeholder rather
/// than a guess at the source: a user function prints `function name() { … }` and a
/// builtin `function name() { [native code] }`. No fixture compares the body.
def cb_native_fn_to_string (r : CbRun) (this_ : CbVal) : CbValue :=
    CbValue.cb_value (cb_text_val (cb_fn_text this_)) r

def cb_fn_text (v : CbVal) : String :=
    match v {
        CbVal.cb_fn f => cb_fn_text_of f.name (cb_native_is f.native),
        _ => "function () { … }",
    }

def cb_fn_text_of (name : String) (native : Bool) : String :=
    String.concat "function " (String.concat name
        (String.concat "() { " (if native then "[native code] }" else "… }")))

/// Is this closure a BUILTIN? `Option String` has no `is_some` in the surface this mote
/// imports, and a match here would be a binder read twice.
def cb_native_is (key : Option String) : Bool :=
    match key {
        Option.some _ => true,
        Option.none => false,
    }

/// `Number.prototype.toString(radix)`.
///
/// A number's `toString` is its OWN, and the receiver must reach it BEFORE the inherited
/// `Object.prototype.toString` -- otherwise `(255).toString(16)` answered
/// `[object Object]`, the tell that the lookup never consulted Number's prototype.
/// A radix of 10 (or omitted, or anything outside `[2, 36]`) is the ordinary decimal
/// spelling; any other radix is the integer form.
#[partial]
def cb_native_number_to_string (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let n : F64 := cb_number_of_val this_ in
    let radix : I64 := cb_radix_of (cb_to_i64 (cb_to_number r (cb_arg args 0i64))) in
    CbValue.cb_value (cb_text_val (cb_number_text_in n radix)) r

/// The receiver as a double. A non-number is `NaN`, which is what `ToString` of a
/// misused receiver would report.
def cb_number_of_val (v : CbVal) : F64 :=
    match v {
        CbVal.cb_number n => n,
        _ => F64.nan,
    }

/// `0` (no argument, or `undefined`'s `ToInteger`) means ten; a radix outside `[2, 36]`
/// falls back to ten rather than failing, because the RangeError the spec asks for
/// belongs with the rest of the builtin surface in Phase 5.
def cb_radix_of (n : I64) : I64 :=
    if Bool.and (I64.gt n 1i64) (I64.lt n 37i64) then n else 10i64

/// The number's text in `radix`: decimal through the standard spelling, otherwise the
/// INTEGER form. A non-integral value keeps the decimal spelling, which is a recorded
/// limit -- the spec has a fraction form for other radixes and no fixture needs it.
def cb_number_text_in (n : F64) (radix : I64) : String :=
    cb_number_text_if (cb_number_to_text n) n radix (I64.beq radix 10i64)

def cb_number_text_if (decimal : String) (n : F64) (radix : I64) (is_ten : Bool) : String :=
    if is_ten then decimal else cb_int_in_radix (F64.to_i64 n) radix

/// `hasOwnProperty`, which asks the STORE rather than the prototype chain.
def cb_native_has_own (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    CbValue.cb_value (cb_bool_of (cb_own_check r this_ (cb_to_key r (cb_arg args 0i64)))) r

def cb_own_check (r : CbRun) (this_ : CbVal) (key : String) : Bool :=
    match this_ {
        CbVal.cb_obj id shape => cb_own_check_at r id shape key,
        _ => false,
    }

def cb_own_check_at (r : CbRun) (id : I64) (shape : I64) (key : String) : Bool :=
    let _sh : I64 := shape in
    cb_has_own (cb_own (CbRun.store r) id key)

def cb_has_own (found : Option CbCell) : Bool :=
    match found {
        Option.some _ => true,
        Option.none => false,
    }

/// `String.prototype.charAt(i)`: the unit at `i`, or `""` out of range.
def cb_native_char_at (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let n : I64 := cb_to_i64 (cb_to_number r (cb_arg args 0i64)) in
    CbValue.cb_value (cb_string (cb_str_new (cb_unit_at_list this_ n))) r

/// `ToInteger`, which is `trunc` and is what every index conversion in this engine
/// uses.
pub def cb_to_i64 (n : F64) : I64 :=
    if Bool.not (F64.is_finite n) then 0i64 else F64.to_i64 (F64.trunc n)

/// The one-unit list at `i`, or empty.
def cb_unit_at_list (this_ : CbVal) (i : I64) : List I64 :=
    match this_ {
        CbVal.cb_str s => cb_unit_list s i,
        _ => List.empty,
    }

def cb_unit_list (s : CbStr) (i : I64) : List I64 :=
    cb_unit_list_at s (cb_unit_index i)

/// A negative index on `charAt` is `""`, not an error.
def cb_unit_index (i : I64) : I64 :=
    if I64.lt i 0i64 then -1i64 else i

def cb_unit_list_at (s : CbStr) (i : I64) : List I64 :=
    cb_unit_list_go s i (CbStr.unit_at s i)

def cb_unit_list_go (s : CbStr) (i : I64) (u : Option I64) : List I64 :=
    let _s : CbStr := s in
    let _i : I64 := i in
    match u {
        Option.some x => List.cons x List.empty,
        Option.none => List.empty,
    }

/// `String.prototype.charCodeAt(i)`: the code UNIT at `i` as a number, and
/// `NaN` out of range -- where `charAt` answers `""`. A missing or `NaN`
/// index is `0` (`ToIntegerOrInfinity`), so `"abc".charCodeAt()` is `97`.
def cb_native_char_code_at (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let n : I64 := cb_to_i64 (cb_to_number r (cb_arg args 0i64)) in
    match this_ {
        CbVal.cb_str s => cb_char_code_at_s r s n,
        _ => CbValue.cb_value (cb_number F64.nan) r,
    }

def cb_char_code_at_s (r : CbRun) (s : CbStr) (n : I64) : CbValue :=
    match CbStr.unit_at s n {
        Option.some u => CbValue.cb_value (cb_number_of_i64 u) r,
        Option.none => CbValue.cb_value (cb_number F64.nan) r,
    }

/// `String.prototype.slice(start, end)` over code units, with the negative-index rule
/// (`-1` means the last unit).
def cb_native_string_slice (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    cb_string_slice_arg r (cb_args_of args) this_

/// The first two arguments as a pair, in ONE pass: two `cb_arg` calls would name the
/// list twice, and `List` has no `Copy` instance.
def cb_args_of (args : List CbVal) : Pair CbVal CbVal :=
    match args {
        List.empty => Pair.pair CbVal.cb_undefined CbVal.cb_undefined,
        List.cons a rest => cb_args_of_first a rest,
    }

def cb_args_of_first (a : CbVal) (rest : List CbVal) : Pair CbVal CbVal :=
    match rest {
        List.empty => Pair.pair a CbVal.cb_undefined,
        List.cons b more => cb_args_of_pair a b more,
    }

def cb_args_of_pair (a : CbVal) (b : CbVal) (more : List CbVal) : Pair CbVal CbVal :=
    let _m : List CbVal := more in
    Pair.pair a b

/// The bounds as values, then the receiver: this ordering is what lets the argument
/// list be read exactly twice without naming it again.
def cb_string_slice_arg (r : CbRun) (bounds : Pair CbVal CbVal) (this_ : CbVal) : CbValue :=
    match this_ {
        CbVal.cb_str s => cb_string_slice_at r s bounds,
        _ => CbValue.cb_value (cb_string cb_str_empty) r,
    }

/// Both bounds, clamped to `[0, n]`. `n` is a `Copy` integer, so it is named at each
/// clamp; the two argument VALUES are read once each, through the pair. The answer's
/// run is the caller's, which is why the store comes along unchanged.
pub def cb_string_slice_at (r : CbRun) (s : CbStr) (bounds : Pair CbVal CbVal) : CbValue :=
    match bounds {
        Pair.pair from to =>
            cb_string_slice_pair r s (CbStr.length s) from to,
    }

/// The one def that sees all four inputs, so nothing is named twice.
pub def cb_string_slice_pair (r : CbRun) (s : CbStr) (n : I64) (from : CbVal) (to : CbVal)
    : CbValue :=
    cb_string_slice_finish r s n (cb_clamp_index (cb_to_i64 (cb_to_number r from)) n)
        (cb_clamp_index_or_end to (cb_to_i64 (cb_to_number r to)) n)

def cb_string_slice_finish (r : CbRun) (s : CbStr) (n : I64) (a : I64) (b : I64) : CbValue :=
    let _n : I64 := n in
    CbValue.cb_value (cb_string (cb_str_slice s a b)) r

/// A `slice` bound: negative counts from the end, and both ends clamp.
pub def cb_clamp_index (i : I64) (n : I64) : I64 :=
    if I64.lt i 0i64 then I64.max 0i64 (n + i) else I64.min i n

/// The END bound, where a missing argument means "to the end": `none` is `n`.
pub def cb_clamp_index_or_end (given : CbVal) (i : I64) (n : I64) : I64 :=
    cb_clamp_end_if given (CbVal.is_undefined given) i n

def cb_clamp_end_if (given : CbVal) (missing : Bool) (i : I64) (n : I64) : I64 :=
    let _g : CbVal := given in
    if missing then n else cb_clamp_index i n

/// The units `[a, b)` as a string.
pub def cb_str_slice (s : CbStr) (a : I64) (b : I64) : CbStr :=
    cb_str_new (cb_units_between (CbStr.to_units s) a b 0i64 List.empty)

#[terminating]
def cb_units_between (units : List I64) (a : I64) (b : I64) (i : I64) (acc : List I64)
    : List I64 :=
    match units {
        List.empty => List.reverse acc,
        List.cons u rest => cb_units_between rest a b (i + 1i64) (cb_take_unit u i a b acc),
    }

def cb_take_unit (u : I64) (i : I64) (a : I64) (b : I64) (acc : List I64) : List I64 :=
    cb_take_unit_if u i acc (Bool.and (Bool.not (I64.lt i a)) (I64.lt i b))

def cb_take_unit_if (u : I64) (i : I64) (acc : List I64) (take : Bool) : List I64 :=
    let _i : I64 := i in
    if take then List.cons u acc else acc

// ─── statements ───

/// Run a statement list in `env`.
///
/// Statements do NOT spend fuel the way expressions do: an empty `while (true) {}`
/// would spin forever if only its condition were charged. `cb_exec_while` charges one
/// step per iteration for exactly that reason.
#[partial]
pub def cb_exec_stmts (r : CbRun) (env : I64) (body : List CbStmt) : CbStmtsStep :=
    match body {
        List.empty => CbStmtsStep.cb_stmts_ok r CbVal.cb_undefined,
        List.cons s rest => cb_exec_one r env s rest,
    }

#[partial]
def cb_exec_one (r : CbRun) (env : I64) (s : CbStmt) (rest : List CbStmt) : CbStmtsStep :=
    match cb_exec_stmt r env s {
        CbFlow.cb_normal v r1 => cb_exec_rest r1 env v rest,
        CbFlow.cb_return v r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_return v r1),
        CbFlow.cb_break label r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_break label r1),
        CbFlow.cb_continue label r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_continue label r1),
        CbFlow.cb_thrown v r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_thrown v r1),
        CbFlow.cb_stopped r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_stopped r1),
        CbFlow.cb_failed err r1 => CbStmtsStep.cb_stmts_flow (CbFlow.cb_failed err r1),
    }

/// The completion value of a list is the LAST statement's, so a normal completion
/// carries its value forward.
#[partial]
def cb_exec_rest (r : CbRun) (env : I64) (v : CbVal) (rest : List CbStmt) : CbStmtsStep :=
    match cb_exec_stmts r env rest {
        CbStmtsStep.cb_stmts_ok r1 v1 => cb_exec_keep r1 v v1,
        CbStmtsStep.cb_stmts_flow flow => CbStmtsStep.cb_stmts_flow flow,
    }

/// `v` is the earlier statement's value and `v1` the later one: the later wins unless
/// it is `undefined`, which is what makes `1; var x;` complete with `undefined` and
/// `1; ;` complete with `1`.
def cb_exec_keep (r : CbRun) (v : CbVal) (v1 : CbVal) : CbStmtsStep :=
    CbStmtsStep.cb_stmts_ok r (cb_keep_value v v1)

def cb_keep_value (v : CbVal) (v1 : CbVal) : CbVal :=
    if CbVal.is_undefined v1 then v else v1

/// One statement.
///
/// Fuel is ALSO spent here, per statement, as a belt-and-braces bound on top of the
/// per-node spend in `cb_eval_expr` and the per-iteration spend in each loop form
/// (`cb_exec_while`, `cb_exec_do`, ...). MEASURED: removing this does not change the
/// outcome for `while (…) { }` or `do { } while (…)`, because those already spend fuel
/// each iteration — so this is not what makes a loop terminate, and
/// `fuel_is_spent_per_statement` passes either way. It is kept because a statement is the
/// only place a construct that evaluates no expression can be charged, and a future
/// construct of that shape (a `switch` fall-through body, say) would otherwise spin for
/// free. Anyone relying on THIS def for a bound should check which one actually applies.
#[partial]
pub def cb_exec_stmt (r : CbRun) (env : I64) (s : CbStmt) : CbFlow :=
    match CbRun.step r {
        Option.none => CbFlow.cb_stopped r,
        Option.some r1 => cb_exec_stmt_node r1 env (CbStmt.node s),
    }

#[partial]
def cb_exec_stmt_node (r : CbRun) (env : I64) (n : CbStmtNode) : CbFlow :=
    match n {
        CbStmtNode.st_expr e _ => cb_exec_expr_stmt r env e,
        CbStmtNode.st_var kind decls => cb_exec_var r env kind decls,
        CbStmtNode.st_func name params body => cb_exec_func r env name params body,
        CbStmtNode.st_class name elts => cb_exec_class r env name elts,
        CbStmtNode.st_block body => cb_exec_block r env body,
        CbStmtNode.st_if c t f => cb_exec_if r env c t f,
        CbStmtNode.st_while c b => cb_exec_while r env c b,
        CbStmtNode.st_do b c => cb_exec_do r env b c,
        CbStmtNode.st_for head b => cb_exec_for r env head b,
        CbStmtNode.st_switch disc cases => cb_exec_switch r env disc cases,
        CbStmtNode.st_try block param handler fin => cb_exec_try r env block param handler fin,
        CbStmtNode.st_throw value => cb_exec_throw r env value,
        CbStmtNode.st_return value => cb_exec_return r env value,
        CbStmtNode.st_break label => CbFlow.cb_break label r,
        CbStmtNode.st_continue label => CbFlow.cb_continue label r,
        CbStmtNode.st_labeled label body => cb_exec_labeled r env label body,
        // `;` completes normally with `undefined`, which is what makes it the value a
        // REPL shows as "nothing".
        CbStmtNode.st_empty => CbFlow.cb_normal CbVal.cb_undefined r,
        CbStmtNode.st_debugger => CbFlow.cb_normal CbVal.cb_undefined r,
    }

#[partial]
def cb_exec_expr_stmt (r : CbRun) (env : I64) (e : CbExpr) : CbFlow :=
    cb_exec_expr_value (cb_eval_expr r env e)

def cb_exec_expr_value (step : CbValue) : CbFlow :=
    match step {
        CbValue.cb_value v r => CbFlow.cb_normal v r,
        CbValue.cb_throw v r => CbFlow.cb_thrown v r,
        CbValue.cb_halt r => CbFlow.cb_stopped r,
        CbValue.cb_broken err r => CbFlow.cb_failed err r,
    }

/// `var x = 1` / `let x = 1` / `const x = 1`.
///
/// A `var` declares into the function scope and a lexical one into `env`, which is
/// the whole of the difference at run time (the hoisting pass already put the binding
/// in place; this writes the initialiser).
#[partial]
def cb_exec_var (r : CbRun) (env : I64) (kind : CbBindKind) (decls : List CbDeclarator)
    : CbFlow :=
    cb_bind_decls r (cb_target_env r env kind) (CbBindKind.is_lexical kind) decls

/// The environment a declaration of `kind` writes into.
pub def cb_target_env (r : CbRun) (env : I64) (kind : CbBindKind) : I64 :=
    cb_target_env_if r env kind (CbBindKind.is_lexical kind)

def cb_target_env_if (r : CbRun) (env : I64) (kind : CbBindKind) (lexical : Bool) : I64 :=
    let _k : CbBindKind := kind in
    if lexical then env else cb_var_scope r env

/// The `var` scope: `CbRun.var_env` when a function body or the script set one, else
/// `env` itself.
///
/// This used to answer `env` unconditionally, ignoring the field, and the consequence was
/// a `var` declared below a block's own scope never reaching the function scope: the
/// hoisted binding sat at `undefined` and the write went to a copy. That made
/// `for (var i = 0; …) { } i` undefined instead of 3, `var i = 99` outside a loop stay 99,
/// and a nested `catch (e) { var x = 1; } x` unreachable.
///
/// `-1` is the sentinel `cb_run_init` sets: no function body has claimed a var scope, so
/// the caller's environment is the top level's.
#[terminating]
def cb_var_scope (r : CbRun) (env : I64) : I64 :=
    if I64.lt r.var_env 0i64 then env else r.var_env

#[partial]
def cb_bind_decls (r : CbRun) (target : I64) (lexical : Bool) (decls : List CbDeclarator)
    : CbFlow :=
    match decls {
        List.empty => CbFlow.cb_normal CbVal.cb_undefined r,
        List.cons d rest => cb_bind_decl r target lexical d rest,
    }

#[partial]
def cb_bind_decl (r : CbRun) (target : I64) (lexical : Bool) (d : CbDeclarator)
    (rest : List CbDeclarator) : CbFlow :=
    match d.init {
        Option.none => cb_bind_decl_default r target lexical d.pat rest,
        Option.some e => cb_bind_decl_init r target lexical e d.pat rest,
    }

/// No initialiser: a lexical binding becomes `undefined` (a `const` without one is a
/// parse error, so it cannot reach here), and a `var` keeps whatever a hoisting pass
/// put there.
#[partial]
def cb_bind_decl_default (r : CbRun) (target : I64) (lexical : Bool) (pat : CbPat)
    (rest : List CbDeclarator) : CbFlow :=
    cb_bind_decl_none r target lexical pat rest

/// No initialiser: every name the pattern binds becomes `undefined`. The parser
/// only allows an identifier here (a destructuring declarator requires an
/// initializer), so this is totality rather than a real case.
#[partial]
def cb_bind_decl_none (r : CbRun) (target : I64) (lexical : Bool) (pat : CbPat)
    (rest : List CbDeclarator) : CbFlow :=
    cb_bind_decl_undefined r target lexical (CbPat.names pat) rest

#[partial]
def cb_bind_decl_undefined (r : CbRun) (target : I64) (lexical : Bool) (names : List String)
    (rest : List CbDeclarator) : CbFlow :=
    match names {
        List.empty => cb_bind_decls r target lexical rest,
        List.cons n more =>
            cb_bind_decl_undefined (cb_bind_one_name r target n CbVal.cb_undefined lexical)
                target lexical more rest,
    }

#[partial]
def cb_bind_decl_init (r : CbRun) (target : I64) (lexical : Bool) (e : CbExpr) (pat : CbPat)
    (rest : List CbDeclarator) : CbFlow :=
    cb_bind_decl_eval r target lexical e pat rest

#[partial]
def cb_bind_decl_eval (r : CbRun) (target : I64) (lexical : Bool) (e : CbExpr) (pat : CbPat)
    (rest : List CbDeclarator) : CbFlow :=
    match cb_eval_expr r target e {
        CbValue.cb_value v r1 => cb_bind_pat_decls r1 target lexical pat v rest,
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

/// Bind the pattern from the initializer's value, then continue the declarator
/// list on a normal completion.
#[partial]
def cb_bind_pat_decls (r : CbRun) (target : I64) (lexical : Bool) (pat : CbPat) (v : CbVal)
    (rest : List CbDeclarator) : CbFlow :=
    match cb_bind_pat r target lexical pat v {
        CbFlow.cb_normal _ r1 => cb_bind_decls r1 target lexical rest,
        CbFlow.cb_return x r1 => CbFlow.cb_return x r1,
        CbFlow.cb_break l r1 => CbFlow.cb_break l r1,
        CbFlow.cb_continue l r1 => CbFlow.cb_continue l r1,
        CbFlow.cb_thrown e r1 => CbFlow.cb_thrown e r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

/// Write one binding. `lexical` only matters for a name that is not there yet, which
/// the hoisting pass has already handled; this is the initialisation.
pub def cb_bind_one_name (r : CbRun) (target : I64) (name : String) (v : CbVal) (lexical : Bool)
    : CbRun :=
    let _l : Bool := lexical in
    CbRun.with_store r (cb_env_bind (CbRun.store r) target name v)

// ─── destructuring: bind a whole pattern from one value ───

/// Bind every name a pattern carries from the value `v`. An identifier takes
/// the value whole; an object form reads each listed property off it; an array
/// form reads index properties. DEVIATION, recorded: the spec iterates array
/// patterns with the iterator protocol, which Phase 7 owns, so this reads index
/// properties instead -- `var [a, b] = { 0: 1, 1: 2, length: 2 }` binds here
/// where the spec would throw for want of an iterator.
#[partial]
def cb_bind_pat (r : CbRun) (target : I64) (lexical : Bool) (pat : CbPat) (v : CbVal) : CbFlow :=
    match pat {
        CbPat.cb_pat_ident name =>
            CbFlow.cb_normal CbVal.cb_undefined (cb_bind_one_name r target name v lexical),
        CbPat.cb_pat_object props rest => cb_bind_pat_object r target lexical props rest v,
        CbPat.cb_pat_array elems rest => cb_bind_pat_array r target lexical elems rest v 0i64,
    }

/// Read `key` off a destructuring source the way a member read does: an object
/// walks its prototype chain, a primitive reads off its wrapper surface, and
/// null/undefined throw. The walk checks nullish at entry, so the throw arms
/// here are totality.
def cb_pat_read (r : CbRun) (src : CbVal) (key : String) : CbValue :=
    match src {
        CbVal.cb_obj id _ => CbValue.cb_value (cb_get_prop (CbRun.store r) id key) r,
        CbVal.cb_null => cb_throw_error r 1i64 "TypeError" "cannot destructure null",
        CbVal.cb_undefined => cb_throw_error r 1i64 "TypeError" "cannot destructure undefined",
        CbVal.cb_str s => CbValue.cb_value (cb_string_prop r s key) r,
        CbVal.cb_number n => CbValue.cb_value (cb_number_prop r n key) r,
        CbVal.cb_bool _ => CbValue.cb_value CbVal.cb_undefined r,
        CbVal.cb_fn f => cb_member_read_fn r f key,
    }

/// The value a pattern element binds: the read answer, or the default's value
/// when the read answered `undefined`. A missing key and a key holding
/// `undefined` both take the default, as the spec says.
#[partial]
def cb_pat_defaulted (r : CbRun) (env : I64) (got : CbVal) (default : Option CbExpr) : CbValue :=
    match default {
        Option.none => CbValue.cb_value got r,
        Option.some d => cb_pat_defaulted_eval r env got d,
    }

#[partial]
def cb_pat_defaulted_eval (r : CbRun) (env : I64) (got : CbVal) (d : CbExpr) : CbValue :=
    if CbVal.is_undefined got then cb_eval_expr r env d
    else CbValue.cb_value got r

/// A TypeError as a thrown FLOW, for the walks that answer CbFlow.
def cb_pat_throw (r : CbRun) (message : String) : CbFlow :=
    let thrown : CbValue := cb_throw_error r 1i64 "TypeError" message in
    match thrown {
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_value v r1 => CbFlow.cb_normal v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

// ─── the object form ───

/// The nullish check the spec makes before any property read
/// (RequireObjectCoercible), then the property walk. `excluded` accumulates the
/// keys the pattern listed, which the `...rest` object must not copy.
#[partial]
def cb_bind_pat_object (r : CbRun) (target : I64) (lexical : Bool) (props : List CbPatProp)
    (rest : Option String) (src : CbVal) : CbFlow :=
    if CbVal.is_nullish src then cb_pat_throw r "cannot destructure a null or undefined value"
    else cb_bind_pat_object_go r target lexical props rest src List.empty

#[partial]
def cb_bind_pat_object_go (r : CbRun) (target : I64) (lexical : Bool) (props : List CbPatProp)
    (rest : Option String) (src : CbVal) (excluded : List String) : CbFlow :=
    match props {
        List.empty => cb_bind_pat_obj_rest r target lexical rest src excluded,
        List.cons p more => cb_bind_pat_prop r target lexical p more rest src excluded,
    }

#[partial]
def cb_bind_pat_prop (r : CbRun) (target : I64) (lexical : Bool) (p : CbPatProp)
    (more : List CbPatProp) (rest : Option String) (src : CbVal) (excluded : List String) : CbFlow :=
    match p {
        { key, pat, default, .. } =>
            cb_bind_pat_prop_go r target lexical key pat default more rest src excluded,
    }

#[partial]
def cb_bind_pat_prop_go (r : CbRun) (target : I64) (lexical : Bool) (key : String) (pat : CbPat)
    (default : Option CbExpr) (more : List CbPatProp) (rest : Option String) (src : CbVal)
    (excluded : List String) : CbFlow :=
    match cb_pat_read r src key {
        CbValue.cb_value got r1 =>
            cb_bind_pat_prop_value r1 target lexical key pat default more rest src excluded got,
        CbValue.cb_throw e r1 => CbFlow.cb_thrown e r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_bind_pat_prop_value (r : CbRun) (target : I64) (lexical : Bool) (key : String) (pat : CbPat)
    (default : Option CbExpr) (more : List CbPatProp) (rest : Option String) (src : CbVal)
    (excluded : List String) (got : CbVal) : CbFlow :=
    match cb_pat_defaulted r target got default {
        CbValue.cb_value v r1 =>
            cb_bind_pat_prop_bound r1 target lexical pat more rest src (List.cons key excluded) v,
        CbValue.cb_throw e r1 => CbFlow.cb_thrown e r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_bind_pat_prop_bound (r : CbRun) (target : I64) (lexical : Bool) (pat : CbPat)
    (more : List CbPatProp) (rest : Option String) (src : CbVal) (excluded : List String)
    (v : CbVal) : CbFlow :=
    match cb_bind_pat r target lexical pat v {
        CbFlow.cb_normal _ r1 => cb_bind_pat_object_go r1 target lexical more rest src excluded,
        CbFlow.cb_return x r1 => CbFlow.cb_return x r1,
        CbFlow.cb_break l r1 => CbFlow.cb_break l r1,
        CbFlow.cb_continue l r1 => CbFlow.cb_continue l r1,
        CbFlow.cb_thrown e r1 => CbFlow.cb_thrown e r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

/// The `...rest` of an object pattern: a fresh object carrying the source's own
/// keys except the ones the pattern listed. DEVIATION, recorded: own keys only
/// (cb_store_keys), where the spec's CopyDataProperties takes own ENUMERABLE
/// keys -- canebrake has no enumerability yet, the same approximation `for..in`
/// already makes.
#[partial]
def cb_bind_pat_obj_rest (r : CbRun) (target : I64) (lexical : Bool) (rest : Option String)
    (src : CbVal) (excluded : List String) : CbFlow :=
    match rest {
        Option.none => CbFlow.cb_normal CbVal.cb_undefined r,
        Option.some name => cb_bind_pat_obj_rest_build r target lexical name src excluded,
    }

#[partial]
def cb_bind_pat_obj_rest_build (r : CbRun) (target : I64) (lexical : Bool) (name : String)
    (src : CbVal) (excluded : List String) : CbFlow :=
    match src {
        CbVal.cb_obj id _ => cb_bind_pat_obj_rest_obj r target lexical name id excluded,
        _ => cb_bind_pat_obj_rest_empty r target lexical name,
    }

/// A primitive source has no own keys to copy, so the rest object is empty.
#[partial]
def cb_bind_pat_obj_rest_empty (r : CbRun) (target : I64) (lexical : Bool) (name : String) : CbFlow :=
    let made : Pair I64 CbStore := cb_heap_object (CbRun.store r) (CbRealm.obj_proto r.realm) in
    match made {
        Pair.pair rid s1 =>
            CbFlow.cb_normal CbVal.cb_undefined
                (cb_bind_one_name (CbRun.with_store r s1) target name (cb_object rid 0i64) lexical),
    }

#[partial]
def cb_bind_pat_obj_rest_obj (r : CbRun) (target : I64) (lexical : Bool) (name : String)
    (sid : I64) (excluded : List String) : CbFlow :=
    let keys : List String := cb_store_keys (CbRun.store r) sid in
    let made : Pair I64 CbStore := cb_heap_object (CbRun.store r) (CbRealm.obj_proto r.realm) in
    match made {
        Pair.pair rid s1 => cb_bind_pat_obj_rest_copy r target lexical name sid keys excluded rid s1,
    }

#[partial]
def cb_bind_pat_obj_rest_copy (r : CbRun) (target : I64) (lexical : Bool) (name : String)
    (sid : I64) (keys : List String) (excluded : List String) (rid : I64) (s1 : CbStore) : CbFlow :=
    let copied : Pair I64 CbRun := cb_pat_rest_object (CbRun.with_store r s1) sid keys excluded rid in
    match copied {
        Pair.pair rid2 r2 =>
            CbFlow.cb_normal CbVal.cb_undefined
                (cb_bind_one_name r2 target name (cb_object rid2 0i64) lexical),
    }

/// Copy the source's own keys except `excluded` into the fresh object `rid`.
#[partial]
def cb_pat_rest_object (r : CbRun) (sid : I64) (keys : List String) (excluded : List String)
    (rid : I64) : Pair I64 CbRun :=
    match keys {
        List.empty => Pair.pair rid r,
        List.cons k more => cb_pat_rest_object_one r sid k more excluded rid,
    }

#[partial]
def cb_pat_rest_object_one (r : CbRun) (sid : I64) (k : String) (more : List String)
    (excluded : List String) (rid : I64) : Pair I64 CbRun :=
    // `excluded` is needed for the test and for the continuation, so it is
    // cloned into two owners.
    match Clone.clone excluded {
        Pair.pair ex_test ex_keep =>
            if cb_pat_key_member k ex_test then cb_pat_rest_object r sid more ex_keep rid
            else cb_pat_rest_object_copy r sid k more ex_keep rid,
    }

#[partial]
def cb_pat_rest_object_copy (r : CbRun) (sid : I64) (k : String) (more : List String)
    (excluded : List String) (rid : I64) : Pair I64 CbRun :=
    let v : CbVal := cb_get_prop (CbRun.store r) sid k in
    cb_pat_rest_object (CbRun.with_store r (cb_heap_put (CbRun.store r) rid k v)) sid more excluded rid

#[terminating]
def cb_pat_key_member (k : String) (xs : List String) : Bool :=
    match xs {
        List.empty => false,
        List.cons h more =>
            if String.beq h k then true
            else cb_pat_key_member k more,
    }

// ─── the array form ───

#[partial]
def cb_bind_pat_array (r : CbRun) (target : I64) (lexical : Bool) (elems : List (Option CbPatElem))
    (rest : Option String) (src : CbVal) (i : I64) : CbFlow :=
    if CbVal.is_nullish src then cb_pat_throw r "cannot destructure a null or undefined value"
    else cb_bind_pat_array_go r target lexical elems rest src i

#[partial]
def cb_bind_pat_array_go (r : CbRun) (target : I64) (lexical : Bool) (elems : List (Option CbPatElem))
    (rest : Option String) (src : CbVal) (i : I64) : CbFlow :=
    match elems {
        List.empty => cb_bind_pat_arr_rest r target lexical rest src i,
        List.cons e more => cb_bind_pat_arr_elem r target lexical e more rest src i,
    }

#[partial]
def cb_bind_pat_arr_elem (r : CbRun) (target : I64) (lexical : Bool) (e : Option CbPatElem)
    (more : List (Option CbPatElem)) (rest : Option String) (src : CbVal) (i : I64) : CbFlow :=
    match e {
        Option.none => cb_bind_pat_array_go r target lexical more rest src (i + 1i64),
        Option.some el => cb_bind_pat_arr_elem_go r target lexical el more rest src i,
    }

#[partial]
def cb_bind_pat_arr_elem_go (r : CbRun) (target : I64) (lexical : Bool) (el : CbPatElem)
    (more : List (Option CbPatElem)) (rest : Option String) (src : CbVal) (i : I64) : CbFlow :=
    match el {
        { pat, default, .. } => cb_bind_pat_arr_read r target lexical pat default more rest src i,
    }

#[partial]
def cb_bind_pat_arr_read (r : CbRun) (target : I64) (lexical : Bool) (pat : CbPat)
    (default : Option CbExpr) (more : List (Option CbPatElem)) (rest : Option String) (src : CbVal)
    (i : I64) : CbFlow :=
    let key : String := I64.to_string i in
    match cb_pat_read r src key {
        CbValue.cb_value got r1 =>
            cb_bind_pat_arr_value r1 target lexical pat default more rest src i got,
        CbValue.cb_throw e r1 => CbFlow.cb_thrown e r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_bind_pat_arr_value (r : CbRun) (target : I64) (lexical : Bool) (pat : CbPat)
    (default : Option CbExpr) (more : List (Option CbPatElem)) (rest : Option String) (src : CbVal)
    (i : I64) (got : CbVal) : CbFlow :=
    match cb_pat_defaulted r target got default {
        CbValue.cb_value v r1 => cb_bind_pat_arr_bound r1 target lexical pat more rest src i v,
        CbValue.cb_throw e r1 => CbFlow.cb_thrown e r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_bind_pat_arr_bound (r : CbRun) (target : I64) (lexical : Bool) (pat : CbPat)
    (more : List (Option CbPatElem)) (rest : Option String) (src : CbVal) (i : I64) (v : CbVal) : CbFlow :=
    match cb_bind_pat r target lexical pat v {
        CbFlow.cb_normal _ r1 => cb_bind_pat_array_go r1 target lexical more rest src (i + 1i64),
        CbFlow.cb_return x r1 => CbFlow.cb_return x r1,
        CbFlow.cb_break l r1 => CbFlow.cb_break l r1,
        CbFlow.cb_continue l r1 => CbFlow.cb_continue l r1,
        CbFlow.cb_thrown e r1 => CbFlow.cb_thrown e r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

/// The `...rest` of an array pattern: a fresh array of the source's elements
/// from the current index on.
#[partial]
def cb_bind_pat_arr_rest (r : CbRun) (target : I64) (lexical : Bool) (rest : Option String)
    (src : CbVal) (i : I64) : CbFlow :=
    match rest {
        Option.none => CbFlow.cb_normal CbVal.cb_undefined r,
        Option.some name => cb_bind_pat_arr_rest_build r target lexical name src i,
    }

#[partial]
def cb_bind_pat_arr_rest_build (r : CbRun) (target : I64) (lexical : Bool) (name : String)
    (src : CbVal) (i : I64) : CbFlow :=
    match src {
        CbVal.cb_obj id _ => cb_bind_pat_arr_rest_obj r target lexical name id i,
        _ => cb_bind_pat_arr_rest_empty r target lexical name,
    }

#[partial]
def cb_bind_pat_arr_rest_obj (r : CbRun) (target : I64) (lexical : Bool) (name : String)
    (id : I64) (i : I64) : CbFlow :=
    let items : List CbVal := cb_array_items (CbRun.store r) id in
    let tail : List CbVal := cb_pat_drop items i in
    let made : Pair I64 CbStore := cb_array_from (CbRun.store r) tail (CbRealm.arr_proto r.realm) in
    match made {
        Pair.pair aid s1 =>
            CbFlow.cb_normal CbVal.cb_undefined
                (cb_bind_one_name (CbRun.with_store r s1) target name (cb_object aid 0i64) lexical),
    }

/// A primitive source yields an empty rest (its indices are not enumerable here).
#[partial]
def cb_bind_pat_arr_rest_empty (r : CbRun) (target : I64) (lexical : Bool) (name : String) : CbFlow :=
    let made : Pair I64 CbStore := cb_array_from (CbRun.store r) List.empty (CbRealm.arr_proto r.realm) in
    match made {
        Pair.pair aid s1 =>
            CbFlow.cb_normal CbVal.cb_undefined
                (cb_bind_one_name (CbRun.with_store r s1) target name (cb_object aid 0i64) lexical),
    }

/// Drop the first `n` items.
#[terminating]
def cb_pat_drop (xs : List CbVal) (n : I64) : List CbVal :=
    if Bool.not (I64.gt n 0i64) then xs
    else
        match xs {
            List.empty => List.empty,
            List.cons _ more => cb_pat_drop more (n - 1i64),
        }

// ─── destructuring assignment: write a whole target from one value ───

/// Evaluate the right-hand side, write every leaf the target carries from it,
/// and answer the right-hand side's value -- a destructuring assignment's
/// value is its RHS, exactly as `x = v` answers `v`.
///
/// The READS mirror `cb_bind_pat` (cb_pat_read, and the index-property
/// DEVIATION for array forms that Phase 7's iterator protocol owns); the
/// WRITES go where an ordinary assignment puts them: a name through
/// `cb_assign_name_write` (existing binding, else the global object), a member
/// through `cb_set_member` after evaluating its object and key in source
/// order. `answer` is threaded so every success arm can return the RHS value.
#[partial]
def cb_eval_dest_assign (r : CbRun) (env : I64) (target : CbDest) (value : CbExpr)
    (span : CbSpan) : CbValue :=
    let _s : CbSpan := span in
    match cb_eval_expr r env value {
        CbValue.cb_value v r1 => cb_dest_write r1 env v target v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_dest_write (r : CbRun) (env : I64) (answer : CbVal) (target : CbDest) (v : CbVal) : CbValue :=
    match target {
        CbDest.cb_dest_ident name => cb_dest_write_name r env answer name v,
        CbDest.cb_dest_member obj key computed =>
            cb_dest_write_member r env answer obj key computed v,
        CbDest.cb_dest_object props rest => cb_dest_write_object r env answer props rest v,
        CbDest.cb_dest_array elems rest => cb_dest_write_array r env answer elems rest v 0i64,
    }

/// A name leaf writes the way `x = v` does; the answer is the RHS value, not
/// the written one (they differ when a default ran).
def cb_dest_write_name (r : CbRun) (env : I64) (answer : CbVal) (name : String) (v : CbVal) : CbValue :=
    match cb_assign_name_write r env name v {
        CbValue.cb_value _ r1 => CbValue.cb_value answer r1,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// A member leaf evaluates its object, then its key, then writes -- the same
/// order and the same primitives `cb_assign_member` uses.
#[partial]
def cb_dest_write_member (r : CbRun) (env : I64) (answer : CbVal) (obj : CbExpr) (key : CbExpr)
    (computed : Bool) (v : CbVal) : CbValue :=
    match cb_eval_member_parts r env obj key computed (CbExpr.span obj) {
        CbValue.cb_value ov r1 => cb_dest_write_member_key r1 env answer ov key computed v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_dest_write_member_key (r : CbRun) (env : I64) (answer : CbVal) (ov : CbVal) (key : CbExpr)
    (computed : Bool) (v : CbVal) : CbValue :=
    if computed then cb_dest_write_member_computed r env answer ov key v
    else cb_dest_write_member_static r env answer ov key v

#[partial]
def cb_dest_write_member_static (r : CbRun) (env : I64) (answer : CbVal) (ov : CbVal) (key : CbExpr)
    (v : CbVal) : CbValue :=
    match CbExpr.node key {
        CbExprNode.ex_ident name => cb_dest_write_member_named r answer ov name v,
        _ => cb_dest_write_member_computed r env answer ov key v,
    }

#[partial]
def cb_dest_write_member_computed (r : CbRun) (env : I64) (answer : CbVal) (ov : CbVal)
    (key : CbExpr) (v : CbVal) : CbValue :=
    match cb_eval_expr r env key {
        CbValue.cb_value kv r1 => cb_dest_write_member_named r1 answer ov (cb_to_key r1 kv) v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_dest_write_member_named (r : CbRun) (answer : CbVal) (ov : CbVal) (name : String)
    (v : CbVal) : CbValue :=
    match cb_set_member r ov name v {
        CbValue.cb_value _ r1 => CbValue.cb_value answer r1,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// A TypeError as a thrown VALUE, for the walks that answer CbValue.
def cb_dest_throw (r : CbRun) (message : String) : CbValue :=
    cb_throw_error r 1i64 "TypeError" message

// ─── the object form ───

/// The nullish check the spec makes before any property read, then the
/// property walk. `excluded` accumulates the keys the pattern listed, which
/// the `...rest` object must not copy.
#[partial]
def cb_dest_write_object (r : CbRun) (env : I64) (answer : CbVal) (props : List CbDestProp)
    (rest : Option CbDest) (src : CbVal) : CbValue :=
    if CbVal.is_nullish src then cb_dest_throw r "cannot destructure a null or undefined value"
    else cb_dest_write_object_go r env answer props rest src List.empty

#[partial]
def cb_dest_write_object_go (r : CbRun) (env : I64) (answer : CbVal) (props : List CbDestProp)
    (rest : Option CbDest) (src : CbVal) (excluded : List String) : CbValue :=
    match props {
        List.empty => cb_dest_write_obj_rest r env answer rest src excluded,
        List.cons p more => cb_dest_write_prop r env answer p more rest src excluded,
    }

#[partial]
def cb_dest_write_prop (r : CbRun) (env : I64) (answer : CbVal) (p : CbDestProp)
    (more : List CbDestProp) (rest : Option CbDest) (src : CbVal) (excluded : List String) : CbValue :=
    match p {
        { key, dest, default, .. } =>
            cb_dest_write_prop_go r env answer key dest default more rest src excluded,
    }

#[partial]
def cb_dest_write_prop_go (r : CbRun) (env : I64) (answer : CbVal) (key : String) (dest : CbDest)
    (default : Option CbExpr) (more : List CbDestProp) (rest : Option CbDest) (src : CbVal)
    (excluded : List String) : CbValue :=
    match cb_pat_read r src key {
        CbValue.cb_value got r1 =>
            cb_dest_write_prop_value r1 env answer key dest default more rest src excluded got,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_dest_write_prop_value (r : CbRun) (env : I64) (answer : CbVal) (key : String) (dest : CbDest)
    (default : Option CbExpr) (more : List CbDestProp) (rest : Option CbDest) (src : CbVal)
    (excluded : List String) (got : CbVal) : CbValue :=
    match cb_pat_defaulted r env got default {
        CbValue.cb_value v r1 =>
            cb_dest_write_prop_bound r1 env answer dest more rest src (List.cons key excluded) v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_dest_write_prop_bound (r : CbRun) (env : I64) (answer : CbVal) (dest : CbDest)
    (more : List CbDestProp) (rest : Option CbDest) (src : CbVal) (excluded : List String)
    (v : CbVal) : CbValue :=
    match cb_dest_write r env answer dest v {
        CbValue.cb_value _ r1 => cb_dest_write_object_go r1 env answer more rest src excluded,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// The `...rest` of an object target: a fresh object carrying the source's own
/// keys except the ones the target listed, written to the rest target. The same
/// own-keys DEVIATION `cb_bind_pat_obj_rest` records applies (no enumerability
/// yet).
#[partial]
def cb_dest_write_obj_rest (r : CbRun) (env : I64) (answer : CbVal) (rest : Option CbDest)
    (src : CbVal) (excluded : List String) : CbValue :=
    match rest {
        Option.none => CbValue.cb_value answer r,
        Option.some d => cb_dest_write_obj_rest_build r env answer d src excluded,
    }

#[partial]
def cb_dest_write_obj_rest_build (r : CbRun) (env : I64) (answer : CbVal) (d : CbDest)
    (src : CbVal) (excluded : List String) : CbValue :=
    match src {
        CbVal.cb_obj id _ => cb_dest_write_obj_rest_obj r env answer d id excluded,
        _ => cb_dest_write_obj_rest_empty r env answer d,
    }

/// A primitive source has no own keys to copy, so the rest object is empty.
#[partial]
def cb_dest_write_obj_rest_empty (r : CbRun) (env : I64) (answer : CbVal) (d : CbDest) : CbValue :=
    let made : Pair I64 CbStore := cb_heap_object (CbRun.store r) (CbRealm.obj_proto r.realm) in
    match made {
        Pair.pair rid s1 => cb_dest_write (CbRun.with_store r s1) env answer d (cb_object rid 0i64),
    }

#[partial]
def cb_dest_write_obj_rest_obj (r : CbRun) (env : I64) (answer : CbVal) (d : CbDest)
    (sid : I64) (excluded : List String) : CbValue :=
    let keys : List String := cb_store_keys (CbRun.store r) sid in
    let made : Pair I64 CbStore := cb_heap_object (CbRun.store r) (CbRealm.obj_proto r.realm) in
    match made {
        Pair.pair rid s1 =>
            let copied : Pair I64 CbRun := cb_pat_rest_object (CbRun.with_store r s1) sid keys excluded rid in
            match copied {
                Pair.pair rid2 r2 => cb_dest_write r2 env answer d (cb_object rid2 0i64),
            },
    }

// ─── the array form ───

#[partial]
def cb_dest_write_array (r : CbRun) (env : I64) (answer : CbVal) (elems : List (Option CbDestElem))
    (rest : Option CbDest) (src : CbVal) (i : I64) : CbValue :=
    if CbVal.is_nullish src then cb_dest_throw r "cannot destructure a null or undefined value"
    else cb_dest_write_array_go r env answer elems rest src i

#[partial]
def cb_dest_write_array_go (r : CbRun) (env : I64) (answer : CbVal) (elems : List (Option CbDestElem))
    (rest : Option CbDest) (src : CbVal) (i : I64) : CbValue :=
    match elems {
        List.empty => cb_dest_write_arr_rest r env answer rest src i,
        List.cons e more => cb_dest_write_arr_elem r env answer e more rest src i,
    }

#[partial]
def cb_dest_write_arr_elem (r : CbRun) (env : I64) (answer : CbVal) (e : Option CbDestElem)
    (more : List (Option CbDestElem)) (rest : Option CbDest) (src : CbVal) (i : I64) : CbValue :=
    match e {
        Option.none => cb_dest_write_array_go r env answer more rest src (i + 1i64),
        Option.some el => cb_dest_write_arr_elem_go r env answer el more rest src i,
    }

#[partial]
def cb_dest_write_arr_elem_go (r : CbRun) (env : I64) (answer : CbVal) (el : CbDestElem)
    (more : List (Option CbDestElem)) (rest : Option CbDest) (src : CbVal) (i : I64) : CbValue :=
    match el {
        { dest, default, .. } => cb_dest_write_arr_read r env answer dest default more rest src i,
    }

#[partial]
def cb_dest_write_arr_read (r : CbRun) (env : I64) (answer : CbVal) (dest : CbDest)
    (default : Option CbExpr) (more : List (Option CbDestElem)) (rest : Option CbDest) (src : CbVal)
    (i : I64) : CbValue :=
    let key : String := I64.to_string i in
    match cb_pat_read r src key {
        CbValue.cb_value got r1 =>
            cb_dest_write_arr_value r1 env answer dest default more rest src i got,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_dest_write_arr_value (r : CbRun) (env : I64) (answer : CbVal) (dest : CbDest)
    (default : Option CbExpr) (more : List (Option CbDestElem)) (rest : Option CbDest) (src : CbVal)
    (i : I64) (got : CbVal) : CbValue :=
    match cb_pat_defaulted r env got default {
        CbValue.cb_value v r1 => cb_dest_write_arr_bound r1 env answer dest more rest src i v,
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

#[partial]
def cb_dest_write_arr_bound (r : CbRun) (env : I64) (answer : CbVal) (dest : CbDest)
    (more : List (Option CbDestElem)) (rest : Option CbDest) (src : CbVal) (i : I64)
    (v : CbVal) : CbValue :=
    match cb_dest_write r env answer dest v {
        CbValue.cb_value _ r1 => cb_dest_write_array_go r1 env answer more rest src (i + 1i64),
        CbValue.cb_throw e r1 => CbValue.cb_throw e r1,
        CbValue.cb_halt r1 => CbValue.cb_halt r1,
        CbValue.cb_broken err r1 => CbValue.cb_broken err r1,
    }

/// The `...rest` of an array target: a fresh array of the source's elements
/// from the current index on, written to the rest target. The same
/// index-property DEVIATION `cb_bind_pat_arr_rest` records applies.
#[partial]
def cb_dest_write_arr_rest (r : CbRun) (env : I64) (answer : CbVal) (rest : Option CbDest)
    (src : CbVal) (i : I64) : CbValue :=
    match rest {
        Option.none => CbValue.cb_value answer r,
        Option.some d => cb_dest_write_arr_rest_build r env answer d src i,
    }

#[partial]
def cb_dest_write_arr_rest_build (r : CbRun) (env : I64) (answer : CbVal) (d : CbDest)
    (src : CbVal) (i : I64) : CbValue :=
    match src {
        CbVal.cb_obj id _ => cb_dest_write_arr_rest_obj r env answer d id i,
        _ => cb_dest_write_arr_rest_empty r env answer d,
    }

#[partial]
def cb_dest_write_arr_rest_obj (r : CbRun) (env : I64) (answer : CbVal) (d : CbDest)
    (id : I64) (i : I64) : CbValue :=
    let items : List CbVal := cb_array_items (CbRun.store r) id in
    let tail : List CbVal := cb_pat_drop items i in
    let made : Pair I64 CbStore := cb_array_from (CbRun.store r) tail (CbRealm.arr_proto r.realm) in
    match made {
        Pair.pair aid s1 => cb_dest_write (CbRun.with_store r s1) env answer d (cb_object aid 0i64),
    }

/// A primitive source yields an empty rest (its indices are not enumerable here).
#[partial]
def cb_dest_write_arr_rest_empty (r : CbRun) (env : I64) (answer : CbVal) (d : CbDest) : CbValue :=
    let made : Pair I64 CbStore := cb_array_from (CbRun.store r) List.empty (CbRealm.arr_proto r.realm) in
    match made {
        Pair.pair aid s1 => cb_dest_write (CbRun.with_store r s1) env answer d (cb_object aid 0i64),
    }

/// A function DECLARATION: a binding in `env` whose closure captures `env`.
def cb_exec_func (r : CbRun) (env : I64) (name : String) (params : List CbParam)
    (body : List CbStmt) : CbFlow :=
    cb_exec_func_go r env name params body

def cb_exec_func_go (r : CbRun) (env : I64) (name : String) (params : List CbParam)
    (body : List CbStmt) : CbFlow :=
    match cb_fn_with_proto r name params body env {
        Pair.pair fnv r1 =>
            CbFlow.cb_normal CbVal.cb_undefined (cb_bind_one_name r1 env name fnv false),
    }

/// A block: a fresh scope, so a `let` inside it does not leak.
///
/// The allocation is real (one object per block entry) and a loop body pays it every
/// iteration, so it is a candidate for reuse when the block declares nothing lexical.
/// MEASURED, that reuse is worth about 7% of a tight loop's time (1508ms vs 1612ms over
/// 100,000 iterations), which does not pay for changing which environment a block sees.
/// Left as the straightforward correct version; the speed is Phase 4's bytecode VM to
/// win, and the store's per-write growth -- the unbounded problem -- is fixed in `heap.mo`.
#[partial]
def cb_exec_block (r : CbRun) (env : I64) (body : List CbStmt) : CbFlow :=
    match cb_env_child r env {
        Pair.pair inner r1 => cb_exec_block_at r1 inner body,
    }

#[partial]
def cb_exec_block_at (r : CbRun) (inner : I64) (body : List CbStmt) : CbFlow :=
    match cb_exec_stmts r inner body {
        CbStmtsStep.cb_stmts_ok r1 v => CbFlow.cb_normal v r1,
        CbStmtsStep.cb_stmts_flow flow => flow,
    }

#[partial]
def cb_exec_if (r : CbRun) (env : I64) (c : CbExpr) (t : CbStmt) (f : Option CbStmt) : CbFlow :=
    match cb_eval_expr r env c {
        CbValue.cb_value v r1 => cb_if_branch r1 env t f (cb_truthy v),
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_if_branch (r : CbRun) (env : I64) (t : CbStmt) (f : Option CbStmt) (yes : Bool) : CbFlow :=
    if yes then cb_exec_stmt r env t else cb_if_else r env f

#[partial]
def cb_if_else (r : CbRun) (env : I64) (f : Option CbStmt) : CbFlow :=
    match f {
        Option.some e => cb_exec_stmt r env e,
        Option.none => CbFlow.cb_normal CbVal.cb_undefined r,
    }

/// `while (c) b`: the condition is evaluated before every iteration, and a `continue`
/// goes back to it while a `break` leaves.
#[partial]
def cb_exec_while (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) : CbFlow :=
    cb_exec_while_labelled r env c b Option.none

/// A `while` whose label is known, if it has one.
///
/// The label comes from the enclosing `st_labeled`, and the loop has to know it so that it
/// can match `continue thatlabel` ITSELF -- a loop that did not would read one as
/// unlabelled, or lose it on the way out.
///
/// The TEST-FIRST entry point, for the labelled form and the plain one alike. It used to be
/// that `cb_exec_labeled` reached the body directly, which made `w: while (false) { … }`
/// run its body once while `while (false) { … }` ran it zero times: adding a label changed
/// the program's meaning. The one-step charge is here rather than in the body for the same
/// reason `cb_exec_while` has always carried it -- a label must not cost a loop its fuel
/// accounting.
#[partial]
def cb_exec_while_labelled (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt)
    (mine : Option String) : CbFlow :=
    match CbRun.step r {
        Option.none => CbFlow.cb_stopped r,
        Option.some r1 => cb_while_go_test r1 env c b mine,
    }

#[partial]
def cb_while_test (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) : CbFlow :=
    match cb_eval_expr r env c {
        CbValue.cb_value v r1 => cb_while_body r1 env c b (cb_truthy v),
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_while_body (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) (go : Bool) : CbFlow :=
    if go then cb_while_body_again r env c b Option.none else CbFlow.cb_normal CbVal.cb_undefined r

/// The body-then-continue half of a `while`: the test has ALREADY been evaluated by
/// `cb_exec_while_labelled`, so this runs the body and routes its completion.
///
/// The name carries the contract. This used to be `cb_while_go`, and `cb_exec_labeled`
/// called it directly for a labelled `while`, so the body ran before the first test. A name
/// that says "the test already ran" is the cheapest guard against that call site coming
/// back.
#[partial]
def cb_while_body_again (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt)
    (mine : Option String) : CbFlow :=
    match cb_exec_stmt r env b {
        CbFlow.cb_normal _ r1 => cb_while_again r1 env c b mine,
        CbFlow.cb_continue label r1 => cb_while_continue r1 env c b mine label,
        CbFlow.cb_break label r1 => cb_loop_break_mine mine label r1,
        CbFlow.cb_return v r1 => CbFlow.cb_return v r1,
        CbFlow.cb_thrown v r1 => CbFlow.cb_thrown v r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_while_again (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) (mine : Option String)
    : CbFlow :=
    cb_while_go_test r env c b mine

#[partial]
def cb_while_go_test (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) (mine : Option String)
    : CbFlow :=
    match cb_eval_expr r env c {
        CbValue.cb_value v r1 => cb_while_go_gate r1 env c b mine (cb_truthy v),
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_while_go_gate (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) (mine : Option String)
    (go : Bool) : CbFlow :=
    if go then cb_while_body_again r env c b mine else CbFlow.cb_normal CbVal.cb_undefined r

/// A `continue` in a `while` body: unlabelled restarts this loop; one naming this loop
/// restarts it too; any other propagates outward with its label intact.
#[partial]
def cb_while_continue (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) (mine : Option String)
    (label : Option String) : CbFlow :=
    match label {
        Option.none => cb_while_again r env c b mine,
        Option.some name => cb_while_continue_named r env c b mine name,
    }

#[partial]
def cb_while_continue_named (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt)
    (mine : Option String) (name : String) : CbFlow :=
    // `mine` is needed twice -- for the label test and for the loop again -- so it is
    // cloned into two owners rather than wrapped in a `Shared.of` that would move it.
    match Clone.clone mine {
        Pair.pair m_test m_keep =>
            if cb_loop_is_mine m_test name then cb_while_again r env c b m_keep
            else CbFlow.cb_continue (Option.some name) r,
    }

/// A loop's `break`: unlabelled or naming this loop ends it; another label propagates.
#[partial]
def cb_loop_break_mine (mine : Option String) (label : Option String) (r : CbRun) : CbFlow :=
    match label {
        Option.none => CbFlow.cb_normal CbVal.cb_undefined r,
        Option.some name => cb_loop_break_named mine name r,
    }

#[partial]
def cb_loop_break_named (mine : Option String) (name : String) (r : CbRun) : CbFlow :=
    if cb_loop_is_mine_shared (Shared.of mine) name then CbFlow.cb_normal CbVal.cb_undefined r
    else CbFlow.cb_break (Option.some name) r

/// `do b while (c)`: the body runs once before the test.
#[partial]
def cb_exec_do (r : CbRun) (env : I64) (b : CbStmt) (c : CbExpr) : CbFlow :=
    match CbRun.step r {
        Option.none => CbFlow.cb_stopped r,
        Option.some r1 => cb_do_body r1 env b c,
    }

#[partial]
def cb_do_body (r : CbRun) (env : I64) (b : CbStmt) (c : CbExpr) : CbFlow :=
    cb_do_go r env b c Option.none

/// A `do` loop told its own label, so `continue thatlabel` restarts it.
#[partial]
def cb_do_go (r : CbRun) (env : I64) (b : CbStmt) (c : CbExpr) (mine : Option String)
    : CbFlow :=
    match cb_exec_stmt r env b {
        CbFlow.cb_normal _ r1 => cb_do_test_mine r1 env c b mine,
        CbFlow.cb_continue label r1 => cb_do_continue r1 env c b mine label,
        CbFlow.cb_break label r1 => cb_loop_break_mine mine label r1,
        CbFlow.cb_return v r1 => CbFlow.cb_return v r1,
        CbFlow.cb_thrown v r1 => CbFlow.cb_thrown v r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_do_continue (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) (mine : Option String)
    (label : Option String) : CbFlow :=
    match label {
        Option.none => cb_do_test_mine r env c b mine,
        Option.some name => cb_do_continue_named r env c b mine name,
    }

#[partial]
def cb_do_continue_named (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt)
    (mine : Option String) (name : String) : CbFlow :=
    match Clone.clone mine {
        Pair.pair m_test m_keep =>
            if cb_loop_is_mine m_test name then cb_do_test_mine r env c b m_keep
            else CbFlow.cb_continue (Option.some name) r,
    }

#[partial]
def cb_do_test_mine (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) (mine : Option String)
    : CbFlow :=
    match cb_eval_expr r env c {
        CbValue.cb_value v r1 => cb_do_again_mine r1 env c b mine (cb_truthy v),
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_do_again_mine (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) (mine : Option String)
    (again : Bool) : CbFlow :=
    if again then cb_do_go r env b c mine else CbFlow.cb_normal CbVal.cb_undefined r

#[partial]
def cb_do_test (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) : CbFlow :=
    match cb_eval_expr r env c {
        CbValue.cb_value v r1 => cb_do_again r1 env c b (cb_truthy v),
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_do_again (r : CbRun) (env : I64) (c : CbExpr) (b : CbStmt) (again : Bool) : CbFlow :=
    if again then cb_exec_do r env b c else CbFlow.cb_normal CbVal.cb_undefined r

/// `for (…; …; …)`, `for (x in o)` and `for (x of xs)`.
#[partial]
def cb_exec_for (r : CbRun) (env : I64) (head : CbForHead) (body : CbStmt) : CbFlow :=
    cb_exec_for_labelled r env head body Option.none

/// The same, told the label the enclosing `st_labeled` gave it (if any), so the loop can
/// match `continue thatlabel` itself.
#[partial]
def cb_exec_for_labelled (r : CbRun) (env : I64) (head : CbForHead) (body : CbStmt)
    (mine : Option String) : CbFlow :=
    match head {
        CbForHead.cb_for_classic iv ie test update =>
            cb_for_classic r env iv ie test update body mine,
        CbForHead.cb_for_in kind target obj => cb_for_in r env kind target obj body mine,
        CbForHead.cb_for_of kind target it => cb_for_of r env kind target it body mine,
    }

/// The state a classic `for` carries between iterations.
///
/// A struct rather than four parameters because `Option CbExpr` has no `Copy`
/// instance that the checker will find at a use site (this mote declares
/// `Copy (Option CbExpr)` in `ast.mo` and the resolver does not pick it up), and an
/// arm binder is affine. One `Copy` struct whose body is `Pair.pair p p` never
/// inspects its fields, so the same information threads through two arms cleanly.
struct CbForState {
    inner : I64,
    test : Option CbExpr,
    update : Option CbExpr,
    body : CbStmt,
    /// The label this loop carries, if the enclosing `st_labeled` gave it one. A
    /// `continue`/`break` naming it belongs to THIS loop; one naming any other label
    /// must propagate outward untouched.
    label : Option String,
}

instance Copy CbForState {
    def copy (f : CbForState) : Pair CbForState CbForState := Pair.pair f f
}

/// The classic `for`. The head's own scope holds the loop variable, which is what
/// makes `for (let i = 0; …)` see its own `i`; Phase 3 does not clone the binding per
/// iteration, which is a recorded limit.
#[partial]
def cb_for_classic (r : CbRun) (env : I64) (iv : Option (Pair CbBindKind (List CbDeclarator)))
    (ie : Option CbExpr) (test : Option CbExpr) (update : Option CbExpr) (body : CbStmt)
    (mine : Option String) : CbFlow :=
    let st : CbForState := { inner := env, test := test, update := update, body := body,
        label := mine } in
    match cb_env_child r env {
        Pair.pair inner r1 => cb_for_classic_init r1 (cb_state_inner st inner) iv ie,
    }

/// The same state with its scope replaced. A field write on a `Copy` value is one use
/// of the binder, which is why this is a def rather than a literal at the call site.
def cb_state_inner (st : CbForState) (inner : I64) : CbForState :=
    let n : CbForState := { inner := inner, test := st.test, update := st.update,
        body := st.body, label := st.label } in
    n

#[partial]
def cb_for_classic_init (r : CbRun) (st : CbForState)
    (iv : Option (Pair CbBindKind (List CbDeclarator))) (ie : Option CbExpr) : CbFlow :=
    match iv {
        Option.some pair => cb_for_classic_var r st pair ie,
        Option.none => cb_for_classic_expr r st ie,
    }

#[partial]
def cb_for_classic_var (r : CbRun) (st : CbForState) (pair : Pair CbBindKind (List CbDeclarator))
    (ie : Option CbExpr) : CbFlow :=
    match pair {
        Pair.pair kind decls => cb_for_classic_var_at r st kind decls ie,
    }

#[partial]
def cb_for_classic_var_at (r : CbRun) (st : CbForState) (kind : CbBindKind)
    (decls : List CbDeclarator) (ie : Option CbExpr) : CbFlow :=
    let _ie : Option CbExpr := ie in
    let target : I64 := cb_target_env r st.inner kind in
    cb_for_head_of (cb_bind_decls r target (CbBindKind.is_lexical kind) decls) st

/// The initialiser's flow, then the loop.
#[partial]
def cb_for_head_of (flow : CbFlow) (st : CbForState) : CbFlow :=
    match flow {
        CbFlow.cb_normal _ r1 => cb_for_loop r1 st,
        CbFlow.cb_return v r1 => CbFlow.cb_return v r1,
        CbFlow.cb_break label r1 => CbFlow.cb_break label r1,
        CbFlow.cb_continue label r1 => CbFlow.cb_continue label r1,
        CbFlow.cb_thrown v r1 => CbFlow.cb_thrown v r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_for_classic_expr (r : CbRun) (st : CbForState) (ie : Option CbExpr) : CbFlow :=
    match ie {
        Option.none => cb_for_loop r st,
        Option.some e => cb_for_head_of (cb_exec_expr_stmt r st.inner e) st,
    }

#[partial]
def cb_for_loop (r : CbRun) (st : CbForState) : CbFlow :=
    match CbRun.step r {
        Option.none => CbFlow.cb_stopped r,
        Option.some r1 => cb_for_test r1 st,
    }

#[partial]
def cb_for_test (r : CbRun) (st : CbForState) : CbFlow :=
    match st.test {
        Option.none => cb_for_body r st,
        Option.some e => cb_for_test_eval r st e,
    }

#[partial]
def cb_for_test_eval (r : CbRun) (st : CbForState) (e : CbExpr) : CbFlow :=
    match cb_eval_expr r st.inner e {
        CbValue.cb_value v r1 => cb_for_gate r1 st (cb_truthy v),
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_for_gate (r : CbRun) (st : CbForState) (go : Bool) : CbFlow :=
    if go then cb_for_body r st else CbFlow.cb_normal CbVal.cb_undefined r

#[partial]
def cb_for_body (r : CbRun) (st : CbForState) : CbFlow :=
    match cb_exec_stmt r st.inner st.body {
        CbFlow.cb_normal _ r1 => cb_for_update r1 st,
        CbFlow.cb_continue label r1 => cb_for_continue st label r1,
        CbFlow.cb_break label r1 => cb_for_break st label r1,
        CbFlow.cb_return v r1 => CbFlow.cb_return v r1,
        CbFlow.cb_thrown v r1 => CbFlow.cb_thrown v r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

/// A `continue` in this loop's body.
///
/// An UNLABELLED `continue` belongs to this loop and runs its update. A LABELLED one
/// belongs to it only when the label names it -- `continue outer` from inside an inner
/// loop reaching this loop's body has to run THIS loop's update and restart THIS loop's
/// test. Any other label is not this loop's business and propagates outward untouched,
/// which is what `cb_labeled_of` then matches against.
///
/// The first version of this took every `continue` as its own, so `continue outer`
/// behaved like a bare `continue` of the inner loop, and the assertion that caught it
/// disagreed with Node by exactly the inner iterations.
#[partial]
def cb_for_continue (st : CbForState) (label : Option String) (r : CbRun) : CbFlow :=
    match label {
        Option.none => cb_for_update r st,
        Option.some name => cb_for_continue_named st name r,
    }

#[partial]
def cb_for_continue_named (st : CbForState) (name : String) (r : CbRun) : CbFlow :=
    if cb_loop_is_mine st.label name then cb_for_update r st
    else CbFlow.cb_continue (Option.some name) r

/// A `break` in this loop's body: unlabelled, or naming this loop, ends it.
#[partial]
def cb_for_break (st : CbForState) (label : Option String) (r : CbRun) : CbFlow :=
    match label {
        Option.none => CbFlow.cb_normal CbVal.cb_undefined r,
        Option.some name => cb_for_break_named st name r,
    }

#[partial]
def cb_for_break_named (st : CbForState) (name : String) (r : CbRun) : CbFlow :=
    if cb_loop_is_mine st.label name then CbFlow.cb_normal CbVal.cb_undefined r
    else CbFlow.cb_break (Option.some name) r

/// Whether a loop labelled `mine` is the one a `break`/`continue` naming `name` targets.
#[terminating]
def cb_loop_is_mine (mine : Option String) (name : String) : Bool :=
    match mine {
        Option.none => false,
        Option.some own => String.beq own name,
    }

/// The same, from a `Shared` view, for a caller that must use `mine` again afterwards.
/// `Option String` has no `Copy` instance the resolver finds here, so a def that needs
/// the answer AND the label has to share one rather than name the binder twice.
#[terminating]
def cb_loop_is_mine_shared (mine : Shared (Option String)) (name : String) : Bool :=
    Shared.read_with (fn m => cb_loop_is_mine m name) mine

#[partial]
def cb_for_update (r : CbRun) (st : CbForState) : CbFlow :=
    match st.update {
        Option.none => cb_for_loop r st,
        Option.some e => cb_for_update_eval r st e,
    }

#[partial]
def cb_for_update_eval (r : CbRun) (st : CbForState) (e : CbExpr) : CbFlow :=
    match cb_eval_expr r st.inner e {
        CbValue.cb_value _ r1 => cb_for_loop r1 st,
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

/// `for (x in o)`: the OWN enumerable keys, in insertion order. The prototype chain is
/// deliberately NOT walked: `for..in` includes inherited enumerable properties, and
/// Phase 3 has no property attributes, so walking the chain would list every
/// `Object.prototype` method and be wrong in a louder way.
#[partial]
def cb_for_in (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (obj : CbExpr) (body : CbStmt) (mine : Option String) : CbFlow :=
    match cb_eval_expr r env obj {
        CbValue.cb_value v r1 => cb_for_in_keys r1 env kind target v body mine,
        CbValue.cb_throw e r1 => CbFlow.cb_thrown e r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_for_in_keys (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (v : CbVal) (body : CbStmt) (mine : Option String) : CbFlow :=
    match v {
        CbVal.cb_obj id shape =>
            cb_for_in_walk r env kind target body (cb_obj_keys r id shape) mine,
        _ => CbFlow.cb_normal CbVal.cb_undefined r,
    }

/// The keys of an object value, in insertion order.
///
/// `cb_store_keys` already keeps insertion order (heap.mo), and that order is
/// observable (`for..in`, `Object.keys`), so this must not sort or reverse. `shape` is
/// the hidden-class handle and carries no key information in Phase 3, so it is
/// deliberately unread.
///
/// KNOWN GAP, recorded here rather than left to be discovered: these are the object's OWN
/// keys, and EnumerateObjectProperties (ES2024 14.7.5.9) walks the PROTOTYPE CHAIN as well,
/// skipping a shadowed key and any non-enumerable one. `for (var k in o)` over a plain `{}`
/// cannot tell the difference, because every object's prototype is `Object.prototype`,
/// which has no enumerable own properties -- so `fixtures/canebrake/loops.js` agrees with
/// node on every case it has while this gap is real. Closing it needs the object model's
/// enumeration order and not just this walk; `Object.create` is also still unsupported,
/// which is the other way to build a chain to test against.
#[terminating]
def cb_obj_keys (r : CbRun) (id : I64) (shape : I64) : List String :=
    let _s : I64 := shape in
    cb_store_keys (CbRun.store r) id

#[partial]
def cb_for_in_walk (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (body : CbStmt) (keys : List String) (mine : Option String) : CbFlow :=
    match keys {
        List.empty => CbFlow.cb_normal CbVal.cb_undefined r,
        List.cons k rest => cb_for_in_one r env kind target k rest body mine,
    }

#[partial]
def cb_for_in_one (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (k : String) (rest : List String) (body : CbStmt) (mine : Option String) : CbFlow :=
    match CbRun.step r {
        Option.none => CbFlow.cb_stopped r,
        Option.some r1 => cb_for_in_bind r1 env kind target k rest body mine,
    }

#[partial]
def cb_for_in_bind (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (k : String) (rest : List String) (body : CbStmt) (mine : Option String) : CbFlow :=
    cb_for_in_bind_at r env target (cb_text_val k) (cb_loop_kind kind) rest body mine

/// Bind a `for..in`/`for..of` loop variable: with a declaration the binding goes in
/// `env`, without one the value is assigned to an existing name. `#[partial]` because
/// a pattern default re-enters the eval cycle, which can run a loop that binds again.
#[partial]
pub def cb_bind_loop_var (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (v : CbVal) : CbFlow :=
    match kind {
        Option.some k => cb_bind_loop_decl r env target v k,
        Option.none => cb_bind_loop_assign r env target v,
    }

#[partial]
def cb_bind_loop_decl (r : CbRun) (env : I64) (target : CbPat) (v : CbVal) (k : CbBindKind) : CbFlow :=
    cb_bind_loop_pat r target v (cb_target_env r env k) (CbBindKind.is_lexical k)

/// A declaration head binds the whole pattern -- `for (var [a, b] of pairs)`
/// binds both names from each item.
#[partial]
def cb_bind_loop_pat (r : CbRun) (target : CbPat) (v : CbVal) (tenv : I64) (lexical : Bool) : CbFlow :=
    match cb_bind_pat r tenv lexical target v {
        CbFlow.cb_normal _ r1 => CbFlow.cb_normal CbVal.cb_undefined r1,
        CbFlow.cb_return x r1 => CbFlow.cb_return x r1,
        CbFlow.cb_break l r1 => CbFlow.cb_break l r1,
        CbFlow.cb_continue l r1 => CbFlow.cb_continue l r1,
        CbFlow.cb_thrown e r1 => CbFlow.cb_thrown e r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

/// An expression head assigns to an existing name. The parser refuses a
/// pattern here (assignment destructuring needs the cover grammar), so only
/// the identifier form reaches this.
def cb_bind_loop_assign (r : CbRun) (env : I64) (target : CbPat) (v : CbVal) : CbFlow :=
    match target {
        CbPat.cb_pat_ident name => cb_bind_loop_assign_name r env name v,
        _ => cb_bind_loop_assign_bad r,
    }

/// Unreachable: a non-identifier assignment target here means the parser let
/// one through, which is an engine bug -- answered as a break, not a binding.
def cb_bind_loop_assign_bad (r : CbRun) : CbFlow :=
    CbFlow.cb_failed (cb_error CbErrorKind.cb_err_link (CbSpan.zero 0i64)
        "internal: a destructuring assignment target reached the interpreter") r

def cb_bind_loop_assign_name (r : CbRun) (env : I64) (name : String) (v : CbVal) : CbFlow :=
    match cb_assign_existing r env name v {
        Pair.pair _ r1 => CbFlow.cb_normal CbVal.cb_undefined r1,
    }

/// The loop-binding kind as a flag pair: `0` no declaration, `1` var, `2` let, `3`
/// const. An `Option CbBindKind` has no `Copy` instance the resolver finds, and this is
/// the same information in a form a parameter can be named twice.
def cb_loop_kind (kind : Option CbBindKind) : I64 :=
    match kind {
        Option.none => 0i64,
        Option.some k => cb_kind_code k,
    }

def cb_kind_code (k : CbBindKind) : I64 :=
    if CbBindKind.is_lexical k then cb_lexical_code k else 1i64

def cb_lexical_code (k : CbBindKind) : I64 :=
    if String.beq (CbBindKind.name k) "let" then 2i64 else 3i64

/// The kind back from its flag pair, for the binding itself.
def cb_kind_of_code (code : I64) : Option CbBindKind :=
    if I64.beq code 0i64 then Option.none
    else if I64.beq code 1i64 then Option.some CbBindKind.cb_bind_var
    else if I64.beq code 2i64 then Option.some CbBindKind.cb_bind_let
    else Option.some CbBindKind.cb_bind_const

#[partial]
def cb_for_in_bind_at (r : CbRun) (env : I64) (target : CbPat) (v : CbVal) (code : I64)
    (rest : List String) (body : CbStmt) (mine : Option String) : CbFlow :=
    match cb_bind_loop_var r env (cb_kind_of_code code) target v {
        CbFlow.cb_normal _ r1 =>
            cb_for_in_body r1 env (cb_kind_of_code code) target rest body mine,
        CbFlow.cb_return v1 r1 => CbFlow.cb_return v1 r1,
        CbFlow.cb_break label r1 => CbFlow.cb_break label r1,
        CbFlow.cb_continue label r1 => CbFlow.cb_continue label r1,
        CbFlow.cb_thrown v1 r1 => CbFlow.cb_thrown v1 r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_for_in_body (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (rest : List String) (body : CbStmt) (mine : Option String) : CbFlow :=
    match cb_exec_stmt r env body {
        CbFlow.cb_normal _ r1 => cb_for_in_walk r1 env kind target body rest mine,
        CbFlow.cb_continue label r1 =>
            cb_for_in_continue env kind target rest body mine label r1,
        CbFlow.cb_break label r1 => cb_loop_break_mine mine label r1,
        CbFlow.cb_return v r1 => CbFlow.cb_return v r1,
        CbFlow.cb_thrown v r1 => CbFlow.cb_thrown v r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

/// A `continue` in a `for..in` body. Unlabelled, or naming this loop, advances to the
/// next key; any other label propagates outward.
#[partial]
def cb_for_in_continue (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (rest : List String) (body : CbStmt) (mine : Option String) (label : Option String)
    (r : CbRun) : CbFlow :=
    match label {
        Option.none => cb_for_in_walk r env kind target body rest mine,
        Option.some name => cb_for_in_continue_named env kind target rest body mine name r,
    }

#[partial]
def cb_for_in_continue_named (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (rest : List String) (body : CbStmt) (mine : Option String) (name : String) (r : CbRun)
    : CbFlow :=
    match Clone.clone mine {
        Pair.pair m_test m_keep =>
            if cb_loop_is_mine m_test name then cb_for_in_walk r env kind target body rest m_keep
            else CbFlow.cb_continue (Option.some name) r,
    }

/// `for (x of xs)`: over an array's elements, or over a string's code points.
#[partial]
def cb_for_of (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (it : CbExpr) (body : CbStmt) (mine : Option String) : CbFlow :=
    match cb_eval_expr r env it {
        CbValue.cb_value v r1 =>
            cb_for_of_items r1 env kind target (cb_iter_items r1 v) body mine,
        CbValue.cb_throw e r1 => CbFlow.cb_thrown e r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

/// The values a `for..of` iterates: an array's elements, or a string's code points as
/// one-unit or two-unit strings. Anything else is empty rather than an error, which is a
/// documented Phase-3 limit (`for..of` over a user iterator needs the iterator
/// protocol and generators).
pub def cb_iter_items (r : CbRun) (v : CbVal) : List CbVal :=
    cb_iter_items_of r v (CbVal.is_string v)

pub def cb_iter_items_of (r : CbRun) (v : CbVal) (is_str : Bool) : List CbVal :=
    if is_str then cb_str_items v else cb_array_iter r v

/// A string's values for `for..of`: one string per CODE POINT.
///
/// Not one per code unit, which is what this used to answer. `String.prototype
/// [Symbol.iterator]` iterates code points, so an astral scalar -- two UTF-16 units --
/// arrives as ONE value: `for (var c of "😀")` runs once, with `c` a length-1 string that
/// is the whole character. Iterating units gave two lone surrogates and a count of 2.
///
/// The unit-based view is still right where the spec says units: `length`, `charCodeAt`,
/// indexing and `slice` all read units, and this changes none of them.
///
/// A high surrogate followed by a low one is a pair; any other lone surrogate is its own
/// value, which is what a string that already holds a mismatched surrogate produces. A
/// non-string answers empty, which `cb_iter_items_of` guards for before reaching here.
def cb_str_items (v : CbVal) : List CbVal :=
    match v {
        CbVal.cb_str s =>
            List.map (fn (point : List I64) => cb_string (cb_str_new point))
                (cb_str_points (CbStr.to_units s) List.empty),
        _ => List.empty,
    }

/// Split units into code points, each as the one- or two-unit list that spells it.
#[terminating]
def cb_str_points (units : List I64) (acc : List (List I64)) : List (List I64) :=
    match units {
        List.empty => List.reverse acc,
        List.cons u rest => cb_str_point_of u rest acc,
    }

#[terminating]
def cb_str_point_of (u : I64) (rest : List I64) (acc : List (List I64))
    : List (List I64) :=
    if cb_is_high_surrogate u then cb_str_point_high u rest acc
    else cb_str_points rest (List.cons [u] acc)

/// A high surrogate pairs only with a LOW one directly after it; anything else leaves it
/// lone. The tail is rebuilt rather than reusing `rest`, because the match consumed it.
#[terminating]
def cb_str_point_high (u : I64) (rest : List I64) (acc : List (List I64))
    : List (List I64) :=
    match rest {
        List.empty => List.reverse (List.cons [u] acc),
        List.cons lo tail =>
            if cb_is_low_surrogate lo then cb_str_points tail (List.cons [u, lo] acc)
            else cb_str_points (List.cons lo tail) (List.cons [u] acc),
    }

/// U+D800..U+DBFF (55296..56319): the high half of a surrogate pair.
def cb_is_high_surrogate (u : I64) : Bool :=
    Bool.and (Bool.not (I64.lt u 55296i64)) (I64.lt u 56320i64)

/// U+DC00..U+DFFF (56320..57343): the low half. Only a LOW unit following a HIGH one pairs.
def cb_is_low_surrogate (u : I64) : Bool :=
    Bool.and (Bool.not (I64.lt u 56320i64)) (I64.lt u 57344i64)

def cb_array_iter (r : CbRun) (v : CbVal) : List CbVal :=
    match v {
        CbVal.cb_obj id shape => cb_array_iter_at r id shape,
        _ => List.empty,
    }

def cb_array_iter_at (r : CbRun) (id : I64) (shape : I64) : List CbVal :=
    let _sh : I64 := shape in
    cb_array_items (CbRun.store r) id

#[partial]
def cb_for_of_items (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (items : List CbVal) (body : CbStmt) (mine : Option String) : CbFlow :=
    match items {
        List.empty => CbFlow.cb_normal CbVal.cb_undefined r,
        List.cons v rest => cb_for_of_one r env kind target v rest body mine,
    }

#[partial]
def cb_for_of_one (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (v : CbVal) (rest : List CbVal) (body : CbStmt) (mine : Option String) : CbFlow :=
    match CbRun.step r {
        Option.none => CbFlow.cb_stopped r,
        Option.some r1 => cb_for_of_bind r1 env kind target v rest body mine,
    }

#[partial]
def cb_for_of_bind (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (v : CbVal) (rest : List CbVal) (body : CbStmt) (mine : Option String) : CbFlow :=
    cb_for_of_bind_at r env target v (cb_loop_kind kind) rest body mine

#[partial]
def cb_for_of_bind_at (r : CbRun) (env : I64) (target : CbPat) (v : CbVal) (code : I64)
    (rest : List CbVal) (body : CbStmt) (mine : Option String) : CbFlow :=
    match cb_bind_loop_var r env (cb_kind_of_code code) target v {
        CbFlow.cb_normal _ r1 =>
            cb_for_of_body r1 env (cb_kind_of_code code) target rest body mine,
        CbFlow.cb_return v1 r1 => CbFlow.cb_return v1 r1,
        CbFlow.cb_break label r1 => CbFlow.cb_break label r1,
        CbFlow.cb_continue label r1 => CbFlow.cb_continue label r1,
        CbFlow.cb_thrown v1 r1 => CbFlow.cb_thrown v1 r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_for_of_body (r : CbRun) (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (rest : List CbVal) (body : CbStmt) (mine : Option String) : CbFlow :=
    match cb_exec_stmt r env body {
        CbFlow.cb_normal _ r1 => cb_for_of_items r1 env kind target rest body mine,
        CbFlow.cb_continue label r1 =>
            cb_for_of_continue env kind target rest body mine label r1,
        CbFlow.cb_break label r1 => cb_loop_break_mine mine label r1,
        CbFlow.cb_return v r1 => CbFlow.cb_return v r1,
        CbFlow.cb_thrown v r1 => CbFlow.cb_thrown v r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

/// A `continue` in a `for..of` body; see `cb_for_in_continue`.
#[partial]
def cb_for_of_continue (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (rest : List CbVal) (body : CbStmt) (mine : Option String) (label : Option String)
    (r : CbRun) : CbFlow :=
    match label {
        Option.none => cb_for_of_items r env kind target rest body mine,
        Option.some name => cb_for_of_continue_named env kind target rest body mine name r,
    }

#[partial]
def cb_for_of_continue_named (env : I64) (kind : Option CbBindKind) (target : CbPat)
    (rest : List CbVal) (body : CbStmt) (mine : Option String) (name : String) (r : CbRun)
    : CbFlow :=
    match Clone.clone mine {
        Pair.pair m_test m_keep =>
            if cb_loop_is_mine m_test name then cb_for_of_items r env kind target rest body m_keep
            else CbFlow.cb_continue (Option.some name) r,
    }

// ─── the rest of the builtins ───

/// `String.prototype.indexOf`, over code units: `-1` when absent.
#[partial]
def cb_native_string_index_of (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let needle : String := cb_to_string r (cb_arg args 0i64) in
    match this_ {
        CbVal.cb_str s => cb_string_index_of_at r s needle,
        _ => CbValue.cb_value (cb_number_of_i64 (-1i64)) r,
    }

def cb_string_index_of_at (r : CbRun) (s : CbStr) (needle : String) : CbValue :=
    CbValue.cb_value (cb_number_of_i64 (cb_index_of_units (CbStr.to_units s)
        (cb_units_of_text needle))) r

/// The first index at which `needle` occurs, or `-1`.
#[terminating]
def cb_index_of_units (hay : List I64) (needle : List I64) : I64 :=
    // Both lists go behind ONE handle each: `Shared.of` moves its argument, so the
    // lengths are read back through the handles instead of measured off the owners.
    let h : Shared (List I64) := Shared.of hay in
    let n : Shared (List I64) := Shared.of needle in
    let hn : I64 := Shared.read_with (fn hs => List.length hs) h in
    let nn : I64 := Shared.read_with (fn ns => List.length ns) n in
    cb_index_of_go h n 0i64 hn nn

/// The scan: a match at `i` is the answer, a MISS advances to `i + 1`.
///
/// The previous version answered `-1` on a miss, so `"abcabc".indexOf("ca")` was
/// `-1`: the search never moved past offset 0. `hi` and `ni` are the two lengths,
/// carried so termination is on `hi - i` without re-measuring either list.
#[terminating]
def cb_index_of_go (hay : Shared (List I64)) (needle : Shared (List I64)) (i : I64) (hi : I64)
    (ni : I64) : I64 :=
    cb_index_of_go_if hay needle i hi ni (I64.lt (I64.sub hi i) ni)

/// Once the remaining haystack is shorter than the needle no match can start, so the
/// search ends; otherwise try offset `i`.
#[terminating]
def cb_index_of_go_if (hay : Shared (List I64)) (needle : Shared (List I64)) (i : I64) (hi : I64)
    (ni : I64) (too_short : Bool) : I64 :=
    if too_short then -1i64 else cb_index_of_try hay needle i hi ni

/// Test the offset, then answer it or move on. Split so the lists are `Shared`
/// parameters at the recursion rather than binders read twice.
///
/// The match test SKIPS `i` units first: `cb_starts_with_units` compares two lists
/// from their fronts, so advancing only the counter (without skipping) would test
/// offset 0 forever and answer `-1` for every needle not at the start -- which is
/// what `"hello".indexOf("l")` did.
#[terminating]
def cb_index_of_try (hay : Shared (List I64)) (needle : Shared (List I64)) (i : I64) (hi : I64)
    (ni : I64) : I64 :=
    Shared.read_with (fn h =>
        Shared.read_with (fn n =>
            cb_index_of_answer hay needle i hi ni
                (cb_starts_with_units (cb_skip_units h i) n)) needle) hay

/// `units` with its first `n` elements dropped.
#[terminating]
def cb_skip_units (units : List I64) (n : I64) : List I64 :=
    match units {
        List.empty => List.empty,
        List.cons u rest => cb_skip_cons u rest n,
    }

/// Rebuild the list when `n` has run out, so the count is checked BEFORE a unit is
/// dropped. A version that consumed first was off by one, and every `indexOf` answer
/// was one below the truth.
#[terminating]
def cb_skip_cons (u : I64) (rest : List I64) (n : I64) : List I64 :=
    if I64.lt n 1i64 then List.cons u rest else cb_skip_units rest (I64.sub n 1i64)

#[terminating]
def cb_index_of_answer (hay : Shared (List I64)) (needle : Shared (List I64)) (i : I64) (hi : I64)
    (ni : I64) (hit : Bool) : I64 :=
    if hit then i else cb_index_of_go hay needle (I64.add i 1i64) hi ni

/// Does `hay` start with `needle`?
#[terminating]
def cb_starts_with_units (hay : List I64) (needle : List I64) : Bool :=
    // Both lists go behind one handle each; the match runs on the payload `Shared.read_with`
    // hands back, because `Shared.of` has already moved the owners into the cells.
    let h : Shared (List I64) := Shared.of hay in
    let n : Shared (List I64) := Shared.of needle in
    Shared.read_with (fn nd =>
        match nd {
            List.empty => true,
            List.cons first rest => Shared.read_with (fn hh => cb_starts_step hh first rest n) h,
        }) n

/// Align the first unit, then compare the tails.
#[terminating]
def cb_starts_step (hay : List I64) (first : I64) (rest : List I64) (n : Shared (List I64))
    : Bool :=
    match hay {
        List.empty => false,
        List.cons h more => Shared.read_with (fn nn => cb_starts_next nn h more first rest) n,
    }

/// A mismatch ends it; a match continues on the tails.
#[terminating]
def cb_starts_next (needle : List I64) (h : I64) (more : List I64) (first : I64)
    (rest : List I64) : Bool :=
    if I64.beq h first then cb_starts_with_units more rest else false

/// `String.prototype.toUpperCase`, ASCII only: full Unicode case mapping is
/// `motes/unicode`'s and is a Phase-5 item (the plan's §3 table). A non-ASCII unit is
/// passed through unchanged, which is a recorded limit rather than a wrong answer for
/// ASCII.
def cb_native_string_upper (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let _a : List CbVal := args in
    CbValue.cb_value (cb_string (cb_case_map this_ true)) r

/// `String.prototype.includes(needle)`: whether the receiver contains the
/// needle. A non-string receiver answers `false`, the same convention
/// `cb_native_string_index_of` keeps for its `-1`.
def cb_native_string_includes (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let needle : String := cb_to_string r (cb_arg args 0i64) in
    match this_ {
        CbVal.cb_str s =>
            CbValue.cb_value (cb_bool_of (Bool.not (I64.lt (cb_index_of_units
                (CbStr.to_units s) (cb_units_of_text needle)) 0i64))) r,
        _ => CbValue.cb_value (cb_bool_of false) r,
    }

/// `String.prototype.startsWith(needle)` / `endsWith(needle)`: prefix and
/// suffix tests over code units.
def cb_native_string_starts_with (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let needle : String := cb_to_string r (cb_arg args 0i64) in
    match this_ {
        CbVal.cb_str s =>
            CbValue.cb_value (cb_bool_of (cb_units_start_with (CbStr.to_units s)
                (cb_units_of_text needle))) r,
        _ => CbValue.cb_value (cb_bool_of false) r,
    }

def cb_native_string_ends_with (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let needle : String := cb_to_string r (cb_arg args 0i64) in
    match this_ {
        CbVal.cb_str s =>
            CbValue.cb_value (cb_bool_of (cb_units_start_with (List.reverse (CbStr.to_units s))
                (List.reverse (cb_units_of_text needle)))) r,
        _ => CbValue.cb_value (cb_bool_of false) r,
    }

/// Does `hay` begin with `needle`? An empty needle matches everywhere.
#[terminating]
def cb_units_start_with (hay : List I64) (needle : List I64) : Bool :=
    match needle {
        List.empty => true,
        List.cons n nrest =>
            match hay {
                List.empty => false,
                List.cons h hrest =>
                    if I64.beq h n then cb_units_start_with hrest nrest else false,
            },
    }

/// `String.prototype.trim()`: both ends, over the spec's WhiteSpace +
/// LineTerminator set -- `cb_trim_units` already trims both.
def cb_native_string_trim (r : CbRun) (this_ : CbVal) : CbValue :=
    match this_ {
        CbVal.cb_str s => CbValue.cb_value (cb_string (cb_str_new (cb_trim_units (CbStr.to_units s)))) r,
        _ => CbValue.cb_value this_ r,
    }

/// The units `[from, to)` of `s` -- shared by `split` and `substring`, and
/// index-based so no list is ever named twice on one path.
#[terminating]
def cb_units_range (s : CbStr) (from : I64) (to : I64) (acc : List I64) : List I64 :=
    if Bool.not (I64.lt from to) then List.reverse acc
    else
        match CbStr.unit_at s from {
            Option.some u => cb_units_range s (from + 1i64) to (List.cons u acc),
            Option.none => List.reverse acc,
        }

/// `String.prototype.substring(from, to)`: like `slice` but negatives clamp
/// to `0` (not from the end) and the bounds SWAP when `from > to`.
def cb_native_string_substring (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    cb_string_substring_pair r (cb_args_of args) this_

def cb_string_substring_pair (r : CbRun) (pair : Pair CbVal CbVal) (this_ : CbVal) : CbValue :=
    match pair {
        Pair.pair a b => cb_string_substring_at r this_ a b,
    }

def cb_string_substring_at (r : CbRun) (this_ : CbVal) (a : CbVal) (b : CbVal) : CbValue :=
    match this_ {
        CbVal.cb_str s => cb_string_substring_s r s a b,
        _ => CbValue.cb_value (cb_string cb_str_empty) r,
    }

def cb_string_substring_s (r : CbRun) (s : CbStr) (a : CbVal) (b : CbVal) : CbValue :=
    let n : I64 := CbStr.length s in
    let x : I64 := cb_substring_index (cb_to_number r a) n in
    let y : I64 := cb_substring_end b r n in
    cb_substring_emit r s x y

/// The END bound: `undefined` (missing or explicit) means `len` -- the same
/// default `slice`'s end keeps. Only the START defaults to `0`; routing the
/// end through `cb_substring_index` directly made `"abcdef".substring(2)`
/// answer `"ab"` (end `NaN` -> 0, then the swap) instead of `"cdef"`.
def cb_substring_end (v : CbVal) (r : CbRun) (n : I64) : I64 :=
    match v {
        CbVal.cb_undefined => n,
        _ => cb_substring_index (cb_to_number r v) n,
    }

/// One `substring` bound: `NaN` is `0`, an infinity clamps to the nearer end,
/// anything else truncates and clamps into `[0, n]`.
def cb_substring_index (v : F64) (n : I64) : I64 :=
    if F64.is_nan v then 0i64
    else if Bool.not (F64.is_finite v) then cb_substring_inf v n
    else cb_substring_clamp (F64.to_i64 (F64.trunc v)) n

def cb_substring_inf (v : F64) (n : I64) : I64 :=
    // `F64.lt` is not visible in this module; `signum` is, and an infinity's
    // sign is exactly the end it clamps to.
    if I64.beq (F64.to_i64 (F64.signum v)) -1i64 then 0i64 else n

def cb_substring_clamp (i : I64) (n : I64) : I64 :=
    if I64.lt i 0i64 then 0i64
    else if I64.lt n i then n
    else i

def cb_substring_emit (r : CbRun) (s : CbStr) (x : I64) (y : I64) : CbValue :=
    if I64.lt y x then cb_substring_range r s y x
    else cb_substring_range r s x y

def cb_substring_range (r : CbRun) (s : CbStr) (from : I64) (to : I64) : CbValue :=
    CbValue.cb_value (cb_string (cb_str_new (cb_units_range s from to List.empty))) r

/// `String.prototype.split(separator, limit)`: string separator only (a regex
/// separator waits for the regex value surface). An `undefined` separator
/// answers the whole string as one piece; an empty one splits into single
/// units. The scan is INDEX-based, so no unit list is named twice.
def cb_native_string_split (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    cb_string_split_pair r (cb_args_of args) this_

def cb_string_split_pair (r : CbRun) (pair : Pair CbVal CbVal) (this_ : CbVal) : CbValue :=
    match pair {
        Pair.pair sep limitv => cb_string_split_at r this_ sep limitv,
    }

def cb_string_split_at (r : CbRun) (this_ : CbVal) (sep : CbVal) (limitv : CbVal) : CbValue :=
    match this_ {
        CbVal.cb_str s => cb_string_split_s r s sep limitv,
        _ => cb_split_make r List.empty,
    }

def cb_string_split_s (r : CbRun) (s : CbStr) (sep : CbVal) (limitv : CbVal) : CbValue :=
    match sep {
        CbVal.cb_undefined => cb_split_make r (List.cons s List.empty),
        _ => cb_string_split_needle r s sep limitv,
    }

def cb_string_split_needle (r : CbRun) (s : CbStr) (sep : CbVal) (limitv : CbVal) : CbValue :=
    let needle : List I64 := cb_units_of_text (cb_to_string r sep) in
    let cap : I64 := cb_split_limit limitv r in
    cb_split_make r (cb_split_dispatch s needle cap)

/// The piece cap: `-1` unbounded (a missing limit, or a negative one --
/// `ToUint32` wraps it to a huge count), `0` no pieces, else the maximum.
def cb_split_limit (limitv : CbVal) (r : CbRun) : I64 :=
    match limitv {
        CbVal.cb_undefined => -1i64,
        _ => cb_to_i64 (cb_to_number r limitv),
    }

def cb_split_capped (count : I64) (cap : I64) : Bool :=
    if I64.lt cap 0i64 then false
    else Bool.not (I64.lt count cap)

/// Empty needle splits into single units; a non-empty one scans by index.
def cb_split_dispatch (s : CbStr) (needle : List I64) (cap : I64) : List CbStr :=
    match needle {
        List.empty => cb_split_units s 0i64 List.empty 0i64 cap,
        List.cons n nrest =>
            cb_split_scan s (List.cons n nrest) (I64.add 1i64 (List.length nrest))
                0i64 0i64 List.empty 0i64 cap,
    }

/// The empty-separator scan: one piece per code unit, so `"".split("")` is
/// `[]` -- no units, no pieces.
#[terminating]
def cb_split_units (s : CbStr) (i : I64) (pieces : List CbStr) (count : I64) (cap : I64)
    : List CbStr :=
    if cb_split_capped count cap then List.reverse pieces
    else if Bool.not (I64.lt i (CbStr.length s)) then List.reverse pieces
    else
        match CbStr.unit_at s i {
            Option.some u => cb_split_units s (i + 1i64)
                (List.cons (cb_str_new (List.cons u List.empty)) pieces) (count + 1i64) cap,
            Option.none => List.reverse pieces,
        }

/// The separator scan: `i` is the cursor, `start` the current piece's first
/// unit, `pieces` the finished pieces (reversed), `count` how many.
#[terminating]
def cb_split_scan (s : CbStr) (needle : List I64) (nlen : I64) (i : I64) (start : I64)
    (pieces : List CbStr) (count : I64) (cap : I64) : List CbStr :=
    if cb_split_capped count cap then List.reverse pieces
    else if Bool.not (I64.lt i (CbStr.length s)) then
        List.reverse (List.cons (cb_str_new (cb_units_range s start (CbStr.length s) List.empty))
            pieces)
    else
        // `List` is not `Copy`, and in an if-chain each condition is on the
        // path of every branch after it -- so the match test and the
        // pass-on would name `needle` twice on one path. The clone gives
        // each its own owner of the same immutable list.
        match Clone.clone needle {
            Pair.pair n_test n_pass =>
                if cb_units_match_at s n_test i 0i64 then
                    cb_split_scan s n_pass nlen (i + nlen) (i + nlen)
                        (List.cons (cb_str_new (cb_units_range s start i List.empty)) pieces)
                        (count + 1i64) cap
                else
                    cb_split_scan s n_pass nlen (i + 1i64) start pieces count cap,
        }

/// Does `needle` match `s` at unit offset `i`? `j` walks the needle.
#[terminating]
def cb_units_match_at (s : CbStr) (needle : List I64) (i : I64) (j : I64) : Bool :=
    match needle {
        List.empty => true,
        List.cons n nrest =>
            match CbStr.unit_at s (i + j) {
                Option.some u =>
                    if I64.beq u n then cb_units_match_at s nrest i (j + 1i64) else false,
                Option.none => false,
            },
    }

/// The pieces as a fresh array under `Array.prototype`.
def cb_split_make (r : CbRun) (pieces : List CbStr) : CbValue :=
    cb_split_make_go r pieces List.empty

#[terminating]
def cb_split_make_go (r : CbRun) (pieces : List CbStr) (acc : List CbVal) : CbValue :=
    match pieces {
        List.empty => cb_array_slice_make r (List.reverse acc),
        List.cons p rest => cb_split_make_go r rest (List.cons (cb_string p) acc),
    }

def cb_native_string_lower (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let _a : List CbVal := args in
    CbValue.cb_value (cb_string (cb_case_map this_ false)) r

/// The receiver's units with ASCII case mapping applied.
def cb_case_map (this_ : CbVal) (upper : Bool) : CbStr :=
    match this_ {
        CbVal.cb_str s => cb_str_new (List.map (fn (u : I64) => cb_case_unit u upper)
            (CbStr.to_units s)),
        _ => cb_str_empty,
    }

/// One unit's ASCII case mapping.
def cb_case_unit (u : I64) (upper : Bool) : I64 :=
    if upper then cb_upper_unit u (Bool.and (I64.lt 96i64 u) (I64.lt u 123i64))
    else cb_lower_unit u (Bool.and (I64.lt 64i64 u) (I64.lt u 91i64))

def cb_upper_unit (u : I64) (is_lower : Bool) : I64 :=
    if is_lower then I64.sub u 32i64 else u

def cb_lower_unit (u : I64) (is_upper : Bool) : I64 :=
    if is_upper then I64.add u 32i64 else u

/// `Array.prototype.toString`, which is `join` with `","` — and which must NOT fall
/// through to `Object.prototype.toString`'s `[object Array]`, because a program's
/// string concatenation calls it.
def cb_native_array_to_string (r : CbRun) (this_ : CbVal) : CbValue :=
    match this_ {
        CbVal.cb_obj id shape => cb_array_to_string_at r id shape,
        _ => CbValue.cb_value (cb_text_val "") r,
    }

def cb_array_to_string_at (r : CbRun) (id : I64) (shape : I64) : CbValue :=
    let _sh : I64 := shape in
    // The SAME def `String(array)` uses: an array's `toString` is `join(",")`, and both
    // spell it one way so they cannot disagree on a nested element.
    CbValue.cb_value (cb_text_val (cb_array_text r id)) r

/// `Array.prototype.push`, answering the new length.
#[partial]
def cb_native_array_push (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    match this_ {
        CbVal.cb_obj id shape => cb_array_push_at r id shape args,
        _ => cb_throw_error r 1i64 "TypeError" "push on a non-array",
    }

#[partial]
def cb_array_push_at (r : CbRun) (id : I64) (shape : I64) (args : List CbVal) : CbValue :=
    let _sh : I64 := shape in
    let start : I64 := cb_array_length (CbRun.store r) id in
    cb_array_push_loop r id start args

/// Append each argument at `i`, then write `length`.
#[partial]
def cb_array_push_loop (r : CbRun) (id : I64) (i : I64) (args : List CbVal) : CbValue :=
    match args {
        List.empty => cb_array_push_finish r id i,
        List.cons v rest => cb_array_push_loop (cb_obj_put r id (I64.to_string i) v) id
            (i + 1i64) rest,
    }

def cb_array_push_finish (r : CbRun) (id : I64) (n : I64) : CbValue :=
    CbValue.cb_value (cb_number_of_i64 n) (cb_obj_put r id "length" (cb_number_of_i64 n))

/// `Array.prototype.pop`: the last element, and the array shortened.
#[partial]
def cb_native_array_pop (r : CbRun) (this_ : CbVal) : CbValue :=
    match this_ {
        CbVal.cb_obj id shape => cb_array_pop_at r id shape,
        _ => CbValue.cb_value CbVal.cb_undefined r,
    }

#[partial]
def cb_array_pop_at (r : CbRun) (id : I64) (shape : I64) : CbValue :=
    let _sh : I64 := shape in
    let n : I64 := cb_array_length (CbRun.store r) id in
    cb_array_pop_at_n r id n

def cb_array_pop_at_n (r : CbRun) (id : I64) (n : I64) : CbValue :=
    if Bool.not (I64.gt n 0i64) then CbValue.cb_value CbVal.cb_undefined r
    else cb_array_pop_do r id n (cb_get_prop (CbRun.store r) id (I64.to_string (n - 1i64)))

def cb_array_pop_do (r : CbRun) (id : I64) (n : I64) (v : CbVal) : CbValue :=
    let r1 : CbRun := CbRun.with_store r (cb_heap_delete (CbRun.store r) id
        (I64.to_string (n - 1i64))) in
    CbValue.cb_value v (cb_obj_put r1 id "length" (cb_number_of_i64 (n - 1i64)))

/// `Array.prototype.join(sep)`: the elements with `sep` between them, `","` by
/// default, and nullish elements print as the empty string.
#[partial]
def cb_native_array_join (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let sep : String := cb_join_sep r (cb_arg args 0i64) in
    match this_ {
        CbVal.cb_obj id shape => cb_array_join_at r id shape sep,
        _ => CbValue.cb_value (cb_text_val sep) r,
    }

/// The separator: `","` when the argument is missing, otherwise its `ToString`.
def cb_join_sep (r : CbRun) (v : CbVal) : String :=
    if CbVal.is_undefined v then "," else cb_to_string r v

pub def cb_array_join_at (r : CbRun) (id : I64) (shape : I64) (sep : String) : CbValue :=
    let _sh : I64 := shape in
    CbValue.cb_value (cb_text_val (cb_join_with r id sep)) r

/// The elements joined with a caller-supplied separator.
/// `Array.prototype.join`: each element through ToString, `,` when no separator is given.
///
/// The elements go through `cb_to_string`, which RECURSES into an object's own
/// `toString`. Using the primitive coercion here answered `[object Object]` for a nested
/// array, so `[1, [2, 3]].join(";")` gave `1;[object Object]` where the spec says
/// `1;2,3` -- an array's `toString` is `join(",")`, so nesting has to re-enter.
pub def cb_join_with (r : CbRun) (id : I64) (sep : String) : String :=
    List.intercalate sep (List.map (fn (v : CbVal) => cb_join_item r v) (cb_array_items (CbRun.store r) id))

/// One element: a nullish one joins as the empty string, anything else is its ToString.
pub def cb_join_item (r : CbRun) (v : CbVal) : String :=
    if CbVal.is_nullish v then "" else cb_to_string r v

/// `Array.prototype.indexOf`: the first `===` match, or `-1`.
#[partial]
def cb_native_array_index_of (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let needle : CbVal := cb_arg args 0i64 in
    match this_ {
        CbVal.cb_obj id shape => cb_array_index_of_at r id shape needle,
        _ => CbValue.cb_value (cb_number_of_i64 (-1i64)) r,
    }

def cb_array_index_of_at (r : CbRun) (id : I64) (shape : I64) (needle : CbVal) : CbValue :=
    let _sh : I64 := shape in
    CbValue.cb_value (cb_number_of_i64 (cb_find_index (CbRun.store r) id needle 0i64)) r

/// The index of the first `===` match, or `-1`.
#[terminating]
def cb_find_index (s : CbStore) (id : I64) (needle : CbVal) (i : I64) : I64 :=
    if Bool.not (I64.lt i (cb_array_length s id)) then -1i64
    else cb_find_step s id needle i (cb_strict_equals (cb_get_prop s id (I64.to_string i)) needle)

#[terminating]
def cb_find_step (s : CbStore) (id : I64) (needle : CbVal) (i : I64) (hit : Bool) : I64 :=
    if hit then i else cb_find_index s id needle (i + 1i64)

/// `Array.prototype.includes(needle)`: SameValueZero membership, which
/// differs from `indexOf`'s `===` exactly on `NaN` (NaN includes NaN).
def cb_native_array_includes (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let needle : CbVal := cb_arg args 0i64 in
    match this_ {
        CbVal.cb_obj id shape =>
            let _sh : I64 := shape in
            CbValue.cb_value (cb_bool_of (Bool.not (I64.lt
                (cb_find_index_zero (CbRun.store r) id needle 0i64) 0i64))) r,
        _ => CbValue.cb_value (cb_bool_of false) r,
    }

/// The `includes` scan: SameValueZero at each index, `-1` when absent.
#[terminating]
def cb_find_index_zero (s : CbStore) (id : I64) (needle : CbVal) (i : I64) : I64 :=
    if Bool.not (I64.lt i (cb_array_length s id)) then -1i64
    else cb_find_zero_step s id needle i
        (cb_same_value_zero (cb_get_prop s id (I64.to_string i)) needle)

#[terminating]
def cb_find_zero_step (s : CbStore) (id : I64) (needle : CbVal) (i : I64) (hit : Bool) : I64 :=
    if hit then i else cb_find_index_zero s id needle (i + 1i64)

/// SameValueZero: `===`, except two NaNs are equal.
def cb_same_value_zero (a : CbVal) (b : CbVal) : Bool :=
    if cb_strict_equals a b then true
    else cb_both_nan a b

def cb_both_nan (a : CbVal) (b : CbVal) : Bool :=
    match a {
        CbVal.cb_number x =>
            match b {
                CbVal.cb_number y => Bool.and (F64.is_nan x) (F64.is_nan y),
                _ => false,
            },
        _ => false,
    }

/// `Array.prototype.slice(start, end)`: a NEW array of the elements in
/// `[start, end)`, with negative indices measured from the end and both
/// clamped into range -- the spec's relative-index rules.
def cb_native_array_slice (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    match this_ {
        CbVal.cb_obj id shape => cb_array_slice_at r id shape args,
        _ => cb_throw_error r 1i64 "TypeError" "slice on a non-array",
    }

def cb_array_slice_at (r : CbRun) (id : I64) (shape : I64) (args : List CbVal) : CbValue :=
    cb_array_slice_bounds r id shape (cb_args_of args)

/// The two bounds arrive as one pair: two `cb_arg` calls would name the
/// argument list twice on one path, and `List` has no `Copy` instance.
def cb_array_slice_bounds (r : CbRun) (id : I64) (shape : I64)
    (bounds : Pair CbVal CbVal) : CbValue :=
    let _sh : I64 := shape in
    match bounds {
        Pair.pair from to =>
            let len : I64 := cb_array_length (CbRun.store r) id in
            let start : I64 := cb_slice_index (cb_to_number r from) len in
            let finish : I64 := cb_slice_end to r len in
            cb_array_slice_collect r id start finish List.empty,
    }

/// One relative index for `start`: `ToNumber`, truncate, negative counts
/// from the end, clamp into `[0, len]`. `NaN` (a missing or non-numeric
/// argument) is `0`.
def cb_slice_index (n : F64) (len : I64) : I64 :=
    if F64.is_nan n then 0i64
    else cb_slice_clamp (F64.to_i64 (F64.trunc n)) len

/// The `end` index: `undefined` (missing or explicit) means `len`; anything
/// else goes through the same relative-index rule as `start`.
def cb_slice_end (v : CbVal) (r : CbRun) (len : I64) : I64 :=
    match v {
        CbVal.cb_undefined => len,
        _ => cb_slice_index (cb_to_number r v) len,
    }

/// The spec's clamp is ONE add and a max, not a loop: a negative index
/// counts from the end (`max(len + i, 0)`), and an index past the end is
/// `len`. A loop here would hang on an empty receiver (`len = 0` never
/// lifts a negative `i`), which is exactly what `[].slice(-1)` would do.
def cb_slice_clamp (i : I64) (len : I64) : I64 :=
    if I64.lt i 0i64 then cb_slice_clamp_neg (i + len)
    else if I64.lt len i then len
    else i

def cb_slice_clamp_neg (j : I64) : I64 :=
    if I64.lt j 0i64 then 0i64 else j

/// Collect `[start, finish)` into a fresh array under `Array.prototype`.
/// The accumulator builds reversed and is reversed once at the end.
#[terminating]
def cb_array_slice_collect (r : CbRun) (id : I64) (i : I64) (finish : I64)
    (acc : List CbVal) : CbValue :=
    if Bool.not (I64.lt i finish) then cb_array_slice_make r (List.reverse acc)
    else cb_array_slice_collect r id (i + 1i64) finish
        (List.cons (cb_get_prop (CbRun.store r) id (I64.to_string i)) acc)

def cb_array_slice_make (r : CbRun) (items : List CbVal) : CbValue :=
    match cb_array_from (CbRun.store r) items (CbRealm.arr_proto (CbRun.realm r)) {
        Pair.pair nid s1 => CbValue.cb_value (cb_object nid 0i64) (CbRun.with_store r s1),
    }

/// `Array.prototype.concat(...)`: a NEW array -- the receiver's elements,
/// then each argument, where an ARRAY argument spreads its elements and any
/// other value appends whole. Array-ness is the prototype chain reaching
/// `Array.prototype`, the same test `instanceof Array` walks.
def cb_native_array_concat (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    match this_ {
        CbVal.cb_obj id shape => cb_array_concat_at r id shape args,
        _ => cb_throw_error r 1i64 "TypeError" "concat on a non-array",
    }

def cb_array_concat_at (r : CbRun) (id : I64) (shape : I64) (args : List CbVal) : CbValue :=
    let _sh : I64 := shape in
    // The accumulator convention is REVERSED (arguments cons onto it and it
    // is reversed once at the end), so the receiver's items are reversed
    // before they become the accumulator -- passing them in order would
    // answer the receiver backwards.
    cb_array_concat_args r (List.reverse (cb_array_items (CbRun.store r) id)) args

/// `acc` builds REVERSED and is reversed once when the arguments run out.
#[terminating]
def cb_array_concat_args (r : CbRun) (acc : List CbVal) (args : List CbVal) : CbValue :=
    match args {
        List.empty => cb_array_slice_make r (List.reverse acc),
        List.cons v rest => cb_array_concat_args r (cb_array_concat_one r v acc) rest,
    }

def cb_array_concat_one (r : CbRun) (v : CbVal) (acc : List CbVal) : List CbVal :=
    match v {
        CbVal.cb_obj id shape => cb_array_concat_obj r id shape acc,
        _ => List.cons v acc,
    }

def cb_array_concat_obj (r : CbRun) (id : I64) (shape : I64) (acc : List CbVal) : List CbVal :=
    let _sh : I64 := shape in
    if cb_on_chain (CbRun.store r) id (CbRealm.arr_proto (CbRun.realm r)) 0i64 then
        cb_array_concat_spread (cb_array_items (CbRun.store r) id) acc
    else
        List.cons (CbVal.cb_obj id shape) acc

/// Spread an array argument's elements onto the reversed accumulator.
#[terminating]
def cb_array_concat_spread (items : List CbVal) (acc : List CbVal) : List CbVal :=
    match items {
        List.empty => acc,
        List.cons v rest => cb_array_concat_spread rest (List.cons v acc),
    }

/// `Array.prototype.lastIndexOf(needle)`: the last `===` match, scanning
/// DOWN. Like `indexOf`, the optional `fromIndex` is not honored yet
/// (recorded deviation, the same one `indexOf` carries).
def cb_native_array_last_index_of (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    let needle : CbVal := cb_arg args 0i64 in
    match this_ {
        CbVal.cb_obj id shape => cb_array_last_index_of_at r id shape needle,
        _ => CbValue.cb_value (cb_number_of_i64 (-1i64)) r,
    }

def cb_array_last_index_of_at (r : CbRun) (id : I64) (shape : I64) (needle : CbVal) : CbValue :=
    let _sh : I64 := shape in
    let n : I64 := cb_array_length (CbRun.store r) id in
    CbValue.cb_value (cb_number_of_i64 (cb_find_last (CbRun.store r) id needle (n - 1i64))) r

#[terminating]
def cb_find_last (s : CbStore) (id : I64) (needle : CbVal) (i : I64) : I64 :=
    if I64.lt i 0i64 then -1i64
    else cb_find_last_step s id needle i
        (cb_strict_equals (cb_get_prop s id (I64.to_string i)) needle)

#[terminating]
def cb_find_last_step (s : CbStore) (id : I64) (needle : CbVal) (i : I64) (hit : Bool) : I64 :=
    if hit then i else cb_find_last s id needle (i - 1i64)

/// `Array.prototype.reverse()`: in place, and answers the receiver.
def cb_native_array_reverse (r : CbRun) (this_ : CbVal) : CbValue :=
    match this_ {
        CbVal.cb_obj id shape => cb_array_reverse_at r id shape this_,
        _ => cb_throw_error r 1i64 "TypeError" "reverse on a non-array",
    }

def cb_array_reverse_at (r : CbRun) (id : I64) (shape : I64) (this_ : CbVal) : CbValue :=
    let _sh : I64 := shape in
    cb_array_reverse_write r id this_ 0i64
        (List.reverse (cb_array_items (CbRun.store r) id))

#[terminating]
def cb_array_reverse_write (r : CbRun) (id : I64) (this_ : CbVal) (i : I64)
    (items : List CbVal) : CbValue :=
    match items {
        List.empty => CbValue.cb_value this_ r,
        List.cons v rest =>
            cb_array_reverse_write (cb_obj_put r id (I64.to_string i) v) id this_
                (i + 1i64) rest,
    }

/// `Math.max` / `Math.min`: no arguments is `-Infinity` / `Infinity`, and any `NaN`
/// argument makes the answer `NaN`.
#[partial]
def cb_native_max (r : CbRun) (args : List CbVal) : CbValue :=
    CbValue.cb_value (cb_number (cb_fold_nums r args true)) r

#[partial]
def cb_native_min (r : CbRun) (args : List CbVal) : CbValue :=
    CbValue.cb_value (cb_number (cb_fold_nums r args false)) r

/// Fold `max` (or `min`) over the arguments.
#[partial]
def cb_fold_nums (r : CbRun) (args : List CbVal) (want_max : Bool) : F64 :=
    match args {
        List.empty => (if want_max then F64.neg F64.infinity else F64.infinity),
        List.cons v rest => cb_fold_num_rest r rest want_max (cb_to_number r v),
    }

#[partial]
def cb_fold_num_rest (r : CbRun) (rest : List CbVal) (want_max : Bool) (acc : F64) : F64 :=
    cb_fold_step (cb_fold_nums r rest want_max) acc want_max

/// One step. `NaN` wins either way, which is what a straight `min`/`max` would get
/// wrong because every comparison against `NaN` is false.
def cb_fold_step (best : F64) (acc : F64) (want_max : Bool) : F64 :=
    if F64.is_nan acc then acc
    else if F64.is_nan best then best
    else cb_fold_pick best acc want_max

def cb_fold_pick (best : F64) (acc : F64) (want_max : Bool) : F64 :=
    if want_max then cb_pick_max best acc else cb_pick_min best acc

/// `Math.hypot(...)`: the square root of the sum of squares, over EVERY
/// argument (zero arguments answer `0`). Delegates to `init::math`'s
/// `F64.hypot_all` after `ToNumber` on each argument.
def cb_native_hypot (r : CbRun) (args : List CbVal) : CbValue :=
    CbValue.cb_value (cb_number (F64.hypot_all (cb_nums_of r args))) r

/// Every argument `ToNumber`ed, in order.
#[terminating]
def cb_nums_of (r : CbRun) (args : List CbVal) : List F64 :=
    match args {
        List.empty => List.empty,
        List.cons v rest => List.cons (cb_to_number r v) (cb_nums_of r rest),
    }

def cb_pick_max (best : F64) (acc : F64) : F64 :=
    if acc > best then acc else best

def cb_pick_min (best : F64) (acc : F64) : F64 :=
    if acc < best then acc else best

/// `Math.pow(base, exponent)`.
#[partial]
def cb_native_pow (r : CbRun) (args : List CbVal) : CbValue :=
    cb_native_pow_of r (cb_args_of args)

def cb_native_pow_of (r : CbRun) (pair : Pair CbVal CbVal) : CbValue :=
    match pair {
        Pair.pair base exp =>
            CbValue.cb_value
                (cb_number (F64.pow_f64 (cb_to_number r base) (cb_to_number r exp))) r,
    }

/// `String(v)`, one argument.
#[partial]
def cb_native_string_ctor (r : CbRun) (args : List CbVal) : CbValue :=
    CbValue.cb_value (cb_text_val (cb_to_string r (cb_arg args 0i64))) r

/// `Number(v)`.
#[partial]
def cb_native_number_ctor (r : CbRun) (args : List CbVal) : CbValue :=
    CbValue.cb_value (cb_number (cb_to_number r (cb_arg args 0i64))) r

/// `Boolean(v)`, which is `ToBoolean`.
#[partial]
def cb_native_boolean_ctor (r : CbRun) (args : List CbVal) : CbValue :=
    CbValue.cb_value (cb_bool_of (cb_truthy (cb_arg args 0i64))) r

/// `Object(v)`: a fresh empty object when given nothing, the argument when it is
/// already an object, and a wrapper object for a primitive (a recorded Phase-5 gap:
/// here the primitive is returned, because there is no wrapper shape yet).
#[partial]
def cb_native_object_ctor (r : CbRun) (args : List CbVal) : CbValue :=
    match cb_heap_object (CbRun.store r) (CbRealm.obj_proto r.realm) {
        Pair.pair id s1 =>
            CbValue.cb_value (cb_object id 0i64) (CbRun.with_store r s1),
    }

/// `Array(n)`: `n` holes, or the arguments as elements.
#[partial]
def cb_native_array_ctor (r : CbRun) (args : List CbVal) : CbValue :=
    cb_eval_array_at r args

/// `parseInt(s, radix)`: an integer prefix, which is NOT the `ToNumber` grammar: it
/// stops at the first non-digit and reads a leading radix prefix only when no radix
/// argument is given.
#[partial]
def cb_native_parse_int (r : CbRun) (args : List CbVal) : CbValue :=
    cb_native_parse_int_pair r (cb_args_of args)

/// The first two arguments as a pair, then `parseInt`.
def cb_native_parse_int_pair (r : CbRun) (pair : Pair CbVal CbVal) : CbValue :=
    match pair {
        Pair.pair v radixv => cb_native_parse_int_of r v radixv,
    }

def cb_native_parse_int_of (r : CbRun) (v : CbVal) (radixv : CbVal) : CbValue :=
    CbValue.cb_value (cb_number (cb_parse_int_text (cb_to_string r v)
        (cb_to_i64 (cb_to_number r radixv)))) r

/// `parseFloat(s)`: the longest valid decimal PREFIX, which is not the
/// `ToNumber` grammar either -- `parseFloat("12px")` is `12` where
/// `Number("12px")` is `NaN`. The scanner lives in `coerce.mo` beside the
/// decimal machinery it reuses.
def cb_native_parse_float (r : CbRun) (args : List CbVal) : CbValue :=
    CbValue.cb_value (cb_number (cb_parse_float_text (cb_to_string r (cb_arg args 0i64)))) r

/// `parseInt`'s grammar over text: trim, an optional sign, then the LONGEST run of
/// digits valid in `radix`, and `NaN` when there are none.
///
/// This is deliberately NOT `ToNumber`'s grammar (§19.2.5): `parseInt("12px")` is `12`
/// where `Number("12px")` is `NaN`, so the two cannot share `cb_radix_value`, which
/// rejects a trailing character. The one thing they DO share is `cb_radix_value`'s
/// fold, which is why the digit run is collected first and handed over as values.
pub def cb_parse_int_text (text : String) (radix : I64) : F64 :=
    cb_parse_int_go (cb_trim_units (cb_units_of_text text)) radix

/// Trim, then a sign, then the digits.
#[terminating]
def cb_parse_int_go (units : List I64) (radix : I64) : F64 :=
    match units {
        List.empty => F64.nan,
        List.cons u rest => cb_parse_int_first u rest radix,
    }

#[terminating]
def cb_parse_int_first (u : I64) (rest : List I64) (radix : I64) : F64 :=
    if I64.beq u 45i64 then cb_parse_int_body rest radix (-1.0)
    else if I64.beq u 43i64 then cb_parse_int_body rest radix 1.0
    else cb_parse_int_body (List.cons u rest) radix 1.0

/// The body: with no radix argument a leading `0x`/`0X` selects 16, then the digit run.
#[terminating]
def cb_parse_int_body (units : List I64) (radix : I64) (sign : F64) : F64 :=
    match units {
        List.empty => F64.nan,
        List.cons u rest => cb_parse_int_body_cons u rest radix sign,
    }

/// An EXPLICIT radix scans from the first character, which is what makes
/// `parseInt("0x10", 10)` zero: the longest decimal run in `"0x10"` is `"0"`.
#[terminating]
def cb_parse_int_body_cons (u : I64) (rest : List I64) (radix : I64) (sign : F64) : F64 :=
    if I64.beq radix 0i64 then
        match cb_parse_int_auto u rest {
            Pair.pair digits r => cb_parse_int_run digits r sign,
        }
    else cb_parse_int_run (List.cons u rest) radix sign

/// Split the `0x`/`0X` prefix off, answering the remaining digits and the radix.
///
/// A def answering a PAIR, rather than a `Bool` test followed by a drop, because that
/// shape reads the tail twice and `List` is affine. `"0x"` needs no special case: the
/// prefix is consumed and the digit run is empty, which `cb_radix_value` answers `NaN`
/// for -- exactly what `parseInt("0x")` must be.
#[terminating]
def cb_parse_int_auto (u : I64) (rest : List I64) : Pair (List I64) I64 :=
    if I64.beq u 48i64 then cb_parse_int_zero rest
    else Pair.pair (List.cons u rest) 10i64

#[terminating]
def cb_parse_int_zero (rest : List I64) : Pair (List I64) I64 :=
    match rest {
        List.empty => Pair.pair (List.cons 48i64 List.empty) 10i64,
        List.cons u more => cb_parse_int_after_zero u more,
    }

/// `0x`/`0X` is the only prefix: ES5 removed `parseInt`'s octal default, so `"010"`
/// is ten and `"0b11"` is zero.
def cb_parse_int_after_zero (u : I64) (more : List I64) : Pair (List I64) I64 :=
    if Bool.or (I64.beq u 120i64) (I64.beq u 88i64) then Pair.pair more 16i64
    else Pair.pair (List.cons 48i64 (List.cons u more)) 10i64

/// The longest digit run, folded.
///
/// The digits are passed to `cb_radix_value` as CODE UNITS, not values: that fold
/// runs `cb_digit_rank` itself, so handing it `7` instead of `'7'` would make every
/// digit `-1` and the whole call `NaN`. What `parseInt` adds on top is the
/// TRUNCATION: `cb_radix_value` rejects a trailing non-digit outright, which is
/// `ToNumber`'s rule and not `parseInt`'s.
#[terminating]
def cb_parse_int_run (units : List I64) (radix : I64) (sign : F64) : F64 :=
    sign * cb_radix_value radix (cb_int_digit_prefix units radix List.empty)

/// The longest prefix of `units` whose digits are all valid in `radix`, as code units.
#[terminating]
def cb_int_digit_prefix (units : List I64) (radix : I64) (acc : List I64) : List I64 :=
    match units {
        List.empty => List.reverse acc,
        List.cons u rest => cb_int_digit_step u rest radix acc,
    }

/// A digit stays in the run; the first non-digit ends it, DISCARDING it and the rest.
/// The previous version counted digits here and never consed, which made every call
/// `NaN` -- the accumulator is the whole point of the parameter.
#[terminating]
def cb_int_digit_step (u : I64) (rest : List I64) (radix : I64) (acc : List I64) : List I64 :=
    cb_int_digit_take u rest radix acc (cb_digit_in_radix u radix)

#[terminating]
def cb_int_digit_take (u : I64) (rest : List I64) (radix : I64) (acc : List I64) (ok : Bool)
    : List I64 :=
    if ok then cb_int_digit_prefix rest radix (List.cons u acc) else List.reverse acc

/// Is `u` a digit in `radix`?
def cb_digit_in_radix (u : I64) (radix : I64) : Bool :=
    cb_digit_in_radix_go radix (cb_radix_digit_value u)

/// The digit's value, or `-1` when the code unit is no digit in ANY radix.
def cb_radix_digit_value (u : I64) : I64 :=
    if Bool.and (I64.lt 47i64 u) (I64.lt u 58i64) then I64.sub u 48i64
    else if Bool.and (I64.lt 96i64 u) (I64.lt u 123i64) then I64.sub u 87i64
    else if Bool.and (I64.lt 64i64 u) (I64.lt u 91i64) then I64.sub u 55i64
    else -1i64

def cb_digit_in_radix_go (radix : I64) (v : I64) : Bool :=
    Bool.and (Bool.not (I64.beq v (-1i64))) (I64.lt v radix)

/// `isNaN(v)`, which is NOT `Number.isNaN`: it converts first, so `isNaN("x")` is true.
#[partial]
def cb_native_is_nan (r : CbRun) (args : List CbVal) : CbValue :=
    CbValue.cb_value (cb_bool_of (F64.is_nan (cb_to_number r (cb_arg args 0i64)))) r

/// `Number.prototype.toFixed(digits)`.
#[partial]
def cb_native_to_fixed (r : CbRun) (this_ : CbVal) (args : List CbVal) : CbValue :=
    cb_to_fixed_of r this_ (cb_arg args 0i64)

def cb_to_fixed_of (r : CbRun) (this_ : CbVal) (dv : CbVal) : CbValue :=
    let digits : I64 := cb_to_i64 (cb_to_number r dv) in
    CbValue.cb_value (cb_text_val (cb_fixed_text (cb_to_number r this_) digits)) r

/// A fixed-point rendering. `F64.round_to` does the rounding; the padding to exactly
/// `digits` places is this def's job because `round_to` drops trailing zeros.
pub def cb_fixed_text (n : F64) (digits : I64) : String :=
    if Bool.not (F64.is_finite n) then cb_number_to_text n
    else if I64.lt digits 0i64 then cb_number_to_text n
    else cb_fixed_pad (F64.round_to n digits) digits

/// The rounded value as text with `digits` fraction places.
def cb_fixed_pad (n : F64) (digits : I64) : String :=
    cb_fixed_pad_go (F64.to_string n) digits

/// Pad the fraction to `digits` places, which is what makes `(1).toFixed(2)` be
/// `"1.00"` rather than `"1"`.
def cb_fixed_pad_go (text : String) (digits : I64) : String :=
    cb_fixed_have text digits (cb_fraction_len text)

/// How many characters follow the `.` (0 when there is none).
def cb_fraction_len (text : String) : I64 :=
    match String.index_of text "." {
        Option.some i => String.length text - i - 1i64,
        Option.none => 0i64,
    }

def cb_fixed_have (text : String) (digits : I64) (have : I64) : String :=
    if I64.beq digits 0i64 then cb_fixed_strip_dot text
    else cb_fixed_more text digits have

def cb_fixed_strip_dot (text : String) : String :=
    match String.index_of text "." {
        Option.some i => String.slice text 0i64 i,
        Option.none => text,
    }

/// Add the missing places, or (defensively) leave an over-long fraction alone.
def cb_fixed_more (text : String) (digits : I64) (have : I64) : String :=
    cb_fixed_more_if text digits have (I64.lt have digits)

def cb_fixed_more_if (text : String) (digits : I64) (have : I64) (short : Bool) : String :=
    if short then cb_fixed_join text (I64.sub digits have) (cb_has_dot text)
    else text

def cb_has_dot (text : String) : Bool :=
    match String.index_of text "." {
        Option.some _ => true,
        Option.none => false,
    }

/// Append a `.` (if needed) and `n` zeros.
def cb_fixed_join (text : String) (n : I64) (dot : Bool) : String :=
    String.concat (cb_fixed_dot text dot) (String.repeat "0" n)

def cb_fixed_dot (text : String) (dot : Bool) : String :=
    if dot then text else String.concat text "."

/// The five error constructors: an error object with `message` set.
#[partial]
def cb_native_error_ctor (r : CbRun) (args : List CbVal) (kind : I64) (name : String) : CbValue :=
    cb_error_ctor_pair r kind name (cb_first_arg_of args)

/// The first argument, or `undefined`, in one pass.
def cb_first_arg_of (args : List CbVal) : CbVal :=
    cb_arg args 0i64

def cb_error_ctor_pair (r : CbRun) (kind : I64) (name : String) (first : CbVal) : CbValue :=
    let missing : Bool := CbVal.is_undefined first in
    cb_error_ctor_do r (cb_error_message_if (cb_to_string r first) missing) kind name

/// A constructor with no argument has an EMPTY message, not `"undefined"`.
def cb_error_message_if (message : String) (missing : Bool) : String :=
    if missing then "" else message

def cb_error_ctor_do (r : CbRun) (message : String) (kind : I64) (name : String) : CbValue :=
    match cb_make_error r kind name message {
        Pair.pair v r1 => CbValue.cb_value v r1,
    }

// ─── switch ───

/// What a `switch` carries while it runs: the scope, the whole arm list, and the
/// discriminant. A struct with a `Copy` instance because an arm binder is affine and
/// three of these fields are read from two different arms.
struct CbSwitchState {
    env : I64,
    all : List CbCase,
    disc : CbVal,
}

instance Copy CbSwitchState {
    def copy (s : CbSwitchState) : Pair CbSwitchState CbSwitchState := Pair.pair s s
}

/// `switch (d) { case a: … default: … }`.
///
/// The discriminant is compared with `===` against each `case` in order; once one
/// matches, execution FALLS THROUGH every later case (and past `default`) until a
/// `break`. That fall-through is the part a naive "match the arm and run its body"
/// gets wrong, which is why the search and the run are separate.
#[partial]
def cb_exec_switch (r : CbRun) (env : I64) (disc : CbExpr) (cases : List CbCase) : CbFlow :=
    cb_switch_go (cb_eval_expr r env disc) env cases

#[partial]
def cb_switch_go (step : CbValue) (env : I64) (cases : List CbCase) : CbFlow :=
    match step {
        CbValue.cb_value v r1 => cb_switch_enter r1 env cases v,
        CbValue.cb_throw e r1 => CbFlow.cb_thrown e r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_switch_enter (r : CbRun) (env : I64) (cases : List CbCase) (v : CbVal) : CbFlow :=
    let st : CbSwitchState := { env := env, all := cases, disc := v } in
    cb_switch_match r st st.all

/// Find the matching arm, in source order. A `default` does not decide anything here.
#[partial]
def cb_switch_match (r : CbRun) (st : CbSwitchState) (cases : List CbCase) : CbFlow :=
    match cases {
        // No arm matched: run from `default`, if there is one.
        List.empty => cb_switch_skip r st,
        List.cons c rest => cb_switch_one r st c rest,
    }

#[partial]
def cb_switch_one (r : CbRun) (st : CbSwitchState) (c : CbCase) (rest : List CbCase) : CbFlow :=
    match c.test {
        Option.none => cb_switch_match r st rest,
        Option.some t => cb_switch_test r st c rest t,
    }

#[partial]
def cb_switch_test (r : CbRun) (st : CbSwitchState) (c : CbCase) (rest : List CbCase) (t : CbExpr)
    : CbFlow :=
    match cb_eval_expr r st.env t {
        CbValue.cb_value cv r1 => cb_switch_hit r1 st (cb_strict_equals st.disc cv) c rest,
        CbValue.cb_throw e r1 => CbFlow.cb_thrown e r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_switch_hit (r : CbRun) (st : CbSwitchState) (hit : Bool) (c : CbCase) (rest : List CbCase)
    : CbFlow :=
    if hit then cb_switch_arm r st c.body rest else cb_switch_match r st rest

/// Run from the matched arm's body, falling through every later arm in the SAME scope
/// (which is what lets a `var` in one arm be visible in the next).
#[partial]
def cb_switch_arm (r : CbRun) (st : CbSwitchState) (body : List CbStmt) (rest : List CbCase)
    : CbFlow :=
    match cb_run_block_in r st.env body {
        CbStmtsStep.cb_stmts_ok r1 _ => cb_switch_fall r1 st rest,
        CbStmtsStep.cb_stmts_flow flow => cb_switch_flow flow,
    }

/// A flow out of an arm: `break` leaves the `switch`; anything else propagates.
#[partial]
def cb_switch_flow (flow : CbFlow) : CbFlow :=
    match flow {
        CbFlow.cb_break label run => CbFlow.cb_normal CbVal.cb_undefined run,
        CbFlow.cb_normal v run => CbFlow.cb_normal v run,
        CbFlow.cb_return v run => CbFlow.cb_return v run,
        CbFlow.cb_continue label run => CbFlow.cb_continue label run,
        CbFlow.cb_thrown v run => CbFlow.cb_thrown v run,
        CbFlow.cb_stopped run => CbFlow.cb_stopped run,
        CbFlow.cb_failed err run => CbFlow.cb_failed err run,
    }

/// The later arms, each run for its own body.
#[partial]
def cb_switch_fall (r : CbRun) (st : CbSwitchState) (rest : List CbCase) : CbFlow :=
    match rest {
        List.empty => CbFlow.cb_normal CbVal.cb_undefined r,
        List.cons c more => cb_switch_arm r st c.body more,
    }

/// No `case` matched: run the `default` arm and everything after it, or complete.
#[partial]
def cb_switch_skip (r : CbRun) (st : CbSwitchState) : CbFlow :=
    cb_switch_skip_walk r st st.all

#[partial]
def cb_switch_skip_walk (r : CbRun) (st : CbSwitchState) (all : List CbCase) : CbFlow :=
    match all {
        List.empty => CbFlow.cb_normal CbVal.cb_undefined r,
        List.cons c more => cb_switch_skip_one r st c more,
    }

#[partial]
def cb_switch_skip_one (r : CbRun) (st : CbSwitchState) (c : CbCase) (more : List CbCase) : CbFlow :=
    match c.test {
        Option.none => cb_switch_arm r st c.body more,
        Option.some _ => cb_switch_skip_walk r st more,
    }

/// A statement list run in its own scope, which a `try` block and an arm body both are.
#[partial]
def cb_run_block_in (r : CbRun) (env : I64) (body : List CbStmt) : CbStmtsStep :=
    match cb_env_child r env {
        Pair.pair inner r1 => cb_exec_stmts r1 inner body,
    }

// ─── try / catch / finally, throw, return, labels ───

/// `try { } catch (e) { } finally { }`.
///
/// The `finally` block runs for EVERY completion: normal, `return`, `break`,
/// `continue` and THROW. That is what keeps the throw in `CbFlow` alongside `return`:
/// a separate exception channel would need `finally` twice.
#[partial]
def cb_exec_try (r : CbRun) (env : I64) (block : List CbStmt) (param : Option CbPat)
    (handler : Option (List CbStmt)) (fin : Option (List CbStmt)) : CbFlow :=
    cb_try_finish (cb_try_body r env block param handler) env fin

/// The body, then the handler if the body threw.
#[partial]
def cb_try_body (r : CbRun) (env : I64) (block : List CbStmt) (param : Option CbPat)
    (handler : Option (List CbStmt)) : CbFlow :=
    match cb_run_block_in r env block {
        CbStmtsStep.cb_stmts_ok r1 v => CbFlow.cb_normal v r1,
        CbStmtsStep.cb_stmts_flow flow => cb_try_catch flow env param handler,
    }

/// A throw goes to the handler; anything else passes through (and is still subject to
/// `finally`).
#[partial]
def cb_try_catch (flow : CbFlow) (env : I64) (param : Option CbPat) (handler : Option (List CbStmt))
    : CbFlow :=
    match flow {
        CbFlow.cb_thrown v r1 => cb_try_handler r1 env v param handler,
        CbFlow.cb_normal v r1 => CbFlow.cb_normal v r1,
        CbFlow.cb_return v r1 => CbFlow.cb_return v r1,
        CbFlow.cb_break label r1 => CbFlow.cb_break label r1,
        CbFlow.cb_continue label r1 => CbFlow.cb_continue label r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

/// The handler's own scope holds the catch binding, so `catch (e)` does not leak `e`.
#[partial]
def cb_try_handler (r : CbRun) (env : I64) (v : CbVal) (param : Option CbPat)
    (handler : Option (List CbStmt)) : CbFlow :=
    match handler {
        Option.none => CbFlow.cb_thrown v r,
        Option.some body => cb_try_handler_at r env v param body,
    }

#[partial]
def cb_try_handler_at (r : CbRun) (env : I64) (v : CbVal) (param : Option CbPat)
    (body : List CbStmt) : CbFlow :=
    match cb_env_child r env {
        Pair.pair inner r1 => cb_try_bind_and_run r1 inner v param body,
    }

#[partial]
def cb_try_bind_and_run (r : CbRun) (inner : I64) (v : CbVal) (param : Option CbPat)
    (body : List CbStmt) : CbFlow :=
    match param {
        Option.none => cb_try_run_handler r inner body,
        Option.some p => cb_try_bind_pat r inner p v body,
    }

/// `catch ({ message }) { ... }` binds every name the pattern carries from the
/// thrown value.
#[partial]
def cb_try_bind_pat (r : CbRun) (inner : I64) (p : CbPat) (v : CbVal) (body : List CbStmt) : CbFlow :=
    match cb_bind_pat r inner false p v {
        CbFlow.cb_normal _ r1 => cb_try_run_handler r1 inner body,
        CbFlow.cb_return x r1 => CbFlow.cb_return x r1,
        CbFlow.cb_break l r1 => CbFlow.cb_break l r1,
        CbFlow.cb_continue l r1 => CbFlow.cb_continue l r1,
        CbFlow.cb_thrown e r1 => CbFlow.cb_thrown e r1,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_try_run_handler (r : CbRun) (inner : I64) (body : List CbStmt) : CbFlow :=
    match cb_exec_stmts r inner body {
        CbStmtsStep.cb_stmts_ok r1 v => CbFlow.cb_normal v r1,
        CbStmtsStep.cb_stmts_flow flow => flow,
    }

/// The `finally` block. Its own completion REPLACES an in-flight one, which is what
/// makes `try { return 1 } finally { return 2 }` answer `2`.
#[partial]
def cb_try_finish (flow : CbFlow) (env : I64) (fin : Option (List CbStmt)) : CbFlow :=
    match fin {
        Option.none => flow,
        Option.some body => cb_try_finally_at flow env body,
    }

#[partial]
def cb_try_finally_at (flow : CbFlow) (env : I64) (body : List CbStmt) : CbFlow :=
    cb_try_finally_of flow (cb_run_finally flow env body)

/// The finally block's own flow, if it completed abruptly.
#[partial]
def cb_run_finally (flow : CbFlow) (env : I64) (body : List CbStmt) : CbFlow :=
    match flow {
        CbFlow.cb_normal _ r1 => cb_run_finally_at r1 env body,
        CbFlow.cb_return _ r1 => cb_run_finally_at r1 env body,
        CbFlow.cb_break _ r1 => cb_run_finally_at r1 env body,
        CbFlow.cb_continue _ r1 => cb_run_finally_at r1 env body,
        CbFlow.cb_thrown _ r1 => cb_run_finally_at r1 env body,
        CbFlow.cb_stopped r1 => CbFlow.cb_stopped r1,
        CbFlow.cb_failed err r1 => CbFlow.cb_failed err r1,
    }

#[partial]
def cb_run_finally_at (r : CbRun) (env : I64) (body : List CbStmt) : CbFlow :=
    cb_try_finally_wait (cb_run_block_in r env body)

/// The `finally` ran: an ABNORMAL completion from it wins, otherwise the in-flight
/// one is restored.
#[partial]
def cb_try_finally_wait (step : CbStmtsStep) : CbFlow :=
    match step {
        CbStmtsStep.cb_stmts_ok r1 v => CbFlow.cb_normal v r1,
        CbStmtsStep.cb_stmts_flow flow => flow,
    }

/// Merge the pending flow with the `finally`'s own: §14.15.3's `UpdateEmpty`, where a
/// NORMAL `finally` completion resumes the pending one and an ABNORMAL one replaces it.
///
/// The two cases must be one decision. Splitting them was the bug: `cb_try_finally_of`
/// ignored `pending` and answered whatever `finally` produced, so a normal `finally`
/// after a `throw` swallowed the throw and the program carried on as if nothing had
/// happened (`err_finally_after_throw`).
#[partial]
def cb_try_finally_of (pending : CbFlow) (fin : CbFlow) : CbFlow :=
    match fin {
        CbFlow.cb_normal _ run => cb_try_resume pending run,
        _ => cb_try_finally_take fin,
    }

/// The pending completion, restored after a normal `finally`.
///
/// The KIND and VALUE come from `pending`, but the RUN comes from the `finally`: a
/// `finally` that assigns must keep the assignment, so `try { n = 1 } finally { n =
/// n + 10 }` leaves `n` at 11. Carrying `pending`'s run instead threw the `finally`'s
/// store writes away, which made every `finally` assignment disappear.
#[partial]
def cb_try_resume (pending : CbFlow) (run : CbRun) : CbFlow :=
    match pending {
        CbFlow.cb_normal v _ => CbFlow.cb_normal v run,
        CbFlow.cb_return v _ => CbFlow.cb_return v run,
        CbFlow.cb_break label _ => CbFlow.cb_break label run,
        CbFlow.cb_continue label _ => CbFlow.cb_continue label run,
        CbFlow.cb_thrown v _ => CbFlow.cb_thrown v run,
        CbFlow.cb_stopped _ => CbFlow.cb_stopped run,
        CbFlow.cb_failed err _ => CbFlow.cb_failed err run,
    }

#[partial]
def cb_try_finally_take (fin : CbFlow) : CbFlow :=
    match fin {
        CbFlow.cb_normal v r => CbFlow.cb_normal v r,
        CbFlow.cb_return v r => CbFlow.cb_return v r,
        CbFlow.cb_break label r => CbFlow.cb_break label r,
        CbFlow.cb_continue label r => CbFlow.cb_continue label r,
        CbFlow.cb_thrown v r => CbFlow.cb_thrown v r,
        CbFlow.cb_stopped r => CbFlow.cb_stopped r,
        CbFlow.cb_failed err r => CbFlow.cb_failed err r,
    }

/// `throw e`.
#[partial]
def cb_exec_throw (r : CbRun) (env : I64) (value : CbExpr) : CbFlow :=
    match cb_eval_expr r env value {
        CbValue.cb_value v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

/// `return e`, or `return` with `undefined`.
#[partial]
def cb_exec_return (r : CbRun) (env : I64) (value : Option CbExpr) : CbFlow :=
    match value {
        Option.none => CbFlow.cb_return CbVal.cb_undefined r,
        Option.some e => cb_exec_return_at r env e,
    }

#[partial]
def cb_exec_return_at (r : CbRun) (env : I64) (e : CbExpr) : CbFlow :=
    match cb_eval_expr r env e {
        CbValue.cb_value v r1 => CbFlow.cb_return v r1,
        CbValue.cb_throw v r1 => CbFlow.cb_thrown v r1,
        CbValue.cb_halt r1 => CbFlow.cb_stopped r1,
        CbValue.cb_broken err r1 => CbFlow.cb_failed err r1,
    }

/// `label: stmt`. A `break label` that escapes the body is the label's, so it becomes
/// a normal completion; anything else propagates.
#[partial]
def cb_exec_labeled (r : CbRun) (env : I64) (label : String) (body : CbStmt) : CbFlow :=
    cb_labeled_dispatch r env label (CbStmt.node body) body

/// A labelled LOOP is told its own label, so the loop can match `continue thatlabel`
/// itself (a `while`/`do` restart, a `for` running its update) rather than the label
/// being consumed one level too high and the loop restarting from the wrong place.
///
/// Every other labelled statement — a block, an `if` — goes through `cb_labeled_of`,
/// where a `break` naming this label leaves the statement and a `continue` naming a
/// non-loop is the program's to report.
#[partial]
def cb_labeled_dispatch (r : CbRun) (env : I64) (label : String) (n : CbStmtNode)
    (body : CbStmt) : CbFlow :=
    match n {
        CbStmtNode.st_while c b => cb_exec_while_labelled r env c b (Option.some label),
        CbStmtNode.st_do b c => cb_do_go r env b c (Option.some label),
        CbStmtNode.st_for head b => cb_exec_for_labelled r env head b (Option.some label),
        _ => cb_labeled_of (cb_exec_stmt r env body) label,
    }

#[partial]
def cb_labeled_of (flow : CbFlow) (label : String) : CbFlow :=
    match flow {
        CbFlow.cb_break l r => cb_label_match l label r,
        CbFlow.cb_normal v r => CbFlow.cb_normal v r,
        CbFlow.cb_return v r => CbFlow.cb_return v r,
        CbFlow.cb_continue l r => cb_label_continue l label r,
        CbFlow.cb_thrown v r => CbFlow.cb_thrown v r,
        CbFlow.cb_stopped r => CbFlow.cb_stopped r,
        CbFlow.cb_failed err r => CbFlow.cb_failed err r,
    }

/// A `continue` reaching a labelled statement.
///
/// If the label names this statement, the `continue` is CONSUMED here: the statement is
/// the labelled loop, which has already restarted its own test on the way out (a loop
/// matches the label itself via `cb_loop_is_mine`), so this answers "completed" for an
/// unlabelled `continue` that got past it, and re-throws anything naming another label.
///
/// Not matching continues here at all — which is what this used to do — makes
/// `continue outer` reach the program's top level and be treated as a plain completion,
/// so the outer loop keeps running and the count comes out wrong.
#[partial]
def cb_label_continue (l : Option String) (label : String) (r : CbRun) : CbFlow :=
    match l {
        Option.none => CbFlow.cb_normal CbVal.cb_undefined r,
        Option.some name => cb_label_continue_named name label r,
    }

def cb_label_continue_named (name : String) (label : String) (r : CbRun) : CbFlow :=
    if String.beq name label then CbFlow.cb_normal CbVal.cb_undefined r
    else CbFlow.cb_continue (Option.some name) r

/// Does the `break`'s label name this statement?
def cb_label_match (l : Option String) (label : String) (r : CbRun) : CbFlow :=
    cb_label_match_if l label r

def cb_label_match_if (l : Option String) (label : String) (r : CbRun) : CbFlow :=
    match l {
        Option.some name => cb_label_named name label r,
        Option.none => CbFlow.cb_break Option.none r,
    }

def cb_label_named (name : String) (label : String) (r : CbRun) : CbFlow :=
    if String.beq name label then CbFlow.cb_normal CbVal.cb_undefined r
    else CbFlow.cb_break (Option.some name) r

// ─── the program ───

/// Run a whole script: hoist, then execute.
///
/// Hoisting is a separate pass because `var` and function declarations are visible
/// BEFORE the statement that declares them: `f(); function f() {}` runs, and
/// `console.log(x); var x = 1` prints `undefined` rather than throwing. Lexical
/// declarations are hoisted too, but into the TDZ state, which is what makes
/// `console.log(y); let y = 1` a `ReferenceError`.
pub def cb_interp_script (script : CbScript) (fuel : I64) : CbExit :=
    cb_interp_realm script (cb_realm_new) fuel

/// The same, from a realm the caller built (a test that wants to inspect it).
pub def cb_interp_realm (script : CbScript) (realm : CbRealm) (fuel : I64) : CbExit :=
    cb_interp_hoisted script (cb_run_init realm fuel)

#[partial]
def cb_interp_hoisted (script : CbScript) (r : CbRun) : CbExit :=
    cb_interp_body script (cb_hoist_run r (cb_env_global r) script.body)

/// The statement list, in the global scope, with the top-level `var` scope set to the
/// global environment.
#[partial]
def cb_interp_body (script : CbScript) (r : CbRun) : CbExit :=
    cb_interp_at script (CbRun.with_var_env r (cb_env_global r))

#[partial]
def cb_interp_at (script : CbScript) (r : CbRun) : CbExit :=
    cb_interp_result script (cb_exec_stmts r (cb_env_global r) script.body)

#[partial]
def cb_interp_result (script : CbScript) (step : CbStmtsStep) : CbExit :=
    let _sc : CbScript := script in
    match step {
        CbStmtsStep.cb_stmts_ok r1 v => cb_exit_ok v (CbRun.store r1),
        CbStmtsStep.cb_stmts_flow flow => cb_interp_flow flow,
    }

#[partial]
def cb_interp_flow (flow : CbFlow) : CbExit :=
    match flow {
        CbFlow.cb_normal v r => cb_exit_ok v (CbRun.store r),
        CbFlow.cb_return v r => cb_exit_ok v (CbRun.store r),
        CbFlow.cb_thrown v r => cb_exit_threw v (CbRun.store r),
        CbFlow.cb_stopped r => cb_exit_fuel (CbRun.store r),
        CbFlow.cb_failed err r => cb_exit_broke err (CbRun.store r),
        CbFlow.cb_break label r => cb_exit_ok CbVal.cb_undefined (CbRun.store r),
        CbFlow.cb_continue label r => cb_exit_ok CbVal.cb_undefined (CbRun.store r),
    }

/// Out of fuel: the exit says so, and no value is reported.
pub def cb_exit_fuel (s : CbStore) : CbExit :=
    let e : CbExit :=
        { value := CbVal.cb_undefined, store := s, threw := Option.none, broke := Option.none,
            out_of_fuel := true } in
    e

/// An engine failure, rendered.
pub def cb_exit_broke (err : CbError) (s : CbStore) : CbExit :=
    let e : CbExit :=
        { value := CbVal.cb_undefined, store := s, threw := Option.none,
            broke := Option.some (CbError.render_message err), out_of_fuel := false } in
    e

// ─── hoisting ───

/// Declare every `var` and function of `body` in `env`, and every lexical one in the
/// TDZ, before the first statement runs.
///
/// Only the TOP level of the list is hoisted: a nested block's `let` is hoisted into
/// that block's scope when the block is entered, which `cb_exec_block` does by making
/// the scope and running the list. A `var` inside a block is hoisted to the function
/// scope, which is why this walks into blocks looking for `var` and functions.
#[partial]
pub def cb_hoist_run (r : CbRun) (env : I64) (body : List CbStmt) : CbRun :=
    cb_hoist_stmts r (cb_var_scope r env) body

/// A list of statements. The `var` scope is the FUNCTION's, so this recurses through
/// blocks and loops but not into a function body (which hoists its own).
#[partial]
def cb_hoist_stmts (r : CbRun) (venv : I64) (body : List CbStmt) : CbRun :=
    match body {
        List.empty => r,
        List.cons s rest => cb_hoist_stmts (cb_hoist_one r venv s) venv rest,
    }

/// One statement's declarations, then its nested blocks.
#[partial]
def cb_hoist_one (r : CbRun) (venv : I64) (s : CbStmt) : CbRun :=
    cb_hoist_node r venv (CbStmt.node s)

#[partial]
def cb_hoist_node (r : CbRun) (venv : I64) (n : CbStmtNode) : CbRun :=
    match n {
        CbStmtNode.st_var kind decls => cb_hoist_var r venv kind decls,
        CbStmtNode.st_func name params body => cb_hoist_func r venv name params body,
        CbStmtNode.st_class name _ => cb_declare r venv name true,
        CbStmtNode.st_block body => cb_hoist_stmts r venv body,
        CbStmtNode.st_if _ t f => cb_hoist_if r venv t f,
        CbStmtNode.st_while _ b => cb_hoist_one r venv b,
        CbStmtNode.st_do b _ => cb_hoist_one r venv b,
        CbStmtNode.st_for head b => cb_hoist_for r venv head b,
        CbStmtNode.st_switch _ cases => cb_hoist_cases r venv cases,
        CbStmtNode.st_try block param handler fin => cb_hoist_try r venv block handler fin,
        CbStmtNode.st_labeled _ b => cb_hoist_one r venv b,
        _ => r,
    }

/// A `var` declares `undefined` in the function scope; a `let`/`const` declares a TDZ
/// slot in the scope it appears in (which here is the function scope, because a
/// DECLARATION inside a block is handled when the block is entered).
#[partial]
def cb_hoist_var (r : CbRun) (venv : I64) (kind : CbBindKind) (decls : List CbDeclarator)
    : CbRun :=
    cb_hoist_decls r venv (CbBindKind.is_lexical kind) decls

#[partial]
def cb_hoist_decls (r : CbRun) (venv : I64) (lexical : Bool) (decls : List CbDeclarator)
    : CbRun :=
    match decls {
        List.empty => r,
        List.cons d rest => cb_hoist_decl r venv lexical d rest,
    }

#[partial]
def cb_hoist_decl (r : CbRun) (venv : I64) (lexical : Bool) (d : CbDeclarator)
    (rest : List CbDeclarator) : CbRun :=
    match d {
        { pat, .. } => cb_hoist_decl_names r venv lexical (CbPat.names pat) rest,
    }

/// Every name a pattern binds gets its slot -- `let { a, b } = o` hoists both.
#[partial]
def cb_hoist_decl_names (r : CbRun) (venv : I64) (lexical : Bool) (names : List String)
    (rest : List CbDeclarator) : CbRun :=
    match names {
        List.empty => cb_hoist_decls r venv lexical rest,
        List.cons n more =>
            cb_hoist_decl_names (cb_declare r venv n lexical) venv lexical more rest,
    }

/// A function declaration: bind the CLOSURE during hoisting, not the placeholder.
///
/// §10.2.11 puts the whole `FunctionDeclarationInstantiation` in the hoisting pass, so
/// `f(); function f() {}` works. Declaring `undefined` here and binding the closure in
/// `cb_exec_func` (which is what this used to do) makes every call that PRECEDES the
/// declaration throw `TypeError: not a function`, while the same call after it works.
///
/// The captured `env` must be the SAME scope `cb_exec_func` would have used -- the
/// scope the statement list runs in, `venv`'s child at the top level -- or a hoisted
/// function and a nested one would close over different objects.
#[partial]
def cb_hoist_func (r : CbRun) (venv : I64) (name : String) (params : List CbParam)
    (body : List CbStmt) : CbRun :=
    cb_hoist_func_bind r venv name params body (cb_scope_of venv)

/// The closure captures `scope`; `cb_bind_one_name` writes it into `venv`, which is
/// where a reference resolves because `venv` is `scope` or one of its ancestors.
#[partial]
def cb_hoist_func_bind (r : CbRun) (venv : I64) (name : String) (params : List CbParam)
    (body : List CbStmt) (scope : I64) : CbRun :=
    match cb_fn_with_proto r name params body scope {
        Pair.pair fnv r1 => cb_bind_one_name r1 venv name fnv false,
    }

/// The scope a hoisted closure captures.
///
/// `cb_hoist_run` is handed the function's var scope, and at the top level that is the
/// realm's global environment, whose child is the environment the body actually runs
/// in (`cb_interp_hoisted` opens it). Answering `venv` itself is therefore correct only
/// when `venv` is already a declaration scope; the caller passes the scope directly, so
/// this def exists to keep the choice in ONE place rather than at the call site.
pub def cb_scope_of (venv : I64) : I64 := venv

#[partial]
def cb_hoist_if (r : CbRun) (venv : I64) (t : CbStmt) (f : Option CbStmt) : CbRun :=
    match f {
        Option.none => cb_hoist_one r venv t,
        Option.some e => cb_hoist_one (cb_hoist_one r venv t) venv e,
    }

#[partial]
def cb_hoist_for (r : CbRun) (venv : I64) (head : CbForHead) (body : CbStmt) : CbRun :=
    cb_hoist_for_body (cb_hoist_head r venv head) venv body

/// The head's declarations, then the body's.
#[partial]
def cb_hoist_head (r : CbRun) (venv : I64) (head : CbForHead) : CbRun :=
    match head {
        CbForHead.cb_for_classic iv ie test update => cb_hoist_head_var r venv iv,
        CbForHead.cb_for_in kind target obj => cb_hoist_head_kind r venv kind target,
        CbForHead.cb_for_of kind target it => cb_hoist_head_kind r venv kind target,
    }

#[partial]
def cb_hoist_head_var (r : CbRun) (venv : I64)
    (iv : Option (Pair CbBindKind (List CbDeclarator))) : CbRun :=
    match iv {
        Option.none => r,
        Option.some pair => cb_hoist_head_pair r venv pair,
    }

#[partial]
def cb_hoist_head_pair (r : CbRun) (venv : I64) (pair : Pair CbBindKind (List CbDeclarator))
    : CbRun :=
    match pair {
        Pair.pair kind decls => cb_hoist_var r venv kind decls,
    }

#[partial]
def cb_hoist_head_kind (r : CbRun) (venv : I64) (kind : Option CbBindKind) (target : CbPat)
    : CbRun :=
    match kind {
        Option.none => r,
        Option.some k => cb_hoist_head_names r venv (CbPat.names target) (CbBindKind.is_lexical k),
    }

#[partial]
def cb_hoist_head_names (r : CbRun) (venv : I64) (names : List String) (lexical : Bool) : CbRun :=
    match names {
        List.empty => r,
        List.cons n more => cb_hoist_head_names (cb_declare r venv n lexical) venv more lexical,
    }

#[partial]
def cb_hoist_for_body (r : CbRun) (venv : I64) (body : CbStmt) : CbRun :=
    cb_hoist_one r venv body

#[partial]
def cb_hoist_cases (r : CbRun) (venv : I64) (cases : List CbCase) : CbRun :=
    match cases {
        List.empty => r,
        List.cons c rest => cb_hoist_cases (cb_hoist_stmts r venv c.body) venv rest,
    }

#[partial]
def cb_hoist_try (r : CbRun) (venv : I64) (block : List CbStmt)
    (handler : Option (List CbStmt)) (fin : Option (List CbStmt)) : CbRun :=
    cb_hoist_try_fin (cb_hoist_try_handler (cb_hoist_stmts r venv block) venv handler) venv fin

#[partial]
def cb_hoist_try_handler (r : CbRun) (venv : I64) (handler : Option (List CbStmt)) : CbRun :=
    match handler {
        Option.none => r,
        Option.some body => cb_hoist_stmts r venv body,
    }

#[partial]
def cb_hoist_try_fin (r : CbRun) (venv : I64) (fin : Option (List CbStmt)) : CbRun :=
    match fin {
        Option.none => r,
        Option.some body => cb_hoist_stmts r venv body,
    }
