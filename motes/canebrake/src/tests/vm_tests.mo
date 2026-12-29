/// The bytecode VM's tests (Phase 4, increment 1).
///
/// Two kinds. AGREEMENT tests run one script on BOTH engines and require
/// the same answer -- output, completion value, throw class, fuel -- which
/// is the phase's gate: the VM may never disagree with the interpreter on a
/// script both can take. REFUSAL tests assert the compiler's all-or-nothing
/// rule: a construct it does not cover yet makes `cb_compile_script` answer
/// `err`, and the pipeline then runs the interpreter, so those scripts are
/// the interpreter's alone and never reach the VM.
use canebrake::interp {
    cb_interp_script, CbExit, CbExit.value, CbExit.threw, CbExit.output,
    CbExit.out_of_fuel, CbExit.broke, CbExit.store,
}
use canebrake::pipeline {cb_compile_pure, CbProgram, CbProgram.script}
use canebrake::compile {cb_compile_script}
use canebrake::vm {cb_vm_script}
use canebrake::ast {CbScript}
use canebrake::value {CbVal}
use canebrake::string {CbStr, CbStr.to_units, cb_text_of_units}
use canebrake::coerce {cb_number_to_text}
use canebrake::error {CbError, CbError.message}
use canebrake::heap {CbStore}
use canebrake::realm {cb_get_prop}

// ─── the two-engine harness ───

/// Run `src` on both engines and answer `"agree"`, `"uncompiled"` (the
/// compiler refused it, so only the interpreter ran -- the all-or-nothing
/// rule working as designed), or a description of the divergence.
pub def agree (src : String) : String :=
    match cb_compile_pure src {
        Result.err e => String.concat "compile: " (CbError.message e),
        Result.ok p => agree_script (CbProgram.script p),
    }

def agree_script (script : CbScript) : String :=
    let interp : CbExit := cb_interp_script script 500000i64 in
    match cb_compile_script script {
        Result.err _ => "uncompiled",
        Result.ok compiled =>
            let vm : CbExit := cb_vm_script compiled 500000i64 in
            agree_exits interp vm,
    }

/// Bool inequality: the prelude has `not`/`and`/`or` but no `beq`.
def cb_bool_neq (a : Bool) (b : Bool) : Bool :=
    if a then Bool.not b else b

/// The two exits compared field by field, so a divergence says WHICH field.
def agree_exits (a : CbExit) (b : CbExit) : String :=
    agree_fuel a b

def agree_fuel (a : CbExit) (b : CbExit) : String :=
    if cb_bool_neq (CbExit.out_of_fuel a) (CbExit.out_of_fuel b) then "fuel differs"
    else agree_broke a b

def agree_broke (a : CbExit) (b : CbExit) : String :=
    match CbExit.broke a {
        Option.some msg => agree_broke_some a b msg,
        Option.none =>
            match CbExit.broke b {
                Option.some _ => "broke differs",
                Option.none => agree_threw a b,
            },
    }

def agree_broke_some (a : CbExit) (b : CbExit) (msg : String) : String :=
    match CbExit.broke b {
        Option.some msg2 => agree_broke_msgs a b msg msg2,
        Option.none => "broke differs",
    }

def agree_broke_msgs (a : CbExit) (b : CbExit) (msg : String) (msg2 : String) : String :=
    if String.beq msg msg2 then agree_threw a b
    else String.concat "broke differs: " (String.concat msg msg2)

def agree_threw (a : CbExit) (b : CbExit) : String :=
    if cb_bool_neq (cb_threw_some a) (cb_threw_some b) then "threw differs"
    else agree_threw_name a b

def cb_threw_some (e : CbExit) : Bool :=
    match CbExit.threw e {
        Option.some _ => true,
        Option.none => false,
    }

def agree_threw_name (a : CbExit) (b : CbExit) : String :=
    match CbExit.threw a {
        Option.some v =>
            match CbExit.threw b {
                Option.some w =>
                    let na : String := cb_error_name v (CbExit.store a) in
                    let nb : String := cb_error_name w (CbExit.store b) in
                    if String.beq na nb then agree_output a b
                    else String.concat "throw class differs: " (String.concat na nb),
                Option.none => "threw differs",
            },
        Option.none => agree_output a b,
    }

def agree_output (a : CbExit) (b : CbExit) : String :=
    if String.beq (CbExit.output a) (CbExit.output b) then agree_value a b
    else "output differs"

def agree_value (a : CbExit) (b : CbExit) : String :=
    let va : String := cb_exit_text a in
    let vb : String := cb_exit_text b in
    if String.beq va vb then "agree"
    else String.concat "value differs: " (String.concat va vb)

/// A completion value as text, the same rendering `interp_tests.mo` uses.
def cb_exit_text (e : CbExit) : String :=
    cb_exit_text_of (CbExit.value e)

def cb_exit_text_of (v : CbVal) : String :=
    match v {
        CbVal.cb_number n => cb_number_to_text n,
        CbVal.cb_str s => cb_text_of_units (CbStr.to_units s),
        _ => CbVal.type_of v,
    }

/// A thrown value's `name` through the prototype chain, in the exit's OWN
/// store -- copied from `interp_tests.mo`, where the comment records why the
/// store must be the one the program ran in.
def cb_error_name (v : CbVal) (s : CbStore) : String :=
    cb_error_name_at v s (cb_val_id v)

def cb_val_id (v : CbVal) : I64 :=
    match v {
        CbVal.cb_obj id shape =>
            let _sh : I64 := shape in
            id,
        _ => -1i64,
    }

def cb_error_name_at (v : CbVal) (s : CbStore) (id : I64) : String :=
    if I64.lt id 0i64 then CbVal.type_of v else cb_val_text (cb_get_prop s id "name")

def cb_val_text (v : CbVal) : String :=
    match v {
        CbVal.cb_str s => cb_text_of_units (CbStr.to_units s),
        _ => CbVal.type_of v,
    }

/// The compiler's answer for `src`: `"ok"` or the refusal message.
pub def compiles (src : String) : String :=
    match cb_compile_pure src {
        Result.err e => String.concat "compile: " (CbError.message e),
        Result.ok p =>
            match cb_compile_script (CbProgram.script p) {
                Result.ok _ => "ok",
                Result.err msg => msg,
            },
    }

// ─── refusal: the all-or-nothing rule ───

#[test]
def refuse_for : Bool := String.beq (compiles "for (var i = 0; i < 3; i++) { }") "statement not compilable yet: for"

#[test]
def refuse_try : Bool := String.beq (compiles "try { } catch (e) { }") "statement not compilable yet: try"

#[test]
def refuse_class : Bool := String.beq (compiles "class A { }") "statement not compilable yet: class"

#[test]
def refuse_arrow : Bool := String.beq (compiles "var f = (x) => x;") "expression not compilable yet: arrow"

#[test]
def refuse_destructuring : Bool :=
    String.beq (compiles "var { a } = { a: 1 };") "a destructuring declaration is not compilable yet"

#[test]
def refuse_throw : Bool := String.beq (compiles "throw 1;") "statement not compilable yet: throw"

// ─── agreement: arithmetic and completion values ───

#[test]
def agree_arith : Bool := String.beq (agree "1 + 2 * 3") "agree"

#[test]
def agree_parens : Bool := String.beq (agree "(1 + 2) * 3") "agree"

#[test]
def agree_unary : Bool := String.beq (agree "-1 + 2") "agree"

#[test]
def agree_not : Bool := String.beq (agree "!true") "agree"

#[test]
def agree_string_concat : Bool := String.beq (agree "\"a\" + \"b\"") "agree"

#[test]
def agree_completion_last : Bool := String.beq (agree "1; 2; 3") "agree"

#[test]
def agree_completion_undefined_keeps : Bool := String.beq (agree "1; var x = 2;") "agree"

#[test]
def agree_completion_empty : Bool := String.beq (agree "") "agree"

#[test]
def agree_completion_semi : Bool := String.beq (agree "1; ;") "agree"

// ─── agreement: variables and scope ───

#[test]
def agree_var : Bool := String.beq (agree "var x = 1; x + 2") "agree"

#[test]
def agree_let : Bool := String.beq (agree "let x = 1; x + 2") "agree"

#[test]
def agree_const : Bool := String.beq (agree "const x = 1; x + 2") "agree"

#[test]
def agree_block_scope : Bool := String.beq (agree "var x = 1; { let x = 2; x; } x") "agree"

#[test]
def agree_var_hoist : Bool := String.beq (agree "y = x; var x = 5; var y; y") "agree"

#[test]
def agree_assign_expr : Bool := String.beq (agree "var x = 0; var y = (x = 5); y") "agree"

#[test]
def agree_compound : Bool := String.beq (agree "var x = 1; x += 4; x") "agree"

#[test]
def agree_update_post : Bool := String.beq (agree "var i = 1; var j = i++; j") "agree"

#[test]
def agree_update_pre : Bool := String.beq (agree "var i = 1; var j = ++i; j") "agree"

// ─── agreement: control flow ───

#[test]
def agree_if_taken : Bool := String.beq (agree "var x = 0; if (true) { x = 5; } x") "agree"

#[test]
def agree_if_else : Bool := String.beq (agree "var x = 0; if (false) { x = 5; } else { x = 6; } x") "agree"

#[test]
def agree_if_no_else : Bool := String.beq (agree "var x = 1; if (false) { x = 5; } x") "agree"

#[test]
def agree_while : Bool := String.beq (agree "var i = 0; while (i < 3) { i = i + 1; } i") "agree"

#[test]
def agree_while_value_discarded : Bool := String.beq (agree "1; var i = 0; while (i < 2) { 2; i = i + 1; }") "agree"

#[test]
def agree_ternary : Bool := String.beq (agree "var x = 1; x ? 10 : 20") "agree"

#[test]
def agree_logical_and : Bool := String.beq (agree "var x = 0; x && 7") "agree"

#[test]
def agree_logical_or : Bool := String.beq (agree "var x = 0; x || 7") "agree"

#[test]
def agree_logical_nullish : Bool := String.beq (agree "var x = null; x ?? 7") "agree"

#[test]
def agree_seq : Bool := String.beq (agree "var x = 0; (x = 1, x + 1)") "agree"

// ─── agreement: functions ───

#[test]
def agree_call : Bool := String.beq (agree "function f(a) { return a * 2; } f(21)") "agree"

#[test]
def agree_call_no_return : Bool := String.beq (agree "function f() { 1; } f()") "agree"

#[test]
def agree_hoisted_call : Bool := String.beq (agree "f(); function f() { return 7; }") "agree"

#[test]
def agree_recursion : Bool :=
    String.beq (agree (String.concat "function fib(n) { if (n < 2) { return n; } "
        "return fib(n - 1) + fib(n - 2); } fib(10)")) "agree"

#[test]
def agree_closure : Bool :=
    String.beq (agree "function mk() { var x = 1; return function() { return x; }; } var f = mk(); f()") "agree"

#[test]
def agree_missing_arg : Bool := String.beq (agree "function f(a) { return a; } f()") "agree"

#[test]
def agree_method_call : Bool := String.beq (agree "var o = { m: function() { return 3; } }; o.m()") "agree"

// ─── agreement: aggregates and members ───

#[test]
def agree_array : Bool := String.beq (agree "var a = [1, 2, 3]; a[0] + a[2]") "agree"

#[test]
def agree_array_length : Bool := String.beq (agree "var a = [1, 2, 3]; a.length") "agree"

#[test]
def agree_object : Bool := String.beq (agree "var o = { x: 1, y: 2 }; o.x + o.y") "agree"

#[test]
def agree_member_assign : Bool := String.beq (agree "var o = { x: 1 }; o.x = 5; o.x") "agree"

#[test]
def agree_member_computed : Bool := String.beq (agree "var o = { x: 1 }; var k = \"x\"; o[k]") "agree"

#[test]
def agree_duplicate_key : Bool := String.beq (agree "var o = { a: 1, a: 2 }; o.a") "agree"

// ─── agreement: errors ───

#[test]
def agree_reference_error : Bool := String.beq (agree "no_such_name") "agree"

#[test]
def agree_type_error : Bool := String.beq (agree "null.x") "agree"

#[test]
def agree_not_callable : Bool := String.beq (agree "var x = 1; x()") "agree"

// ─── the fallback: an uncompilable script still runs, on the interpreter ───

#[test]
def fallback_for_loop : Bool :=
    String.beq (agree "var s = 0; for (var i = 0; i < 3; i++) { s = s + i; } s") "uncompiled"

// ─── agreement: do-while, break, continue (Phase 4 increment 2) ───

#[test]
def agree_do_while : Bool := String.beq (agree "var i = 0; do { i = i + 1; } while (i < 3); i") "agree"

#[test]
def agree_do_while_runs_once : Bool := String.beq (agree "var i = 0; do { i = i + 1; } while (false); i") "agree"

#[test]
def agree_do_nonblock_body : Bool := String.beq (agree "var i = 0; do i = i + 1; while (i < 2); i") "agree"

#[test]
def agree_break : Bool := String.beq (agree "var i = 0; while (true) { i = i + 1; if (i === 3) break; } i") "agree"

/// The break sits in the SECOND statement of the body, so the first
/// statement's folded value is still on the stack -- the unwind must drop
/// it, which is what the mark's depth is for.
#[test]
def agree_break_unwinds_stack : Bool :=
    String.beq (agree "var i = 0; while (true) { i = i + 1; if (i === 2) break; } i") "agree"

#[test]
def agree_continue : Bool :=
    String.beq (agree "var s = 0; var i = 0; while (i < 5) { i = i + 1; if (i === 3) continue; s = s + i; } s") "agree"

#[test]
def agree_do_continue_retests : Bool :=
    String.beq (agree "var i = 0; do { i = i + 1; if (i === 2) continue; } while (i < 3); i") "agree"

#[test]
def agree_nested_loop_break : Bool :=
    String.beq (agree (String.concat "var n = 0; var i = 0; while (i < 3) { var j = 0; "
        "while (j < 3) { j = j + 1; if (j === 2) break; n = n + 1; } i = i + 1; } n")) "agree"

/// A break out of a nested block skips the block's leave_block; the unwind
/// restores the mark's env, so the block's `let` must NOT be readable after.
#[test]
def agree_break_restores_env : Bool :=
    String.beq (agree "var i = 0; while (true) { { let y = 7; i = i + 1; break; } } y") "agree"

/// A callee that returns from inside its own loop must not leave a stale
/// mark for the caller's break -- the frame saves and restores marks.
#[test]
def agree_return_inside_loop_then_break : Bool :=
    String.beq (agree (String.concat "function f() { var k = 0; while (true) { k = k + 1; return k; } } "
        "var i = 0; while (true) { f(); i = i + 1; if (i === 2) break; } i")) "agree"

// ─── refusal: what increment 2 still does not compile ───

#[test]
def fallback_labeled_break : Bool :=
    String.beq (agree "var i = 0; outer: while (true) { i = i + 1; break outer; } i") "uncompiled"

#[test]
def fallback_break_outside_loop : Bool := String.beq (agree "var i = 0; if (i === 0) break; i") "uncompiled"

#[test]
def fallback_switch : Bool := String.beq (agree "var x = 1; switch (x) { case 1: x = 2; } x") "uncompiled"
