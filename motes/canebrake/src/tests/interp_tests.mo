use canebrake::interp {
    cb_interp_script, CbExit, CbExit.value, CbExit.threw, CbExit.output, CbExit.out_of_fuel,
    CbExit.broke, cb_to_string,
}
use canebrake::pipeline {cb_compile_pure, CbProgram, CbProgram.script}
use canebrake::value {CbVal, CbVal.type_of}
use canebrake::string {CbStr, CbStr.to_units, cb_text_of_units}
use canebrake::coerce {cb_number_to_text}
use canebrake::error {CbError, CbError.message, CbErrorKind, CbErrorKind.name}
use canebrake::heap {CbStore}
use canebrake::realm {cb_get_prop}

/// Run `src` and answer what it PRINTED, or a marker naming the failure.
///
/// A marker rather than an `Option` because a failing test should say WHICH of the four
/// things happened: a compile failure, an engine bug, exhausted fuel and an uncaught throw
/// are four different bugs, and a test that answers `"false"` to all of them costs the
/// next reader an hour.
pub def out (src : String) : String :=
    match cb_compile_pure src {
        Result.err e => String.concat "compile: " (CbError.message e),
        Result.ok p => cb_out_of (cb_interp_script (CbProgram.script p) 500000i64),
    }

/// Run `src` and answer its completion value, rendered. An uncaught throw is
/// `"threw: <name>"`, so a test can assert on the CLASS of the failure.
pub def val (src : String) : String := val_with_fuel src 500000i64

/// `val` with an explicit fuel budget, for a program whose POINT is to run out.
pub def val_with_fuel (src : String) (fuel : I64) : String :=
    match cb_compile_pure src {
        Result.err e => String.concat "compile: " (CbError.message e),
        Result.ok p => cb_val_of (cb_interp_script (CbProgram.script p) fuel),
    }

def cb_out_of (e : CbExit) : String :=
    cb_out_of_if e (CbExit.out_of_fuel e)

def cb_out_of_if (e : CbExit) (fuel : Bool) : String :=
    if fuel then "fuel"
    else
        match CbExit.broke e {
            Option.some msg => String.concat "broken: " msg,
            Option.none =>
                match CbExit.threw e {
                    Option.some _ => String.concat (CbExit.output e) "threw",
                    Option.none => CbExit.output e,
                },
        }

def cb_val_of (e : CbExit) : String :=
    cb_val_of_if e (CbExit.out_of_fuel e)

def cb_val_of_if (e : CbExit) (fuel : Bool) : String :=
    if fuel then "fuel"
    else
        match CbExit.broke e {
            Option.some msg => String.concat "broken: " msg,
            Option.none =>
                match CbExit.threw e {
                    // The value is read against the exit's OWN store: a handle is an index
                    // into one store, so looking it up in a freshly built realm found no
                    // object at all and every name answered `undefined`.
                    Option.some v => String.concat "threw: " (cb_error_name v (CbExit.store e)),
                    Option.none => cb_exit_text e,
                },
        }

/// A value as text: a number through ECMAScript's `ToString`, a string as itself, and
/// anything else as its `typeof` (`"boolean"`, `"undefined"`, `"object"`).
def cb_exit_text (e : CbExit) : String :=
    cb_exit_text_of e (CbExit.value e)

def cb_exit_text_of (e : CbExit) (v : CbVal) : String :=
    match v {
        CbVal.cb_number n => cb_number_to_text n,
        CbVal.cb_str s => cb_text_of_units (CbStr.to_units s),
        _ => CbVal.type_of v,
    }

/// A thrown value's `name`, reached the way a program would: `thrown.name`.
///
/// The value is an ERROR OBJECT whose prototype carries `name` (`realm.mo` installs it on
/// each error prototype), so this reads the property through a realm rather than guessing
/// from the constructor. An earlier version answered the literal `"Error"` for every
/// object, which made all five `"threw: Error"` assertions in this file VACUOUS -- they
/// would have passed for a `TypeError`, a `ReferenceError`, or any object at all. The
/// `err_*` tests now name the class they mean, so this def is what lets them fail.
///
/// The STORE is a parameter, and that is load-bearing rather than tidy: a `CbVal` object
/// carries a handle that indexes one store, so rebuilding a realm and looking the handle up
/// there finds nothing and answers `undefined` for every name. `CbExit.store` is the store
/// the program actually ran in.
def cb_error_name (v : CbVal) (s : CbStore) : String :=
    cb_error_name_at v s (cb_val_id v)

/// The handle of an object value, or `-1`. Split out so `cb_error_name_at` takes it as a
/// PARAMETER: a match-arm binder is affine, and `v` is read again for its `shape`.
def cb_val_id (v : CbVal) : I64 :=
    match v {
        CbVal.cb_obj id shape =>
            let _sh : I64 := shape in
            id,
        _ => -1i64,
    }

def cb_error_name_at (v : CbVal) (s : CbStore) (id : I64) : String :=
    cb_error_name_if v s id (I64.lt id 0i64)

/// A non-object throws a primitive, whose "name" is its `typeof`.
def cb_error_name_if (v : CbVal) (s : CbStore) (id : I64) (not_obj : Bool) : String :=
    if not_obj then CbVal.type_of v else cb_err_named s id

/// The `name` property through the prototype chain, in the store the value belongs to.
def cb_err_named (s : CbStore) (id : I64) : String :=
    cb_val_text (cb_get_prop s id "name")

/// A property value as text: a string by content, anything else by `typeof` (`undefined`
/// when the prototype chain had no `name`, which is itself the signal a test wants).
def cb_val_text (v : CbVal) : String :=
    match v {
        CbVal.cb_str s => cb_text_of_units (CbStr.to_units s),
        _ => CbVal.type_of v,
    }

/// The compile stage's answer for `src`: `"ok"` if it compiled, otherwise the kind and
/// message of the refusal.
///
/// The Phase-2b constructs (`for`, labelled statements, `new`) are not interpreter
/// questions at all: the PARSER refuses them by name, with exit code 7. Their tests
/// assert that refusal rather than a result, so flipping one on in Phase 2b turns the
/// assertion red and forces the real test to be written.
pub def refuse (src : String) : String :=
    match cb_compile_pure src {
        Result.ok _ => "ok",
        Result.err e => cb_refusal_text e,
    }

def cb_refusal_text (e : CbError) : String :=
    String.concat (CbErrorKind.name (CbError.kind e)) (String.concat ": " (CbError.message e))

/// Is `src` refused as an unsupported (not a malformed) program, naming `what`?
pub def refuses (src : String) (what : String) : Bool :=
    String.beq (refuse src)
        (String.concat "unsupported: " (String.concat what
            " is not supported yet (planned for a later phase)"))

// ─── arithmetic ───

#[test]
def arith_add : Bool := String.beq (val "1 + 2") "3"

#[test]
def arith_precedence : Bool := String.beq (val "1 + 2 * 3") "7"

#[test]
def arith_parens : Bool := String.beq (val "(1 + 2) * 3") "9"

#[test]
def arith_unary_minus : Bool := String.beq (val "-1 + 2") "1"

#[test]
def arith_div_is_float : Bool := String.beq (val "7 / 2") "3.5"

#[test]
def arith_mod_keeps_dividend_sign : Bool := String.beq (val "-1 % 3") "-1"

#[test]
def arith_exp : Bool := String.beq (val "2 ** 10") "1024"

#[test]
def arith_shift_left_wraps_32 : Bool := String.beq (val "1 << 31") "-2147483648"

#[test]
def arith_shift_right_is_arithmetic : Bool := String.beq (val "-8 >> 1") "-4"

#[test]
def arith_unsigned_shift : Bool := String.beq (val "-1 >>> 0") "4294967295"

#[test]
def arith_bitand : Bool := String.beq (val "12 & 10") "8"

#[test]
def arith_bitnot : Bool := String.beq (val "~5") "-6"

#[test]
def arith_nan_is_not_itself : Bool := String.beq (val "NaN === NaN ? 1 : 2") "2"

#[test]
def arith_zero_division : Bool := String.beq (val "1 / 0") "Infinity"

#[test]
def arith_minus_zero_prints_zero : Bool := String.beq (val "-0") "0"

// ─── strings ───

#[test]
def str_concat : Bool := String.beq (val "\"a\" + \"b\"") "ab"

#[test]
def str_plus_number : Bool := String.beq (val "\"a\" + 1") "a1"

#[test]
def str_number_plus_string : Bool := String.beq (val "1 + \"2\"") "12"

#[test]
def str_number_plus_number_is_numeric : Bool := String.beq (val "1 + 2") "3"

#[test]
def str_truthiness_of_empty : Bool := String.beq (val "(\"\") ? 1 : 2") "2"

#[test]
def str_truthiness_of_zero_string : Bool := String.beq (val "(\"0\") ? 1 : 2") "1"

#[test]
def str_compare_by_units : Bool := String.beq (val "\"ab\" < \"abc\" ? 1 : 2") "1"

#[test]
def str_length : Bool := String.beq (val "\"abc\".length") "3"

#[test]
def str_index : Bool := String.beq (val "\"abc\"[1]") "b"

#[test]
def str_index_out_of_range : Bool := String.beq (val "typeof \"abc\"[9]") "undefined"

#[test]
def str_char_at : Bool := String.beq (val "\"abc\".charAt(0)") "a"

#[test]
def str_slice : Bool := String.beq (val "\"abcdef\".slice(1, 3)") "bc"

#[test]
def str_slice_negative : Bool := String.beq (val "\"abcdef\".slice(-2)") "ef"

#[test]
def str_to_upper_case : Bool := String.beq (val "\"abC\".toUpperCase()") "ABC"

#[test]
def str_to_lower_case : Bool := String.beq (val "\"aBc\".toLowerCase()") "abc"

#[test]
def str_index_of : Bool := String.beq (val "\"abcabc\".indexOf(\"ca\")") "2"

#[test]
def str_index_of_missing : Bool := String.beq (val "\"abc\".indexOf(\"z\")") "-1"

#[test]
def str_of_number : Bool := String.beq (val "String(123)") "123"

#[test]
def str_of_true : Bool := String.beq (val "String(true)") "true"

#[test]
def str_to_number : Bool := String.beq (val "Number(\" 12 \")") "12"

#[test]
def str_to_number_bad : Bool := String.beq (val "Number(\"12px\")") "NaN"

#[test]
def str_parse_int_hex : Bool := String.beq (val "parseInt(\"0x10\")") "16"

#[test]
def str_parse_int_stops : Bool := String.beq (val "parseInt(\"12px\")") "12"

#[test]
def str_is_nan_converts : Bool := String.beq (val "isNaN(\"x\") ? 1 : 2") "1"

// ─── objects ───

#[test]
def obj_literal_read : Bool := String.beq (val "var o = { a: 1 }; o.a") "1"

#[test]
def obj_literal_write : Bool := String.beq (val "var o = {}; o.a = 2; o.a") "2"

#[test]
def obj_literal_missing : Bool := String.beq (val "typeof ({}).nope") "undefined"

#[test]
def obj_identity_is_shared : Bool :=
    String.beq (val "var a = {}; var b = a; a.x = 1; b.x") "1"

#[test]
def obj_computed_key : Bool := String.beq (val "var o = { [\"k\"]: 3 }; o.k") "3"

#[test]
def obj_delete : Bool := String.beq (val "var o = { a: 1 }; delete o.a; typeof o.a") "undefined"

#[test]
def obj_in_operator : Bool := String.beq (val "var o = { a: 1 }; (\"a\" in o) ? 1 : 2") "1"

#[test]
def obj_to_string : Bool := String.beq (val "String({})") "[object Object]"

#[test]
def obj_null_member_read_throws : Bool :=
    String.beq (val "var o = null; o.a") "threw: TypeError"

#[test]
def obj_array_literal : Bool := String.beq (val "[1, 2, 3].length") "3"

#[test]
def obj_array_index : Bool := String.beq (val "[1, 2, 3][1]") "2"

#[test]
def obj_array_join : Bool := String.beq (val "[1, 2, 3].join(\"-\")") "1-2-3"

#[test]
def obj_array_join_nullish : Bool := String.beq (val "[null, 1].join(\",\")") ",1"

#[test]
def obj_array_push : Bool := String.beq (val "var a = []; a.push(1); a.length") "1"

#[test]
def obj_array_pop : Bool := String.beq (val "var a = [1, 2]; a.pop()") "2"

#[test]
def obj_array_index_of : Bool := String.beq (val "[1, 2, 3].indexOf(2)") "1"

#[test]
def obj_array_to_string : Bool := String.beq (val "String([1, 2])") "1,2"

#[test]
def obj_instanceof_array : Bool := String.beq (val "[] instanceof Array ? 1 : 2") "1"

// ─── coercion ───

#[test]
def coerce_null_plus_one : Bool := String.beq (val "null + 1") "1"

#[test]
def coerce_true_plus_true : Bool := String.beq (val "true + true") "2"

#[test]
def coerce_string_times_string : Bool := String.beq (val "\"5\" * \"2\"") "10"

#[test]
def coerce_array_plus_object : Bool := String.beq (val "[] + {}") "[object Object]"

#[test]
def coerce_loose_null_undefined : Bool := String.beq (val "null == undefined ? 1 : 2") "1"

#[test]
def coerce_strict_null_undefined : Bool := String.beq (val "null === undefined ? 1 : 2") "2"

#[test]
def coerce_loose_string_number : Bool := String.beq (val "\"1\" == 1 ? 1 : 2") "1"

#[test]
def coerce_nullish_operator : Bool := String.beq (val "0 ?? 1") "0"

#[test]
def coerce_or_operator : Bool := String.beq (val "0 || 1") "1"

#[test]
def coerce_and_operator : Bool := String.beq (val "1 && 2") "2"

#[test]
def coerce_typeof_null : Bool := String.beq (val "typeof null") "object"

#[test]
def coerce_typeof_undefined : Bool := String.beq (val "typeof undefined") "undefined"

#[test]
def coerce_typeof_function : Bool := String.beq (val "typeof function () {}") "function"

#[test]
def coerce_typeof_missing_does_not_throw : Bool :=
    String.beq (val "typeof notDeclaredAnywhere") "undefined"

// ─── variables and control flow ───

#[test]
def var_hoisting_value : Bool := String.beq (val "hoisted; var hoisted = 1; hoisted") "1"

#[test]
def var_is_undefined_before_init : Bool :=
    String.beq (out "var x = 1; console.log(x); var x;") "1\n"

#[test]
def let_tdz_is_reference_error : Bool := String.beq (val "let y = y") "threw: ReferenceError"

#[test]
def const_value : Bool := String.beq (val "const k = 4; k") "4"

#[test]
def if_else_branch : Bool := String.beq (val "if (0) 1; else 2") "2"

#[test]
def while_loop_counts : Bool :=
    String.beq (val "var i = 0; var n = 0; while (i < 5) { n = n + i; i = i + 1; } n") "10"

#[test]
def do_while_runs_once : Bool :=
    String.beq (val "var n = 0; do { n = n + 1; } while (0); n") "1"

#[test]
def break_leaves_loop : Bool :=
    String.beq (val "var n = 0; while (1) { n = n + 1; if (n === 3) break; } n") "3"

/// `continue` in a `while` head is a Phase-3 construct; the `for` form that used to be
/// tested here needs Phase 2b's grammar, so the `while` spelling carries the assertion.
#[test]
def continue_skips_rest : Bool :=
    String.beq (val "var n = 0; var i = 0; while (i < 5) { i = i + 1; if (i === 3) continue; n = n + 1; } n") "4"

// ─── `for`, all three forms (Phase 2b), and labelled statements ───
//
// These replaced the `*_is_refused_by_name` pins when the grammar landed, as the plan
// requires: each refusal test went red, and a behavioural one took its place.

#[test]
def for_counts_to_three : Bool :=
    String.beq (val "var n = 0; for (var i = 0; i < 3; i = i + 1) { n = n + 1; } n") "3"

/// An empty head with a `break`, which is the form that exercises the optional `test`
/// and `update` positions at once.
#[test]
def for_empty_head_breaks : Bool :=
    String.beq (val "var n = 0; for (;;) { n = n + 1; if (n === 3) break; } n") "3"

/// The initialiser and update are optional independently: `for (; i < 2; )`.
#[test]
def for_optional_positions : Bool :=
    String.beq (val "var n = 0; var i = 0; for (; i < 2; ) { n = n + 1; i = i + 1; } n") "2"

/// `continue` runs the UPDATE, not just the next test -- the classic `for` subtlety that
/// distinguishes it from a `while` loop.
#[test]
def for_continue_runs_the_update : Bool :=
    String.beq (val "var n = 0; for (var i = 0; i < 5; i = i + 1) { if (i === 3) continue; n = n + 1; } n") "4"

/// Two declarators in one head.
#[test]
def for_two_declarators : Bool :=
    String.beq (val "var n = 0; for (var i = 0, j = 3; i < j; i = i + 1) { n = n + 1; } n") "3"

/// A `var` head binding is visible AFTER the loop, which is what makes `var` `var`.
#[test]
def for_var_head_leaks_after_the_loop : Bool :=
    String.beq (val "for (var i = 0; i < 3; i = i + 1) { } i") "3"

// ─── `for..in` and `for..of` ───

/// `for..in` walks the object's OWN keys in insertion order. The assertion is the
/// concatenation, not a count: the key-list helper was a stub returning nothing, and a
/// count would have passed against it.
#[test]
def for_in_walks_keys_in_order : Bool :=
    String.beq (val "var o = {}; o.a = 1; o.b = 2; var s = ''; for (var k in o) { s = s + k; } s") "ab"

/// The bare (undeclared) target form: `for (k in o)` assigns to an existing binding.
#[test]
def for_in_without_a_declaration : Bool :=
    String.beq (val "var o = {}; o.x = 1; var k = ''; for (k in o) { } k") "x"

/// An empty object iterates zero times rather than failing.
#[test]
def for_in_over_empty_object_runs_zero_times : Bool :=
    String.beq (val "var n = 0; var o = {}; for (var k in o) { n = n + 1; } n") "0"

/// A non-object has no keys: `for (k in 1)` is a no-op, not a throw.
#[test]
def for_in_over_a_number_runs_zero_times : Bool :=
    String.beq (val "var n = 0; for (var k in 1) { n = n + 1; } n") "0"

#[test]
def for_of_over_an_array : Bool :=
    String.beq (val "var s = ''; for (var v of [1, 2, 3]) { s = s + v; } s") "123"

/// A string iterates by CODE POINT, which is why `String.prototype[Symbol.iterator]` is
/// not a unit walk. `'ab'` cannot tell the two apart -- an astral scalar is the case that
/// does, and `for_of_over_an_astral_character_is_one_value` is that case.
#[test]
def for_of_over_a_string : Bool :=
    String.beq (val "var s = ''; for (var c of 'ab') { s = s + c; } s") "ab"

/// Two UTF-16 units, ONE value: `😀` is U+1F600, and the iterator yields code points.
///
/// Counting units would answer 2 and hand the body two lone surrogates. The length is
/// appended so a wrong count is visible even if the concatenation happened to match.
#[test]
def for_of_over_an_astral_character_is_one_value : Bool :=
    String.beq (val "var n = 0; for (var c of '😀') { n = n + 1; } n") "1"

#[test]
def for_of_continue : Bool :=
    String.beq (val "var s = ''; for (var c of 'abc') { if (c === 'b') continue; s = s + c; } s") "ac"

#[test]
def for_of_break : Bool :=
    String.beq (val "var s = ''; for (var v of [1, 2, 3]) { if (v === 2) break; s = s + v; } s") "1"

/// `of` is contextual, so a variable may be called `of` and the head `for (of of of)`
/// binds the variable named `of` over the array named `of`.
#[test]
def for_of_binds_a_variable_named_of : Bool :=
    String.beq (val "var of = [7, 8]; var t = ''; for (of of of) { t = t + of; } t") "78"

// ─── labelled statements ───

/// `break outer` leaves BOTH loops: the label's statement is the whole outer loop.
///
/// `n` is 1, not 3: the inner loop breaks on its first iteration, and the label takes
/// the outer loop with it, so the outer body runs exactly once.
#[test]
def labelled_break_leaves_both_loops : Bool :=
    let src : String :=
        "var n = 0; outer: for (var i = 0; i < 3; i = i + 1) {
            for (var j = 0; j < 3; j = j + 1) { if (j === 1) break outer; n = n + 1; } } n" in
    String.beq (val src) "1"

/// `continue outer` runs the OUTER update and restarts the outer test, so the inner
/// counter resets each time and the inner body contributes exactly once per outer pass.
///
/// `n` is 3, not 6: only the `j === 0` iteration reaches the increment.
#[test]
def labelled_continue_restarts_the_outer_loop : Bool :=
    let src : String :=
        "var n = 0; outer: for (var i = 0; i < 3; i = i + 1) {
            for (var j = 0; j < 3; j = j + 1) { if (j === 1) continue outer; n = n + 1; } } n" in
    String.beq (val src) "3"

/// A label may prefix a block, which is legal JavaScript and the reason the label
/// parser must not restrict its body to a loop.
#[test]
def labelled_block : Bool :=
    String.beq (val "var n = 0; outer: { n = n + 1; break outer; n = n + 100; } n") "1"

/// A labelled `while` tests BEFORE its body runs, exactly like an unlabelled one.
///
/// `while (1)` with an immediate `break` cannot tell the two orders apart, which is why the
/// bug this pins survived a test written in that shape. A FALSE test can: an engine that
/// runs the body first answers 1, and node answers 0.
#[test]
def labelled_while : Bool :=
    String.beq (val "var n = 0; outer: while (1) { n = n + 1; break outer; } n") "1"

/// The case that catches a body-before-test `while`.
#[test]
def a_labelled_while_with_a_false_test_runs_the_body_zero_times : Bool :=
    String.beq (val "var n = 0; outer: while (false) { n = n + 1; } n") "0"

#[test]
def switch_falls_through : Bool :=
    String.beq (val "var n = 0; switch (1) { case 1: n = n + 1; case 2: n = n + 10; break; case 3: n = 100; } n") "11"

#[test]
def switch_default : Bool :=
    String.beq (val "var n = 0; switch (9) { case 1: n = 1; break; default: n = 42; } n") "42"

#[test]
def switch_break_stops : Bool :=
    String.beq (val "var n = 0; switch (1) { case 1: n = 1; break; case 2: n = 2; } n") "1"

/// An unlabelled `break` leaves the loop, which is the part Phase 3 owns; the labelled
/// form needs Phase 2b's label grammar and is asserted as a refusal above.
#[test]
def labeled_break_leaves : Bool :=
    String.beq (val "var n = 0; while (1) { n = n + 1; break; } n") "1"

#[test]
def ternary_evaluates_one_side : Bool :=
    String.beq (out "var n = 0; var v = 1 ? 1 : (n = 99); console.log(n);") "0\n"

// ─── functions and closures ───

#[test]
def fn_declaration_call : Bool := String.beq (val "function f() { return 7; } f()") "7"

#[test]
def fn_hoisted_call : Bool := String.beq (val "f(); function f() {} 1") "1"

#[test]
def fn_params : Bool := String.beq (val "function add(a, b) { return a + b; } add(2, 3)") "5"

#[test]
def fn_missing_arg_is_undefined : Bool :=
    String.beq (val "function f(a) { return typeof a; } f()") "undefined"

#[test]
def fn_expression : Bool := String.beq (val "var f = function () { return 5; }; f()") "5"

#[test]
def fn_named_expression_recurses : Bool :=
    String.beq (val "var f = function g(n) { return n <= 0 ? 0 : 1 + g(n - 1); }; f(4)") "4"

#[test]
def fn_recursion_fib : Bool :=
    String.beq (val "function fib(n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); } fib(10)") "55"

#[test]
def closure_captures : Bool :=
    String.beq (val "function make() { var n = 5; return function () { return n; }; } make()()") "5"

#[test]
def closure_sees_update : Bool :=
    String.beq (val "function make() { var n = 0; var f = function () { n = n + 1; return n; }; f(); return f(); } make()") "2"

#[test]
def closure_two_instances : Bool :=
    String.beq (val "function mk() { var n = 0; return function () { n = n + 1; return n; }; } var a = mk(); a(); a(); var b = mk(); b(); b()") "2"

#[test]
def arrow_expression_body : Bool := String.beq (val "var f = (x) => x * 2; f(21)") "42"

#[test]
def arrow_empty_params : Bool := String.beq (val "var f = () => 3; f()") "3"

#[test]
def arrow_block_body : Bool := String.beq (val "var f = (x) => { return x + 1; }; f(1)") "2"

#[test]
def arrow_captures_this : Bool :=
    String.beq (val "var o = { v: 9, get: function () { return (() => this.v)(); } }; o.get()") "9"

#[test]
def fn_this_is_receiver : Bool :=
    String.beq (val "var o = { v: 4, get: function () { return this.v; } }; o.get()") "4"

#[test]
def fn_default_param : Bool :=
    String.beq (val "function f(a) { return a === undefined ? 1 : a; } f()") "1"

#[test]
def fn_expression_name_property : Bool :=
    String.beq (val "var f = function named() {}; f.name") "named"

#[test]
def fn_length_property : Bool :=
    String.beq (val "function f(a, b) {} f.length") "2"

// ─── default and rest parameters (Phase 2b) ───

/// The default runs only for `undefined`: a missing argument and an explicit
/// `undefined` take it, while any other value -- `null` included -- does not.
#[test]
def fn_default_runs_for_undefined : Bool :=
    Bool.and (String.beq (val "function f(a = 1) { return a; } f()") "1")
        (Bool.and (String.beq (val "function f(a = 1) { return a; } f(undefined)") "1")
            (String.beq (val "function f(a = 1) { return a; } f(5)") "5"))

#[test]
def fn_default_sees_earlier_params : Bool :=
    String.beq (val "function f(a, b = a + 1) { return b; } f(1)") "2"

#[test]
def fn_default_in_arrow : Bool :=
    String.beq (val "var f = (a = 2) => a; f()") "2"

/// The rest parameter collects every remaining argument into an array, and an
/// empty remainder is an EMPTY array rather than `[undefined]`.
#[test]
def fn_rest_collects_remaining : Bool :=
    Bool.and (String.beq (val "function f(...xs) { return xs.length; } f(1, 2, 3)") "3")
        (Bool.and (String.beq (val "function f(...xs) { return xs.length; } f()") "0")
            (String.beq (val "function f(a, ...xs) { return a + xs.length; } f(1, 2, 3)") "3"))

#[test]
def fn_rest_in_arrow : Bool :=
    String.beq (val "var f = (...xs) => xs.length; f(1, 2)") "2"

/// `length` counts the parameters before the first default or rest marker.
#[test]
def fn_length_stops_at_default_and_rest : Bool :=
    Bool.and (String.beq (val "function f(a, b = 1, ...c) {} f.length") "1")
        (String.beq (val "function f(a, b) {} f.length") "2")

// ─── template literals (Phase 2b) ───

#[test]
def tmpl_splices_values : Bool :=
    Bool.and (String.beq (val "`a${1}b${2}c`") "a1b2c")
        (Bool.and (String.beq (val "`${1 + 1}`") "2")
            (String.beq (val "var x = \"Q\"; `a${x}b`") "aQb"))

/// A substitution is ToString'd, so a number formats the way String(n) does.
#[test]
def tmpl_tostring_of_number : Bool :=
    String.beq (val "`${1.5}`") "1.5"

/// Templates nest: the inner substitution is evaluated in the outer one's place.
#[test]
def tmpl_nested : Bool :=
    String.beq (val "`a${`b${1}c`}d`") "ab1cd"

/// The splice works on code units, so a lone surrogate in a string value
/// survives: laundering it through text would replace it with U+FFFD and the
/// equality would fail. (A boolean completion renders as its `typeof` under
/// `val`, so the assertion goes through the conditional idiom.)
#[test]
def tmpl_preserves_lone_surrogates : Bool :=
    String.beq (val "var s = \"\\uD800\"; `${s}` === s ? 1 : 2") "1"

/// A tagged template calls the tag with the cooked-quasis array first and the
/// substitution values after it.
#[test]
def tmpl_tagged_call : Bool :=
    Bool.and (String.beq (val "function t(s, v) { return s[0] + v + s[1]; } t`a${1}b`") "a1b")
        (Bool.and (String.beq (val "function t(s) { return s[0] + s.length; } t`a${1}b`") "a2")
            (String.beq (val "function t(s) { return s[0]; } t`abc`") "abc"))

/// A newline before the backtick does not break the tagged template -- Node
/// reads `tag\n`abc`` as one expression, and so do we.
#[test]
def tmpl_tagged_across_a_newline : Bool :=
    String.beq (val "function t(s) { return s[0]; } var r = t\n`xy`; r") "xy"

// ─── optional chaining (Phase 2b) ───

/// `?.` answers undefined for a nullish receiver instead of throwing, and
/// reads normally otherwise. The control case -- the same read WITHOUT `?.`
/// -- still throws, which is what makes the first assertion mean something.
#[test]
def opt_member_short_circuits : Bool :=
    Bool.and (String.beq (val "var a = null; a?.b") "undefined")
        (Bool.and (String.beq (val "var a = {b: 1}; a?.b") "1")
            (String.beq (val "var a = null; a.b") "threw: TypeError"))

/// The short-circuit propagates outward through the rest of the SAME chain:
/// `a?.b.c` never reads `.c` of undefined, and `a?.b()` never calls.
#[test]
def opt_short_circuit_propagates : Bool :=
    Bool.and (String.beq (val "var a = null; a?.b.c") "undefined")
        (Bool.and (String.beq (val "var a = null; a?.b.c.d") "undefined")
            (String.beq (val "var a = null; a?.b()") "undefined"))

/// The call's own `?.` short-circuits on a nullish callee or method. The
/// contrast case is load-bearing: `o?.m()` with a non-nullish `o` reads the
/// member and then calls undefined, which THROWS -- the `?.` there is on the
/// member, not the call -- while `o?.m?.()` short-circuits at the call.
#[test]
def opt_call_short_circuits : Bool :=
    Bool.and (String.beq (val "var f = null; f?.()") "undefined")
        (Bool.and (String.beq (val "var o = {m: null}; o.m?.()") "undefined")
            (Bool.and (String.beq (val "var o = {}; o?.m()") "threw: TypeError")
                (String.beq (val "var o = {}; o?.m?.()") "undefined")))

/// A short-circuited chain evaluates NEITHER the key nor the arguments --
/// the side effect counter stays at zero, which is the observable difference
/// from evaluating them and discarding the result.
#[test]
def opt_short_circuit_skips_evaluation : Bool :=
    Bool.and (String.beq (val "var n = 0; function g() { n = n + 1; return 1; } var a = null; a?.[g()]; n") "0")
        (String.beq (val "var n = 0; function g() { n = n + 1; return 1; } var a = null; a?.b(g()); n") "0")

/// Parentheses END the chain: `(a?.b)()` evaluates the group (short-circuit
/// discarded) and then calls undefined, which throws -- the spec's rule, and
/// the reason the flag is threaded rather than inferred from the value.
#[test]
def opt_parentheses_end_the_chain : Bool :=
    String.beq (val "var a = null; (a?.b)()") "threw: TypeError"

/// `delete` through a short-circuited chain answers true.
#[test]
def opt_delete_short_circuits_to_true : Bool :=
    String.beq (val "var a = null; delete a?.b ? 1 : 2") "1"

// ─── prototypes and the realm ───

#[test]
def proto_object_has_property : Bool :=
    String.beq (val "({ a: 1 }).hasOwnProperty(\"a\") ? 1 : 2") "1"

#[test]
def proto_has_own_false_for_missing : Bool :=
    String.beq (val "({}).hasOwnProperty(\"a\") ? 1 : 2") "2"

#[test]
def proto_object_to_string : Bool :=
    String.beq (val "({}).toString()") "[object Object]"

#[test]
def proto_array_to_string : Bool :=
    String.beq (val "[1, 2].toString()") "1,2"

#[test]
def proto_inherited_method : Bool :=
    String.beq (val "var a = []; (\"push\" in a) ? 1 : 2") "1"

/// The Phase-2b constructs still refused by name are pinned here, so flipping one on
/// turns its assertion red and forces the real test to be written. `for`, labels,
/// default/rest parameters, template literals, `new`, classes and destructuring left
/// this list when their grammar landed; generators are still waiting.
#[test]
def a_generator_is_still_refused_by_name : Bool :=
    refuses "function* g() { }" "a generator"

// ─── destructuring ───

#[test]
def destruct_object_shorthand : Bool :=
    String.beq (val "var o = { a: 1, b: 2 }; var { a, b } = o; a + b") "3"

#[test]
def destruct_object_rename : Bool :=
    String.beq (val "var o = { a: 1 }; var { a : b } = o; b") "1"

#[test]
def destruct_object_nested : Bool :=
    String.beq (val "var o = { a: { b: 7 } }; var { a : { b } } = o; b") "7"

#[test]
def destruct_object_default : Bool :=
    String.beq (val "var o = { }; var { a = 5 } = o; a") "5"

#[test]
def destruct_object_default_skips_present : Bool :=
    String.beq (val "var o = { a: 0 }; var { a = 5 } = o; a") "0"

#[test]
def destruct_object_rest : Bool :=
    String.beq (val "var o = { a: 1, b: 2, c: 3 }; var { a, ...rest } = o; rest.b + rest.c") "5"

#[test]
def destruct_array_basic : Bool :=
    String.beq (val "var [a, b] = [1, 2]; a + b") "3"

#[test]
def destruct_array_hole : Bool :=
    String.beq (val "var [a, , b] = [1, 2, 3]; a + b") "4"

#[test]
def destruct_array_default : Bool :=
    String.beq (val "var [a = 9] = [ ]; a") "9"

#[test]
def destruct_array_rest : Bool :=
    String.beq (val "var [a, ...rest] = [1, 2, 3]; rest.length") "2"

#[test]
def destruct_array_nested : Bool :=
    String.beq (val "var [[a]] = [[7]]; a") "7"

#[test]
def destruct_param_object : Bool :=
    String.beq (val "function f({ a }) { return a; } f({ a: 3 })") "3"

#[test]
def destruct_param_array : Bool :=
    String.beq (val "function f([a, b]) { return a + b; } f([1, 2])") "3"

#[test]
def destruct_param_default : Bool :=
    String.beq (val "function f({ a } = { a: 4 }) { return a; } f()") "4"

#[test]
def destruct_catch_pattern : Bool :=
    String.beq (val "try { throw { message: 'boom' }; } catch ({ message }) { message }") "boom"

#[test]
def destruct_for_of_pattern : Bool :=
    String.beq (val "var out = 0; for (var [a, b] of [[1, 2], [3, 4]]) { out = out + a + b; } out") "10"

#[test]
def destruct_for_in_pattern : Bool :=
    // for..in binds the KEY, so the pattern reads index 0 of each key string.
    String.beq (val "var out = ''; for (var [c] in { x: 1, y: 2 }) { out = out + c; } out") "xy"

#[test]
def destruct_var_hoists_to_function_scope : Bool :=
    String.beq (val "function f() { { var { a } = { a: 5 }; } return a; } f()") "5"

#[test]
def destruct_null_source_throws : Bool :=
    String.beq (val "var { a } = null;") "threw: TypeError"

// ─── destructuring assignment (the cover grammar) ───

#[test]
def dassign_array_basic : Bool :=
    String.beq (val "var a = 0; var b = 0; [a, b] = [1, 2]; a + b") "3"

#[test]
def dassign_object_shorthand : Bool :=
    String.beq (val "var a = 0; var o = { a: 7 }; ({ a } = o); a") "7"

#[test]
def dassign_expression_value_is_the_rhs : Bool :=
    String.beq (val "var a = 0; var x = ([a] = [5]); x[0]") "5"

#[test]
def dassign_member_leaf : Bool :=
    String.beq (val "var o = { x: 0 }; [o.x] = [9]; o.x") "9"

#[test]
def dassign_member_leaf_computed : Bool :=
    String.beq (val "var o = { x: 0 }; var k = \"x\"; [o[k]] = [9]; o.x") "9"

#[test]
def dassign_object_rename_to_member : Bool :=
    String.beq (val "var o = { x: 0 }; ({ a : o.x } = { a: 4 }); o.x") "4"

#[test]
def dassign_array_hole : Bool :=
    String.beq (val "var a = 0; var b = 0; [a, , b] = [1, 2, 3]; a + b") "4"

#[test]
def dassign_array_default : Bool :=
    String.beq (val "var a = 0; [a = 9] = []; a") "9"

#[test]
def dassign_array_default_skips_present : Bool :=
    String.beq (val "var a = 0; [a = 9] = [1]; a") "1"

#[test]
def dassign_object_default : Bool :=
    String.beq (val "var a = 0; ({ a = 5 } = {}); a") "5"

#[test]
def dassign_array_rest : Bool :=
    String.beq (val "var a = 0; var rest = 0; [a, ...rest] = [1, 2, 3]; rest.length") "2"

#[test]
def dassign_object_rest : Bool :=
    String.beq (val "var a = 0; var rest = 0; ({ a, ...rest } = { a: 1, b: 2, c: 3 }); rest.b + rest.c") "5"

#[test]
def dassign_nested : Bool :=
    String.beq (val "var a = 0; var b = 0; [[a], { b }] = [[7], { b: 8 }]; a + b") "15"

#[test]
def dassign_existing_binding_not_global : Bool :=
    String.beq (val "function f() { var a = 1; [a] = [2]; return a; } f()") "2"

/// An undeclared name takes exactly the route plain assignment takes --
/// cb_assign_name_write, sloppy global included. The engine's sloppy global
/// WRITE is not readable back (a pre-existing gap that `gg = 3; gg` shows
/// equally, recorded in the plan), so this pins PARITY with the plain form
/// rather than Node's answer.
#[test]
def dassign_undeclared_name_matches_plain_assignment : Bool :=
    String.beq (val "[gg] = [3]; gg") (val "gg = 3; gg")

#[test]
def dassign_null_source_throws : Bool :=
    String.beq (val "var a = 0; [a] = null;") "threw: TypeError"

#[test]
def dassign_undefined_source_throws : Bool :=
    String.beq (val "var a = 0; ({ a } = undefined);") "threw: TypeError"

#[test]
def dassign_member_on_null_throws : Bool :=
    String.beq (val "var o = null; [o.x] = [1];") "threw: TypeError"

#[test]
def dassign_rest_member_leaf : Bool :=
    String.beq (val "var o = { r: 0 }; [a, ...o.r] = [1, 2, 3]; o.r.length") "2"

// ─── class ───

#[test]
def class_declaration_binds_a_function : Bool :=
    String.beq (val "class C { } typeof C") "function"

#[test]
def class_constructor_runs_on_new : Bool :=
    String.beq (val "class C { constructor() { this.x = 1; } } var o = new C(); o.x") "1"

#[test]
def class_constructor_takes_arguments : Bool :=
    String.beq (val "class C { constructor(x) { this.x = x; } } var o = new C(9); o.x") "9"

#[test]
def class_default_constructor_makes_an_object : Bool :=
    String.beq (val "class C { } var o = new C(); typeof o") "object"

#[test]
def class_method_is_reachable_through_the_prototype : Bool :=
    String.beq (val "class C { m() { return 7; } } var o = new C(); o.m()") "7"

#[test]
def class_method_this_is_the_instance : Bool :=
    // `get` followed by `(` names a METHOD called get -- the contextual keyword
    // only modifies when it introduces an element rather than naming one.
    String.beq (val "class C { constructor() { this.x = 3; } get() { return this.x; } } var o = new C(); o.get()") "3"

#[test]
def class_methods_live_on_the_constructor_prototype : Bool :=
    String.beq (val "class C { m() { return 1; } } C.prototype.m = function () { return 2; }; var o = new C(); o.m()") "2"

#[test]
def class_inner_name_is_bound_in_methods : Bool :=
    String.beq (val "class C { m() { return typeof C; } } var o = new C(); o.m()") "function"

#[test]
def class_expression_anonymous : Bool :=
    String.beq (val "var C = class { m() { return 5; } }; var o = new C(); o.m()") "5"

#[test]
def class_expression_named_binds_its_own_name : Bool :=
    String.beq (val "var D = class Inner { m() { return typeof Inner; } }; var o = new D(); o.m()") "function"

#[test]
def class_instanceof_uses_the_prototype : Bool :=
    String.beq (val "class C { } var o = new C(); String(o instanceof C)") "true"

#[test]
def class_read_before_declaration_throws : Bool :=
    // The hoisting pass declares the TDZ slot, so the read throws ReferenceError
    // rather than answering undefined -- the same shape a `let` read takes.
    String.beq (val "C; class C { }") "threw: ReferenceError"

#[test]
def class_method_is_not_a_constructor : Bool :=
    // The spec's MethodDefinition has no [[Construct]]: a method carries no
    // `.prototype` and `new` on it throws, where a plain function would construct.
    String.beq (val "class C { m() { return 1; } } var o = new C(); new o.m()") "threw: TypeError"

// ─── new ───

#[test]
def new_constructs_with_prototype : Bool :=
    String.beq (val "function F() { this.x = 1; } var o = new F(); o.x") "1"

#[test]
def new_without_parens : Bool :=
    String.beq (val "function F() { this.x = 3; } var o = new F; o.x") "3"

#[test]
def new_instanceof_uses_the_prototype : Bool :=
    // String() wraps the boolean: the completion-value renderer answers a
    // boolean's TYPEOF, not its text (cb_exit_text_of in this file).
    Bool.and (String.beq (val "function F() {} var o = new F(); String(o instanceof F)") "true")
        (String.beq (val "function F() {} function G() {} var o = new F(); String(o instanceof G)") "false")

#[test]
def new_prototype_property_is_shared : Bool :=
    String.beq (val "function F() {} F.prototype.y = 2; var o = new F(); o.y") "2"

#[test]
def new_prototype_constructor_back_reference : Bool :=
    // `===` on two function values is not identity-compared yet (cb_strict_equals_prim
    // answers false for every object -- object identity is a Phase 5 builtins gap),
    // so the back-reference is asserted through typeof rather than equality.
    String.beq (val "function F() {} typeof F.prototype.constructor") "function"

#[test]
def new_constructor_return_object_wins : Bool :=
    String.beq (val "function F() { return { z: 9 }; } var o = new F(); o.z") "9"

#[test]
def new_constructor_primitive_return_is_discarded : Bool :=
    String.beq (val "function F() { this.x = 1; return 5; } var o = new F(); o.x") "1"

#[test]
def new_builtin_error : Bool :=
    // `instanceof TypeError` walks to the error's own prototype. `instanceof Error`
    // is false here where the spec would make it true: the realm allocates its
    // prototype objects as SIBLINGS under one root (realm.mo's cb_alloc_all), so
    // TypeError.prototype's chain never reaches Error.prototype. That flat chain
    // is a pre-existing Phase 5 builtins gap, not something `new` changed.
    Bool.and (String.beq (val "var e = new TypeError('x'); e.name") "TypeError")
        (String.beq (val "var e = new TypeError('x'); String(e instanceof TypeError)") "true")

#[test]
def new_array_builtin : Bool :=
    String.beq (val "var a = new Array(1, 2); a.length") "2"

#[test]
def new_arrow_is_not_a_constructor : Bool :=
    String.beq (val "var f = () => 1; new f()") "threw: TypeError"

#[test]
def new_non_function_is_not_a_constructor : Bool :=
    String.beq (val "new 42()") "threw: TypeError"

#[test]
def new_member_callee : Bool :=
    String.beq (val "var ns = { F: function () { this.x = 7; } }; var o = new ns.F(); o.x") "7"

/// A template literal with NO substitution (`\`x\`) lexes as an ordinary string and
/// runs, which is correct — `\`x\`` IS the string `"x"`. One WITH a substitution used
/// to be refused by name; that pin was removed when the substitution grammar landed,
/// and the `tmpl_*` tests above are its behavioural replacement.
#[test]
def a_template_literal_without_a_substitution_is_a_string : Bool :=
    String.beq (val "`plain`") "plain"

/// `new` needs Phase 2b's grammar (the parser refuses it by name). What Phase 3 must
/// get right is the part underneath: calling the constructor builtin as a plain call
/// still produces an error OBJECT with the right prototype, which is what a feature
/// test reads when it does not use `new`.
#[test]
def proto_error_constructible : Bool :=
    Bool.and (String.beq (val "var e = TypeError(\"x\"); typeof e") "object")
        (String.beq (val "var e = TypeError(\"x\"); e.name") "TypeError")

#[test]
def proto_math_floor : Bool := String.beq (val "Math.floor(1.9)") "1"

#[test]
def proto_math_max : Bool := String.beq (val "Math.max(1, 5, 3)") "5"

#[test]
def proto_math_min_empty : Bool := String.beq (val "Math.min()") "Infinity"

#[test]
def proto_math_pow : Bool := String.beq (val "Math.pow(2, 8)") "256"

#[test]
def proto_number_to_fixed : Bool := String.beq (val "(1).toFixed(2)") "1.00"

#[test]
def proto_math_sign : Bool :=
    Bool.and (String.beq (val "Math.sign(-3)") "-1")
        (Bool.and (String.beq (val "Math.sign(2.5)") "1")
            (String.beq (val "Math.sign(0)") "0"))

/// `F64.cbrt` documents `-8` as exact; `27` is probed against node in the
/// differential fixture rather than asserted here, because a Newton iteration
/// is not owed a perfect cube.
#[test]
def proto_math_cbrt : Bool :=
    Bool.and (String.beq (val "Math.cbrt(-8)") "-2")
        (String.beq (val "Math.cbrt(0)") "0")

#[test]
def proto_math_hypot : Bool :=
    Bool.and (String.beq (val "Math.hypot(3, 4)") "5")
        (String.beq (val "Math.hypot()") "0")

#[test]
def proto_string_includes : Bool :=
    Bool.and (String.beq (val "\"abc\".includes(\"b\") ? 1 : 2") "1")
        (Bool.and (String.beq (val "\"abc\".includes(\"x\") ? 1 : 2") "2")
            (String.beq (val "\"abc\".includes(\"\") ? 1 : 2") "1"))

#[test]
def proto_string_starts_ends_with : Bool :=
    Bool.and (String.beq (val "\"abc\".startsWith(\"ab\") ? 1 : 2") "1")
        (Bool.and (String.beq (val "\"abc\".startsWith(\"bc\") ? 1 : 2") "2")
            (Bool.and (String.beq (val "\"abc\".endsWith(\"bc\") ? 1 : 2") "1")
                (String.beq (val "\"abc\".endsWith(\"ab\") ? 1 : 2") "2")))

/// Whitespace escapes (tab, newline) are exercised in the differential
/// fixture, where the JS source carries them naturally; a Monad string
/// literal would smuggle a RAW control character into the JS source.
#[test]
def proto_string_trim : Bool :=
    Bool.and (String.beq (val "\"  hi  \".trim()") "hi")
        (String.beq (val "\"   \".trim()") "")

#[test]
def proto_array_slice : Bool :=
    Bool.and (String.beq (val "[1, 2, 3].slice(1).toString()") "2,3")
        (Bool.and (String.beq (val "[1, 2, 3].slice(-2).toString()") "2,3")
            (Bool.and (String.beq (val "[1, 2, 3].slice(0, 2).toString()") "1,2")
                (String.beq (val "[1, 2, 3].slice(5).toString()") "")))

/// `includes` is SameValueZero, so NaN matches NaN where `indexOf`'s `===`
/// does not -- the pair of assertions pins the difference.
#[test]
def proto_array_includes : Bool :=
    Bool.and (String.beq (val "[1, 2, 3].includes(2) ? 1 : 2") "1")
        (Bool.and (String.beq (val "[1, 2, 3].includes(9) ? 1 : 2") "2")
            (Bool.and (String.beq (val "[NaN].includes(NaN) ? 1 : 2") "1")
                (String.beq (val "[NaN].indexOf(NaN)") "-1")))

#[test]
def proto_parse_float : Bool :=
    Bool.and (String.beq (val "parseFloat(\"3.14\")") "3.14")
        (Bool.and (String.beq (val "parseFloat(\"42px\")") "42")
            (Bool.and (String.beq (val "parseFloat(\"abc\")") "NaN")
                (String.beq (val "parseFloat(\"1e\")") "1")))

#[test]
def proto_parse_float_prefix_forms : Bool :=
    Bool.and (String.beq (val "parseFloat(\".5\")") "0.5")
        (Bool.and (String.beq (val "parseFloat(\"5.\")") "5")
            (Bool.and (String.beq (val "parseFloat(\"Infinity\")") "Infinity")
                (String.beq (val "parseFloat(\"0x10\")") "0")))

#[test]
def proto_char_code_at : Bool :=
    Bool.and (String.beq (val "\"abc\".charCodeAt(0)") "97")
        (Bool.and (String.beq (val "\"abc\".charCodeAt(9)") "NaN")
            (String.beq (val "\"abc\".charCodeAt()") "97"))

#[test]
def proto_string_split : Bool :=
    Bool.and (String.beq (val "\"a,b,c\".split(\",\").join(\"-\")") "a-b-c")
        (Bool.and (String.beq (val "\"abc\".split(\"\").join(\"-\")") "a-b-c")
            (Bool.and (String.beq (val "\"\".split(\"\").length") "0")
                (String.beq (val "\"a,b,c\".split(\",\", 2).join(\"-\")") "a-b")))

#[test]
def proto_string_substring : Bool :=
    Bool.and (String.beq (val "\"abcdef\".substring(1, 3)") "bc")
        (Bool.and (String.beq (val "\"abcdef\".substring(3, 1)") "bc")
            (Bool.and (String.beq (val "\"abcdef\".substring(-2)") "abcdef")
                (String.beq (val "\"abcdef\".substring(2)") "cdef")))

#[test]
def proto_array_concat : Bool :=
    Bool.and (String.beq (val "[1, 2].concat([3], 4).join(\"-\")") "1-2-3-4")
        (String.beq (val "[1].concat().join(\"-\")") "1")

#[test]
def proto_array_last_index_of : Bool :=
    Bool.and (String.beq (val "[1, 2, 1].lastIndexOf(1)") "2")
        (Bool.and (String.beq (val "[1, 2, 3].lastIndexOf(9)") "-1")
            (String.beq (val "[NaN].lastIndexOf(NaN)") "-1"))

#[test]
def proto_array_reverse : Bool :=
    Bool.and (String.beq (val "var a = [1, 2, 3]; a.reverse(); a.join(\"-\")") "3-2-1")
        (String.beq (val "[1, 2].reverse().join(\"-\")") "2-1")

// ─── errors ───

#[test]
def err_catch_binds : Bool :=
    String.beq (val "var m = \"\"; try { throw \"boom\"; } catch (e) { m = e; } m") "boom"

#[test]
def err_catch_skipped_when_normal : Bool :=
    String.beq (val "var n = 0; try { n = 1; } catch (e) { n = 2; } n") "1"

#[test]
def err_finally_always_runs : Bool :=
    String.beq (val "var n = 0; try { n = 1; } finally { n = n + 10; } n") "11"

#[test]
def err_finally_after_throw : Bool :=
    String.beq (val "var n = 0; try { try { throw 1; } finally { n = 2; } } catch (e) { n = n + 10; } n") "12"

#[test]
def err_finally_overrides_return : Bool :=
    String.beq (val "function f() { try { return 1; } finally { return 2; } } f()") "2"

#[test]
def err_rethrow_propagates : Bool :=
    String.beq (val "try { try { throw 1; } catch (e) { throw e; } } catch (e) { 7 }") "7"

#[test]
def err_catch_scope_does_not_leak : Bool :=
    String.beq (val "try { throw 1; } catch (e) {} typeof e") "undefined"

#[test]
def err_reference_error_on_missing : Bool := String.beq (val "missingName") "threw: ReferenceError"

#[test]
def err_call_non_function : Bool := String.beq (val "var n = 1; n()") "threw: TypeError"

#[test]
def err_reading_null_property : Bool := String.beq (val "null.x") "threw: TypeError"

// ─── output ───

#[test]
def out_one_line : Bool := String.beq (out "console.log(\"hi\");") "hi\n"

#[test]
def out_two_lines : Bool := String.beq (out "console.log(1); console.log(2);") "1\n2\n"

#[test]
def out_numbers_use_ecmascript_text : Bool :=
    String.beq (out "console.log(0.1 + 0.2);") "0.30000000000000004\n"

#[test]
def out_joins_arguments_with_space : Bool :=
    String.beq (out "console.log(1, \"a\", true);") "1 a true\n"

#[test]
def out_before_a_throw_is_kept : Bool :=
    String.beq (out "console.log(\"a\"); throw 1;") "a\nthrew"

// ─── fuel ───

/// `while (1) {}` with the ordinary fuel budget outlives the test driver's own time
/// limit, so the fuel test states the budget it wants. A smaller number still proves
/// the property (the loop is bounded by fuel, not by wall clock) and keeps the file
/// inside the driver's patience.
#[test]
def fuel_bounds_an_infinite_loop : Bool :=
    String.beq (val_with_fuel "while (1) {}" 2000i64) "fuel"

/// Every loop form spends fuel per ITERATION, so a condition that stays true cannot spin
/// for free -- including one whose body does nothing. MEASURED: this passes with the
/// per-statement spend removed from `cb_exec_stmt`, because `cb_exec_while` charges the
/// iteration itself; the def that actually bounds these is the loop form, not the
/// statement. Kept as the behavioural assertion either way: a change that made any of
/// these hang would be a regression regardless of which def was responsible.
#[test]
def fuel_is_spent_per_statement : Bool :=
    Bool.and (String.beq (val_with_fuel "while (1) { }" 5000i64) "fuel")
        (Bool.and (String.beq (val_with_fuel "while (true) { }" 5000i64) "fuel")
            (String.beq (val_with_fuel "var i=0; while (i < 1) { }" 5000i64) "fuel"))

/// A loop that terminates on its OWN is unaffected by the budget: 1000 iterations of a
/// counter finish without approaching it. This is the other side of the assertion above --
/// fuel must bound runaway work WITHOUT truncating ordinary work.
#[test]
def fuel_does_not_truncate_ordinary_loops : Bool :=
    Bool.and (String.beq (val_with_fuel "var n=0; while (n < 1000) { n = n + 1; } n" 500000i64) "1000")
        (String.beq (val_with_fuel "var n=0; while (n < 10000) { n = n + 1; } n" 500000i64) "10000")
