/// Phase 2's gate: every fixture parses to the RIGHT TREE or reports a positioned
/// error, and a corpus of truncated and mutated inputs never aborts.
///
/// Tree tests rather than kind-sequence tests, because a kind sequence cannot see a
/// precedence bug: `a + b * c` and `(a + b) * c` produce the same tokens.
use canebrake::ast {CbScript, CbStmt, CbStmtNode, CbExpr, CbExprNode, CbScript.render,
    CbStmt.render, CbExpr.render, CbBindKind}
use canebrake::error {CbError, CbError.exit_code, CbError.span, CbSpan}
use canebrake::lexer {cb_lex}
use canebrake::parse {cb_parse_tokens, cb_max_nest}
use canebrake::token {CbTok}

// ─── helpers ───

/// `src` parsed, or the error.
def parse_of (src : String) : Result CbError CbScript :=
    match cb_lex src {
        Result.err e => Result.err e,
        Result.ok toks => cb_parse_tokens toks,
    }

/// The program's render, or `!<error>`.
def tree (src : String) : String :=
    match parse_of src {
        Result.err e => String.concat "!" (CbError.render e),
        Result.ok s => CbScript.render s,
    }

/// Whether `src` renders exactly this, ignoring surrounding whitespace.
def is_tree (src : String) (want : String) : Bool :=
    String.beq (String.trim (tree src)) (String.trim want)

/// The FIRST statement's expression render, which is what a precedence test wants.
def expr_tree (src : String) : String :=
    match parse_of src {
        Result.err e => String.concat "!" (CbError.render e),
        Result.ok s => cb_first_expr s
    }

#[terminating]
def cb_first_expr (s : CbScript) : String :=
    cb_first_in (cb_body_of s)

def cb_body_of (s : CbScript) : List CbStmt :=
    match s {
        { body, .. } => body,
    }

#[terminating]
def cb_first_in (body : List CbStmt) : String :=
    match body {
        List.empty => "<none>",
        List.cons st rest => cb_first_of_stmt st,
    }

#[terminating]
def cb_first_of_stmt (st : CbStmt) : String :=
    match CbStmt.node st {
        CbStmtNode.st_expr e _ => CbExpr.render e,
        _ => "<not an expression>",
    }

/// Whether `src`'s first statement is this expression tree.
def is_expr (src : String) (want : String) : Bool :=
    String.beq (expr_tree src) want

/// Whether `src` parses.
def parses (src : String) : Bool :=
    match parse_of src {
        Result.err _ => false,
        Result.ok _ => true,
    }

/// The exit code a failure carries, 0 for success.
def code_of (src : String) : I64 :=
    match parse_of src {
        Result.err e => CbError.exit_code e,
        Result.ok _ => 0i64,
    }

/// A parse error (exit 3).
def is_parse_error (src : String) : Bool := I64.beq (code_of src) 3i64

/// A refusal of an unimplemented construct (exit 7).
def is_unsupported (src : String) : Bool := I64.beq (code_of src) 7i64

// ─── shapes ───

#[test]
def test_empty_program : Bool := parses ""

#[test]
def test_a_declaration : Bool :=
    is_tree "var x = 1;" "(var x=int 1 )"

#[test]
def test_two_statements : Bool :=
    is_tree "var x = 1; var y = 2;" "(var x=int 1 )\n(var y=int 2 )"

#[test]
def test_a_block : Bool := parses "{ }" && parses "{ a; }"

#[test]
def test_an_if_without_else : Bool :=
    is_tree "if (a) b;" "(if ident a expr ident b _)"

#[test]
def test_an_if_with_else : Bool :=
    is_tree "if (a) b; else c;" "(if ident a expr ident b expr ident c)"

#[test]
def test_an_else_if_chain : Bool :=
    is_tree "if (a) b; else if (c) d; else e;"
        "(if ident a expr ident b (if ident c expr ident d expr ident e))"

#[test]
def test_a_while : Bool :=
    is_tree "while (a) b;" "(while ident a expr ident b)"

#[test]
def test_a_do_while : Bool :=
    is_tree "do a; while (b);" "(do expr ident a ident b)"

#[test]
def test_a_switch : Bool :=
    parses "switch (x) { case 1: a(); break; default: b(); }"

#[test]
def test_a_try_with_catch : Bool :=
    parses "try { a(); } catch (e) { b(e); }"

#[test]
def test_a_try_with_finally : Bool :=
    parses "try { a(); } finally { b(); }"

#[test]
def test_throw_return_break_continue : Bool :=
    parses "function f() { if (a) return 1; throw e; }" &&
    parses "while (a) { break; continue; }" &&
    parses "while (a) { if (b) break; }"

#[test]
def test_a_function_declaration : Bool :=
    parses "function f(a, b) { return a; }" &&
    is_tree "function f() { }" "(func f [] )"

// ─── precedence and associativity: what a kind-only test cannot see ───

#[test]
def test_multiplication_binds_tighter_than_addition : Bool :=
    is_expr "a + b * c;" "(bin + ident a (bin * ident b ident c))"

#[test]
def test_parentheses_override_precedence : Bool :=
    is_expr "(a + b) * c;" "(bin * (paren (bin + ident a ident b)) ident c)"

/// `-` is left-associative: `a - b - c` is `(a - b) - c`.
#[test]
def test_subtraction_is_left_associative : Bool :=
    is_expr "a - b - c;" "(bin - (bin - ident a ident b) ident c)"

/// `**` is RIGHT-associative: the one operator whose recursion goes the other way.
#[test]
def test_exponent_is_right_associative : Bool :=
    is_expr "a ** b ** c;" "(bin ** ident a (bin ** ident b ident c))"

#[test]
def test_equality_is_looser_than_relational : Bool :=
    is_expr "a < b == c;" "(bin == (bin < ident a ident b) ident c)"

#[test]
def test_logical_and_binds_tighter_than_or : Bool :=
    is_expr "a || b && c;" "(log || ident a (log && ident b ident c))"

/// `??` may not mix with `||`/`&&` without parens: the spec makes it a SyntaxError so
/// the grouping cannot be silently wrong.
#[test]
def test_nullish_does_not_mix : Bool :=
    is_parse_error "a ?? b || c;" && is_parse_error "a && b ?? c;" &&
    parses "(a ?? b) || c;" && parses "a ?? (b || c);"

#[test]
def test_unary_binds_tighter_than_binary : Bool :=
    is_expr "-a * b;" "(bin * (un - ident a) ident b)"

#[test]
def test_a_conditional_sits_between_assignment_and_or : Bool :=
    is_expr "a || b ? c : d;" "(cond (log || ident a ident b) ident c ident d)"

#[test]
def test_assignment_nests_to_the_right : Bool :=
    is_expr "a = b = c;" "(assign = ident a (assign = ident b ident c))"

#[test]
def test_a_sequence_from_the_comma_operator : Bool :=
    is_expr "a, b, c;" "(seq ident a ident b ident c )"

#[test]
def test_a_comma_is_not_a_sequence_inside_a_call : Bool :=
    is_expr "f(a, b);" "(call ident f ident a ident b )"

// ─── member access and calls ───

#[test]
def test_dot_and_index_are_distinguished : Bool :=
    is_expr "a.b;" "(dot ident a ident b)" &&
    is_expr "a[b];" "(idx ident a ident b)"

#[test]
def test_a_chain_of_calls_and_members : Bool :=
    is_expr "a.b(c).d;" "(dot (call (dot ident a ident b) ident c ) ident d)"

#[test]
def test_a_keyword_is_a_legal_property_name : Bool :=
    is_expr "a.if;" "(dot ident a ident if)"

// ─── literals ───

#[test]
def test_literals : Bool :=
    is_expr "1;" "int 1" && is_expr "1.5;" "num 1.5" &&
    is_expr "null;" "null" && is_expr "true;" "true" && is_expr "'a';" "str"

#[test]
def test_an_array_literal : Bool :=
    is_expr "[a, b];" "(arr ident a ident b )"

#[test]
def test_an_object_literal : Bool :=
    is_expr "({a: 1});" "(paren (obj a:int 1 ))"

#[test]
def test_an_object_shorthand : Bool :=
    is_expr "({a});" "(paren (obj a:ident a sh ))"

// ─── ASI: the three rules ───

/// Rule 1: a newline before a token that cannot continue the statement inserts a
/// semicolon.
#[test]
def test_asi_splits_two_expressions : Bool :=
    is_tree "a\nb" "expr ident a\nexpr ident b"

/// The case a "skip whitespace then look for a newline" lexer gets WRONG: `a \n (b)` is
/// a CALL, because ASI never inserts where the grammar can continue.
#[test]
def test_asi_does_not_split_a_call : Bool :=
    is_expr "a\n(b);" "(call ident a ident b )"

/// Rule 1 applies before `}` with no newline at all.
#[test]
def test_asi_before_a_closing_brace : Bool :=
    parses "{ a }"

#[test]
def test_asi_at_end_of_input : Bool :=
    parses "a" && parses "var x = 1"

/// Rule 3: `return` takes no argument across a newline, so `return\n1` is `return;`
/// then `1`.
#[test]
def test_asi_return_ends_at_a_newline : Bool :=
    is_tree "function f() { return\n1 }" "(func f [] (return _) expr int 1 )"

#[test]
def test_asi_return_keeps_a_value_on_the_same_line : Bool :=
    is_tree "function f() { return 1 }" "(func f [] (return int 1) )"

/// The same rule with INDENTATION after the newline, which is what real code looks
/// like. A trivia loop that skips a space by clearing the newline flag parses this as
/// `return 1`, so the indented form is pinned separately from the flush one above.
#[test]
def test_asi_return_ends_at_an_indented_newline : Bool :=
    is_tree "function f() { return\n    1 }" "(func f [] (return _) expr int 1 )" &&
    is_tree "function f() { return\n  1 }" "(func f [] (return _) expr int 1 )"

/// A postfix `++` must be on its operand's line; across one it becomes a prefix on the
/// next statement.
#[test]
def test_a_postfix_update_across_a_newline_is_prefix : Bool :=
    is_tree "a\n++b" "expr ident a\nexpr (upd ++ pre ident b)"

#[test]
def test_a_postfix_update_on_one_line_stays_postfix : Bool :=
    is_expr "a++;" "(upd ++ post ident a)"

/// `throw` may not be followed by a newline at all: that is a SyntaxError, not an
/// insertion.
#[test]
def test_throw_across_a_newline_is_an_error : Bool :=
    is_parse_error "throw\n1;"

// ─── early errors ───

#[test]
def test_a_duplicate_let_is_an_early_error : Bool :=
    is_parse_error "let x = 1, x = 2;"

/// The other half of the rule: `var x; var x;` is legal.
#[test]
def test_a_duplicate_var_is_legal : Bool :=
    parses "var x = 1, x = 2;" && parses "var x; var x;"

#[test]
def test_an_invalid_assignment_target_is_an_error : Bool :=
    is_parse_error "a + b = 1;" && is_parse_error "1 = 2;" &&
    parses "a.b = 1;" && parses "a[b] = 1;"

#[test]
def test_an_invalid_update_target_is_an_error : Bool :=
    is_parse_error "(a + b)++;" && parses "a.b++;" && parses "a + b++;"

/// §7.2 makes `with` a rejected CONSTRUCT in every mode, not an incidental strict-mode
/// error.
#[test]
def test_with_is_refused : Bool :=
    is_unsupported "with (a) b;"

// ─── deferred constructs are refused BY NAME ───

/// Classes landed with Phase 2b: declarations and expressions, a constructor
/// and plain methods. `static()`/`get()` parse as METHODS named `static`/`get`
/// (the token after the name decides), and a stray `;` is an empty element.
#[test]
def test_a_class_parses : Bool :=
    parses "class C { }" &&
    parses "class C { constructor() { } m() { return 1; } }" &&
    parses "var C = class { };" &&
    parses "var D = class Inner { m() { } };" &&
    parses "class C { static() { } get() { } }" &&
    parses "class C { ; m() { } }"

/// The class sub-forms that need later phases are still refused BY NAME:
/// `extends`, the `static`/accessor/async modifiers, generator methods,
/// computed names and field declarations.
#[test]
def test_class_subforms_are_refused : Bool :=
    is_unsupported "class C extends B { }" &&
    is_unsupported "class C { static m() { } }" &&
    is_unsupported "class C { get x() { return 1; } }" &&
    is_unsupported "class C { set x(v) { } }" &&
    is_unsupported "class C { async m() { } }" &&
    is_unsupported "class C { *m() { } }" &&
    is_unsupported "class C { m *() { } }" &&
    is_unsupported "class C { [k]() { } }" &&
    is_unsupported "class C { x = 1; }" &&
    is_unsupported "class C { x; }"

/// A second `constructor` is an early ERROR (exit 3), not a refusal.
#[test]
def test_a_duplicate_constructor_is_a_parse_error : Bool :=
    is_parse_error "class C { constructor() { } constructor() { } }"

#[test]
def test_a_module_is_refused : Bool :=
    is_unsupported "import x from 'y';" && is_unsupported "export var x = 1;"

/// Optional chaining landed with Phase 2b: all three `?.` forms parse, the
/// chain continues through plain suffixes, and the spec's early errors hold --
/// an optional chain is neither an assignment nor an update target.
#[test]
def test_optional_chaining_parses : Bool :=
    Bool.and (I64.beq (code_of "a?.b;") 0i64)
        (Bool.and (I64.beq (code_of "a?.[k];") 0i64)
            (Bool.and (I64.beq (code_of "a?.();") 0i64)
                (Bool.and (I64.beq (code_of "a?.b.c(d)?.e;") 0i64)
                    (I64.beq (code_of "a?.b.c;") 0i64))))

#[test]
def test_an_optional_chain_is_not_an_assignment_or_update_target : Bool :=
    Bool.and (I64.beq (code_of "a?.b = 1;") 3i64)
        (Bool.and (I64.beq (code_of "a?.b++;") 3i64)
            (I64.beq (code_of "a?.[k] = 1;") 3i64))

/// `new` landed with Phase 2b: both forms parse, the callee is a
/// MemberExpression (so `new ns.F(1)` reads as new (ns.F) with args, not a
/// call of ns.F), and a `new` callee can itself be a `new` expression.
#[test]
def test_new_parses : Bool :=
    Bool.and (I64.beq (code_of "new F();") 0i64)
        (Bool.and (I64.beq (code_of "new F;") 0i64)
            (Bool.and (I64.beq (code_of "new ns.F(1, 2);") 0i64)
                (Bool.and (I64.beq (code_of "new ns['F']();") 0i64)
                    (I64.beq (code_of "new new F();") 0i64))))

/// A digit after `?.` is the conditional form (`a?.3:0` is `a ? .3 : 0`),
/// which needs backtracking this descent parser does not do; it is a
/// positioned parse error rather than a misparse.
#[test]
def test_optional_chaining_before_a_digit_is_a_positioned_error : Bool :=
    I64.beq (code_of "a?.3:0;") 3i64

/// `for` landed with Phase 2b, so this is no longer a refusal: the classic head, the
/// empty head, and both iterator forms all parse. The forms that are STILL refused are
/// the ones needing the assignment-target grammar (`for (var [a] of xs)`), and they are
/// pinned below.
#[test]
def test_a_for_statement_parses : Bool :=
    I64.beq (code_of "for (;;) { }") 0i64

#[test]
def test_a_classic_for_parses : Bool :=
    I64.beq (code_of "for (var i = 0; i < 3; i = i + 1) { }") 0i64

/// The expression init, and a comma-separated declarator list: both are classic heads,
/// and the second is the one a naive "does a comma appear" dispatch would misread.
#[test]
def test_a_for_with_an_expression_init_parses : Bool :=
    I64.beq (code_of "for (i = 0; i < 3; i = i + 1) { }") 0i64

#[test]
def test_a_for_with_two_declarators_parses : Bool :=
    I64.beq (code_of "for (var i = 0, j = 3; i < j; i = i + 1) { }") 0i64

/// `in` inside a `for` head is the separator, NOT the operator -- so an `in` operator
/// in the initialiser is a syntax error here, exactly as the spec's `[~In]` says.
#[test]
def test_in_as_an_operator_is_refused_in_a_for_init : Bool :=
    is_parse_error "for (var i = 0 in {} ? 1 : 0; ; ) { }"

/// Parentheses restore the `in` operator, which is the half of the `[~In]` rule that a
/// blanket refusal would get wrong.
#[test]
def test_in_is_allowed_in_parentheses_in_a_for_init : Bool :=
    I64.beq (code_of "for (var i = ((\"x\" in a) ? 2 : 5); i < 3; i = i + 1) { }") 0i64

/// `[~In]` covers the INITIALISER ONLY. The test and the update are `[+In]`, so `in` is the
/// operator in both -- `for (var i = 0; "x" in o; i = i + 1)` is a legal program, and a
/// parser that refuses it reports the program as wrong when it is not.
#[test]
def test_in_is_an_operator_in_a_for_test : Bool :=
    I64.beq (code_of "for (var i = 0; \"x\" in o; i = i + 1) { }") 0i64

#[test]
def test_in_is_an_operator_in_a_for_update : Bool :=
    I64.beq (code_of "for (var i = 0; i < 1; i = \"y\" in o) { }") 0i64

#[test]
def test_for_in_parses : Bool :=
    I64.beq (code_of "for (var k in o) { }") 0i64

#[test]
def test_for_of_parses : Bool :=
    I64.beq (code_of "for (var v of xs) { }") 0i64

/// `for (var a, b in o)` is a SyntaxError, not `for..in` over a two-declarator list:
/// only the ONE-declarator head takes an iterator. This is the case that makes the head
/// dispatch order-sensitive rather than a scan for `in`.
#[test]
def test_two_declarators_with_in_is_a_syntax_error : Bool :=
    is_parse_error "for (var a, b in {}) { }"

/// Binding destructuring landed in declaration heads; an EXPRESSION head target
/// still needs the assignment-target cover grammar, so it is refused BY NAME.
#[test]
def test_a_destructuring_for_target_is_refused : Bool :=
    is_unsupported "for ([a] of [1]) { }" && is_unsupported "for ({ a } in {}) { }"

/// `of` is a CONTEXTUAL word, not a keyword: it is a perfectly good variable name.
#[test]
def test_of_is_still_an_ordinary_identifier : Bool :=
    I64.beq (code_of "var of = 1; for (var v of of) { }") 0i64

#[test]
def test_a_generator_is_refused : Bool :=
    is_unsupported "function* g() { }"

/// Binding destructuring landed with Phase 2b: every binding position takes a
/// pattern. A pattern as a rest-parameter target is still refused BY NAME
/// (the spec allows only an identifier there).
#[test]
def test_a_destructuring_rest_parameter_is_refused : Bool :=
    Bool.and (is_unsupported "function f(...[a]) { }")
        (is_unsupported "function f(...{ a }) { }")

/// Assignment-position destructuring (the cover grammar) landed: a bracket
/// group whose matching close is followed by a plain `=` parses as a TARGET,
/// in both forms, with member leaves, defaults, holes, rests and nesting.
#[test]
def test_a_destructuring_assignment_parses : Bool :=
    parses "([a] = b);" &&
    parses "([a, , b = 2, ...rest] = xs);" &&
    parses "({ a } = o);" &&
    parses "({ a : b, c = 1, ...rest } = o);" &&
    parses "({ a = 1 } = o);" &&
    parses "([a.b] = c);" &&
    parses "([a[0]] = c);" &&
    parses "({ x : o.y } = p);" &&
    parses "([[a], { b }] = q);" &&
    parses "([a] = b = c);" &&
    parses "var x = ([a] = b);"

/// The cover grammar's early errors, each the spec's SyntaxError rather than a
/// refusal: a compound operator with a literal target, a parenthesised
/// pattern, a rest that is not last, and a rest carrying a default.
#[test]
def test_a_destructuring_assignment_early_errors : Bool :=
    is_parse_error "[a] += b;" &&
    is_parse_error "([a]) = b;" &&
    is_parse_error "([a, ...r, b] = xs);" &&
    is_parse_error "({ a, ...r, b } = o);" &&
    is_parse_error "([...r = 1] = xs);" &&
    is_parse_error "({ ...r = 1 } = o);"

/// The binding positions that now parse.
#[test]
def test_a_destructuring_pattern_parses : Bool :=
    parses "var [a] = b;" &&
    parses "var { a } = b;" &&
    parses "var { a : b, c = 1, ...rest } = o;" &&
    parses "var [a, , b = 2, ...rest] = xs;" &&
    parses "let { a, b } = o;" &&
    parses "const [x, y] = p;" &&
    parses "function f({ a }, [b]) { }" &&
    parses "try { } catch ({ message }) { }" &&
    parses "for (var [a] of xs) { }" &&
    parses "for (var { k } in o) { }" &&
    parses "for (var [a] = xs; ; ) { }"

/// A destructuring declarator REQUIRES an initializer, as the spec says.
#[test]
def test_a_destructuring_declaration_needs_an_initializer : Bool :=
    is_parse_error "var [a];" && is_parse_error "var { a };"

/// A rest element must be last, in both forms.
#[test]
def test_a_destructuring_rest_must_be_last : Bool :=
    is_parse_error "var [a, ...r, b] = xs;" && is_parse_error "var { a, ...r, b } = o;"

/// Every name a pattern binds takes part in the duplicate-declaration early
/// error, so `let { a, b : a } = o` fails like `let a; let a`.
#[test]
def test_a_destructuring_duplicate_name_is_an_early_error : Bool :=
    is_parse_error "let { a, b : a } = o;" && is_parse_error "let [a, a] = xs;"

// ─── arrows and function expressions (landed with Phase 3) ───

/// The single-identifier arrow, which is the form a callback is usually written
/// in: `x => x + 1`.
#[test]
def test_a_single_identifier_arrow_parses : Bool :=
    I64.beq (code_of "var f = x => x + 1;") 0i64

/// An empty parameter list, and one with several: both need the parameter
/// grammar, and `(a, b) => …` is the form that would otherwise be read as a
/// comma EXPRESSION.
#[test]
def test_a_parenthesised_arrow_parses : Bool :=
    I64.beq (code_of "var f = () => 1;") 0i64

#[test]
def test_a_single_param_parenthesised_arrow_parses : Bool :=
    I64.beq (code_of "var f = (x) => x;") 0i64

#[test]
def test_a_two_param_parenthesised_arrow_parses : Bool :=
    I64.beq (code_of "var f = (a, b) => a + b;") 0i64

/// A block body is a statement list, and its `{` is NOT an object literal.
#[test]
def test_an_arrow_with_a_block_body_parses : Bool :=
    I64.beq (code_of "var f = (x) => { return x; };") 0i64

/// Arrows nest and curry: `x => y => x + y`.
#[test]
def test_arrows_associate_to_the_right : Bool :=
    I64.beq (code_of "var f = x => y => x + y;") 0i64

/// A function EXPRESSION, with and without a name.
#[test]
def test_a_function_expression_parses : Bool :=
    Bool.and (I64.beq (code_of "var f = function (x) { return x; };") 0i64)
        (I64.beq (code_of "var f = function g() { return g; };") 0i64)

/// The parenthesised-arrow lookahead must not swallow ordinary grouping: `(1)`,
/// `(a + b)` and `(a.b)` are all expressions, and a call's argument list is a
/// call.
#[test]
def test_grouping_after_the_arrow_lookahead_still_parses : Bool :=
    Bool.and (I64.beq (code_of "var a = (1);") 0i64)
        (Bool.and (I64.beq (code_of "var b = (x + 1) * 2;") 0i64)
            (Bool.and (I64.beq (code_of "f(a, b);") 0i64)
                (I64.beq (code_of "var c = (a.b);") 0i64)))

/// A `function` expression is a VALUE, so it can be an argument and a method
/// argument -- but a statement-position `function` is still a declaration.
#[test]
def test_a_function_expression_in_argument_position_parses : Bool :=
    I64.beq (code_of "f(function (x) { return x; });") 0i64

// ─── default and rest parameters (landed with Phase 2b) ───

/// A default initializer is an assignment expression, so it stops at the
/// separating comma: `function f(a = 1, b) {}` is two parameters, not one.
#[test]
def test_a_default_parameter_parses : Bool :=
    Bool.and (I64.beq (code_of "function f(a = 1) { }") 0i64)
        (Bool.and (I64.beq (code_of "function f(a = 1, b) { }") 0i64)
            (I64.beq (code_of "var g = function (x = f(1, 2)) { return x; };") 0i64))

/// The rest parameter parses, and the spec's two early errors around it hold:
/// it must be LAST, and it cannot carry a default. Both are parse errors (3),
/// not named refusals (7).
#[test]
def test_a_rest_parameter_parses : Bool :=
    Bool.and (I64.beq (code_of "function f(...xs) { }") 0i64)
        (I64.beq (code_of "function f(a, ...xs) { }") 0i64)

#[test]
def test_a_rest_parameter_must_be_last : Bool :=
    Bool.and (I64.beq (code_of "function f(...xs, y) { }") 3i64)
        (I64.beq (code_of "function f(...xs = 1) { }") 3i64)

/// Defaults and rest work in ARROW parameter lists too, which is why the
/// parenthesised-group lookahead scans bracket depth rather than names. An
/// arrow INSIDE a default needs its own parentheses, exactly as in V8.
#[test]
def test_an_arrow_with_default_and_rest_params_parses : Bool :=
    Bool.and (I64.beq (code_of "var f = (a = 1) => a;") 0i64)
        (Bool.and (I64.beq (code_of "var f = (...xs) => xs;") 0i64)
            (Bool.and (I64.beq (code_of "var f = (a, b = 2, ...xs) => a;") 0i64)
                (I64.beq (code_of "var f = (a = (x => x)) => a;") 0i64)))

/// The lookahead must still not swallow ordinary grouping now that it scans to
/// the matching `)`: a parenthesised assignment is an expression when no `=>`
/// follows, and a group that IS followed by `=>` but is not a parameter list is
/// still an error.
#[test]
def test_the_arrow_lookahead_still_separates_groups : Bool :=
    Bool.and (I64.beq (code_of "var a = (x = 1);") 0i64)
        (Bool.and (I64.beq (code_of "var b = (f(1));") 0i64)
            (Bool.and (I64.beq (code_of "var c = (a + b) => c;") 3i64)
                (I64.beq (code_of "var d = (a.b) => c;") 3i64)))

// ─── template literals (landed with Phase 2b) ───

/// Untagged templates with substitutions parse; the quasis are n+1 for n
/// substitutions, and a substitution may hold any expression, commas included.
#[test]
def test_a_template_with_substitutions_parses : Bool :=
    Bool.and (I64.beq (code_of "var s = `a${1}b`;") 0i64)
        (Bool.and (I64.beq (code_of "var s = `${x}`;") 0i64)
            (Bool.and (I64.beq (code_of "var s = `${a, b}`;") 0i64)
                (I64.beq (code_of "var s = `${ `${x}` }`;") 0i64)))

/// A substitution-free template is an ordinary string in primary position...
#[test]
def test_a_plain_template_parses_as_a_string : Bool :=
    I64.beq (code_of "var s = `abc`;") 0i64

/// ...and a TAGGED template after an expression, with or without substitutions,
/// and with postfix suffixes still able to follow the whole literal.
#[test]
def test_a_tagged_template_parses : Bool :=
    Bool.and (I64.beq (code_of "var s = tag`a${1}b`;") 0i64)
        (Bool.and (I64.beq (code_of "var s = tag`abc`;") 0i64)
            (Bool.and (I64.beq (code_of "var s = tag\n`abc`;") 0i64)
                (I64.beq (code_of "var n = `a${1}`.length;") 0i64)))

/// The token kind is what separates a tagged template from two adjacent
/// expressions: `a "b"` on one line is still a syntax error, while the same
/// two tokens across a line break are two statements by ASI.
#[test]
def test_a_quoted_string_after_a_name_is_not_a_tagged_template : Bool :=
    Bool.and (I64.beq (code_of "var x = a \"b\";") 3i64)
        (I64.beq (code_of "a\n\"b\";") 0i64)

// `async` is context-sensitive: the lexer leaves it an identifier, so the parser is
// the only place that can name the construct. Both forms must be refused as
// `unsupported` (7), not as a stray "expected `;`" (3).
#[test]
def test_an_async_function_is_refused : Bool :=
    is_unsupported "async function f() { }"

#[test]
def test_an_async_arrow_is_refused : Bool :=
    is_unsupported "var f = async () => 1;" && is_unsupported "var f = async x => x;"

/// And the other half: `async` NOT followed by a function or arrow is an ordinary
/// identifier, which is why it cannot simply be refused at the token.
#[test]
def test_async_remains_a_legal_identifier : Bool :=
    I64.beq (code_of "var async = 1;") 0i64
        && I64.beq (code_of "async;") 0i64
        && I64.beq (code_of "async = 1;") 0i64

/// A line terminator after `async` ends the statement (ASI), so `async \n function`
/// is an identifier statement followed by a function declaration -- not one construct.
#[test]
def test_a_newline_after_async_ends_the_statement : Bool :=
    I64.beq (code_of "async \n function f() { }") 0i64

// ─── the depth cap ───

/// 300 nested parens exceeds the cap and must be a POSITIONED error, not a stack
/// overflow. This is the shape that would crash without the cap.
#[test]
def test_the_depth_cap_refuses_deep_nesting : Bool :=
    is_parse_error (cb_nest_source 300)

#[test]
def test_the_depth_cap_allows_ordinary_nesting : Bool :=
    parses (cb_nest_source 40)

/// `((( ... 1 ... )))` with `n` levels.
def cb_nest_source (n : I64) : String :=
    String.concat (cb_repeat "(" n) (String.concat "1" (cb_repeat ")" n))

#[terminating]
def cb_repeat (s : String) (n : I64) : String :=
    if I64.lt n 1i64 then "" else String.concat s (cb_repeat s (I64.sub n 1i64))

// ─── the fuzz leg ───

/// A corpus that reaches every statement and expression form the parser has.
def corpus : List String :=
    ["var x = 1 + 2 * 3;",
        "function f(a, b) { return a + b; }",
        "if (a) { b(); } else { c(); }",
        "while (a) { break; }",
        "do { n--; } while (n > 0);",
        "switch (x) { case 1: a(); break; default: b(); }",
        "try { a(); } catch (e) { b(e); } finally { c(); }",
        "throw new Error('x');",
        "var o = { a: 1, b: 2 };",
        "var arr = [1, 2, 3];",
        "a = b ? c : d, e;",
        "outer: while (a) { continue outer; }"]

/// Every PREFIX of every corpus entry must produce an ANSWER -- a tree or a positioned
/// error, never a crash. `monad test` aborts the whole file on an abort, so a parser
/// whose error path faults fails here rather than passing silently.
#[test]
def test_truncated_corpus_never_crashes : Bool :=
    all_prefixes_ok corpus

#[terminating]
def all_prefixes_ok (srcs : List String) : Bool :=
    match srcs {
        List.empty => true,
        List.cons s rest => Bool.and (prefixes_ok s) (all_prefixes_ok rest),
    }

#[terminating]
def prefixes_ok (s : String) : Bool :=
    prefixes_from s 0i64

#[terminating]
def prefixes_from (s : String) (n : I64) : Bool :=
    if I64.gt n (String.length s) then true
    else if answers (String.slice s 0i64 n) then prefixes_from s (I64.add n 1i64)
    else false

/// Whether any input produces an answer: a tree or an error, and either way a parse that
/// returned.
def answers (src : String) : Bool :=
    match parse_of src {
        Result.err _ => true,
        Result.ok s => script_ok s (String.length src),
    }

/// Every statement's span is in bounds and not inverted; that is what a caret-placement
/// bug looks like, and it is cheap to check.
#[terminating]
def script_ok (s : CbScript) (len : I64) : Bool :=
    stmts_ok (cb_body_of s) len

#[terminating]
def stmts_ok (body : List CbStmt) (len : I64) : Bool :=
    match body {
        List.empty => true,
        List.cons st rest => Bool.and (span_ok (CbStmt.span st) len) (stmts_ok rest len),
    }

def span_ok (s : CbSpan) (len : I64) : Bool :=
    Bool.and (Bool.not (I64.lt (CbSpan.start s) 0i64))
        (Bool.and (Bool.not (I64.lt len (CbSpan.end s)))
            (Bool.not (I64.gt (CbSpan.start s) (CbSpan.end s))))

/// Every single-byte MUTATION of the corpus must also answer. A prefix corpus only sees
/// truncations; this puts an unbalanced `)` or a lone backtick in the MIDDLE, which is
/// the input shape a parser's error path chokes on.
#[test]
def test_mutated_corpus_never_crashes : Bool :=
    all_mutations_ok corpus mutation_bytes

def mutation_bytes : List U8 :=
    [0u8, 34u8, 39u8, 40u8, 41u8, 92u8, 96u8, 36u8, 123u8, 125u8, 47u8, 10u8, 59u8]

#[terminating]
def all_mutations_ok (srcs : List String) (bs : List U8) : Bool :=
    all_mutations_shared srcs (Shared.of bs)

#[terminating]
def all_mutations_shared (srcs : List String) (bs : Shared (List U8)) : Bool :=
    match srcs {
        List.empty => true,
        List.cons s rest => Bool.and (mutations_ok s bs) (all_mutations_shared rest bs),
    }

#[terminating]
def mutations_ok (s : String) (bs : Shared (List U8)) : Bool :=
    mutations_at s bs 0i64

#[terminating]
def mutations_at (s : String) (bs : Shared (List U8)) (i : I64) : Bool :=
    if Bool.not (I64.lt i (String.length s)) then true
    else if mutations_byte_ok s bs i then mutations_at s bs (I64.add i 1i64)
    else false

#[terminating]
def mutations_byte_ok (s : String) (bs : Shared (List U8)) (i : I64) : Bool :=
    Shared.read_with (fn list => match list {
        List.empty => true,
        List.cons b rest =>
            if answers (mutate s i b) then mutations_byte_tail s (Shared.of rest) i else false,
    }) bs

#[terminating]
def mutations_byte_tail (s : String) (bs : Shared (List U8)) (i : I64) : Bool :=
    mutations_byte_ok s bs i

/// `s` with byte `i` replaced by `b`.
def mutate (s : String) (i : I64) (b : U8) : String :=
    String.from_list (mutate_bytes (String.to_list s) i b)

#[terminating]
def mutate_bytes (bytes : List U8) (i : I64) (b : U8) : List U8 :=
    match bytes {
        List.empty => List.empty,
        List.cons x rest =>
            if I64.beq i 0i64 then List.cons b rest
            else List.cons x (mutate_bytes rest (I64.sub i 1i64) b),
    }

/// Every failure is POSITIONED and classified: a parse error (3) or an unsupported
/// construct (7), with a span inside the source.
#[test]
def test_every_failure_is_positioned : Bool :=
    failures_positioned corpus

#[terminating]
def failures_positioned (srcs : List String) : Bool :=
    match srcs {
        List.empty => true,
        List.cons s rest => Bool.and (failure_positioned s) (failures_positioned rest),
    }

def failure_positioned (s : String) : Bool :=
    match parse_of s {
        Result.err e => failure_of e (String.length s),
        Result.ok _ => true,
    }

/// A failure, read twice (a span and a code) through one `Shared` handle.
def failure_of (e : CbError) (len : I64) : Bool :=
    failure_shared (Shared.of e) len

def failure_shared (e : Shared CbError) (len : I64) : Bool :=
    Shared.read_with (fn err => failure_parts (CbError.span err) (CbError.exit_code err) len) e

def failure_parts (span : CbSpan) (code : I64) (len : I64) : Bool :=
    Bool.and (span_ok span len) (Bool.or (I64.beq code 3i64) (I64.beq code 7i64))
