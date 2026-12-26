/// The parser: tokens in, an AST or a positioned error.
///
/// ## The step discipline (read this before adding a def)
///
/// Three gaps in the self-hosted compiler shape every def here. All three were
/// reproduced in isolation, and all three are dodged by ONE rule:
///
/// > **A parse step is a NON-GENERIC ADT with flat constructors, matched one level
/// > deep, and its scrutinee is always a NAME.**
///
/// 1. A nested constructor pattern in a match arm (`Result.ok (Pair.pair x y) =>`)
///    is accepted by the surface parser in some positions and rejected in others.
///    So no arm pattern may contain another constructor: `ex_ok v p => ...`, never
///    `ex_ok (Pair.pair v p) => ...`.
/// 2. `monad test` cannot compile an elimination of a GENERIC ADT that a mote
///    declares and instantiates at a struct type ("Term.elim minor has fewer
///    lambdas than its constructor has fields"). So a step is a dedicated
///    non-generic type per payload, not `CbStep A`.
/// 3. A `match` scrutinee must be a name: `match f x {` and `match (f x) {` are both
///    rejected. So every match-over-a-call binds first:
///    `let s := f x in match s { ... }`.
///
/// The cost is one step type per payload (`StStep`, `ExStep`, `StmtStep`, ...) and
/// a `let` before each match. The benefit is that every def is a plain
/// recursive-descent rule that the checker and the code generator both accept.
///
/// ## Two further traps Phase 3 hit, both of them silent
///
/// The rule above is not the whole discipline. Adding arrows and function
/// expressions surfaced two MORE shapes that type-check and then miscompile:
///
/// 4. **Never derive two arguments from one affine cursor.** `cb_p_with_toks p
///    (cb_rest_of_list p.toks)` compiles the second use as a read of the MOVED
///    value. `cb_advance` itself had exactly this shape and therefore did not
///    advance -- every cursor in the parser answered its first token, which made
///    the arrow lookahead always FALSE. `cb_paren_inner` taking the cursor twice
///    had the same effect. The fix is one binding, one derivation, usually by
///    destructuring and rebuilding.
/// 5. **A `let` bound from a value, then that value used again**, has the same
///    effect: `let at := cb_peek_span p` followed by `cb_parse_params p` reads a
///    moved `p`. Compute it in the branch that needs it, or thread it as a
///    parameter.
///
/// Both are invisible to the affine checker, because a PARAMETER may be named
/// more than once (`heap.mo` and `interp.mo` rely on that deliberately). What
/// catches them is a test that asserts the ORDINARY path still works, not only
/// the new one: `parse_tests.mo` pins `(a + b) * c` alongside `(a, b) => …`,
/// because the failure mode of trap 4 is a misparse, not an error.

///
/// ## Recursive descent for statements, precedence climbing for expressions
///
/// Statements are a fixed grammar over a small vocabulary, so one def per form is
/// the clearest thing that works. Expressions are a precedence chain: one def per
/// level would be twelve defs of the same three lines, so the climb is one loop
/// over a table, and `**`'s right-associativity falls out of recursing at the SAME
/// precedence rather than a special case.
///
/// ## ASI is decided here, from the lexer's flag
///
/// The lexer reports `newline_before`; the three rules are applied in
/// `cb_semicolon` and in the restricted productions (`return`, `throw`, `break`,
/// `continue`, and a postfix `++`/`--`). `a \n (b)` is a CALL: ASI never inserts
/// where the grammar can continue, which is the distinction a lexer that only
/// skipped whitespace could not make.
///
/// ## The depth cap
///
/// Every recursive entry ascends through `cb_descend` and refuses past
/// `cb_max_nest`, so a hundred thousand opening parens is a positioned diagnostic
/// rather than a stack overflow.
use lib::error {CbError, CbErrorKind, CbSpan, cb_error}
use lib::token {CbTok, CbTokKind, cb_tok, CbTok.kind, CbTok.span, CbTok.newline_before,
    CbTok.is_eof}
use lib::string {CbStr, CbStr.to_units, cb_text_of_units}
use lib::ast {
    CbBindKind, CbPat, CbPatProp, CbPatElem, CbDest, CbDestProp, CbDestElem,
    CbAssignOp, CbBinOp, CbLogicOp, CbUnOp, CbUpdateOp, CbExprNode,
    CbExpr, CbStmtNode, CbStmt, CbProp, CbParam, CbCase, CbForHead, CbDeclarator,
    CbClassElt,
    CbScript, cb_ex, cb_stmt, CbExpr.span, CbExpr.node, CbStmt.span, CbStmt.node,
}

/// The deepest nesting a program may have: a bound on SYNTAX, so hostile input is a
/// diagnostic rather than a stack overflow. Far deeper than real code nests.
pub def cb_max_nest : I64 := 256i64

// ─── the cursor ───

/// The parser's state: the remaining tokens, the nesting depth, and whether the
/// code being parsed is strict.
///
/// `Copy` because every def reads `toks` and `nest` from one state, and the
/// duplicate is a pointer duplicate (a `List` handle and two integers) -- the same
/// argument `init/src/meta.mo` makes for its `Expr`. The type is Region-classified,
/// so an alias is never freed individually.
pub struct CbP {
    toks : List CbTok,
    nest : I64,
    strict : Bool,
}

pub instance Copy CbP {
    def copy (p : CbP) : Pair CbP CbP := Pair.pair p p
}

/// The parser at the start of `toks`, depth 0, not strict.
pub def cb_p_of_tokens (toks : List CbTok) : CbP :=
    let p : CbP := { toks := toks, nest := 0i64, strict := false } in p

/// A parser with a new nesting depth.
#[terminating]
def cb_p_with_nest (p : CbP) (nest : I64) : CbP :=
    let q : CbP := { toks := p.toks, nest := nest, strict := p.strict } in q

/// A parser with new strictness.
#[terminating]
def cb_p_with_strict (p : CbP) (strict : Bool) : CbP :=
    let q : CbP := { toks := p.toks, nest := p.nest, strict := strict } in q

/// A zero-width EOF token. `cb_lex` always ends its output with one, so a cursor
/// built from a lex never reads this; it exists so a cursor over an empty list is a
/// parse error at byte 0 rather than a crash.
pub def cb_eof_tok : CbTok := cb_tok CbTokKind.cb_tk_eof (CbSpan.zero 0i64) false false

/// The first token of `toks`, or the EOF sentinel when it is empty.
#[terminating]
def cb_head (toks : List CbTok) : CbTok :=
    match toks {
        List.empty => cb_eof_tok,
        List.cons t rest => t,
    }

/// `toks` without its first element.
#[terminating]
def cb_rest_of_list (toks : List CbTok) : List CbTok :=
    match toks {
        List.empty => List.empty,
        List.cons t rest => rest,
    }

/// The token at the cursor.
pub def cb_peek (p : CbP) : CbTok := cb_head p.toks

/// The token after the cursor, for the lookahead `for (x of y)` needs.
pub def cb_peek2 (p : CbP) : CbTok := cb_head (cb_rest_of_list p.toks)

/// Advance past one token.
///
/// The cursor is destructured ONCE and rebuilt from its parts: `cb_p_with_toks p
/// (cb_rest_of_list p.toks)` names `p` twice (a field read and an argument), and
/// under the affine rules that second use compiles to reading the MOVED value --
/// which showed up here as "advance does not advance" (every cursor answered the
/// first token's span). One destructure is both the sanctioned spelling and the
/// correct one.
#[terminating]
pub def cb_advance (p : CbP) : CbP :=
    let toks : List CbTok := cb_rest_of_list p.toks in
    let q : CbP := { toks := toks, nest := p.nest, strict := p.strict } in q

/// A parser over `toks`, keeping every other field.
#[terminating]
def cb_p_with_toks (p : CbP) (toks : List CbTok) : CbP :=
    let q : CbP := { toks := toks, nest := p.nest, strict := p.strict } in q

/// The current token's span.
#[terminating]
def cb_peek_span (p : CbP) : CbSpan := CbTok.span (cb_peek p)

/// The current token's start byte.
#[terminating]
def cb_pos (p : CbP) : I64 := CbSpan.start (cb_peek_span p)

/// The end of the token just consumed, as a zero-width span: where a node that ends
/// at the previous token should stop.
#[terminating]
def cb_end_here (p : CbP) : CbSpan := CbSpan.zero (cb_pos p)

// ─── the step ADTs, one per payload ───
//
// One type per payload, because a generic one cannot be eliminated when `monad
// test` compiles it at a struct type. Every constructor is FLAT (one field shape
// per arm, no nested patterns) and every success carries the cursor.

/// A step that yields nothing (`()`), for statements that only advance.
pub type StStep {
    st_ok (p : CbP),
    st_err (e : CbError),
}

/// A step that yields an expression.
pub type ExStep {
    ex_ok (v : CbExpr) (p : CbP),
    ex_err (e : CbError),
}

/// A step that yields an expression, or nothing, for an optional construct.
pub type OptExStep {
    oex_some (v : CbExpr) (p : CbP),
    oex_none (p : CbP),
    oex_err (e : CbError),
}

/// A step that yields a statement.
pub type StmtStep {
    stmt_ok (v : CbStmt) (p : CbP),
    stmt_err (e : CbError),
}

/// A step that yields a binding pattern.
pub type PatStep {
    pat_ok (v : CbPat) (p : CbP),
    pat_err (e : CbError),
}

/// A step that yields an assignment target (destructuring assignment).
pub type DestStep {
    dest_ok (v : CbDest) (p : CbP),
    dest_err (e : CbError),
}

/// A step that yields a name.
pub type NameStep {
    name_ok (v : String) (p : CbP),
    name_err (e : CbError),
}

/// A step that yields a parameter list.
pub type ParamsStep {
    params_ok (v : List CbParam) (p : CbP),
    params_err (e : CbError),
}

/// A step that yields a class body's elements.
pub type ClassStep {
    class_ok (v : List CbClassElt) (p : CbP),
    class_err (e : CbError),
}

/// A step that yields a property list.
pub type PropsStep {
    props_ok (v : List CbProp) (p : CbP),
    props_err (e : CbError),
}

/// A step that yields a case list.
pub type CasesStep {
    cases_ok (v : List CbCase) (p : CbP),
    cases_err (e : CbError),
}

/// A step that yields a declarator list.
pub type DeclsStep {
    decls_ok (v : List CbDeclarator) (p : CbP),
    decls_err (e : CbError),
}

/// A step that yields an argument list.
pub type ArgsStep {
    args_ok (v : List CbExpr) (p : CbP),
    args_err (e : CbError),
}

/// A step that yields a statement list.
pub type StmtsStep {
    stmts_ok (v : List CbStmt) (p : CbP),
    stmts_err (e : CbError),
}

/// A step that yields a `for` head.
pub type HeadStep {
    head_ok (v : CbForHead) (p : CbP),
    head_err (e : CbError),
}

// ─── descending, and the depth cap ───

/// One level deeper, or a positioned refusal once the cap is reached.
///
/// The cap is checked BEFORE the work at the deeper level, so an input that would
/// exceed it never recurses.
#[terminating]
def cb_descend (p : CbP) : StStep :=
    if I64.lt p.nest cb_max_nest then
        StStep.st_ok (cb_p_with_nest p (I64.add p.nest 1i64))
    else
        StStep.st_err (cb_parse_error (cb_peek_span p)
            (String.concat "nesting is deeper than "
                (String.concat (I64.to_string cb_max_nest) " levels")))

/// Drop one level of nesting as a construct ends.
#[terminating]
def cb_unnest (p : CbP) : CbP :=
    if I64.gt p.nest 0i64 then cb_p_with_nest p (I64.sub p.nest 1i64) else p

// ─── token predicates ───

/// Whether the token is the punctuator `text`.
#[terminating]
def cb_is_punct (p : CbP) (text : String) : Bool :=
    cb_tok_is_punct (cb_peek p) text

/// Whether `t` is the punctuator `text`.
pub def cb_tok_is_punct (t : CbTok) (text : String) : Bool :=
    match CbTok.kind t {
        CbTokKind.cb_tk_punct s => String.beq s text,
        _ => false,
    }

/// Whether the token is the keyword `word`.
#[terminating]
def cb_is_kw (p : CbP) (word : String) : Bool :=
    cb_tok_is_kw (cb_peek p) word

/// Whether `t` is the keyword `word`.
pub def cb_tok_is_kw (t : CbTok) (word : String) : Bool :=
    match CbTok.kind t {
        CbTokKind.cb_tk_keyword w => String.beq w word,
        _ => false,
    }

/// Whether `t` is the contextual WORD `word` -- an identifier that only has a special
/// meaning in one grammar position.
///
/// `of` in `for (x of xs)` is the JavaScript case this exists for: it is NOT a reserved
/// word, so `var of = 1; for (x of xs)` is legal and `for (of of xs)` is a
/// `for..of` binding the variable named `of`. Refusing it as a keyword would be wrong in
/// both programs.
pub def cb_tok_is_word (t : CbTok) (word : String) : Bool :=
    match CbTok.kind t {
        CbTokKind.cb_tk_ident s => String.beq s word,
        _ => false,
    }

/// Whether the cursor is at the contextual word `word`.
#[terminating]
def cb_is_word (p : CbP) (word : String) : Bool :=
    cb_tok_is_word (cb_peek p) word

/// Whether the identifier's text, if the token IS an identifier. A keyword is not one, even
/// when it spells `let`.
#[terminating]
def cb_ident_of (t : CbTok) : Option String :=
    match CbTok.kind t {
        CbTokKind.cb_tk_ident s => Option.some s,
        _ => Option.none,
    }

/// The property name a token spells when used AS a name: an identifier, or a
/// keyword (`a.if` is legal, and so is `{ if: 1 }`).
#[terminating]
def cb_prop_name (t : CbTok) : Option String :=
    match CbTok.kind t {
        CbTokKind.cb_tk_ident s => Option.some s,
        CbTokKind.cb_tk_keyword s => Option.some s,
        _ => Option.none,
    }

/// Whether the cursor is at end of input.
#[terminating]
def cb_at_eof (p : CbP) : Bool := CbTok.is_eof (cb_peek p)

/// Whether a line terminator came before the current token.
#[terminating]
def cb_nl_before (p : CbP) : Bool := CbTok.newline_before (cb_peek p)

// ─── errors ───

/// A positioned parse error.
pub def cb_parse_error (span : CbSpan) (message : String) : CbError :=
    cb_error CbErrorKind.cb_err_parse span message

/// A positioned "not implemented yet" error, exit code 7, so a caller can tell "your
/// program is wrong" from "this engine cannot run it".
pub def cb_unsupported_error (span : CbSpan) (message : String) : CbError :=
    cb_error CbErrorKind.cb_err_unsupported span message

/// The failure for a construct a later phase owns, naming it.
pub def cb_deferred_at (span : CbSpan) (what : String) : CbError :=
    cb_unsupported_error span
        (String.concat what " is not supported yet (planned for a later phase)")

/// A token's text for a diagnostic.
pub def cb_tok_text (t : CbTok) : String :=
    match CbTok.kind t {
        CbTokKind.cb_tk_eof => "end of input",
        CbTokKind.cb_tk_ident s => String.concat "`" (String.concat s "`"),
        CbTokKind.cb_tk_keyword s => String.concat "`" (String.concat s "`"),
        CbTokKind.cb_tk_punct s => String.concat "`" (String.concat s "`"),
        CbTokKind.cb_tk_number _ _ => "a number",
        CbTokKind.cb_tk_string _ => "a string",
        CbTokKind.cb_tk_template_plain _ => "a template literal",
        CbTokKind.cb_tk_regex _ _ => "a regular expression",
        CbTokKind.cb_tk_template_head _ => "a template literal",
        CbTokKind.cb_tk_template_middle _ => "a template literal",
        CbTokKind.cb_tk_template_tail _ => "a template literal",
    }

/// An "expected" message: what was wanted, and what the cursor is on.
#[terminating]
def cb_expect_message (p : CbP) (what : String) : String :=
    String.concat "expected " (String.concat what
        (String.concat ", found " (cb_tok_text (cb_peek p))))

/// The "expected" failure, for each step type. Five one-line defs rather than a
/// polymorphic one, because a generic helper at a struct type is exactly what
/// blocker 2 forbids.
#[terminating]
def cb_expect_st (p : CbP) (what : String) : StStep :=
    StStep.st_err (cb_parse_error (cb_peek_span p) (cb_expect_message p what))

#[terminating]
def cb_expect_ex (p : CbP) (what : String) : ExStep :=
    ExStep.ex_err (cb_parse_error (cb_peek_span p) (cb_expect_message p what))

#[terminating]
def cb_expect_stmt (p : CbP) (what : String) : StmtStep :=
    StmtStep.stmt_err (cb_parse_error (cb_peek_span p) (cb_expect_message p what))

#[terminating]
def cb_expect_pat (p : CbP) (what : String) : PatStep :=
    PatStep.pat_err (cb_parse_error (cb_peek_span p) (cb_expect_message p what))

#[terminating]
def cb_expect_name (p : CbP) (what : String) : NameStep :=
    NameStep.name_err (cb_parse_error (cb_peek_span p) (cb_expect_message p what))

#[terminating]
def cb_expect_params (p : CbP) (what : String) : ParamsStep :=
    ParamsStep.params_err (cb_parse_error (cb_peek_span p) (cb_expect_message p what))

// ─── ASI ───

/// Whether ASI applies at the cursor: a line terminator before it, `}`, or EOF.
/// The three conditions of the spec's rule 1, and the whole check, because this is
/// called only where a semicolon is EXPECTED.
#[terminating]
def cb_asi_here (p : CbP) : Bool :=
    Bool.or (cb_nl_before p) (Bool.or (cb_is_punct p "}") (cb_at_eof p))

/// A `;` position: consume an explicit `;`, or insert one by ASI.
#[terminating]
def cb_semicolon (p : CbP) : StStep :=
    if cb_is_punct p ";" then StStep.st_ok (cb_advance p)
    else if cb_asi_here p then StStep.st_ok p
    else StStep.st_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "`;`"))

// ─── expect helpers ───

/// Consume the punctuator `text`, or fail.
#[terminating]
def cb_eat_punct (p : CbP) (text : String) : StStep :=
    if cb_is_punct p text then StStep.st_ok (cb_advance p)
    else cb_expect_st p (String.concat "`" (String.concat text "`"))

/// Consume the keyword `word`, or fail.
#[terminating]
def cb_eat_kw (p : CbP) (word : String) : StStep :=
    if cb_is_kw p word then StStep.st_ok (cb_advance p)
    else cb_expect_st p word

/// Consume an identifier of any name, yielding it.
#[terminating]
def cb_eat_ident (p : CbP) (what : String) : NameStep :=
    match cb_ident_of (cb_peek p) {
        Option.some s => NameStep.name_ok s (cb_advance p),
        Option.none => cb_expect_name p what,
    }

// ─── precedence tables ───

/// The binding power of a binary operator spelling, or 0 if it is not one.
///
/// `**` is 13 and RIGHT-associative; the climb gets that by recursing at the SAME
/// precedence, so `a ** b ** c` nests right while every other operator left.
pub def cb_bin_prec (text : String) : I64 :=
    if String.beq text "??" then 1i64
    else if String.beq text "||" then 2i64
    else if String.beq text "&&" then 3i64
    else if String.beq text "|" then 4i64
    else if String.beq text "^" then 5i64
    else if String.beq text "&" then 6i64
    else if Bool.or (String.beq text "==") (String.beq text "!=") then 7i64
    else if Bool.or (String.beq text "===") (String.beq text "!==") then 7i64
    else if Bool.or (String.beq text "<") (Bool.or (String.beq text ">")
        (Bool.or (String.beq text "<=") (String.beq text ">="))) then 8i64
    else if Bool.or (String.beq text "in") (String.beq text "instanceof") then 8i64
    else if Bool.or (String.beq text "<<") (Bool.or (String.beq text ">>")
        (String.beq text ">>>")) then 9i64
    else if Bool.or (String.beq text "+") (String.beq text "-") then 10i64
    else if Bool.or (String.beq text "*") (Bool.or (String.beq text "/")
        (String.beq text "%")) then 11i64
    else if String.beq text "**" then 13i64
    else 0i64

/// The binary operator a spelling names, if it is one.
pub def cb_bin_op_of (text : String) : Option CbBinOp :=
    if String.beq text "|" then Option.some CbBinOp.cb_bin_or
    else if String.beq text "^" then Option.some CbBinOp.cb_bin_xor
    else if String.beq text "&" then Option.some CbBinOp.cb_bin_and
    else if String.beq text "==" then Option.some CbBinOp.cb_bin_eq
    else if String.beq text "!=" then Option.some CbBinOp.cb_bin_ne
    else if String.beq text "===" then Option.some CbBinOp.cb_bin_strict_eq
    else if String.beq text "!==" then Option.some CbBinOp.cb_bin_strict_ne
    else if String.beq text "<" then Option.some CbBinOp.cb_bin_lt
    else if String.beq text ">" then Option.some CbBinOp.cb_bin_gt
    else if String.beq text "<=" then Option.some CbBinOp.cb_bin_le
    else if String.beq text ">=" then Option.some CbBinOp.cb_bin_ge
    else if String.beq text "<<" then Option.some CbBinOp.cb_bin_shl
    else if String.beq text ">>" then Option.some CbBinOp.cb_bin_shr
    else if String.beq text ">>>" then Option.some CbBinOp.cb_bin_ushr
    else if String.beq text "+" then Option.some CbBinOp.cb_bin_add
    else if String.beq text "-" then Option.some CbBinOp.cb_bin_sub
    else if String.beq text "*" then Option.some CbBinOp.cb_bin_mul
    else if String.beq text "/" then Option.some CbBinOp.cb_bin_div
    else if String.beq text "%" then Option.some CbBinOp.cb_bin_mod
    else if String.beq text "**" then Option.some CbBinOp.cb_bin_exp
    else if String.beq text "in" then Option.some CbBinOp.cb_bin_in
    else if String.beq text "instanceof" then Option.some CbBinOp.cb_bin_instanceof
    else Option.none

/// The short-circuiting operator a spelling names, if it is one.
pub def cb_logic_op_of (text : String) : Option CbLogicOp :=
    if String.beq text "&&" then Option.some CbLogicOp.cb_logic_and
    else if String.beq text "||" then Option.some CbLogicOp.cb_logic_or
    else if String.beq text "??" then Option.some CbLogicOp.cb_logic_nullish
    else Option.none

/// The assignment operator a spelling names, if it is one.
pub def cb_assign_op_of (text : String) : Option CbAssignOp :=
    if String.beq text "=" then Option.some CbAssignOp.cb_assign_set
    else if String.beq text "+=" then Option.some CbAssignOp.cb_assign_add
    else if String.beq text "-=" then Option.some CbAssignOp.cb_assign_sub
    else if String.beq text "*=" then Option.some CbAssignOp.cb_assign_mul
    else if String.beq text "/=" then Option.some CbAssignOp.cb_assign_div
    else if String.beq text "%=" then Option.some CbAssignOp.cb_assign_mod
    else if String.beq text "**=" then Option.some CbAssignOp.cb_assign_exp
    else if String.beq text "<<=" then Option.some CbAssignOp.cb_assign_shl
    else if String.beq text ">>=" then Option.some CbAssignOp.cb_assign_shr
    else if String.beq text ">>>=" then Option.some CbAssignOp.cb_assign_ushr
    else if String.beq text "&=" then Option.some CbAssignOp.cb_assign_and
    else if String.beq text "|=" then Option.some CbAssignOp.cb_assign_or
    else if String.beq text "^=" then Option.some CbAssignOp.cb_assign_xor
    else if String.beq text "&&=" then Option.some CbAssignOp.cb_assign_andand
    else if String.beq text "||=" then Option.some CbAssignOp.cb_assign_oror
    else if String.beq text "??=" then Option.some CbAssignOp.cb_assign_nullish
    else Option.none

/// The prefix operator a token spells, if it is one.
pub def cb_un_op_of (t : CbTok) : Option CbUnOp :=
    match CbTok.kind t {
        CbTokKind.cb_tk_keyword w =>
            if String.beq w "typeof" then Option.some CbUnOp.cb_un_typeof
            else if String.beq w "void" then Option.some CbUnOp.cb_un_void
            else if String.beq w "delete" then Option.some CbUnOp.cb_un_delete
            else Option.none,
        CbTokKind.cb_tk_punct s =>
            if String.beq s "+" then Option.some CbUnOp.cb_un_plus
            else if String.beq s "-" then Option.some CbUnOp.cb_un_neg
            else if String.beq s "!" then Option.some CbUnOp.cb_un_not
            else if String.beq s "~" then Option.some CbUnOp.cb_un_bitnot
            else Option.none,
        _ => Option.none,
    }

// ─── spans ───

/// The span from `a`'s start to `b`'s end.
#[terminating]
def cb_span_from (a : CbSpan) (b : CbSpan) : CbSpan :=
    CbSpan.span (CbSpan.start a) (CbSpan.end b)

/// The span from a start byte to `b`'s end.
#[terminating]
def cb_span_at (start : I64) (b : CbSpan) : CbSpan :=
    CbSpan.span start (CbSpan.end b)

// ─── expressions ───

/// An expression, at the comma operator's level.
///
/// `allow_in` is false inside a `for` head, where `in` must not be taken as a binary
/// operator: `for (x in y)` and `for (x = a in b; ; )` differ only there.
#[terminating]
pub def cb_parse_expr (p : CbP) (allow_in : Bool) : ExStep :=
    cb_expr_descended (cb_descend p) allow_in

def cb_expr_descended (step : StStep) (allow_in : Bool) : ExStep :=
    match step {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_expr_first q allow_in,
    }

/// The first assignment, then a comma makes a sequence.
#[terminating]
def cb_expr_first (p : CbP) (allow_in : Bool) : ExStep :=
    let a := cb_parse_assign p allow_in in
    match a {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok first q => cb_expr_tail first q allow_in,
    }

#[terminating]
def cb_expr_tail (first : CbExpr) (p : CbP) (allow_in : Bool) : ExStep :=
    if cb_is_punct p "," then
        cb_seq_rest (cb_advance p) allow_in (List.cons first List.empty)
    else ExStep.ex_ok first (cb_unnest p)

/// The remaining `e` items, accumulating newest-first.
///
/// Entered just past a comma, so it parses an ITEM first and only then looks for
/// another comma. Checking for the comma here instead was a real bug: `a, b` came out as
/// just `a`, because the cursor was on `b` and the loop read that as "no more items".
#[terminating]
def cb_seq_rest (p : CbP) (allow_in : Bool) (acc : List CbExpr) : ExStep :=
    match cb_parse_assign p allow_in {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok e q => cb_seq_more q allow_in (List.cons e acc),
    }

/// After one item: a comma continues the sequence, anything else ends it.
#[terminating]
def cb_seq_more (p : CbP) (allow_in : Bool) (acc : List CbExpr) : ExStep :=
    if cb_is_punct p "," then cb_seq_rest (cb_advance p) allow_in acc
    else cb_seq_done acc p

/// One item is that item; more than one is a sequence.
#[terminating]
def cb_seq_done (acc : List CbExpr) (p : CbP) : ExStep :=
    let rev := List.reverse acc in
    match rev {
        List.empty => cb_expect_ex p "an expression",
        List.cons only rest =>
            match rest {
                List.empty => ExStep.ex_ok only (cb_unnest p),
                _ => cb_seq_build rev only p,
            },
    }

#[terminating]
def cb_seq_build (rev : List CbExpr) (only : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from (CbExpr.span only) (cb_end_here p) in
    ExStep.ex_ok (cb_ex (CbExprNode.ex_seq rev) span) (cb_unnest p)

/// An assignment: a conditional, or `target op= value`.
///
/// The target is parsed at the CONDITIONAL level, which is what makes `a = b = c`
/// right-associative and `a ? b : c = d` a conditional rather than an assignment.
#[terminating]
def cb_parse_assign (p : CbP) (allow_in : Bool) : ExStep :=
    let c := cb_parse_cond p allow_in in
    match c {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok lhs q => cb_assign_tail lhs q allow_in,
    }

/// The assignment operator at the cursor, if any.
#[terminating]
def cb_at_assign (p : CbP) : Option CbAssignOp :=
    match CbTok.kind (cb_peek p) {
        CbTokKind.cb_tk_punct text => cb_assign_op_of text,
        _ => Option.none,
    }

#[terminating]
def cb_assign_tail (lhs : CbExpr) (p : CbP) (allow_in : Bool) : ExStep :=
    match cb_at_assign p {
        Option.none => ExStep.ex_ok lhs (cb_unnest p),
        Option.some op => cb_assign_value lhs op p allow_in,
    }

#[terminating]
def cb_assign_value (lhs : CbExpr) (op : CbAssignOp) (p : CbP) (allow_in : Bool) : ExStep :=
    let r := cb_parse_assign (cb_advance p) allow_in in
    match r {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok rhs q => cb_assign_check lhs op rhs q,
    }

#[terminating]
def cb_assign_check (lhs : CbExpr) (op : CbAssignOp) (rhs : CbExpr) (p : CbP) : ExStep :=
    match cb_check_target lhs op {
        Option.some e => ExStep.ex_err e,
        Option.none => cb_assign_build lhs op rhs p,
    }

#[terminating]
def cb_assign_build (lhs : CbExpr) (op : CbAssignOp) (rhs : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from (CbExpr.span lhs) (CbExpr.span rhs) in
    ExStep.ex_ok (cb_ex (CbExprNode.ex_assign op lhs rhs) span) (cb_unnest p)

/// A conditional: `test ? a : b`, else the climb's bottom.
#[terminating]
def cb_parse_cond (p : CbP) (allow_in : Bool) : ExStep :=
    let b := cb_parse_binary p 1i64 allow_in in
    match b {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok test q =>
            (if cb_is_punct q "?" then cb_cond_branches test q allow_in
                else ExStep.ex_ok test (cb_unnest q)),
    }

#[terminating]
def cb_cond_branches (test : CbExpr) (p : CbP) (allow_in : Bool) : ExStep :=
    let a := cb_parse_assign (cb_advance p) true in
    match a {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok then_ q => cb_cond_colon test then_ q allow_in,
    }

#[terminating]
def cb_cond_colon (test : CbExpr) (then_ : CbExpr) (p : CbP) (allow_in : Bool) : ExStep :=
    let c := cb_eat_punct p ":" in
    match c {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok r => cb_cond_else test then_ r allow_in,
    }

#[terminating]
def cb_cond_else (test : CbExpr) (then_ : CbExpr) (p : CbP) (allow_in : Bool) : ExStep :=
    let a := cb_parse_assign p allow_in in
    match a {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok else_ q => cb_cond_build test then_ else_ q,
    }

#[terminating]
def cb_cond_build (test : CbExpr) (then_ : CbExpr) (else_ : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from (CbExpr.span test) (CbExpr.span else_) in
    ExStep.ex_ok (cb_ex (CbExprNode.ex_cond test then_ else_) span) (cb_unnest p)

/// Precedence climbing from binding power `min_prec`.
///
/// A right-associative operator recurses at `prec`, so an operator of the same
/// precedence is taken again on the right and `a ** b ** c` nests right. A
/// left-associative one recurses at `prec + 1`, leaving the same-precedence operator
/// to the outer loop so `a - b - c` nests left.
#[terminating]
def cb_parse_binary (p : CbP) (min_prec : I64) (allow_in : Bool) : ExStep :=
    let u := cb_parse_unary p in
    match u {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok lhs q => cb_binary_loop lhs q min_prec allow_in,
    }

/// The operator at the cursor: its precedence and whether it is right-associative.
/// `none` for a non-operator, and for `in` where the caller forbade it.
/// The binary operator at the cursor, as its SPELLING.
///
/// A `String` rather than a `(precedence, associativity)` pair: the pair would have to
/// be read twice (once for the precedence, once for the associativity), and `Pair
/// I64 Bool` has no `Copy` instance in `init`, so the two halves are re-derived from
/// the spelling instead. `**` is the only right-associative operator in the grammar.
#[terminating]
def cb_at_binary (p : CbP) (allow_in : Bool) : Option String :=
    cb_binary_lexeme (cb_peek p) allow_in

/// The binary operator's spelling a token carries, if it can be one here.
#[terminating]
def cb_binary_lexeme (t : CbTok) (allow_in : Bool) : Option String :=
    match CbTok.kind t {
        CbTokKind.cb_tk_punct s => cb_binary_allow s allow_in,
        CbTokKind.cb_tk_keyword w => cb_binary_allow w allow_in,
        _ => Option.none,
    }

/// `text`, if it is a binary operator the caller permits here.
#[terminating]
def cb_binary_allow (text : String) (allow_in : Bool) : Option String :=
    if Bool.and (Bool.not allow_in) (String.beq text "in") then Option.none
    else if I64.beq (cb_bin_prec text) 0i64 then Option.none
    else Option.some text

#[terminating]
def cb_binary_loop (lhs : CbExpr) (p : CbP) (min_prec : I64) (allow_in : Bool) : ExStep :=
    match cb_at_binary p allow_in {
        Option.none => ExStep.ex_ok lhs (cb_unnest p),
        Option.some text => cb_binary_take lhs p min_prec allow_in text,
    }

#[terminating]
def cb_binary_take (lhs : CbExpr) (p : CbP) (min_prec : I64) (allow_in : Bool)
    (text : String) : ExStep :=
    if I64.lt (cb_bin_prec text) min_prec then ExStep.ex_ok lhs (cb_unnest p)
    else cb_binary_take_do lhs p allow_in min_prec text

/// The take, from an already-computed precedence and associativity.
#[terminating]
def cb_binary_take_do (lhs : CbExpr) (p : CbP) (allow_in : Bool) (min_prec : I64)
    (text : String) : ExStep :=
    cb_binary_rhs lhs p allow_in min_prec (cb_bin_prec text) (String.beq text "**")

/// The right operand, then the node, then back to the loop at the CALLER's `min_prec`.
#[terminating]
def cb_binary_rhs (lhs : CbExpr) (p : CbP) (allow_in : Bool) (min_prec : I64) (prec : I64)
    (right_assoc : Bool) : ExStep :=
    let text := cb_tok_lexeme (cb_peek p) in
    cb_binary_parse lhs text (cb_advance p) allow_in min_prec prec right_assoc

#[terminating]
def cb_binary_parse (lhs : CbExpr) (text : String) (p : CbP) (allow_in : Bool)
    (min_prec : I64) (prec : I64) (right_assoc : Bool) : ExStep :=
    let next := (if right_assoc then prec else I64.add prec 1i64) in
    let r := cb_parse_binary p next allow_in in
    match r {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok rhs q => cb_binary_node lhs text rhs q allow_in min_prec,
    }

/// A token's raw operator spelling, without a diagnostic's backticks.
#[terminating]
def cb_tok_lexeme (t : CbTok) : String :=
    match CbTok.kind t {
        CbTokKind.cb_tk_punct s => s,
        CbTokKind.cb_tk_keyword w => w,
        _ => "",
    }

/// Build the node: `ex_logical` for a short-circuiting operator, `ex_binary`
/// otherwise, then continue the climb.
#[terminating]
def cb_binary_node (lhs : CbExpr) (text : String) (rhs : CbExpr) (p : CbP) (allow_in : Bool)
    (min_prec : I64) : ExStep :=
    match cb_logic_op_of text {
        Option.some op => cb_binary_logic lhs op rhs p allow_in min_prec,
        Option.none => cb_binary_plain lhs text rhs p allow_in min_prec,
    }

#[terminating]
def cb_binary_logic (lhs : CbExpr) (op : CbLogicOp) (rhs : CbExpr) (p : CbP) (allow_in : Bool)
    (min_prec : I64) : ExStep :=
    let span := cb_span_from (CbExpr.span lhs) (CbExpr.span rhs) in
    match cb_mix_check lhs op rhs span {
        Option.some e => ExStep.ex_err e,
        Option.none =>
            cb_binary_loop (cb_ex (CbExprNode.ex_logical op lhs rhs) span) p min_prec allow_in,
    }

#[terminating]
def cb_binary_plain (lhs : CbExpr) (text : String) (rhs : CbExpr) (p : CbP) (allow_in : Bool)
    (min_prec : I64) : ExStep :=
    let span := cb_span_from (CbExpr.span lhs) (CbExpr.span rhs) in
    match cb_bin_op_of text {
        Option.some op =>
            cb_binary_loop (cb_ex (CbExprNode.ex_binary op lhs rhs) span) p min_prec allow_in,
        Option.none => ExStep.ex_err (cb_parse_error span (String.concat "unknown operator " text)),
    }

/// `??` may not mix with `&&` or `||` without parentheses: the spec makes it a
/// SyntaxError so the grouping cannot be silently wrong.
#[terminating]
def cb_mix_check (lhs : CbExpr) (op : CbLogicOp) (rhs : CbExpr) (span : CbSpan)
    : Option CbError :=
    match op {
        CbLogicOp.cb_logic_nullish =>
            (if Bool.or (cb_is_shortcircuit lhs) (cb_is_shortcircuit rhs) then
                Option.some (cb_parse_error span
                    "`??` may not be mixed with `||` or `&&` without parentheses")
                else Option.none),
        CbLogicOp.cb_logic_and => cb_mix_other lhs rhs span,
        CbLogicOp.cb_logic_or => cb_mix_other lhs rhs span,
    }

#[terminating]
def cb_mix_other (lhs : CbExpr) (rhs : CbExpr) (span : CbSpan) : Option CbError :=
    if Bool.or (cb_is_nullish_expr lhs) (cb_is_nullish_expr rhs) then
        Option.some (cb_parse_error span
            "`??` may not be mixed with `||` or `&&` without parentheses")
    else Option.none

/// Whether the expression is an `&&`/`||` (a short-circuit that is not `??`).
#[terminating]
def cb_is_shortcircuit (e : CbExpr) : Bool :=
    cb_shortcircuit_of (CbExpr.node e)

/// Whether a node is a parenthesised group, which the spec lets mix freely.
def cb_is_paren_node (n : CbExprNode) : Bool :=
    match n {
        CbExprNode.ex_paren _ => true,
        _ => false,
    }

#[terminating]
def cb_shortcircuit_of (n : CbExprNode) : Bool :=
    match n {
        CbExprNode.ex_paren _ => false,
        CbExprNode.ex_logical op _ _ =>
            match op {
                CbLogicOp.cb_logic_nullish => false,
                CbLogicOp.cb_logic_and => true,
                CbLogicOp.cb_logic_or => true,
            },
        _ => false,
    }

/// Whether the expression is a `??`.
#[terminating]
def cb_is_nullish_expr (e : CbExpr) : Bool :=
    cb_nullish_of (CbExpr.node e)

#[terminating]
def cb_nullish_of (n : CbExprNode) : Bool :=
    match n {
        CbExprNode.ex_paren _ => false,
        CbExprNode.ex_logical op _ _ =>
            match op {
                CbLogicOp.cb_logic_nullish => true,
                CbLogicOp.cb_logic_and => false,
                CbLogicOp.cb_logic_or => false,
            },
        _ => false,
    }

// ─── assignment targets ───

/// Whether `e` may be assigned to, and if not, why.
///
/// The simple targets are an identifier and a member access; a destructuring pattern
/// is a later phase. `(a) = 1` IS legal and `(a + b) = 1` is not, and parentheses leave
/// no node of their own, so this reads the NODE.
#[terminating]
def cb_check_target (e : CbExpr) (op : CbAssignOp) : Option CbError :=
    cb_target_of (CbExpr.node e) (CbExpr.span e) (CbAssignOp.name op)

#[terminating]
/// A parenthesised assignment target, checked on what it wraps.
def cb_target_op (inner : CbExpr) (op : String) : Option CbError :=
    cb_target_of (CbExpr.node inner) (CbExpr.span inner) op

def cb_target_of (n : CbExprNode) (span : CbSpan) (op : String) : Option CbError :=
    match n {
        CbExprNode.ex_paren inner => cb_target_op inner op,
        CbExprNode.ex_ident _ => Option.none,
        // An array or object literal on the left of an operator reaches this
        // check only parenthesised (`([a]) = b`) or under a COMPOUND operator
        // (`[a] += b`): the cover-grammar lookahead diverts the plain-`=` form
        // to the destructuring parser before an expression is ever built. Both
        // remainders are the spec's early SyntaxError, so they are reported as
        // one rather than as a missing feature.
        CbExprNode.ex_array _ => Option.some (cb_parse_error span
            (String.concat "invalid destructuring assignment target for `"
                (String.concat op "`"))),
        CbExprNode.ex_object _ => Option.some (cb_parse_error span
            (String.concat "invalid destructuring assignment target for `"
                (String.concat op "`"))),
        // An optional chain is never an assignment target: the spec makes
        // `a?.b = 1` an early SyntaxError, so the parser rejects it rather
        // than the interpreter guessing what a short-circuited write means.
        CbExprNode.ex_member _obj _key _computed optional =>
            if optional then Option.some (cb_parse_error span
                (String.concat "an optional chain cannot be assigned to: invalid target for `"
                    (String.concat op "`")))
            else Option.none,
        _ => Option.some (cb_parse_error span
            (String.concat "invalid assignment target for `" (String.concat op "`"))),
    }

/// The same for `++`/`--`, which the spec restricts identically.
#[terminating]
def cb_check_update_target (e : CbExpr) : Option CbError :=
    cb_update_target_of (CbExpr.node e) (CbExpr.span e)

#[terminating]
def cb_update_target_of (n : CbExprNode) (span : CbSpan) : Option CbError :=
    match n {
        CbExprNode.ex_paren inner => cb_check_update_target inner,
        CbExprNode.ex_ident _ => Option.none,
        CbExprNode.ex_member _obj _key _computed optional =>
            if optional then Option.some (cb_parse_error span
                "an optional chain cannot be updated: invalid target for `++` or `--`")
            else Option.none,
        _ => Option.some (cb_parse_error span "invalid target for `++` or `--`"),
    }

// ─── unary and update ───

/// A unary expression: a prefix operator on a unary expression, a prefix `++`/`--`,
/// or the postfix chain.
#[terminating]
def cb_parse_unary (p : CbP) : ExStep :=
    match cb_un_op_of (cb_peek p) {
        Option.some op => cb_unary_operand op p,
        Option.none => cb_parse_unary_update p,
    }

#[terminating]
def cb_unary_operand (op : CbUnOp) (p : CbP) : ExStep :=
    let d := cb_descend p in
    match d {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_unary_inner op q,
    }

#[terminating]
def cb_unary_inner (op : CbUnOp) (p : CbP) : ExStep :=
    let start := cb_pos p in
    let u := cb_parse_unary (cb_advance p) in
    match u {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok operand q => cb_unary_build op start operand q,
    }

#[terminating]
def cb_unary_build (op : CbUnOp) (start : I64) (operand : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_at start (CbExpr.span operand) in
    ExStep.ex_ok (cb_ex (CbExprNode.ex_unary op operand) span) (cb_unnest p)

/// A prefix `++`/`--`, else the postfix chain.
#[terminating]
def cb_parse_unary_update (p : CbP) : ExStep :=
    if cb_is_punct p "++" then cb_prefix_update CbUpdateOp.cb_update_inc p
    else if cb_is_punct p "--" then cb_prefix_update CbUpdateOp.cb_update_dec p
    else cb_parse_postfix p

#[terminating]
def cb_prefix_update (op : CbUpdateOp) (p : CbP) : ExStep :=
    let d := cb_descend p in
    match d {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_prefix_inner op q,
    }

#[terminating]
def cb_prefix_inner (op : CbUpdateOp) (p : CbP) : ExStep :=
    let start := cb_pos p in
    let u := cb_parse_unary (cb_advance p) in
    match u {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok target q => cb_prefix_build op start target q,
    }

#[terminating]
def cb_prefix_build (op : CbUpdateOp) (start : I64) (target : CbExpr) (p : CbP) : ExStep :=
    match cb_check_update_target target {
        Option.some e => ExStep.ex_err e,
        Option.none => cb_prefix_ok op start target p,
    }

#[terminating]
def cb_prefix_ok (op : CbUpdateOp) (start : I64) (target : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_at start (CbExpr.span target) in
    ExStep.ex_ok (cb_ex (CbExprNode.ex_update op true target) span) (cb_unnest p)

// ─── postfix: member access, calls, postfix update ───

#[terminating]
def cb_parse_postfix (p : CbP) : ExStep :=
    let b := cb_parse_primary p in
    match b {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok base q => cb_postfix_loop base q,
    }

/// Extend `e` with the next suffix until the token is no longer one.
#[terminating]
def cb_postfix_loop (e : CbExpr) (p : CbP) : ExStep :=
    if cb_is_punct p "." then cb_member_dot e p
    else if cb_is_punct p "[" then cb_member_index e p
    else if cb_is_punct p "(" then cb_call_args e p
    else if cb_is_punct p "?." then cb_optional_tail e p
    else if cb_is_punct p "++" then cb_postfix_update CbUpdateOp.cb_update_inc e p
    else if cb_is_punct p "--" then cb_postfix_update CbUpdateOp.cb_update_dec e p
    else if cb_is_template_head p then cb_tagged_template e p
    else if cb_is_template_plain p then cb_tagged_plain e p
    else ExStep.ex_ok e (cb_unnest p)

// ─── optional chaining ───

/// `e?.` followed by its operand: a property name (`a?.b`), a computed key
/// (`a?.[k]`), or an argument list (`a?.(xs)`). The token after `?.` decides,
/// which is why this is one dispatch rather than three entries in the loop.
///
/// Two spec corners are refused with positioned errors rather than guessed:
/// a DIGIT after `?.` (`a?.3:0` is the conditional `a ? .3 : 0`, which needs
/// backtracking this descent parser does not do), and a template after `?.`
/// (an optional tagged template).
#[terminating]
def cb_optional_tail (e : CbExpr) (p : CbP) : ExStep :=
    let k := CbTok.kind (cb_peek2 p) in
    match k {
        CbTokKind.cb_tk_ident _ => cb_member_dot_opt e p,
        CbTokKind.cb_tk_keyword _ => cb_member_dot_opt e p,
        CbTokKind.cb_tk_punct s =>
            if String.beq s "[" then cb_member_index_opt e p
            else if String.beq s "(" then cb_call_opt e p
            else cb_optional_error e p,
        _ => cb_optional_error e p,
    }

#[terminating]
def cb_optional_error (e : CbExpr) (p : CbP) : ExStep :=
    let _e : CbExpr := e in
    ExStep.ex_err (cb_parse_error (cb_peek_span p)
        (cb_expect_message p "a property name, `[` or `(` after `?.`"))

/// `e?.name`: the optional dot member. A keyword after the dot is a legal
/// property name here exactly as it is after a plain dot.
#[terminating]
def cb_member_dot_opt (e : CbExpr) (p : CbP) : ExStep :=
    match cb_prop_name (cb_peek2 p) {
        Option.some name => cb_member_dot_opt_build e name p,
        Option.none => cb_expect_ex p "a property name after `?.`",
    }

#[terminating]
def cb_member_dot_opt_build (e : CbExpr) (name : String) (p : CbP) : ExStep :=
    let key := cb_ex (CbExprNode.ex_ident name) (CbTok.span (cb_peek2 p)) in
    let after := cb_advance (cb_advance p) in
    let span := cb_span_from (CbExpr.span e) (CbTok.span (cb_peek2 p)) in
    cb_postfix_loop (cb_ex (CbExprNode.ex_member e key false true) span) after

/// `e?.[key]`: `p` is on `?.`, so the `[` is the next token and the key
/// expression starts two advances out.
#[terminating]
def cb_member_index_opt (e : CbExpr) (p : CbP) : ExStep :=
    let k := cb_parse_expr (cb_advance (cb_advance p)) true in
    match k {
        ExStep.ex_err err => ExStep.ex_err err,
        ExStep.ex_ok key q => cb_member_index_opt_close e key q,
    }

#[terminating]
def cb_member_index_opt_close (e : CbExpr) (key : CbExpr) (p : CbP) : ExStep :=
    let c := cb_eat_punct p "]" in
    match c {
        StStep.st_err err => ExStep.ex_err err,
        StStep.st_ok q => cb_member_index_opt_build e key q,
    }

#[terminating]
def cb_member_index_opt_build (e : CbExpr) (key : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from (CbExpr.span e) (cb_end_here p) in
    cb_postfix_loop (cb_ex (CbExprNode.ex_member e key true true) span) p

/// `e?.(args)`: the optional call.
#[terminating]
def cb_call_opt (e : CbExpr) (p : CbP) : ExStep :=
    let a := cb_parse_args_paren (cb_advance (cb_advance p)) List.empty in
    match a {
        ArgsStep.args_err err => ExStep.ex_err err,
        ArgsStep.args_ok args q => cb_call_opt_build e args q,
    }

#[terminating]
def cb_call_opt_build (e : CbExpr) (args : List CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from (CbExpr.span e) (cb_end_here p) in
    cb_postfix_loop (cb_ex (CbExprNode.ex_call e args true) span) p

/// Whether the cursor is on a template HEAD, which after an expression opens a
/// TAGGED template. There is no line-terminator restriction here -- Node reads
/// `tag\n`abc`` as one tagged template -- so the token kind alone decides.
#[terminating]
def cb_is_template_head (p : CbP) : Bool :=
    let k := CbTok.kind (cb_peek p) in
    match k {
        CbTokKind.cb_tk_template_head _ => true,
        _ => false,
    }

/// Whether the cursor is on a substitution-free template, which after an
/// expression is a tagged template with one quasi and no values.
#[terminating]
def cb_is_template_plain (p : CbP) : Bool :=
    let k := CbTok.kind (cb_peek p) in
    match k {
        CbTokKind.cb_tk_template_plain _ => true,
        _ => false,
    }

/// `tag`head${e}...tail``: the tag is the expression already built, and the
/// head token is at `p`.
#[terminating]
def cb_tagged_template (e : CbExpr) (p : CbP) : ExStep :=
    let k := CbTok.kind (cb_peek p) in
    match k {
        CbTokKind.cb_tk_template_head text =>
            cb_template_subst (cb_advance p) (Option.some e) (CbExpr.span e)
                (List.cons text List.empty) List.empty,
        _ => ExStep.ex_ok e (cb_unnest p),
    }

/// `tag`plain``: one quasi, no substitutions.
#[terminating]
def cb_tagged_plain (e : CbExpr) (p : CbP) : ExStep :=
    let k := CbTok.kind (cb_peek p) in
    match k {
        CbTokKind.cb_tk_template_plain text =>
            let span := cb_span_from (CbExpr.span e) (CbTok.span (cb_peek p)) in
            let node := cb_ex (CbExprNode.ex_template (Option.some e)
                (List.cons text List.empty) List.empty) span in
            cb_postfix_loop node (cb_advance p),
        _ => ExStep.ex_ok e (cb_unnest p),
    }

// ─── template literals ───

/// A substitution's expression, then whatever template token follows it. The
/// `}` that closes a substitution never reaches the parser -- the LEXER consumes
/// it and resumes template scanning -- so the token after the expression IS the
/// next middle or tail. `quasis` and `exprs` are accumulated reversed; a
/// template with n substitutions has n+1 quasis.
#[terminating]
def cb_template_subst (p : CbP) (tag : Option CbExpr) (at : CbSpan) (quasis : List CbStr)
    (exprs : List CbExpr) : ExStep :=
    match cb_parse_expr p true {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok v q => cb_template_after_expr tag at quasis (List.cons v exprs) q,
    }

#[terminating]
def cb_template_after_expr (tag : Option CbExpr) (at : CbSpan) (quasis : List CbStr)
    (exprs : List CbExpr) (p : CbP) : ExStep :=
    let k := CbTok.kind (cb_peek p) in
    match k {
        CbTokKind.cb_tk_template_middle text =>
            cb_template_subst (cb_advance p) tag at (List.cons text quasis) exprs,
        CbTokKind.cb_tk_template_tail text =>
            let span := cb_span_from at (CbTok.span (cb_peek p)) in
            let node := cb_ex (CbExprNode.ex_template tag (List.reverse (List.cons text quasis))
                (List.reverse exprs)) span in
            cb_postfix_loop node (cb_advance p),
        _ => ExStep.ex_err (cb_parse_error (cb_peek_span p)
            (cb_expect_message p "a template middle or tail")),
    }

/// `e.name`. A keyword after the dot is a legal property name (`a.if`).
#[terminating]
def cb_member_dot (e : CbExpr) (p : CbP) : ExStep :=
    match cb_prop_name (cb_peek2 p) {
        Option.some name => cb_member_dot_build e name p,
        Option.none => cb_expect_ex p "a property name",
    }

#[terminating]
def cb_member_dot_build (e : CbExpr) (name : String) (p : CbP) : ExStep :=
    let key := cb_ex (CbExprNode.ex_ident name) (CbTok.span (cb_peek2 p)) in
    let after := cb_advance (cb_advance p) in
    let span := cb_span_from (CbExpr.span e) (CbTok.span (cb_peek2 p)) in
    cb_postfix_loop (cb_ex (CbExprNode.ex_member e key false false) span) after

/// `e[index]`.
#[terminating]
def cb_member_index (e : CbExpr) (p : CbP) : ExStep :=
    let k := cb_parse_expr (cb_advance p) true in
    match k {
        ExStep.ex_err err => ExStep.ex_err err,
        ExStep.ex_ok key q => cb_member_index_close e key q,
    }

#[terminating]
def cb_member_index_close (e : CbExpr) (key : CbExpr) (p : CbP) : ExStep :=
    let c := cb_eat_punct p "]" in
    match c {
        StStep.st_err err => ExStep.ex_err err,
        StStep.st_ok q => cb_member_index_build e key q,
    }

#[terminating]
def cb_member_index_build (e : CbExpr) (key : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from (CbExpr.span e) (cb_end_here p) in
    cb_postfix_loop (cb_ex (CbExprNode.ex_member e key true false) span) p

/// `e(args)`.
#[terminating]
def cb_call_args (e : CbExpr) (p : CbP) : ExStep :=
    let a := cb_parse_args_paren (cb_advance p) List.empty in
    match a {
        ArgsStep.args_err err => ExStep.ex_err err,
        ArgsStep.args_ok args q => cb_call_build e args q,
    }

#[terminating]
def cb_call_build (e : CbExpr) (args : List CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from (CbExpr.span e) (cb_end_here p) in
    cb_postfix_loop (cb_ex (CbExprNode.ex_call e args false) span) p

/// An argument list after its `(`, through and including the `)`.
#[terminating]
def cb_parse_args_paren (p : CbP) (acc : List CbExpr) : ArgsStep :=
    if cb_is_punct p ")" then ArgsStep.args_ok (List.reverse acc) (cb_advance p)
    else cb_parse_one_arg p acc

#[terminating]
def cb_parse_one_arg (p : CbP) (acc : List CbExpr) : ArgsStep :=
    if cb_is_punct p "..." then cb_spread_arg p acc
    else cb_plain_arg p acc

#[terminating]
def cb_spread_arg (p : CbP) (acc : List CbExpr) : ArgsStep :=
    let at := cb_tok_span_here p in
    let a := cb_parse_assign (cb_advance p) true in
    match a {
        ExStep.ex_err e => ArgsStep.args_err e,
        ExStep.ex_ok v q => cb_spread_push at v q acc,
    }

#[terminating]
def cb_spread_push (at : CbSpan) (v : CbExpr) (p : CbP) (acc : List CbExpr) : ArgsStep :=
    let span := cb_span_from at (CbExpr.span v) in
    cb_arg_sep p (List.cons (cb_ex (CbExprNode.ex_spread v) span) acc)

#[terminating]
def cb_plain_arg (p : CbP) (acc : List CbExpr) : ArgsStep :=
    let a := cb_parse_assign p true in
    match a {
        ExStep.ex_err e => ArgsStep.args_err e,
        ExStep.ex_ok e q => cb_arg_sep q (List.cons e acc),
    }

#[terminating]
def cb_arg_sep (p : CbP) (acc : List CbExpr) : ArgsStep :=
    if cb_is_punct p "," then cb_parse_args_paren (cb_advance p) acc
    else if cb_is_punct p ")" then ArgsStep.args_ok (List.reverse acc) (cb_advance p)
    else ArgsStep.args_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "`,` or `)`"))

/// The current token's span, as a node start.
#[terminating]
def cb_tok_span_here (p : CbP) : CbSpan := cb_peek_span p

/// A postfix `++`/`--`, which must be on its operand's line: a line terminator makes
/// it a PREFIX operator on the next statement, which is ASI's third rule.
#[terminating]
def cb_postfix_update (op : CbUpdateOp) (e : CbExpr) (p : CbP) : ExStep :=
    if cb_nl_before p then ExStep.ex_ok e (cb_unnest p)
    else
        match cb_check_update_target e {
            Option.some err => ExStep.ex_err err,
            Option.none => cb_postfix_ok op e p,
        }

#[terminating]
def cb_postfix_ok (op : CbUpdateOp) (e : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from (CbExpr.span e) (CbTok.span (cb_peek p)) in
    cb_postfix_loop (cb_ex (CbExprNode.ex_update op false e) span) (cb_advance p)

// ─── primary expressions ───

/// A primary expression: a literal, a name, `this`, an array or object literal, a
/// function or arrow, a template, `new`, or a parenthesised expression.
///
/// The deferred constructs are refused HERE, at the token that starts them, so a
/// class or a module hears "not supported yet" rather than "expected an expression".
#[terminating]
def cb_parse_primary (p : CbP) : ExStep :=
    cb_primary_kind (CbTok.kind (cb_peek p)) p

#[terminating]
def cb_primary_kind (k : CbTokKind) (p : CbP) : ExStep :=
    match k {
        CbTokKind.cb_tk_number v is_int => cb_primary_lit (CbExprNode.ex_num v is_int) p,
        CbTokKind.cb_tk_string s => cb_primary_lit (CbExprNode.ex_str s) p,
        CbTokKind.cb_tk_regex pattern flags => cb_primary_lit (CbExprNode.ex_regex pattern flags) p,
        CbTokKind.cb_tk_template_head text =>
            cb_template_subst (cb_advance p) Option.none (cb_peek_span p)
                (List.cons text List.empty) List.empty,
        CbTokKind.cb_tk_template_plain s => cb_primary_lit (CbExprNode.ex_str s) p,
        CbTokKind.cb_tk_ident name => cb_primary_ident name p,
        CbTokKind.cb_tk_keyword w => cb_primary_keyword w p,
        CbTokKind.cb_tk_punct _ => cb_primary_punct p,
        CbTokKind.cb_tk_eof => cb_expect_ex p "an expression",
        CbTokKind.cb_tk_template_middle _ => cb_expect_ex p "an expression",
        CbTokKind.cb_tk_template_tail _ => cb_expect_ex p "an expression",
    }

/// A literal token: the node spans the token itself.
#[terminating]
def cb_primary_lit (node : CbExprNode) (p : CbP) : ExStep :=
    ExStep.ex_ok (cb_ex node (cb_peek_span p)) (cb_advance p)

/// An identifier: a name, an arrow's single parameter (`x => x`), or `async`
/// introducing one of its two deferred forms.
///
/// `async` is NOT a keyword: the lexer leaves it an ordinary identifier because it
/// is context-sensitive (`lexer.mo`), so the two constructs it can introduce are
/// recognised HERE, where the following token is visible. Refusing it in
/// `cb_primary_keyword` would be wrong, and refusing it unconditionally here would
/// reject `var async = 1`, which is legal.
#[terminating]
def cb_primary_ident (name : String) (p : CbP) : ExStep :=
    if cb_tok_is_punct (cb_peek2 p) "=>" then cb_arrow_single name p
    else if cb_ident_starts_async name p then
        ExStep.ex_err (cb_deferred_at (cb_peek_span p) cb_async_what)
    else cb_primary_lit (CbExprNode.ex_ident name) p

/// `x => body`: the single-parameter arrow.
///
/// The parameter is a `CbPat`, not an expression, so `x => x` and `x.y => x` are
/// told apart at parse time -- the latter is a SyntaxError in the spec, not a
/// semantic question.
///
/// The body is either an expression (`x => x + 1`) or a block (`x => { … }`),
/// and which one it is decides where the arrow's span ends and whether the
/// result can be an assignment target. `expr_body` carries the expression form
/// and `block_body` the statement form, exactly as `ex_arrow` is shaped.
#[terminating]
def cb_arrow_single (name : String) (p : CbP) : ExStep :=
    let at : CbSpan := cb_peek_span p in
    let param : CbParam := { pat := CbPat.cb_pat_ident name, default := Option.none,
        rest := false, span := at } in
    // Skip the name and the `=>`.
    let p2 : CbP := cb_advance (cb_advance p) in
    cb_arrow_body (List.cons param List.empty) at p2

/// The `=>` has been consumed: an expression body or a block body.
#[terminating]
def cb_arrow_body (params : List CbParam) (at : CbSpan) (p : CbP) : ExStep :=
    if cb_is_punct p "{" then cb_arrow_block params at p
    else cb_arrow_expr_body params at (cb_parse_assign p true)

/// `x => { … }`: a statement list, which is NOT an object literal. The
/// distinction is made by the position (a block is a statement context), which
/// is why this is decided here rather than in the expression parser.
#[terminating]
def cb_arrow_block (params : List CbParam) (at : CbSpan) (p : CbP) : ExStep :=
    match cb_eat_punct p "{" {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_arrow_block_of params at (cb_parse_block_stmts q List.empty),
    }

#[terminating]
def cb_arrow_block_of (params : List CbParam) (at : CbSpan) (step : StmtsStep) : ExStep :=
    match step {
        StmtsStep.stmts_err e => ExStep.ex_err e,
        StmtsStep.stmts_ok body q =>
            ExStep.ex_ok (cb_ex (CbExprNode.ex_arrow params Option.none body)
                (cb_span_from at (cb_end_here q))) (cb_unnest q),
    }

#[terminating]
def cb_arrow_expr_body (params : List CbParam) (at : CbSpan) (step : ExStep) : ExStep :=
    match step {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok value q =>
            ExStep.ex_ok (cb_ex (CbExprNode.ex_arrow params (Option.some value) List.empty)
                (cb_span_from at (CbExpr.span value))) q,
    }

/// The two forms `async` introduces, named once so the parser and its test agree.
pub def cb_async_what : String := "an `async` function or arrow"

/// Whether `name` is `async` used as the PREFIX of a function or arrow, which is the
/// one position where it is not an ordinary identifier: `async function`, `async x =>
/// ...`, `async (x) => ...`. `newline_before` is checked because ASI forbids a line
/// terminator here -- `async \n function` is two statements, not one construct.
#[terminating]
def cb_ident_starts_async (name : String) (p : CbP) : Bool :=
    if Bool.not (String.beq name "async") then false
    else if CbTok.newline_before (cb_peek2 p) then false
    else cb_tok_starts_async_operand (cb_peek2 p)

/// Whether `t` can follow `async` in one of its two forms: the `function` keyword, or
/// a parameter list / single parameter beginning an arrow.
#[terminating]
def cb_tok_starts_async_operand (t : CbTok) : Bool :=
    match CbTok.kind t {
        CbTokKind.cb_tk_keyword w => String.beq w "function",
        CbTokKind.cb_tk_ident _ => true,
        CbTokKind.cb_tk_punct s => String.beq s "(",
        _ => false,
    }

/// A keyword that starts an expression, or a construct a later phase owns.
#[terminating]
def cb_primary_keyword (w : String) (p : CbP) : ExStep :=
    if String.beq w "this" then cb_primary_lit CbExprNode.ex_this p
    else if String.beq w "null" then cb_primary_lit CbExprNode.ex_null p
    else if String.beq w "true" then cb_primary_lit (CbExprNode.ex_bool true) p
    else if String.beq w "false" then cb_primary_lit (CbExprNode.ex_bool false) p
    else if String.beq w "new" then cb_parse_new p
    else if String.beq w "function" then cb_primary_function p
    else if String.beq w "class" then cb_parse_class_expr p
    else if String.beq w "await" then ExStep.ex_err (cb_deferred_at (cb_peek_span p) "`await`")
    else if String.beq w "yield" then ExStep.ex_err (cb_deferred_at (cb_peek_span p) "`yield`")
    else if String.beq w "super" then ExStep.ex_err (cb_deferred_at (cb_peek_span p) "`super`")
    else if String.beq w "import" then ExStep.ex_err (cb_deferred_at (cb_peek_span p) "a module `import`")
    else cb_expect_ex p "an expression"

// ─── new ───

/// `new F(args)` and `new F`. The callee is a MemberExpression -- a primary
/// plus `.`/`[]` tails, NO calls -- then an optional argument list, which is
/// why the callee loop below is not `cb_postfix_loop`: `new f()` means new (f)
/// with args (), and parsing the callee with the full postfix loop would read
/// it as new (f ()), calling `f` before constructing anything.
#[terminating]
def cb_parse_new (p : CbP) : ExStep :=
    let at : CbSpan := cb_peek_span p in
    let d := cb_descend p in
    match d {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_new_callee at (cb_advance q),
    }

#[terminating]
def cb_new_callee (at : CbSpan) (p : CbP) : ExStep :=
    let b := cb_parse_primary p in
    match b {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok base q => cb_new_member_loop at base q,
    }

/// The member-only tail loop. A `new` callee can itself be a `new` expression
/// (`new new F()`), which `cb_parse_primary` already recurses into.
#[terminating]
def cb_new_member_loop (at : CbSpan) (e : CbExpr) (p : CbP) : ExStep :=
    if cb_is_punct p "." then cb_new_member_dot at e p
    else if cb_is_punct p "[" then cb_new_member_index at e p
    else cb_new_args at e p

#[terminating]
def cb_new_member_dot (at : CbSpan) (e : CbExpr) (p : CbP) : ExStep :=
    match cb_prop_name (cb_peek2 p) {
        Option.some name => cb_new_member_dot_build at e name p,
        Option.none => cb_expect_ex p "a property name",
    }

#[terminating]
def cb_new_member_dot_build (at : CbSpan) (e : CbExpr) (name : String) (p : CbP) : ExStep :=
    let key := cb_ex (CbExprNode.ex_ident name) (CbTok.span (cb_peek2 p)) in
    let after := cb_advance (cb_advance p) in
    let span := cb_span_from (CbExpr.span e) (CbTok.span (cb_peek2 p)) in
    cb_new_member_loop at (cb_ex (CbExprNode.ex_member e key false false) span) after

#[terminating]
def cb_new_member_index (at : CbSpan) (e : CbExpr) (p : CbP) : ExStep :=
    let k := cb_parse_expr (cb_advance p) true in
    match k {
        ExStep.ex_err err => ExStep.ex_err err,
        ExStep.ex_ok key q => cb_new_member_index_close at e key q,
    }

#[terminating]
def cb_new_member_index_close (at : CbSpan) (e : CbExpr) (key : CbExpr) (p : CbP) : ExStep :=
    let c := cb_eat_punct p "]" in
    match c {
        StStep.st_err err => ExStep.ex_err err,
        StStep.st_ok q => cb_new_member_index_build at e key q,
    }

#[terminating]
def cb_new_member_index_build (at : CbSpan) (e : CbExpr) (key : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from (CbExpr.span e) (cb_end_here p) in
    cb_new_member_loop at (cb_ex (CbExprNode.ex_member e key true false) span) p

/// The optional argument list: `new F` and `new F()` are distinguished by
/// `parens`, which the AST carries so a render does not invent parentheses.
#[terminating]
def cb_new_args (at : CbSpan) (callee : CbExpr) (p : CbP) : ExStep :=
    if cb_is_punct p "(" then
        let a := cb_parse_args_paren (cb_advance p) List.empty in
        match a {
            ArgsStep.args_err err => ExStep.ex_err err,
            ArgsStep.args_ok args q => cb_new_build at callee args true q,
        }
    else cb_new_build at callee List.empty false p

#[terminating]
def cb_new_build (at : CbSpan) (callee : CbExpr) (args : List CbExpr) (parens : Bool)
    (p : CbP) : ExStep :=
    let finish : CbSpan := if parens then cb_end_here p else CbExpr.span callee in
    let span := cb_span_from at finish in
    ExStep.ex_ok (cb_ex (CbExprNode.ex_new callee args parens) span) (cb_unnest p)

// ─── class ───
//
// The core form Phase 2b lands: `class C { constructor (…) { … } name (…) { … } }`,
// as a declaration (the name is required and binds lexically) and as an expression
// (the name is optional and binds inside the body). `extends`, `static` elements,
// accessors, computed names, generator/async methods and fields are refused BY NAME
// -- each names the phase that owns it -- so a class that uses one hears "not
// supported yet" at the token that starts it rather than a misleading parse error.

/// `class C { … }` as a statement. The name is required; a missing one is a
/// positioned parse error, not a refusal.
#[terminating]
def cb_stmt_class (p : CbP) : StmtStep :=
    let at : CbSpan := cb_peek_span p in
    let q : CbP := cb_advance p in
    match cb_ident_of (cb_peek q) {
        Option.some name =>
            let r : CbP := cb_advance q in
            match cb_class_open r {
                ClassStep.class_err e => StmtStep.stmt_err e,
                ClassStep.class_ok elts z => cb_stmt_class_build at name elts z,
            },
        Option.none =>
            StmtStep.stmt_err (cb_parse_error (cb_peek_span q) (cb_expect_message q "a class name")),
    }

#[terminating]
def cb_stmt_class_build (at : CbSpan) (name : String) (elts : List CbClassElt) (p : CbP)
    : StmtStep :=
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_class name elts) (cb_span_from at (cb_end_here p))) p

/// `class C? { … }` as an expression. The name is optional; `extends` is a
/// keyword token, so it cannot be mistaken for one.
#[terminating]
def cb_parse_class_expr (p : CbP) : ExStep :=
    let at : CbSpan := cb_peek_span p in
    let q : CbP := cb_advance p in
    match cb_ident_of (cb_peek q) {
        Option.some name =>
            let r : CbP := cb_advance q in
            cb_class_expr_open at (Option.some name) r,
        Option.none => cb_class_expr_open at Option.none q,
    }

#[terminating]
def cb_class_expr_open (at : CbSpan) (name : Option String) (p : CbP) : ExStep :=
    match cb_class_open p {
        ClassStep.class_err e => ExStep.ex_err e,
        ClassStep.class_ok elts q =>
            ExStep.ex_ok (cb_ex (CbExprNode.ex_class name elts) (cb_span_from at (cb_end_here q))) q,
    }

/// After the name: `extends` is refused by name (the prototype parent chain and
/// `super` are later phases), then the body.
#[terminating]
def cb_class_open (p : CbP) : ClassStep :=
    match CbTok.kind (cb_peek p) {
        CbTokKind.cb_tk_keyword w =>
            if String.beq w "extends" then
                ClassStep.class_err (cb_deferred_at (cb_peek_span p) "class `extends`")
            else cb_class_brace p,
        _ => cb_class_brace p,
    }

#[terminating]
def cb_class_brace (p : CbP) : ClassStep :=
    match cb_eat_punct p "{" {
        StStep.st_err e => ClassStep.class_err e,
        StStep.st_ok q => cb_class_elts q List.empty false,
    }

/// The element loop. `seen_ctor` carries the duplicate-constructor early error:
/// a second `constructor` is a positioned parse error, not a refusal.
#[terminating]
def cb_class_elts (p : CbP) (acc : List CbClassElt) (seen_ctor : Bool) : ClassStep :=
    if cb_is_punct p "}" then ClassStep.class_ok (List.reverse acc) (cb_advance p)
    else cb_class_elt p acc seen_ctor

#[terminating]
def cb_class_elt (p : CbP) (acc : List CbClassElt) (seen_ctor : Bool) : ClassStep :=
    if cb_is_punct p ";" then cb_class_elts (cb_advance p) acc seen_ctor
    else if cb_is_punct p "[" then
        ClassStep.class_err (cb_deferred_at (cb_peek_span p) "computed class element names")
    else if cb_is_punct p "*" then
        ClassStep.class_err (cb_deferred_at (cb_peek_span p) "generator methods")
    else
        match cb_prop_name (cb_peek p) {
            Option.some name => cb_class_elt_named name p acc seen_ctor,
            Option.none =>
                ClassStep.class_err (cb_parse_error (cb_peek_span p)
                    (cb_expect_message p "a class element name")),
        }

/// A named element. The token AFTER the name decides what it is: `(` makes it a
/// method (so `static() {}` is a method named `static`), and the contextual
/// modifiers -- `static`, `get`, `set`, `async` -- are refused by name when they
/// introduce one rather than name one.
#[terminating]
def cb_class_elt_named (name : String) (p : CbP) (acc : List CbClassElt) (seen_ctor : Bool)
    : ClassStep :=
    if cb_tok_is_punct (cb_peek2 p) "(" then cb_class_method name p acc seen_ctor
    else if String.beq name "static" then
        ClassStep.class_err (cb_deferred_at (cb_peek_span p) "static class elements")
    else if String.beq name "get" then
        ClassStep.class_err (cb_deferred_at (cb_peek_span p) "class accessors")
    else if String.beq name "set" then
        ClassStep.class_err (cb_deferred_at (cb_peek_span p) "class accessors")
    else if String.beq name "async" then
        ClassStep.class_err (cb_deferred_at (cb_peek_span p) "async class methods")
    else if cb_tok_is_punct (cb_peek2 p) "*" then
        ClassStep.class_err (cb_deferred_at (cb_peek_span p) "generator methods")
    else if cb_tok_is_punct (cb_peek2 p) "=" then
        ClassStep.class_err (cb_deferred_at (cb_peek_span p) "class fields")
    else if cb_tok_is_punct (cb_peek2 p) ";" then
        ClassStep.class_err (cb_deferred_at (cb_peek_span p) "class fields")
    else
        ClassStep.class_err (cb_parse_error (cb_peek_span p)
            (cb_expect_message p "`(` after a class element name"))

/// `name (params) { body }` -- p is ON the name, so the `(` is the next token.
#[terminating]
def cb_class_method (name : String) (p : CbP) (acc : List CbClassElt) (seen_ctor : Bool)
    : ClassStep :=
    let at : CbSpan := cb_peek_span p in
    let is_ctor : Bool := String.beq name "constructor" in
    if Bool.and is_ctor seen_ctor then
        ClassStep.class_err (cb_parse_error at "duplicate constructor in a class body")
    else
        match cb_eat_punct (cb_advance p) "(" {
            StStep.st_err e => ClassStep.class_err e,
            StStep.st_ok q =>
                cb_class_method_params at name is_ctor (cb_parse_params q List.empty) acc seen_ctor,
        }

#[terminating]
def cb_class_method_params (at : CbSpan) (name : String) (is_ctor : Bool) (step : ParamsStep)
    (acc : List CbClassElt) (seen_ctor : Bool) : ClassStep :=
    match step {
        ParamsStep.params_err e => ClassStep.class_err e,
        ParamsStep.params_ok params q =>
            cb_class_method_body at name is_ctor params q acc seen_ctor,
    }

#[terminating]
def cb_class_method_body (at : CbSpan) (name : String) (is_ctor : Bool) (params : List CbParam)
    (p : CbP) (acc : List CbClassElt) (seen_ctor : Bool) : ClassStep :=
    match cb_eat_punct p "{" {
        StStep.st_err e => ClassStep.class_err e,
        StStep.st_ok q =>
            cb_class_method_body_of at name is_ctor params (cb_parse_block_stmts q List.empty)
                acc seen_ctor,
    }

#[terminating]
def cb_class_method_body_of (at : CbSpan) (name : String) (is_ctor : Bool) (params : List CbParam)
    (step : StmtsStep) (acc : List CbClassElt) (seen_ctor : Bool) : ClassStep :=
    match step {
        StmtsStep.stmts_err e => ClassStep.class_err e,
        StmtsStep.stmts_ok body q =>
            cb_class_method_build at name is_ctor params body q acc seen_ctor,
    }

#[terminating]
def cb_class_method_build (at : CbSpan) (name : String) (is_ctor : Bool) (params : List CbParam)
    (body : List CbStmt) (p : CbP) (acc : List CbClassElt) (seen_ctor : Bool) : ClassStep :=
    let span : CbSpan := cb_span_from at (cb_end_here p) in
    if is_ctor then
        cb_class_elts p (List.cons (CbClassElt.cb_elt_ctor params body span) acc) true
    else
        cb_class_elts p (List.cons (CbClassElt.cb_elt_method name params body span) acc) seen_ctor

/// A `function` EXPRESSION: `function name?(params) { body }`, with the name
/// optional (and, when present, scoped to the function itself).
#[terminating]
def cb_primary_function (p : CbP) : ExStep :=
    let at : CbSpan := cb_peek_span p in
    let after_kw : CbP := cb_advance p in
    if cb_is_punct after_kw "*" then
        ExStep.ex_err (cb_deferred_at (cb_span_from at (cb_peek_span after_kw)) "a generator")
    else cb_fn_expr_name at after_kw

/// The optional name, then `(`.
#[terminating]
def cb_fn_expr_name (at : CbSpan) (p : CbP) : ExStep :=
    let id : Option String := cb_ident_of (cb_peek p) in
    match id {
        Option.some name => cb_fn_expr_params at (Option.some name) (cb_advance p),
        Option.none => cb_fn_expr_params at Option.none p,
    }

#[terminating]
def cb_fn_expr_params (at : CbSpan) (name : Option String) (p : CbP) : ExStep :=
    match cb_eat_punct p "(" {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_fn_expr_params_of at name (cb_parse_params q List.empty),
    }

#[terminating]
def cb_fn_expr_params_of (at : CbSpan) (name : Option String) (step : ParamsStep) : ExStep :=
    match step {
        ParamsStep.params_err e => ExStep.ex_err e,
        ParamsStep.params_ok params q => cb_fn_expr_body at name params q,
    }

#[terminating]
def cb_fn_expr_body (at : CbSpan) (name : Option String) (params : List CbParam) (p : CbP)
    : ExStep :=
    match cb_eat_punct p "{" {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_fn_expr_body_of at name params (cb_parse_block_stmts q List.empty),
    }

#[terminating]
def cb_fn_expr_body_of (at : CbSpan) (name : Option String) (params : List CbParam)
    (step : StmtsStep) : ExStep :=
    match step {
        StmtsStep.stmts_err e => ExStep.ex_err e,
        StmtsStep.stmts_ok body q =>
            ExStep.ex_ok (cb_ex (CbExprNode.ex_function name params body)
                (cb_span_from at (cb_end_here q))) (cb_unnest q),
    }

/// A punctuator that starts an expression.
#[terminating]
def cb_primary_punct (p : CbP) : ExStep :=
    if cb_is_punct p "(" then cb_primary_paren p
    else if cb_is_punct p "[" then cb_primary_array_or_dest p
    else if cb_is_punct p "{" then cb_primary_object_or_dest p
    else cb_expect_ex p "an expression"

/// `[` at a primary position: a destructuring assignment target when the
/// group's matching `]` is followed by a plain `=` (the cover grammar), an
/// array literal otherwise. The lookahead is what keeps the target grammar
/// and the expression grammar from sharing a parse: a cover form that is
/// illegal in value position never has to parse as one.
#[terminating]
def cb_primary_array_or_dest (p : CbP) : ExStep :=
    if cb_group_is_dest_target p then cb_dest_assign_open p
    else cb_primary_array p

/// `{` at a primary position: the same cover-grammar question as `[`. A `{` at
/// STATEMENT position never reaches here -- the statement dispatch reads it as
/// a block -- so `({ a } = o)` is the form this exists for.
#[terminating]
def cb_primary_object_or_dest (p : CbP) : ExStep :=
    if cb_group_is_dest_target p then cb_dest_assign_open p
    else cb_primary_object p

/// `( … )`: a parenthesised expression, or an arrow's parameter list.
///
/// The two are not distinguishable until the `)` is reached, so the group is
/// re-read as a PARAMETER LIST whenever its matching `)` is followed by `=>`
/// (`cb_group_is_arrow_params`). That lookahead is what keeps `(a, b) => …`
/// from being parsed as the comma EXPRESSION `a, b`, and it is a bracket-depth
/// scan rather than a shape test so that defaults (`(a = 1) => …`) and rest
/// parameters (`(...xs) => …`) are recognised too; every other group falls
/// through to the ordinary expression rule.
///
/// `inner_at` (`p` past the `(`) is not carried: `CbP` is a token list with no
/// index, so the arrow case reads the parameters from `p` itself, which is
/// exactly the cursor the `(` opened.
/// The `advance` happens INSIDE the match arm, off the descended cursor `q`.
///
/// Binding `let inner_at := cb_advance p` before the match looks cleaner and is
/// wrong: `d` was computed from `p`, so the arm's `q` and the `inner_at` binding
/// then both derive from one affine `p` and the second read sees the moved value.
/// The symptom is the parameter lookahead answering FALSE, i.e. every
/// parenthesised arrow falling through to "must be names".
#[terminating]
def cb_primary_paren (p : CbP) : ExStep :=
    let open_at : CbSpan := cb_peek_span p in
    let d := cb_descend p in
    match d {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_paren_inner q open_at,
    }

/// `p` is the cursor ON the `(`: the ordinary path re-enters `cb_parse_expr` from
/// `p`, which is the token the group opens with.
///
/// Only ONE `CbP` parameter. An earlier version took the cursor twice (`p` and
/// `cb_advance p`); when two arguments both derive from one affine cursor the
/// second compiles as a read of the MOVED value, so the arrow lookahead answered
/// FALSE and every parenthesised arrow fell through to "must be names".
#[terminating]
def cb_paren_inner (p : CbP) (open_at : CbSpan) : ExStep :=
    if cb_group_is_arrow_params (cb_advance p) then
        // The parameters are read from the token after the `(`.
        cb_arrow_after_group open_at (cb_parse_params (cb_advance p) List.empty)
    else cb_paren_expr p

/// The parameter list has been read, so the cursor is already past its `)`: one
/// more advance steps over the `=>` and leaves it at the body.
///
/// `cb_parse_params` consumes the `)` itself, which is why this advances exactly
/// once more -- stepping over the `)` as well would start the body one token too
/// far.
#[terminating]
def cb_arrow_after_group (at : CbSpan) (step : ParamsStep) : ExStep :=
    match step {
        ParamsStep.params_err e => ExStep.ex_err e,
        ParamsStep.params_ok params q => cb_arrow_body params at (cb_advance q),
    }

#[terminating]
def cb_paren_expr (p : CbP) : ExStep :=
    paren_after_open (cb_peek_span p) (cb_parse_expr (cb_advance p) true)

#[terminating]
def paren_after_open (open_at : CbSpan) (step : ExStep) : ExStep :=
    match step {
        ExStep.ex_err err => ExStep.ex_err err,
        ExStep.ex_ok inner q => cb_paren_close open_at inner q,
    }

#[terminating]
def cb_paren_close (open_at : CbSpan) (inner : CbExpr) (p : CbP) : ExStep :=
    let c := cb_eat_punct p ")" in
    match c {
        StStep.st_err err => ExStep.ex_err err,
        StStep.st_ok q => cb_paren_after open_at inner q,
    }

#[terminating]
def cb_paren_after (open_at : CbSpan) (inner : CbExpr) (p : CbP) : ExStep :=
    if cb_is_punct p "=>" then
        // A group that the lookahead did not recognise but that is followed by
        // `=>` is a parameter list the pattern grammar will grow into; name the
        // one form it cannot be.
        ExStep.ex_err (cb_parse_error (cb_span_from open_at (cb_peek_span p))
            "an arrow's parameter list must be names")
    else ExStep.ex_ok (cb_ex (CbExprNode.ex_paren inner)
        (cb_span_from open_at (cb_end_here p))) (cb_unnest p)

/// The parameter list has been read; wrap it as an arrow whose body starts at
/// `p` (which is past the `=>`).
///
/// A block body is a STATEMENT LIST, not an object literal, because the position
/// after `=>` is a statement context.
#[terminating]
def cb_arrow_from_params (step : ParamsStep) (at : CbSpan) (p : CbP) : ExStep :=
    match step {
        ParamsStep.params_err e => ExStep.ex_err e,
        ParamsStep.params_ok params q => cb_arrow_body params at q,
    }

/// Whether the tokens from `p` form `params ) =>`: an identifier or `,` up to a
/// `)`, and then `=>`.
///
/// The scan counts BRACKET depth rather than recognising parameter shapes,
/// because a default initializer (`(a = f(x)) => …`) is an arbitrary expression
/// and a rest parameter (`(...xs) => …`) is not a name. Strings, templates and
/// regexes are single tokens, so their brackets cannot unbalance the count. A
/// group whose matching `)` is followed by `=>` has no meaning but a parameter
/// list, which is the spec's CoverParenthesizedExpressionAndArrowParameterList
/// rule; a group that is not (`(a + b)`, `(1)`) falls through to the ordinary
/// expression rule.
#[terminating]
def cb_group_is_arrow_params (p : CbP) : Bool :=
    cb_scan_group (cb_peek p) p 0i64

/// Walk to the group's matching `)`. `t` is the token at `p` and `depth` counts
/// the openers seen since the scan began: the group closes when a closer arrives
/// at depth 0, and the answer is whether `=>` follows it.
///
/// The `=>` test uses `cb_peek (cb_advance p)`, NOT `cb_peek2 p`: `p` IS the
/// cursor on `t`, so the token after the closer is the one `cb_advance p` leads
/// to. Testing `cb_peek2` here looks one token too far and never sees the arrow.
#[terminating]
def cb_scan_group (t : CbTok) (p : CbP) (depth : I64) : Bool :=
    if CbTok.is_eof t then false
    else if cb_tok_opens t then cb_scan_group_next p (depth + 1i64)
    else if cb_tok_closes t then
        if I64.beq depth 0i64 then cb_tok_is_punct (cb_peek (cb_advance p)) "=>"
        else cb_scan_group_next p (depth - 1i64)
    else cb_scan_group_next p depth

/// Continue the scan with the NEXT token: `t` is at `p`, so the walk advances
/// and reads the head there.
#[terminating]
def cb_scan_group_next (p : CbP) (depth : I64) : Bool :=
    cb_scan_group (cb_peek (cb_advance p)) (cb_advance p) depth

/// Whether the token opens a bracket the depth count must track.
#[terminating]
def cb_tok_opens (t : CbTok) : Bool :=
    Bool.or (cb_tok_is_punct t "(")
        (Bool.or (cb_tok_is_punct t "[") (cb_tok_is_punct t "{"))

/// Whether the bracket group at the cursor is a destructuring assignment
/// target: the token after its matching close is a plain `=`.
///
/// The scan counts BRACKET depth exactly as the arrow-parameter lookahead
/// (`cb_scan_group`) does -- strings, templates and regexes are single tokens,
/// so their brackets cannot unbalance the count -- and it starts one token
/// PAST the opener, so a closer at depth 0 is the group's own close.
///
/// Only the plain `=` diverts to the target grammar: `==` compares, `=>`
/// belongs to an arrow, and a compound operator (`[a] += b`) falls through to
/// the ordinary expression rule, where the target check reports the spec's
/// early SyntaxError rather than a missing feature.
#[terminating]
def cb_group_is_dest_target (p : CbP) : Bool :=
    cb_scan_dest (cb_peek (cb_advance p)) (cb_advance p) 0i64

#[terminating]
def cb_scan_dest (t : CbTok) (p : CbP) (depth : I64) : Bool :=
    if CbTok.is_eof t then false
    else if cb_tok_opens t then cb_scan_dest_next p (depth + 1i64)
    else if cb_tok_closes t then
        if I64.beq depth 0i64 then cb_tok_is_punct (cb_peek (cb_advance p)) "="
        else cb_scan_dest_next p (depth - 1i64)
    else cb_scan_dest_next p depth

#[terminating]
def cb_scan_dest_next (p : CbP) (depth : I64) : Bool :=
    cb_scan_dest (cb_peek (cb_advance p)) (cb_advance p) depth

/// Whether the token closes one.
#[terminating]
def cb_tok_closes (t : CbTok) : Bool :=
    Bool.or (cb_tok_is_punct t ")")
        (Bool.or (cb_tok_is_punct t "]") (cb_tok_is_punct t "}"))
/// An expression's node, for a `match` (whose scrutinee must be a name).
#[terminating]
def cb_node_of_expr (e : CbExpr) : CbExprNode := CbExpr.node e

// ─── array and object literals ───

/// An array's elements, after its `[`.
///
/// A HOLE (`[a, , b]`) has no value, and `ex_array`'s payload is a `List CbExpr`, so a
/// hole is marked with `cb_h Ole`, an identifier whose name is empty. The lexer cannot
/// produce an empty identifier, so the mark is unambiguous; the evaluator reads it as
/// an elision.
#[terminating]
def cb_primary_array (p : CbP) : ExStep :=
    cb_array_items (cb_advance p) (cb_tok_span_here p) List.empty

#[terminating]
def cb_array_items (p : CbP) (start : CbSpan) (acc : List CbExpr) : ExStep :=
    if cb_is_punct p "]" then cb_array_closed start acc (cb_advance p)
    else cb_array_item p start acc

#[terminating]
def cb_array_item (p : CbP) (start : CbSpan) (acc : List CbExpr) : ExStep :=
    if cb_is_punct p "," then cb_array_items (cb_advance p) start (List.cons cb_hole acc)
    else if cb_is_punct p "..." then cb_array_spread (cb_advance p) (cb_tok_span_here p) start acc
    else cb_array_plain p start acc

/// The elision marker: an identifier with an empty name.
#[terminating]
def cb_hole : CbExpr := cb_ex (CbExprNode.ex_ident "") (CbSpan.zero 0i64)

#[terminating]
def cb_array_spread (p : CbP) (at : CbSpan) (start : CbSpan) (acc : List CbExpr) : ExStep :=
    match cb_parse_assign p true {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok v q => cb_array_after (List.cons (cb_ex (CbExprNode.ex_spread v)
            (cb_span_from at (CbExpr.span v))) acc) start q,
    }

#[terminating]
def cb_array_plain (p : CbP) (start : CbSpan) (acc : List CbExpr) : ExStep :=
    let a := cb_parse_assign p true in
    match a {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok v q => cb_array_after (List.cons v acc) start q,
    }

#[terminating]
def cb_array_closed (start : CbSpan) (acc : List CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from start (cb_end_here p) in
    ExStep.ex_ok (cb_ex (CbExprNode.ex_array (List.reverse acc)) span) p

#[terminating]
def cb_array_after (acc : List CbExpr) (start : CbSpan) (p : CbP) : ExStep :=
    if cb_is_punct p "," then cb_array_items (cb_advance p) start acc
    else if cb_is_punct p "]" then cb_array_closed start acc (cb_advance p)
    else cb_expect_ex p "`,` or `]`"

// ─── object literals ───

/// An object's properties, after its `{`.
#[terminating]
def cb_primary_object (p : CbP) : ExStep :=
    cb_object_props (cb_advance p) (cb_tok_span_here p) List.empty

#[terminating]
def cb_object_props (p : CbP) (start : CbSpan) (acc : List CbProp) : ExStep :=
    if cb_is_punct p "}" then cb_object_closed start acc (cb_advance p)
    else if cb_is_punct p "..." then cb_object_spread (cb_advance p) (cb_tok_span_here p) acc
    else if cb_is_punct p "[" then cb_object_computed (cb_advance p) (cb_tok_span_here p) start acc
    else cb_object_named p start acc

#[terminating]
def cb_object_closed (start : CbSpan) (acc : List CbProp) (p : CbP) : ExStep :=
    let span := cb_span_from start (cb_end_here p) in
    ExStep.ex_ok (cb_ex (CbExprNode.ex_object (List.reverse acc)) span) p

#[terminating]
def cb_object_spread (p : CbP) (at : CbSpan) (acc : List CbProp) : ExStep :=
    match cb_parse_assign p true {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok v q => cb_object_spread_push at v q acc,
    }

#[terminating]
def cb_object_spread_push (at : CbSpan) (v : CbExpr) (p : CbP) (acc : List CbProp) : ExStep :=
    let prop : CbProp := { key := Option.some "...", key_expr := Option.none, value := v,
        shorthand := false, span := cb_span_from at (CbExpr.span v) } in
    cb_object_after (List.cons prop acc) p

/// `[k]: v`.
#[terminating]
def cb_object_computed (p : CbP) (at : CbSpan) (start : CbSpan) (acc : List CbProp) : ExStep :=
    match cb_parse_expr p true {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok key q => cb_object_computed_close at start acc key q,
    }

#[terminating]
def cb_object_computed_close (at : CbSpan) (start : CbSpan) (acc : List CbProp) (key : CbExpr)
    (p : CbP) : ExStep :=
    match cb_eat_punct p "]" {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_object_computed_colon at start acc key q,
    }

#[terminating]
def cb_object_computed_colon (at : CbSpan) (start : CbSpan) (acc : List CbProp) (key : CbExpr)
    (p : CbP) : ExStep :=
    match cb_eat_punct p ":" {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_object_computed_value at start acc key q,
    }

#[terminating]
def cb_object_computed_value (at : CbSpan) (start : CbSpan) (acc : List CbProp) (key : CbExpr)
    (p : CbP) : ExStep :=
    match cb_parse_assign p true {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok v q => cb_object_computed_push at start acc key v q,
    }

#[terminating]
def cb_object_computed_push (at : CbSpan) (start : CbSpan) (acc : List CbProp) (key : CbExpr)
    (v : CbExpr) (p : CbP) : ExStep :=
    let prop : CbProp := { key := Option.none, key_expr := Option.some key, value := v,
        shorthand := false, span := cb_span_from at (CbExpr.span v) } in
    cb_object_after (List.cons prop acc) p

/// `k: v` or a shorthand `k`.
#[terminating]
def cb_object_named (p : CbP) (start : CbSpan) (acc : List CbProp) : ExStep :=
    match cb_prop_name (cb_peek p) {
        Option.some name => cb_object_named_have name (cb_advance p) start acc,
        Option.none => cb_expect_ex p "a property name",
    }

#[terminating]
def cb_object_named_have (name : String) (p : CbP) (start : CbSpan) (acc : List CbProp)
    : ExStep :=
    if cb_is_punct p ":" then cb_object_named_value name (cb_advance p) start acc
    else if cb_is_punct p "," then cb_object_shorthand name p start acc
    else if cb_is_punct p "}" then cb_object_shorthand name p start acc
    else if cb_is_punct p "(" then
        ExStep.ex_err (cb_deferred_at (cb_peek_span p) "a method shorthand in an object literal")
    else cb_expect_ex p "`:`"

#[terminating]
def cb_object_named_value (name : String) (p : CbP) (start : CbSpan) (acc : List CbProp)
    : ExStep :=
    match cb_parse_assign p true {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok v q => cb_object_named_push name v q start acc,
    }

#[terminating]
def cb_object_named_push (name : String) (v : CbExpr) (p : CbP) (start : CbSpan)
    (acc : List CbProp) : ExStep :=
    let prop : CbProp := { key := Option.some name, key_expr := Option.none, value := v,
        shorthand := false, span := cb_span_from (CbExpr.span v) (CbExpr.span v) } in
    cb_object_after (List.cons prop acc) p

/// `{ x }` is `{ x: x }`, and the shorthand flag says the source did not spell it.
#[terminating]
def cb_object_shorthand (name : String) (p : CbP) (start : CbSpan) (acc : List CbProp) : ExStep :=
    let value := cb_ex (CbExprNode.ex_ident name) (cb_peek_span p) in
    let prop : CbProp := { key := Option.some name, key_expr := Option.none, value := value,
        shorthand := true, span := cb_peek_span p } in
    cb_object_after (List.cons prop acc) p

#[terminating]
def cb_object_after (acc : List CbProp) (p : CbP) : ExStep :=
    if cb_is_punct p "," then cb_object_props (cb_advance p) (cb_tok_span_here p) acc
    else if cb_is_punct p "}" then
        cb_object_after_close acc (cb_advance p)
    else cb_expect_ex p "`,` or `}`"

/// Close an object after its last property: the span comes from the properties, which
/// are then moved into the node, so `acc` is named once each.
#[terminating]
def cb_object_after_close (acc : List CbProp) (p : CbP) : ExStep :=
    let acc2 := acc in
    let start := cb_span_of_props acc2 p in
    cb_object_closed start acc2 p

/// The start of an object, recovered from its first property: an object literal is
/// only closed after at least one property here, so the list is never empty.
#[terminating]
def cb_span_of_props (acc : List CbProp) (p : CbP) : CbSpan :=
    match acc {
        List.empty => cb_end_here p,
        List.cons first rest => CbProp.span_of first,
    }

pub def CbProp.span_of (prop : CbProp) : CbSpan :=
    match prop {
        { span, .. } => span,
    }

// ─── statements ───

/// A block's statements, through and including its `}`.
#[terminating]
def cb_parse_block_stmts (p : CbP) (acc : List CbStmt) : StmtsStep :=
    if cb_is_punct p "}" then StmtsStep.stmts_ok (List.reverse acc) (cb_advance p)
    else if cb_at_eof p then StmtsStep.stmts_err (cb_parse_error (cb_peek_span p)
        (cb_expect_message p "`}`"))
    else cb_block_stmt p acc

#[terminating]
def cb_block_stmt (p : CbP) (acc : List CbStmt) : StmtsStep :=
    match cb_parse_stmt p {
        StmtStep.stmt_err e => StmtsStep.stmts_err e,
        StmtStep.stmt_ok s q => cb_parse_block_stmts q (List.cons s acc),
    }

/// One statement, by its leading token.
#[terminating]
def cb_parse_stmt (p : CbP) : StmtStep :=
    match cb_descend p {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_stmt_dispatch q,
    }

#[terminating]
def cb_stmt_dispatch (p : CbP) : StmtStep :=
    cb_stmt_by_kind (CbTok.kind (cb_peek p)) p

#[terminating]
def cb_stmt_by_kind (k : CbTokKind) (p : CbP) : StmtStep :=
    match k {
        CbTokKind.cb_tk_punct s => cb_stmt_punct s p,
        CbTokKind.cb_tk_keyword w => cb_stmt_keyword w p,
        CbTokKind.cb_tk_ident _ => cb_stmt_ident p,
        _ => cb_expr_stmt p,
    }

/// A statement starting with an identifier is either a labelled statement
/// (`outer: while …`) or an expression statement.
///
/// A label is detected by the `:` after the identifier, which needs one token of
/// lookahead -- that is `cb_peek2`. Everything else falls through to the expression
/// parser: `a: 1` is a label, `a ? 1 : 2` is not, and the `:` alone is what tells them
/// apart.
#[terminating]
def cb_stmt_ident (p : CbP) : StmtStep :=
    cb_stmt_ident_at (cb_peek_span p) (cb_tok_is_colon (CbTok.kind (cb_peek2 p))) p

#[terminating]
def cb_stmt_ident_at (at : CbSpan) (labelled : Bool) (p : CbP) : StmtStep :=
    if labelled then cb_label_of at (cb_ident_of (cb_peek p)) p
    else cb_expr_stmt p

/// `name : statement`. The label's own body is parsed with the ordinary statement
/// parser, so a label may prefix any statement -- `outer: { break outer; }` is legal
/// JavaScript, and refusing a non-loop body here would be wrong.
///
/// Three early errors are MISSING here. All three are accepted by this parser and rejected
/// by node, which makes the engine accept programs the spec calls syntax errors:
///
///   * `continue l` where `l` names a statement that is not an iteration statement;
///   * `break l` / `continue l` where `l` names nothing at all;
///   * a duplicate label in the same run of nested labels (`a: a: ;`).
///
/// None of them is caught downstream. `cb_label_match` matches the INNERMOST enclosing
/// label, which is not the same as rejecting a duplicate -- `a: { a: { break a; } }` breaks
/// the inner label and runs, where node refuses the program. And an unknown label matches
/// nothing, so the `break`/`continue` completes normally instead of failing.
///
/// What is needed is small and does NOT wait for the resolver: the parser would carry the
/// set of labels it is inside of, plus for each whether the labelled statement was an
/// iteration statement (the same `CbStmtNode` test `cb_labeled_dispatch` makes at run time).
/// A duplicate is then a lookup on the way in, and an unknown or non-loop target a lookup on
/// `break`/`continue`. Recorded in the plan as a follow-up rather than left silent.
#[terminating]
def cb_label_of (at : CbSpan) (name : Option String) (p : CbP) : StmtStep :=
    match name {
        Option.none => StmtStep.stmt_err (cb_parse_error (cb_peek_span p)
            (cb_expect_message p "a label name")),
        Option.some n => cb_label_body at n (cb_eat_punct (cb_advance p) ":"),
    }

#[terminating]
def cb_label_body (at : CbSpan) (name : String) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_label_stmt at name (cb_parse_stmt q),
    }

#[terminating]
def cb_label_stmt (at : CbSpan) (name : String) (step : StmtStep) : StmtStep :=
    match step {
        StmtStep.stmt_err e => StmtStep.stmt_err e,
        StmtStep.stmt_ok body q => cb_label_build at name body q,
    }

#[terminating]
def cb_label_build (at : CbSpan) (name : String) (body : CbStmt) (p : CbP) : StmtStep :=
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_labeled name body)
        (cb_span_from at (CbStmt.span body))) (cb_unnest p)

/// Is the token kind the `:` punctuator?
#[terminating]
def cb_tok_is_colon (k : CbTokKind) : Bool :=
    match k {
        CbTokKind.cb_tk_punct s => String.beq s ":",
        _ => false,
    }

#[terminating]
def cb_stmt_punct (s : String) (p : CbP) : StmtStep :=
    if String.beq s "{" then cb_stmt_block p
    else if String.beq s ";" then cb_stmt_empty p
    else cb_expr_stmt p

#[terminating]
def cb_stmt_keyword (w : String) (p : CbP) : StmtStep :=
    if String.beq w "var" then cb_stmt_var CbBindKind.cb_bind_var p
    else if String.beq w "let" then cb_stmt_var CbBindKind.cb_bind_let p
    else if String.beq w "const" then cb_stmt_var CbBindKind.cb_bind_const p
    else if String.beq w "function" then cb_stmt_function p
    else if String.beq w "if" then cb_stmt_if p
    else if String.beq w "while" then cb_stmt_while p
    else if String.beq w "do" then cb_stmt_do p
    else if String.beq w "for" then cb_stmt_for p
    else if String.beq w "switch" then cb_stmt_switch p
    else if String.beq w "try" then cb_stmt_try p
    else if String.beq w "throw" then cb_stmt_throw p
    else if String.beq w "return" then cb_stmt_return p
    else if String.beq w "break" then cb_stmt_break p
    else if String.beq w "continue" then cb_stmt_continue p
    else if String.beq w "debugger" then cb_stmt_debugger p
    else if String.beq w "with" then cb_deferred_stmt (cb_peek_span p) "`with`"
    else if String.beq w "class" then cb_stmt_class p
    else if String.beq w "import" then cb_deferred_stmt (cb_peek_span p) "a module `import`"
    else if String.beq w "export" then cb_deferred_stmt (cb_peek_span p) "a module `export`"
    else cb_expr_stmt p

/// The "not implemented" failure. `with` is a REJECTED construct on purpose (plan
/// §7.2), not a strict-mode side effect, so it is refused in every mode.
#[terminating]
def cb_deferred_stmt (span : CbSpan) (what : String) : StmtStep :=
    StmtStep.stmt_err (cb_deferred_at span what)

#[terminating]
def cb_stmt_empty (p : CbP) : StmtStep :=
    StmtStep.stmt_ok (cb_stmt CbStmtNode.st_empty (cb_peek_span p)) (cb_advance p)

#[terminating]
def cb_stmt_debugger (p : CbP) : StmtStep :=
    let at := cb_peek_span p in
    match cb_semicolon (cb_advance p) {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_debugger_build at q,
    }

#[terminating]
def cb_debugger_build (at : CbSpan) (p : CbP) : StmtStep :=
    let span := cb_span_from at (cb_end_here p) in
    StmtStep.stmt_ok (cb_stmt CbStmtNode.st_debugger span) p

#[terminating]
def cb_stmt_block (p : CbP) : StmtStep :=
    cb_block_of (cb_peek_span p) (cb_parse_block_stmts (cb_advance p) List.empty)

#[terminating]
def cb_block_of (at : CbSpan) (step : StmtsStep) : StmtStep :=
    match step {
        StmtsStep.stmts_err e => StmtStep.stmt_err e,
        StmtsStep.stmts_ok body q => cb_block_build at body q,
    }

#[terminating]
def cb_block_build (at : CbSpan) (body : List CbStmt) (p : CbP) : StmtStep :=
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_block body) (cb_span_from at (cb_end_here p))) p

/// An expression statement, with the directive-prologue check.
#[terminating]
def cb_expr_stmt (p : CbP) : StmtStep :=
    cb_expr_stmt_of (cb_peek_span p) (cb_parse_expr p true)

#[terminating]
def cb_expr_stmt_of (at : CbSpan) (step : ExStep) : StmtStep :=
    match step {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok e q => cb_expr_stmt_semi at e q,
    }

#[terminating]
def cb_expr_stmt_semi (at : CbSpan) (e : CbExpr) (p : CbP) : StmtStep :=
    match cb_semicolon p {
        StStep.st_err err => StmtStep.stmt_err err,
        StStep.st_ok q => cb_expr_stmt_build at e q,
    }

#[terminating]
def cb_expr_stmt_build (at : CbSpan) (e : CbExpr) (p : CbP) : StmtStep :=
    let span := cb_span_from at (CbExpr.span e) in
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_expr e (cb_directive_of e)) span) p

/// The directive a statement's expression is, if it is a bare string literal.
///
/// `"use strict"` is a directive; `"use strict" + ""` is not, and neither is a template
/// literal. The spec's rule is that only a `StringLiteral`-only expression statement
/// counts, which is what this checks.
#[terminating]
def cb_directive_of (e : CbExpr) : Option String :=
    cb_directive_node (CbExpr.node e)

#[terminating]
def cb_directive_node (n : CbExprNode) : Option String :=
    match n {
        CbExprNode.ex_str s => Option.some (cb_text_of_units (CbStr.to_units s)),
        _ => Option.none,
    }

// ─── binding patterns ───

/// A binding pattern: an identifier, an object form, or an array form. This is
/// the grammar every binding position shares -- declarators, parameters, the
/// `catch` binding and `for` declaration heads -- so each of those entry points
/// calls here rather than growing its own copy.
#[terminating]
def cb_parse_binding_pat (p : CbP) : PatStep :=
    if cb_is_punct p "[" then cb_pat_array_open p
    else if cb_is_punct p "{" then cb_pat_object_open p
    else
        match cb_ident_of (cb_peek p) {
            Option.some name => PatStep.pat_ok (CbPat.cb_pat_ident name) (cb_advance p),
            Option.none =>
                PatStep.pat_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "a binding pattern")),
        }

// ─── the object form: `{ a, b : c, d = 1, ...rest }` ───

#[terminating]
def cb_pat_object_open (p : CbP) : PatStep :=
    let step : StStep := cb_eat_punct p "{" in
    match step {
        StStep.st_err e => PatStep.pat_err e,
        StStep.st_ok q => cb_pat_props q List.empty Option.none,
    }

/// The property loop. `rest` carries a seen `...name`: anything but `}` after
/// it is the positioned error the spec makes ("rest must be last").
#[terminating]
def cb_pat_props (p : CbP) (acc : List CbPatProp) (rest : Option String) : PatStep :=
    if cb_is_punct p "}" then
        PatStep.pat_ok (CbPat.cb_pat_object (List.reverse acc) rest) (cb_advance p)
    else cb_pat_props_open p acc rest

#[terminating]
def cb_pat_props_open (p : CbP) (acc : List CbPatProp) (rest : Option String) : PatStep :=
    match rest {
        Option.some _ =>
            PatStep.pat_err (cb_parse_error (cb_peek_span p) "a rest property must be last in an object pattern"),
        Option.none => cb_pat_props_next p acc,
    }

#[terminating]
def cb_pat_props_next (p : CbP) (acc : List CbPatProp) : PatStep :=
    if cb_is_punct p "..." then cb_pat_rest_prop p acc
    else if cb_is_punct p "[" then
        PatStep.pat_err (cb_deferred_at (cb_peek_span p) "a computed property name in a pattern")
    else cb_pat_prop p acc

/// One property: `key`, `key : pat`, either with an optional `= default`.
/// cb_prop_name reads the key, so keywords and string literals name properties
/// here exactly as they do in an object literal.
#[terminating]
def cb_pat_prop (p : CbP) (acc : List CbPatProp) : PatStep :=
    match cb_prop_name (cb_peek p) {
        Option.some key => cb_pat_prop_key key (cb_peek_span p) (cb_advance p) acc,
        Option.none =>
            PatStep.pat_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "a property name")),
    }

#[terminating]
def cb_pat_prop_key (key : String) (at : CbSpan) (p : CbP) (acc : List CbPatProp) : PatStep :=
    if cb_is_punct p ":" then cb_pat_prop_rename key at (cb_advance p) acc
    else if cb_is_punct p "=" then cb_pat_prop_default key at (CbPat.cb_pat_ident key) (cb_advance p) acc
    else cb_pat_prop_finish key at (CbPat.cb_pat_ident key) Option.none p acc

#[terminating]
def cb_pat_prop_rename (key : String) (at : CbSpan) (p : CbP) (acc : List CbPatProp) : PatStep :=
    let step : PatStep := cb_parse_binding_pat p in
    match step {
        PatStep.pat_err e => PatStep.pat_err e,
        PatStep.pat_ok pat q => cb_pat_prop_renamed key at pat q acc,
    }

#[terminating]
def cb_pat_prop_renamed (key : String) (at : CbSpan) (pat : CbPat) (p : CbP) (acc : List CbPatProp) : PatStep :=
    if cb_is_punct p "=" then cb_pat_prop_default key at pat (cb_advance p) acc
    else cb_pat_prop_finish key at pat Option.none p acc

/// `= expr` -- the default is an ASSIGNMENT expression, so it stops at the
/// separating comma, exactly like a parameter default.
#[terminating]
def cb_pat_prop_default (key : String) (at : CbSpan) (pat : CbPat) (p : CbP) (acc : List CbPatProp) : PatStep :=
    let step : ExStep := cb_parse_assign p true in
    match step {
        ExStep.ex_err e => PatStep.pat_err e,
        ExStep.ex_ok d q => cb_pat_prop_finish key at pat (Option.some d) q acc,
    }

#[terminating]
def cb_pat_prop_finish (key : String) (at : CbSpan) (pat : CbPat) (default : Option CbExpr) (p : CbP)
    (acc : List CbPatProp) : PatStep :=
    let prop : CbPatProp := { key := key, pat := pat, default := default } in
    cb_pat_prop_done prop p acc

/// After one property: `,` continues the loop, `}` re-enters it (the loop's
/// own `}` check answers), anything else is a positioned error -- `{ a b }`
/// must not parse as two properties.
#[terminating]
def cb_pat_prop_done (prop : CbPatProp) (p : CbP) (acc : List CbPatProp) : PatStep :=
    if cb_is_punct p "," then cb_pat_props (cb_advance p) (List.cons prop acc) Option.none
    else if cb_is_punct p "}" then cb_pat_props p (List.cons prop acc) Option.none
    else
        PatStep.pat_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "`,` or `}` in an object pattern"))

/// `...name` -- the rest property. Its target is an identifier, as the spec's
/// BindingRestElement requires.
#[terminating]
def cb_pat_rest_prop (p : CbP) (acc : List CbPatProp) : PatStep :=
    match cb_ident_of (cb_peek2 p) {
        Option.some name => cb_pat_rest_prop_done name (cb_advance (cb_advance p)) acc,
        Option.none =>
            PatStep.pat_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "a name after `...`")),
    }

#[terminating]
def cb_pat_rest_prop_done (name : String) (p : CbP) (acc : List CbPatProp) : PatStep :=
    if cb_is_punct p "," then cb_pat_props (cb_advance p) acc (Option.some name)
    else if cb_is_punct p "}" then cb_pat_props p acc (Option.some name)
    else
        PatStep.pat_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "`,` or `}` after a rest property"))

// ─── the array form: `[ a, , b = 1, ...rest ]` ───

#[terminating]
def cb_pat_array_open (p : CbP) : PatStep :=
    let step : StStep := cb_eat_punct p "[" in
    match step {
        StStep.st_err e => PatStep.pat_err e,
        StStep.st_ok q => cb_pat_elems q List.empty Option.none,
    }

/// The element loop. A hole is `none` in the element list.
#[terminating]
def cb_pat_elems (p : CbP) (acc : List (Option CbPatElem)) (rest : Option String) : PatStep :=
    if cb_is_punct p "]" then
        PatStep.pat_ok (CbPat.cb_pat_array (List.reverse acc) rest) (cb_advance p)
    else cb_pat_elems_open p acc rest

#[terminating]
def cb_pat_elems_open (p : CbP) (acc : List (Option CbPatElem)) (rest : Option String) : PatStep :=
    match rest {
        Option.some _ =>
            PatStep.pat_err (cb_parse_error (cb_peek_span p) "a rest element must be last in an array pattern"),
        Option.none => cb_pat_elems_next p acc,
    }

#[terminating]
def cb_pat_elems_next (p : CbP) (acc : List (Option CbPatElem)) : PatStep :=
    if cb_is_punct p "," then cb_pat_elems (cb_advance p) (List.cons Option.none acc) Option.none
    else if cb_is_punct p "..." then cb_pat_rest_elem p acc
    else cb_pat_elem p acc

#[terminating]
def cb_pat_elem (p : CbP) (acc : List (Option CbPatElem)) : PatStep :=
    let step : PatStep := cb_parse_binding_pat p in
    match step {
        PatStep.pat_err e => PatStep.pat_err e,
        PatStep.pat_ok pat q => cb_pat_elem_default pat q acc,
    }

#[terminating]
def cb_pat_elem_default (pat : CbPat) (p : CbP) (acc : List (Option CbPatElem)) : PatStep :=
    if cb_is_punct p "=" then cb_pat_elem_default_parse pat (cb_advance p) acc
    else cb_pat_elem_finish pat Option.none p acc

#[terminating]
def cb_pat_elem_default_parse (pat : CbPat) (p : CbP) (acc : List (Option CbPatElem)) : PatStep :=
    let step : ExStep := cb_parse_assign p true in
    match step {
        ExStep.ex_err e => PatStep.pat_err e,
        ExStep.ex_ok d q => cb_pat_elem_finish pat (Option.some d) q acc,
    }

#[terminating]
def cb_pat_elem_finish (pat : CbPat) (default : Option CbExpr) (p : CbP) (acc : List (Option CbPatElem)) : PatStep :=
    let el : CbPatElem := { pat := pat, default := default } in
    cb_pat_elem_done el p acc

/// After one element: `,` continues, `]` re-enters the loop (whose own `]`
/// check answers). A trailing comma is NOT a hole -- the hole is only the
/// comma the loop itself meets at an element position.
#[terminating]
def cb_pat_elem_done (el : CbPatElem) (p : CbP) (acc : List (Option CbPatElem)) : PatStep :=
    if cb_is_punct p "," then cb_pat_elems (cb_advance p) (List.cons (Option.some el) acc) Option.none
    else if cb_is_punct p "]" then cb_pat_elems p (List.cons (Option.some el) acc) Option.none
    else
        PatStep.pat_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "`,` or `]` in an array pattern"))

/// `...name` -- the rest element, identifier target, must be last.
#[terminating]
def cb_pat_rest_elem (p : CbP) (acc : List (Option CbPatElem)) : PatStep :=
    match cb_ident_of (cb_peek2 p) {
        Option.some name => cb_pat_rest_elem_done name (cb_advance (cb_advance p)) acc,
        Option.none =>
            PatStep.pat_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "a name after `...`")),
    }

#[terminating]
def cb_pat_rest_elem_done (name : String) (p : CbP) (acc : List (Option CbPatElem)) : PatStep :=
    if cb_is_punct p "," then cb_pat_elems (cb_advance p) acc (Option.some name)
    else if cb_is_punct p "]" then cb_pat_elems p acc (Option.some name)
    else
        PatStep.pat_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "`,` or `]` after a rest element"))

// ─── assignment targets: the cover grammar ───
//
// A destructuring assignment (`[a, b] = c`, `({ x } = o)`) is parsed by a
// DEDICATED grammar rather than by reinterpreting an expression, because the
// two grammars differ in forms that cannot share a parse: the shorthand
// default `{ a = 1 }` is legal only as a target, and a member access (`[a.b]
// = c`) is legal only as a target leaf. The entry point is the bracket-depth
// lookahead (`cb_group_is_dest_target`) at a primary `[`/`{`; everything below
// is the target grammar itself, mirroring the binding-pattern grammar above
// with member leaves and dest-valued rests instead of name-only ones.

/// The cover-grammar entry: the group at the cursor was looked ahead as a
/// target, so parse the target, then `= rhs` at the assignment level.
#[terminating]
def cb_dest_assign_open (p : CbP) : ExStep :=
    let at : CbSpan := cb_peek_span p in
    match cb_parse_dest p {
        DestStep.dest_err e => ExStep.ex_err e,
        DestStep.dest_ok d q => cb_dest_assign_eq at d q,
    }

#[terminating]
def cb_dest_assign_eq (at : CbSpan) (d : CbDest) (p : CbP) : ExStep :=
    match cb_eat_punct p "=" {
        StStep.st_err e => ExStep.ex_err e,
        StStep.st_ok q => cb_dest_assign_rhs at d q,
    }

#[terminating]
def cb_dest_assign_rhs (at : CbSpan) (d : CbDest) (p : CbP) : ExStep :=
    match cb_parse_assign p true {
        ExStep.ex_err e => ExStep.ex_err e,
        ExStep.ex_ok v q => cb_dest_assign_build at d v q,
    }

#[terminating]
def cb_dest_assign_build (at : CbSpan) (d : CbDest) (v : CbExpr) (p : CbP) : ExStep :=
    let span := cb_span_from at (CbExpr.span v) in
    ExStep.ex_ok (cb_ex (CbExprNode.ex_dest_assign d v) span) (cb_unnest p)

/// An assignment target: an array form, an object form, or a leaf. A bare name
/// or member access never needs this grammar at the TOP level (it parses as an
/// ordinary expression and passes the target check), so the entry points above
/// always arrive at a bracket; the leaf form is for NESTED positions.
#[terminating]
def cb_parse_dest (p : CbP) : DestStep :=
    if cb_is_punct p "[" then cb_dest_array_open p
    else if cb_is_punct p "{" then cb_dest_object_open p
    else cb_parse_dest_leaf p

/// A leaf target: a name, `this`, or a member chain over one. The base is read
/// here and the suffixes in `cb_dest_leaf_loop`; a call result (`[f().x] = y`)
/// is refused by the loop's fall-through, which answers a positioned error
/// rather than evaluating a call inside a target walk.
#[terminating]
def cb_parse_dest_leaf (p : CbP) : DestStep :=
    match cb_ident_of (cb_peek p) {
        Option.some name =>
            cb_dest_leaf_loop (cb_ex (CbExprNode.ex_ident name) (cb_peek_span p)) (cb_advance p),
        Option.none =>
            if cb_is_kw p "this" then
                cb_dest_leaf_loop (cb_ex CbExprNode.ex_this (cb_peek_span p)) (cb_advance p)
            else
                DestStep.dest_err (cb_parse_error (cb_peek_span p)
                    (cb_expect_message p "an assignment target")),
    }

/// The member suffix loop over a leaf base: `.name` and `[key]`, exactly the
/// forms `cb_postfix_loop` reads, minus calls, updates and optional chains --
/// none of which is an assignment target.
#[terminating]
def cb_dest_leaf_loop (e : CbExpr) (p : CbP) : DestStep :=
    if cb_is_punct p "." then cb_dest_member_dot e p
    else if cb_is_punct p "[" then cb_dest_member_index e p
    else cb_dest_leaf_done e p

/// No suffix follows: the accumulated expression converts to the target. An
/// identifier stays a name target, a member chain a member target; anything
/// else (`this` alone, a parenthesised group) is the spec's early SyntaxError.
#[terminating]
def cb_dest_leaf_done (e : CbExpr) (p : CbP) : DestStep :=
    match CbExpr.node e {
        CbExprNode.ex_ident name => DestStep.dest_ok (CbDest.cb_dest_ident name) p,
        CbExprNode.ex_member obj key computed _ =>
            DestStep.dest_ok (CbDest.cb_dest_member obj key computed) p,
        _ => DestStep.dest_err (cb_parse_error (CbExpr.span e)
            "an assignment target is a name or a member access"),
    }

/// `e.name` in a target. A keyword after the dot is a legal property name,
/// exactly as in `cb_member_dot`.
#[terminating]
def cb_dest_member_dot (e : CbExpr) (p : CbP) : DestStep :=
    match cb_prop_name (cb_peek2 p) {
        Option.some name => cb_dest_member_dot_build e name p,
        Option.none =>
            DestStep.dest_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "a property name")),
    }

#[terminating]
def cb_dest_member_dot_build (e : CbExpr) (name : String) (p : CbP) : DestStep :=
    let key := cb_ex (CbExprNode.ex_ident name) (CbTok.span (cb_peek2 p)) in
    let after := cb_advance (cb_advance p) in
    let span := cb_span_from (CbExpr.span e) (CbTok.span (cb_peek2 p)) in
    cb_dest_leaf_loop (cb_ex (CbExprNode.ex_member e key false false) span) after

/// `e[key]` in a target.
#[terminating]
def cb_dest_member_index (e : CbExpr) (p : CbP) : DestStep :=
    match cb_parse_expr (cb_advance p) true {
        ExStep.ex_err err => DestStep.dest_err err,
        ExStep.ex_ok key q => cb_dest_member_index_close e key q,
    }

#[terminating]
def cb_dest_member_index_close (e : CbExpr) (key : CbExpr) (p : CbP) : DestStep :=
    match cb_eat_punct p "]" {
        StStep.st_err err => DestStep.dest_err err,
        StStep.st_ok q => cb_dest_member_index_build e key q,
    }

#[terminating]
def cb_dest_member_index_build (e : CbExpr) (key : CbExpr) (p : CbP) : DestStep :=
    let span := cb_span_from (CbExpr.span e) (cb_end_here p) in
    cb_dest_leaf_loop (cb_ex (CbExprNode.ex_member e key true false) span) p

// ─── the object form: `{ a, b : c, d = 1, ...rest }` ───

#[terminating]
def cb_dest_object_open (p : CbP) : DestStep :=
    match cb_eat_punct p "{" {
        StStep.st_err e => DestStep.dest_err e,
        StStep.st_ok q => cb_dest_props q List.empty Option.none,
    }

/// The property loop. `rest` carries a seen `...target`: anything but `}`
/// after it is the positioned error the spec makes ("rest must be last").
#[terminating]
def cb_dest_props (p : CbP) (acc : List CbDestProp) (rest : Option CbDest) : DestStep :=
    if cb_is_punct p "}" then
        DestStep.dest_ok (CbDest.cb_dest_object (List.reverse acc) rest) (cb_advance p)
    else cb_dest_props_open p acc rest

#[terminating]
def cb_dest_props_open (p : CbP) (acc : List CbDestProp) (rest : Option CbDest) : DestStep :=
    match rest {
        Option.some _ =>
            DestStep.dest_err (cb_parse_error (cb_peek_span p)
                "a rest property must be last in an object pattern"),
        Option.none => cb_dest_props_next p acc,
    }

#[terminating]
def cb_dest_props_next (p : CbP) (acc : List CbDestProp) : DestStep :=
    if cb_is_punct p "..." then cb_dest_rest_prop p acc
    else if cb_is_punct p "[" then
        DestStep.dest_err (cb_deferred_at (cb_peek_span p)
            "a computed property name in an assignment pattern")
    else cb_dest_prop p acc

/// One property: `key`, `key : target`, either with an optional `= default`.
/// `cb_prop_name` reads the key, so keywords name properties here exactly as
/// they do in an object literal.
#[terminating]
def cb_dest_prop (p : CbP) (acc : List CbDestProp) : DestStep :=
    match cb_prop_name (cb_peek p) {
        Option.some key => cb_dest_prop_key key (cb_peek_span p) (cb_advance p) acc,
        Option.none =>
            DestStep.dest_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "a property name")),
    }

#[terminating]
def cb_dest_prop_key (key : String) (at : CbSpan) (p : CbP) (acc : List CbDestProp) : DestStep :=
    if cb_is_punct p ":" then cb_dest_prop_rename key at (cb_advance p) acc
    else if cb_is_punct p "=" then
        cb_dest_prop_default key at (CbDest.cb_dest_ident key) (cb_advance p) acc
    else cb_dest_prop_finish key at (CbDest.cb_dest_ident key) Option.none p acc

#[terminating]
def cb_dest_prop_rename (key : String) (at : CbSpan) (p : CbP) (acc : List CbDestProp) : DestStep :=
    match cb_parse_dest p {
        DestStep.dest_err e => DestStep.dest_err e,
        DestStep.dest_ok d q => cb_dest_prop_renamed key at d q acc,
    }

#[terminating]
def cb_dest_prop_renamed (key : String) (at : CbSpan) (d : CbDest) (p : CbP)
    (acc : List CbDestProp) : DestStep :=
    if cb_is_punct p "=" then cb_dest_prop_default key at d (cb_advance p) acc
    else cb_dest_prop_finish key at d Option.none p acc

/// `= expr` -- the default is an ASSIGNMENT expression, so it stops at the
/// separating comma, exactly like a parameter default.
#[terminating]
def cb_dest_prop_default (key : String) (at : CbSpan) (d : CbDest) (p : CbP)
    (acc : List CbDestProp) : DestStep :=
    match cb_parse_assign p true {
        ExStep.ex_err e => DestStep.dest_err e,
        ExStep.ex_ok df q => cb_dest_prop_finish key at d (Option.some df) q acc,
    }

#[terminating]
def cb_dest_prop_finish (key : String) (at : CbSpan) (d : CbDest) (default : Option CbExpr)
    (p : CbP) (acc : List CbDestProp) : DestStep :=
    let prop : CbDestProp := { key := key, dest := d, default := default } in
    cb_dest_prop_done prop p acc

/// After one property: `,` continues the loop, `}` re-enters it (the loop's
/// own `}` check answers), anything else is a positioned error.
#[terminating]
def cb_dest_prop_done (prop : CbDestProp) (p : CbP) (acc : List CbDestProp) : DestStep :=
    if cb_is_punct p "," then cb_dest_props (cb_advance p) (List.cons prop acc) Option.none
    else if cb_is_punct p "}" then cb_dest_props p (List.cons prop acc) Option.none
    else
        DestStep.dest_err (cb_parse_error (cb_peek_span p)
            (cb_expect_message p "`,` or `}` in an object pattern"))

/// `...target` -- the rest property. Unlike a binding pattern's rest, the
/// target may be a member access (`({ a, ...o.rest } = x)`), as the spec's
/// AssignmentRestProperty allows; a default after it is refused by the loop's
/// `,`/`}` check, as the spec requires.
#[terminating]
def cb_dest_rest_prop (p : CbP) (acc : List CbDestProp) : DestStep :=
    match cb_parse_dest (cb_advance p) {
        DestStep.dest_err e => DestStep.dest_err e,
        DestStep.dest_ok d q => cb_dest_rest_prop_done d q acc,
    }

#[terminating]
def cb_dest_rest_prop_done (d : CbDest) (p : CbP) (acc : List CbDestProp) : DestStep :=
    if cb_is_punct p "," then cb_dest_props (cb_advance p) acc (Option.some d)
    else if cb_is_punct p "}" then cb_dest_props p acc (Option.some d)
    else
        DestStep.dest_err (cb_parse_error (cb_peek_span p)
            (cb_expect_message p "`,` or `}` after a rest property"))

// ─── the array form: `[ a, , b = 1, ...rest ]` ───

#[terminating]
def cb_dest_array_open (p : CbP) : DestStep :=
    match cb_eat_punct p "[" {
        StStep.st_err e => DestStep.dest_err e,
        StStep.st_ok q => cb_dest_elems q List.empty Option.none,
    }

/// The element loop. A hole is `none` in the element list.
#[terminating]
def cb_dest_elems (p : CbP) (acc : List (Option CbDestElem)) (rest : Option CbDest) : DestStep :=
    if cb_is_punct p "]" then
        DestStep.dest_ok (CbDest.cb_dest_array (List.reverse acc) rest) (cb_advance p)
    else cb_dest_elems_open p acc rest

#[terminating]
def cb_dest_elems_open (p : CbP) (acc : List (Option CbDestElem)) (rest : Option CbDest) : DestStep :=
    match rest {
        Option.some _ =>
            DestStep.dest_err (cb_parse_error (cb_peek_span p)
                "a rest element must be last in an array pattern"),
        Option.none => cb_dest_elems_next p acc,
    }

#[terminating]
def cb_dest_elems_next (p : CbP) (acc : List (Option CbDestElem)) : DestStep :=
    if cb_is_punct p "," then cb_dest_elems (cb_advance p) (List.cons Option.none acc) Option.none
    else if cb_is_punct p "..." then cb_dest_rest_elem p acc
    else cb_dest_elem p acc

#[terminating]
def cb_dest_elem (p : CbP) (acc : List (Option CbDestElem)) : DestStep :=
    match cb_parse_dest p {
        DestStep.dest_err e => DestStep.dest_err e,
        DestStep.dest_ok d q => cb_dest_elem_default d q acc,
    }

#[terminating]
def cb_dest_elem_default (d : CbDest) (p : CbP) (acc : List (Option CbDestElem)) : DestStep :=
    if cb_is_punct p "=" then cb_dest_elem_default_parse d (cb_advance p) acc
    else cb_dest_elem_finish d Option.none p acc

#[terminating]
def cb_dest_elem_default_parse (d : CbDest) (p : CbP) (acc : List (Option CbDestElem)) : DestStep :=
    match cb_parse_assign p true {
        ExStep.ex_err e => DestStep.dest_err e,
        ExStep.ex_ok df q => cb_dest_elem_finish d (Option.some df) q acc,
    }

#[terminating]
def cb_dest_elem_finish (d : CbDest) (default : Option CbExpr) (p : CbP)
    (acc : List (Option CbDestElem)) : DestStep :=
    let el : CbDestElem := { dest := d, default := default } in
    cb_dest_elem_done el p acc

/// After one element: `,` continues, `]` re-enters the loop (whose own `]`
/// check answers). A trailing comma is NOT a hole -- the hole is only the
/// comma the loop itself meets at an element position.
#[terminating]
def cb_dest_elem_done (el : CbDestElem) (p : CbP) (acc : List (Option CbDestElem)) : DestStep :=
    if cb_is_punct p "," then cb_dest_elems (cb_advance p) (List.cons (Option.some el) acc) Option.none
    else if cb_is_punct p "]" then cb_dest_elems p (List.cons (Option.some el) acc) Option.none
    else
        DestStep.dest_err (cb_parse_error (cb_peek_span p)
            (cb_expect_message p "`,` or `]` in an array pattern"))

/// `...target` -- the rest element, which may be a member access, must be
/// last and may not carry a default.
#[terminating]
def cb_dest_rest_elem (p : CbP) (acc : List (Option CbDestElem)) : DestStep :=
    match cb_parse_dest (cb_advance p) {
        DestStep.dest_err e => DestStep.dest_err e,
        DestStep.dest_ok d q => cb_dest_rest_elem_done d q acc,
    }

#[terminating]
def cb_dest_rest_elem_done (d : CbDest) (p : CbP) (acc : List (Option CbDestElem)) : DestStep :=
    if cb_is_punct p "," then cb_dest_elems (cb_advance p) acc (Option.some d)
    else if cb_is_punct p "]" then cb_dest_elems p acc (Option.some d)
    else
        DestStep.dest_err (cb_parse_error (cb_peek_span p)
            (cb_expect_message p "`,` or `]` after a rest element"))

// ─── declarations ───

/// `var x = 1, y;`. The declarator list is shared with a `for` head's declaration.
#[terminating]
def cb_stmt_var (kind : CbBindKind) (p : CbP) : StmtStep :=
    cb_stmt_var_of kind (cb_peek_span p) (cb_parse_decls (cb_advance p) List.empty)

#[terminating]
def cb_stmt_var_of (kind : CbBindKind) (at : CbSpan) (step : DeclsStep) : StmtStep :=
    match step {
        DeclsStep.decls_err e => StmtStep.stmt_err e,
        DeclsStep.decls_ok decls q => cb_stmt_var_check kind at decls q,
    }

#[terminating]
def cb_stmt_var_check (kind : CbBindKind) (at : CbSpan) (decls : List CbDeclarator)
    (p : CbP) : StmtStep :=
    // The declarator list is consulted twice: once to look for a duplicate,
    // then again to parse the declaration. A bare alias carries both reads
    // (`view-migration-state.md` rule 3), so no `Shared` handle -- and no
    // `Copy StmtStep` -- is needed at all.
    let d := decls in
    match cb_duplicate_decl kind d List.empty {
        Option.some e => StmtStep.stmt_err e,
        Option.none => cb_stmt_var_semi kind at d p,
    }

#[terminating]
def cb_stmt_var_semi (kind : CbBindKind) (at : CbSpan) (decls : List CbDeclarator)
    (p : CbP) : StmtStep :=
    match cb_semicolon p {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_var_build kind at decls q,
    }

#[terminating]
def cb_var_build (kind : CbBindKind) (at : CbSpan) (decls : List CbDeclarator) (p : CbP)
    : StmtStep :=
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_var kind decls) (cb_span_from at (cb_end_here p))) p

/// A declarator list: `name`, `name = init`, separated by commas.
#[terminating]
def cb_parse_decls (p : CbP) (acc : List CbDeclarator) : DeclsStep :=
    cb_parse_decls_in true p acc

/// The same, with an explicit `allow_in`.
///
/// A `for` head parses its declarations in the *NoIn* grammar: `for (var x = a in b;;)`
/// is not an initialiser reading `in`, because the spec's `[~In]` parameter forbids it
/// here, and the classic head's `;` is what disambiguates. A statement-level `var`
/// passes `true`, so `var x = a in b` stays the `in` operator there.
#[terminating]
def cb_parse_decls_in (allow_in : Bool) (p : CbP) (acc : List CbDeclarator) : DeclsStep :=
    if cb_is_punct p "[" then cb_decl_pat allow_in p acc
    else if cb_is_punct p "{" then cb_decl_pat allow_in p acc
    else
        match cb_ident_of (cb_peek p) {
            Option.some name => cb_parse_decl allow_in name (cb_advance p) acc,
            Option.none => DeclsStep.decls_err (cb_parse_error (cb_peek_span p)
                (cb_expect_message p "a binding name")),
        }

/// A destructuring declarator: the pattern, then a REQUIRED initializer -- the
/// spec makes `var { a };` a SyntaxError -- then the list continues.
#[terminating]
def cb_decl_pat (allow_in : Bool) (p : CbP) (acc : List CbDeclarator) : DeclsStep :=
    let step : PatStep := cb_parse_binding_pat p in
    match step {
        PatStep.pat_err e => DeclsStep.decls_err e,
        PatStep.pat_ok pat q => cb_decl_pat_init allow_in pat q acc,
    }

#[terminating]
def cb_decl_pat_init (allow_in : Bool) (pat : CbPat) (p : CbP) (acc : List CbDeclarator) : DeclsStep :=
    if cb_is_punct p "=" then cb_decl_pat_init_parse allow_in pat (cb_advance p) acc
    else
        DeclsStep.decls_err (cb_parse_error (cb_peek_span p)
            "a destructuring declaration needs an initializer")

#[terminating]
def cb_decl_pat_init_parse (allow_in : Bool) (pat : CbPat) (p : CbP) (acc : List CbDeclarator) : DeclsStep :=
    let step : ExStep := cb_parse_assign p allow_in in
    match step {
        ExStep.ex_err e => DeclsStep.decls_err e,
        ExStep.ex_ok v q => cb_decl_pat_push allow_in pat v q acc,
    }

#[terminating]
def cb_decl_pat_push (allow_in : Bool) (pat : CbPat) (v : CbExpr) (p : CbP) (acc : List CbDeclarator) : DeclsStep :=
    let d : CbDeclarator := { pat := pat, init := Option.some v,
        span := cb_span_from (CbExpr.span v) (CbExpr.span v) } in
    cb_decls_after allow_in (List.cons d acc) p

#[terminating]
def cb_parse_decl (allow_in : Bool) (name : String) (p : CbP) (acc : List CbDeclarator)
    : DeclsStep :=
    if cb_is_punct p "=" then cb_decl_init allow_in name (cb_advance p) acc
    else cb_decls_after allow_in (List.cons (cb_decl_no_init name p) acc) p

#[terminating]
def cb_decl_init (allow_in : Bool) (name : String) (p : CbP) (acc : List CbDeclarator)
    : DeclsStep :=
    match cb_parse_assign p allow_in {
        ExStep.ex_err e => DeclsStep.decls_err e,
        ExStep.ex_ok v q => cb_decl_init_push allow_in name v q acc,
    }

#[terminating]
def cb_decl_init_push (allow_in : Bool) (name : String) (v : CbExpr) (p : CbP)
    (acc : List CbDeclarator) : DeclsStep :=
    let d : CbDeclarator := { pat := CbPat.cb_pat_ident name, init := Option.some v,
        span := cb_span_from (CbExpr.span v) (CbExpr.span v) } in
    cb_decls_after allow_in (List.cons d acc) p

#[terminating]
def cb_decl_no_init (name : String) (p : CbP) : CbDeclarator :=
    let d : CbDeclarator := { pat := CbPat.cb_pat_ident name, init := Option.none,
        span := cb_tok_span_here p } in d

#[terminating]
def cb_decls_after (allow_in : Bool) (acc : List CbDeclarator) (p : CbP) : DeclsStep :=
    if cb_is_punct p "," then cb_parse_decls_in allow_in (cb_advance p) acc
    else DeclsStep.decls_ok (List.reverse acc) p

// ─── the duplicate-lexical-declaration early error ───

/// `let x; let x` in one block is a SyntaxError; `var x; var x` is not.
///
/// The spec's rule is per SCOPE; this checks one declaration list's duplicates, which
/// is the case a reader hits first. A full scope walk needs the resolver a later phase
/// owns, because the AST carries no scopes by design.
#[terminating]
def cb_duplicate_decl (kind : CbBindKind) (decls : List CbDeclarator) (seen : List String)
    : Option CbError :=
    if CbBindKind.is_lexical kind then cb_find_dup decls seen
    else Option.none

#[terminating]
def cb_find_dup (decls : List CbDeclarator) (seen : List String) : Option CbError :=
    match decls {
        List.empty => Option.none,
        List.cons d rest => cb_find_dup_one d rest seen,
    }

#[terminating]
def cb_find_dup_one (d : CbDeclarator) (rest : List CbDeclarator) (seen : List String)
    : Option CbError :=
    match d {
        { pat, span, .. } => cb_find_dup_names (CbPat.names pat) rest span seen,
    }

/// Every name a declarator binds is checked, so `let { a, b : a } = o` is the
/// same early error as `let a; let a`.
#[terminating]
def cb_find_dup_names (names : List String) (rest : List CbDeclarator) (span : CbSpan)
    (seen : List String) : Option CbError :=
    match names {
        List.empty => cb_find_dup rest seen,
        List.cons n more => cb_find_dup_names_check n more rest span seen,
    }

#[terminating]
def cb_find_dup_names_check (n : String) (more : List String) (rest : List CbDeclarator) (span : CbSpan)
    (seen : List String) : Option CbError :=
    // `seen` is needed twice -- for the membership test and for the extended list -- so
    // it is cloned into two owners (`Shared.of` would move it).
    match Clone.clone seen {
        Pair.pair s_test s_keep =>
            if cb_name_member n s_test then
                Option.some (cb_parse_error span
                    (String.concat "`" (String.concat n "` is declared more than once in this block")))
            else cb_find_dup_names more rest span (List.cons n s_keep),
    }

#[terminating]
def cb_name_member (name : String) (seen : List String) : Bool :=
    match seen {
        List.empty => false,
        List.cons s rest => if String.beq s name then true else cb_name_member name rest,
    }

// ─── function declarations and parameters ───

/// A parameter list's entries, through and including its `)`. A parameter is a
/// binding pattern -- a name, an object form or an array form -- optionally
/// with a default initializer (`a = 1`) or as the rest parameter (`...xs`).
/// The rest target stays an identifier, as the spec requires.
#[terminating]
def cb_parse_params (p : CbP) (acc : List CbParam) : ParamsStep :=
    if cb_is_punct p ")" then ParamsStep.params_ok (List.reverse acc) (cb_advance p)
    else if cb_is_punct p "[" then cb_param_pat p acc
    else if cb_is_punct p "{" then cb_param_pat p acc
    else if cb_is_punct p "..." then cb_param_rest p acc
    else
        match cb_ident_of (cb_peek p) {
            Option.some name => cb_param_named name (cb_peek_span p) (cb_advance p) acc,
            Option.none => cb_expect_params p "a parameter name",
        }

/// A destructuring parameter: the pattern, then an optional `= default`.
#[terminating]
def cb_param_pat (p : CbP) (acc : List CbParam) : ParamsStep :=
    let at : CbSpan := cb_peek_span p in
    let step : PatStep := cb_parse_binding_pat p in
    match step {
        PatStep.pat_err e => ParamsStep.params_err e,
        PatStep.pat_ok pat q => cb_param_pat_default at pat q acc,
    }

#[terminating]
def cb_param_pat_default (at : CbSpan) (pat : CbPat) (p : CbP) (acc : List CbParam) : ParamsStep :=
    if cb_is_punct p "=" then cb_param_pat_default_parse at pat (cb_advance p) acc
    else cb_param_pat_finish at pat Option.none p acc

#[terminating]
def cb_param_pat_default_parse (at : CbSpan) (pat : CbPat) (p : CbP) (acc : List CbParam) : ParamsStep :=
    let step : ExStep := cb_parse_assign p true in
    match step {
        ExStep.ex_err e => ParamsStep.params_err e,
        ExStep.ex_ok d q => cb_param_pat_finish at pat (Option.some d) q acc,
    }

#[terminating]
def cb_param_pat_finish (at : CbSpan) (pat : CbPat) (default : Option CbExpr) (p : CbP) (acc : List CbParam)
    : ParamsStep :=
    let param : CbParam := { pat := pat, default := default, rest := false,
        span := cb_span_from at (cb_end_here p) } in
    cb_params_after (List.cons param acc) p

/// `name`, with an optional `= init` default. The initializer is an ASSIGNMENT
/// expression, so it stops at the separating comma; the interpreter runs it only
/// when the argument is `undefined` (`cb_bind_default` in interp.mo), which is
/// what makes `f(undefined)` take the default while `f(null)` does not.
#[terminating]
def cb_param_named (name : String) (name_at : CbSpan) (p : CbP) (acc : List CbParam) : ParamsStep :=
    if cb_is_punct p "=" then cb_param_default name name_at p acc
    else cb_params_after (List.cons (cb_param_at name name_at) acc) p

#[terminating]
def cb_param_default (name : String) (name_at : CbSpan) (p : CbP) (acc : List CbParam)
    : ParamsStep :=
    match cb_parse_assign (cb_advance p) true {
        ExStep.ex_err e => ParamsStep.params_err e,
        ExStep.ex_ok init q =>
            let param : CbParam := { pat := CbPat.cb_pat_ident name,
                default := Option.some init, rest := false,
                span := cb_span_from name_at (CbExpr.span init) } in
            cb_params_after (List.cons param acc) q,
    }

/// `...name`: the rest parameter. The spec requires it to be LAST -- a comma
/// after it is a SyntaxError -- and it cannot carry a default, so the only legal
/// follower is `)`.
#[terminating]
def cb_param_rest (p : CbP) (acc : List CbParam) : ParamsStep :=
    let at : CbSpan := cb_peek_span p in
    match cb_ident_of (cb_peek2 p) {
        Option.some name =>
            let param : CbParam := { pat := CbPat.cb_pat_ident name, default := Option.none,
                rest := true, span := cb_span_from at (CbTok.span (cb_peek2 p)) } in
            cb_rest_after (List.cons param acc) (cb_advance (cb_advance p)),
        Option.none => cb_param_rest_bad p,
    }

/// A rest target that is not a name. A destructuring pattern is still
/// refused BY NAME (exit 7), exactly as in every other binding position, so
/// a test262 case using one counts as a skip rather than a mysterious parse
/// error; anything else is an ordinary parse error.
#[terminating]
def cb_param_rest_bad (p : CbP) : ParamsStep :=
    let k := CbTok.kind (cb_peek2 p) in
    match k {
        CbTokKind.cb_tk_punct s =>
            if Bool.or (String.beq s "[") (String.beq s "{") then
                ParamsStep.params_err (cb_deferred_at (cb_peek_span (cb_advance p))
                    "a destructuring pattern")
            else cb_param_rest_error p,
        _ => cb_param_rest_error p,
    }

#[terminating]
def cb_param_rest_error (p : CbP) : ParamsStep :=
    ParamsStep.params_err (cb_parse_error (cb_peek_span (cb_advance p))
        (cb_expect_message (cb_advance p) "a parameter name after `...`"))

#[terminating]
def cb_rest_after (acc : List CbParam) (p : CbP) : ParamsStep :=
    if cb_is_punct p ")" then ParamsStep.params_ok (List.reverse acc) (cb_advance p)
    else ParamsStep.params_err (cb_parse_error (cb_peek_span p)
        (cb_expect_message p "`)` -- a rest parameter must be last"))

/// A parameter for a plain name.
#[terminating]
def cb_param_at (name : String) (name_at : CbSpan) : CbParam :=
    let q : CbParam := { pat := CbPat.cb_pat_ident name, default := Option.none,
        rest := false, span := name_at } in q

#[terminating]
def cb_params_after (acc : List CbParam) (p : CbP) : ParamsStep :=
    if cb_is_punct p "," then cb_parse_params (cb_advance p) acc
    else if cb_is_punct p ")" then ParamsStep.params_ok (List.reverse acc) (cb_advance p)
    else cb_expect_params p "`,` or `)`"

/// `function name(params) { body }`.
#[terminating]
def cb_stmt_function (p : CbP) : StmtStep :=
    cb_fn_type (cb_peek_span p) (cb_advance p)

#[terminating]
def cb_fn_type (at : CbSpan) (p : CbP) : StmtStep :=
    if cb_is_punct p "*" then cb_deferred_stmt (cb_span_from at (cb_peek_span p)) "a generator"
    else
        match cb_ident_of (cb_peek p) {
            Option.some name => cb_fn_params at name (cb_advance p),
            Option.none => StmtStep.stmt_err (cb_parse_error (cb_peek_span p)
                (cb_expect_message p "a function name")),
        }

#[terminating]
def cb_fn_params (at : CbSpan) (name : String) (p : CbP) : StmtStep :=
    match cb_eat_punct p "(" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_fn_params_of at name (cb_parse_params q List.empty),
    }

#[terminating]
def cb_fn_params_of (at : CbSpan) (name : String) (step : ParamsStep) : StmtStep :=
    match step {
        ParamsStep.params_err e => StmtStep.stmt_err e,
        ParamsStep.params_ok params q => cb_fn_body at name params q,
    }

#[terminating]
def cb_fn_body (at : CbSpan) (name : String) (params : List CbParam) (p : CbP) : StmtStep :=
    match cb_eat_punct p "{" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_fn_body_of at name params (cb_parse_block_stmts q List.empty),
    }

#[terminating]
def cb_fn_body_of (at : CbSpan) (name : String) (params : List CbParam) (step : StmtsStep)
    : StmtStep :=
    match step {
        StmtsStep.stmts_err e => StmtStep.stmt_err e,
        StmtsStep.stmts_ok body q => cb_fn_build at name params body q,
    }

#[terminating]
def cb_fn_build (at : CbSpan) (name : String) (params : List CbParam) (body : List CbStmt)
    (p : CbP) : StmtStep :=
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_func name params body)
        (cb_span_from at (cb_end_here p))) p

// ─── if, while, do ───

/// `if (cond) then [else ...]`.
#[terminating]
def cb_stmt_if (p : CbP) : StmtStep :=
    cb_if_paren (cb_peek_span p) (cb_eat_punct (cb_advance p) "(")

#[terminating]
def cb_if_paren (at : CbSpan) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_if_cond at (cb_parse_expr q true),
    }

#[terminating]
def cb_if_cond (at : CbSpan) (step : ExStep) : StmtStep :=
    match step {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok cond q => cb_if_close at cond (cb_eat_punct q ")"),
    }

#[terminating]
def cb_if_close (at : CbSpan) (cond : CbExpr) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_if_then at cond (cb_parse_stmt q),
    }

#[terminating]
def cb_if_then (at : CbSpan) (cond : CbExpr) (step : StmtStep) : StmtStep :=
    match step {
        StmtStep.stmt_err e => StmtStep.stmt_err e,
        StmtStep.stmt_ok then_ q => cb_if_else at cond then_ q,
    }

/// The optional `else`, and the build. A line terminator before `else` is fine: `else`
/// may start a line, which is why this does not consult ASI.
#[terminating]
def cb_if_else (at : CbSpan) (cond : CbExpr) (then_ : CbStmt) (p : CbP) : StmtStep :=
    if cb_is_kw p "else" then cb_if_else_branch at cond then_ (cb_parse_stmt (cb_advance p))
    else cb_if_finish at cond then_ Option.none then_ p

#[terminating]
def cb_if_else_branch (at : CbSpan) (cond : CbExpr) (then_ : CbStmt) (step : StmtStep)
    : StmtStep :=
    match step {
        StmtStep.stmt_err e => StmtStep.stmt_err e,
        StmtStep.stmt_ok else_ q => cb_if_finish at cond then_ (Option.some else_) else_ q,
    }

#[terminating]
def cb_if_finish (at : CbSpan) (cond : CbExpr) (then_ : CbStmt) (else_ : Option CbStmt)
    (last : CbStmt) (p : CbP) : StmtStep :=
    let span := cb_span_from at (CbStmt.span last) in
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_if cond then_ else_) span) (cb_unnest p)

/// `while (cond) body`.
#[terminating]
def cb_stmt_while (p : CbP) : StmtStep :=
    cb_while_paren (cb_peek_span p) (cb_eat_punct (cb_advance p) "(")

#[terminating]
def cb_while_paren (at : CbSpan) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_while_cond at (cb_parse_expr q true),
    }

#[terminating]
def cb_while_cond (at : CbSpan) (step : ExStep) : StmtStep :=
    match step {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok cond q => cb_while_close at cond (cb_eat_punct q ")"),
    }

#[terminating]
def cb_while_close (at : CbSpan) (cond : CbExpr) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_while_body at cond (cb_parse_stmt q),
    }

#[terminating]
def cb_while_body (at : CbSpan) (cond : CbExpr) (step : StmtStep) : StmtStep :=
    match step {
        StmtStep.stmt_err e => StmtStep.stmt_err e,
        StmtStep.stmt_ok body q => cb_while_build at cond body q,
    }

#[terminating]
def cb_while_build (at : CbSpan) (cond : CbExpr) (body : CbStmt) (p : CbP) : StmtStep :=
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_while cond body)
        (cb_span_from at (CbStmt.span body))) (cb_unnest p)

/// `do body while (cond);`.
#[terminating]
def cb_stmt_do (p : CbP) : StmtStep :=
    cb_do_body (cb_peek_span p) (cb_parse_stmt (cb_advance p))

#[terminating]
def cb_do_body (at : CbSpan) (step : StmtStep) : StmtStep :=
    match step {
        StmtStep.stmt_err e => StmtStep.stmt_err e,
        StmtStep.stmt_ok body q => cb_do_while at body q,
    }

#[terminating]
def cb_do_while (at : CbSpan) (body : CbStmt) (p : CbP) : StmtStep :=
    if cb_is_kw p "while" then cb_do_paren at body (cb_eat_punct (cb_advance p) "(")
    else StmtStep.stmt_err (cb_parse_error (cb_peek_span p) (cb_expect_message p "`while`"))

#[terminating]
def cb_do_paren (at : CbSpan) (body : CbStmt) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_do_cond at body (cb_parse_expr q true),
    }

#[terminating]
def cb_do_cond (at : CbSpan) (body : CbStmt) (step : ExStep) : StmtStep :=
    match step {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok cond q => cb_do_close at body cond (cb_eat_punct q ")"),
    }

#[terminating]
def cb_do_close (at : CbSpan) (body : CbStmt) (cond : CbExpr) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_do_semi at body cond q,
    }

#[terminating]
def cb_do_semi (at : CbSpan) (body : CbStmt) (cond : CbExpr) (p : CbP) : StmtStep :=
    match cb_semicolon p {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q =>
            StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_do body cond)
                (cb_span_from at (CbExpr.span cond))) (cb_unnest q),
    }

// ─── switch ───

#[terminating]
def cb_stmt_switch (p : CbP) : StmtStep :=
    cb_switch_paren (cb_peek_span p) (cb_eat_punct (cb_advance p) "(")

#[terminating]
def cb_switch_paren (at : CbSpan) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_switch_disc at (cb_parse_expr q true),
    }

#[terminating]
def cb_switch_disc (at : CbSpan) (step : ExStep) : StmtStep :=
    match step {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok disc q => cb_switch_open at disc (cb_eat_punct q ")"),
    }

#[terminating]
def cb_switch_open (at : CbSpan) (disc : CbExpr) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_switch_brace at disc (cb_eat_punct q "{"),
    }

#[terminating]
def cb_switch_brace (at : CbSpan) (disc : CbExpr) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_switch_cases at disc (cb_parse_cases q List.empty),
    }

#[terminating]
def cb_switch_cases (at : CbSpan) (disc : CbExpr) (step : CasesStep) : StmtStep :=
    match step {
        CasesStep.cases_err e => StmtStep.stmt_err e,
        CasesStep.cases_ok cases q => cb_switch_build at disc cases q,
    }

#[terminating]
def cb_switch_build (at : CbSpan) (disc : CbExpr) (cases : List CbCase) (p : CbP) : StmtStep :=
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_switch disc cases)
        (cb_span_from at (cb_end_here p))) (cb_unnest p)

/// The `case`/`default` arms, through and including the `}`.
#[terminating]
def cb_parse_cases (p : CbP) (acc : List CbCase) : CasesStep :=
    if cb_is_punct p "}" then CasesStep.cases_ok (List.reverse acc) (cb_advance p)
    else if cb_is_kw p "case" then cb_case_arm (cb_peek_span p) (cb_parse_expr (cb_advance p) true)
        acc
    else if cb_is_kw p "default" then cb_case_stmts (cb_peek_span p) Option.none
        (cb_eat_punct (cb_advance p) ":") acc List.empty
    else if cb_at_eof p then CasesStep.cases_err (cb_parse_error (cb_peek_span p)
        (cb_expect_message p "`}`"))
    else CasesStep.cases_err (cb_parse_error (cb_peek_span p)
        (cb_expect_message p "`case`, `default` or `}`"))

#[terminating]
def cb_case_arm (at : CbSpan) (step : ExStep) (acc : List CbCase) : CasesStep :=
    match step {
        ExStep.ex_err e => CasesStep.cases_err e,
        ExStep.ex_ok t q => cb_case_stmts at (Option.some t) (cb_eat_punct q ":") acc List.empty,
    }

/// An arm's statements, which run until the next `case`, `default`, or `}`.
#[terminating]
def cb_case_stmts (at : CbSpan) (t : Option CbExpr) (step : StStep) (outer : List CbCase)
    (acc : List CbStmt) : CasesStep :=
    match step {
        StStep.st_err e => CasesStep.cases_err e,
        StStep.st_ok q => cb_case_stmts_loop at t outer acc q,
    }

#[terminating]
def cb_case_stmts_loop (at : CbSpan) (t : Option CbExpr) (outer : List CbCase)
    (acc : List CbStmt) (p : CbP) : CasesStep :=
    if cb_is_kw p "case" then cb_case_finish at t outer acc p
    else if cb_is_kw p "default" then cb_case_finish at t outer acc p
    else if cb_is_punct p "}" then cb_case_finish at t outer acc p
    else if cb_at_eof p then CasesStep.cases_err (cb_parse_error (cb_peek_span p)
        (cb_expect_message p "`}`"))
    else
        match cb_parse_stmt p {
            StmtStep.stmt_err e => CasesStep.cases_err e,
            StmtStep.stmt_ok s q => cb_case_stmts_loop at t outer (List.cons s acc) q,
        }

#[terminating]
def cb_case_finish (at : CbSpan) (t : Option CbExpr) (outer : List CbCase) (acc : List CbStmt)
    (p : CbP) : CasesStep :=
    let arm : CbCase := { test := t, body := List.reverse acc,
        span := cb_span_from at (cb_end_here p) } in
    cb_parse_cases p (List.cons arm outer)

// ─── try, throw, return, break, continue ───

/// `try { } catch (e) { } finally { }`: at least one of `catch` and `finally`.
#[terminating]
def cb_stmt_try (p : CbP) : StmtStep :=
    cb_try_open (cb_peek_span p) (cb_eat_punct (cb_advance p) "{")

#[terminating]
def cb_try_open (at : CbSpan) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_try_block at (cb_parse_block_stmts q List.empty),
    }

#[terminating]
def cb_try_block (at : CbSpan) (step : StmtsStep) : StmtStep :=
    match step {
        StmtsStep.stmts_err e => StmtStep.stmt_err e,
        StmtsStep.stmts_ok block q => cb_try_clauses at block q,
    }

#[terminating]
def cb_try_clauses (at : CbSpan) (block : List CbStmt) (p : CbP) : StmtStep :=
    if cb_is_kw p "catch" then cb_try_catch at block (cb_advance p)
    else if cb_is_kw p "finally" then cb_try_finally at block Option.none Option.none (cb_advance p)
    else StmtStep.stmt_err (cb_parse_error (cb_peek_span p)
        (cb_expect_message p "`catch` or `finally`"))

#[terminating]
def cb_try_catch (at : CbSpan) (block : List CbStmt) (p : CbP) : StmtStep :=
    if cb_is_punct p "(" then cb_try_catch_param at block (cb_advance p)
    else cb_try_catch_open at block Option.none (cb_eat_punct p "{")

/// `catch (e) {`: the binding -- a name or a destructuring pattern -- then
/// `)`, then the `{`.
#[terminating]
def cb_try_catch_param (at : CbSpan) (block : List CbStmt) (p : CbP) : StmtStep :=
    if cb_is_punct p "[" then cb_try_catch_pat at block p
    else if cb_is_punct p "{" then cb_try_catch_pat at block p
    else
        match cb_ident_of (cb_peek p) {
            Option.some name => cb_try_catch_name at block name (cb_advance p),
            Option.none => StmtStep.stmt_err (cb_parse_error (cb_peek_span p)
                (cb_expect_message p "a catch binding")),
        }

#[terminating]
def cb_try_catch_pat (at : CbSpan) (block : List CbStmt) (p : CbP) : StmtStep :=
    let step : PatStep := cb_parse_binding_pat p in
    match step {
        PatStep.pat_err e => StmtStep.stmt_err e,
        PatStep.pat_ok pat q => cb_try_catch_pat_close at block pat q,
    }

#[terminating]
def cb_try_catch_pat_close (at : CbSpan) (block : List CbStmt) (pat : CbPat) (p : CbP) : StmtStep :=
    let step : StStep := cb_eat_punct p ")" in
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_try_catch_open at block (Option.some pat) (cb_eat_punct q "{"),
    }

#[terminating]
def cb_try_catch_name (at : CbSpan) (block : List CbStmt) (name : String) (p : CbP) : StmtStep :=
    match cb_eat_punct p ")" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q =>
            cb_try_catch_open at block (Option.some (CbPat.cb_pat_ident name)) (cb_eat_punct q "{"),
    }

#[terminating]
def cb_try_catch_open (at : CbSpan) (block : List CbStmt) (param : Option CbPat) (step : StStep)
    : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_try_catch_body at block param (cb_parse_block_stmts q List.empty),
    }

#[terminating]
def cb_try_catch_body (at : CbSpan) (block : List CbStmt) (param : Option CbPat)
    (step : StmtsStep) : StmtStep :=
    match step {
        StmtsStep.stmts_err e => StmtStep.stmt_err e,
        StmtsStep.stmts_ok handler q => cb_try_after_catch at block param handler q,
    }

#[terminating]
def cb_try_after_catch (at : CbSpan) (block : List CbStmt) (param : Option CbPat)
    (handler : List CbStmt) (p : CbP) : StmtStep :=
    if cb_is_kw p "finally" then
        cb_try_finally at block param (Option.some handler) (cb_advance p)
    else cb_try_build at block param (Option.some handler) Option.none p

#[terminating]
def cb_try_finally (at : CbSpan) (block : List CbStmt) (param : Option CbPat)
    (handler : Option (List CbStmt)) (p : CbP) : StmtStep :=
    match cb_eat_punct p "{" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_try_finally_of at block param handler
            (cb_parse_block_stmts q List.empty),
    }

#[terminating]
def cb_try_finally_of (at : CbSpan) (block : List CbStmt) (param : Option CbPat)
    (handler : Option (List CbStmt)) (step : StmtsStep) : StmtStep :=
    match step {
        StmtsStep.stmts_err e => StmtStep.stmt_err e,
        StmtsStep.stmts_ok fin q => cb_try_build at block param handler (Option.some fin) q,
    }

#[terminating]
def cb_try_build (at : CbSpan) (block : List CbStmt) (param : Option CbPat)
    (handler : Option (List CbStmt)) (fin : Option (List CbStmt)) (p : CbP) : StmtStep :=
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_try block param handler fin)
        (cb_span_from at (cb_end_here p))) (cb_unnest p)

/// `throw e;`. A newline after `throw` is a SyntaxError, not an insertion: that is
/// ASI's third rule, and the only restricted production that refuses rather than
/// inserts.
#[terminating]
def cb_stmt_throw (p : CbP) : StmtStep :=
    let at := cb_peek_span p in
    let after := cb_advance p in
    if cb_nl_before after then
        StmtStep.stmt_err (cb_parse_error (cb_peek_span after)
            "a line terminator may not follow `throw`")
    else cb_throw_of at (cb_parse_expr after true)

#[terminating]
def cb_throw_of (at : CbSpan) (step : ExStep) : StmtStep :=
    match step {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok v q => cb_throw_semi at v q,
    }

#[terminating]
def cb_throw_semi (at : CbSpan) (v : CbExpr) (p : CbP) : StmtStep :=
    match cb_semicolon p {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q =>
            StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_throw v) (cb_span_from at (CbExpr.span v))) q,
    }

/// `return;` or `return e;`. A line terminator after `return` makes the value absent:
/// `return\n1` is `return`, and the `1` is the next statement.
#[terminating]
def cb_stmt_return (p : CbP) : StmtStep :=
    let at := cb_peek_span p in
    let after := cb_advance p in
    if cb_asi_here after then
        match cb_semicolon after {
            StStep.st_err e => StmtStep.stmt_err e,
            StStep.st_ok q => StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_return Option.none) at) q,
        }
    else cb_return_of at (cb_parse_expr after true)

#[terminating]
def cb_return_of (at : CbSpan) (step : ExStep) : StmtStep :=
    match step {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok v q => cb_return_semi at v q,
    }

#[terminating]
def cb_return_semi (at : CbSpan) (v : CbExpr) (p : CbP) : StmtStep :=
    match cb_semicolon p {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_return (Option.some v))
            (cb_span_from at (CbExpr.span v))) q,
    }

/// `break;`, `break label;`, and `continue` likewise. A label on the next line is ASI's
/// third rule: it belongs to the statement after, so this takes no label.
#[terminating]
def cb_stmt_break (p : CbP) : StmtStep :=
    cb_break_like (cb_peek_span p) (cb_advance p) true

#[terminating]
def cb_stmt_continue (p : CbP) : StmtStep :=
    cb_break_like (cb_peek_span p) (cb_advance p) false

#[terminating]
def cb_break_like (at : CbSpan) (p : CbP) (is_break : Bool) : StmtStep :=
    match cb_ident_of (cb_peek p) {
        Option.some name =>
            (if cb_nl_before p then cb_break_nolabel at p is_break
                else cb_break_label at name (cb_advance p) is_break),
        Option.none => cb_break_nolabel at p is_break,
    }

#[terminating]
def cb_break_label (at : CbSpan) (name : String) (p : CbP) (is_break : Bool) : StmtStep :=
    match cb_semicolon p {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_break_build at (Option.some name) q is_break,
    }

#[terminating]
def cb_break_nolabel (at : CbSpan) (p : CbP) (is_break : Bool) : StmtStep :=
    match cb_semicolon p {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_break_build at Option.none q is_break,
    }

#[terminating]
def cb_break_build (at : CbSpan) (label : Option String) (p : CbP) (is_break : Bool) : StmtStep :=
    let span := cb_span_from at (cb_end_here p) in
    if is_break then StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_break label) span) p
    else StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_continue label) span) p

// ─── `for` ───

/// `for` in its three forms: `for (init; test; update)`, `for (x in o)`, `for (x of xs)`.
///
/// The head is parsed in the *NoIn* grammar (`[~In]` in the spec's grammar notation):
/// inside the parentheses a top-level `in` is the `for..in` separator, not the operator,
/// which is why every expression here is parsed with `allow_in = false`. Parentheses
/// restore it, so `for (var x = (a in b); ; )` parses.
///
/// The dispatch is on the FIRST token, because `var`/`let`/`const` open a declaration
/// list and anything else opens an expression:
///
///   * `;` -> empty init, so a classic loop with no initialiser;
///   * a declaration -> parse one declarator, then decide. A single declarator followed
///     by `in`/`of` is the iterator form; a comma (or `=`, inside the declarator) keeps
///     it classic. `for (var a, b in o)` is a SyntaxError, not `for..in`, because only
///     the ONE-declarator shape takes an iterator -- so the declarator list must not be
///     consumed past the first entry before that decision is made;
///   * anything else -> an expression, then `;` (classic) or `in`/`of` (iterator).
#[terminating]
def cb_stmt_for (p : CbP) : StmtStep :=
    cb_for_open (cb_peek_span p) (cb_eat_punct (cb_advance p) "(")

#[terminating]
def cb_for_open (at : CbSpan) (step : StStep) : StmtStep :=
    match step {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_for_head at q,
    }

/// Consume `for (` and dispatch the head. `p` is at the first token inside the parens.
#[terminating]
def cb_for_head (at : CbSpan) (p : CbP) : StmtStep :=
    if cb_is_punct p ";" then cb_for_classic_rest at Option.none Option.none (cb_advance p)
    else if cb_is_kw p "var" then cb_for_decl at CbBindKind.cb_bind_var (cb_advance p)
    else if cb_is_kw p "let" then cb_for_decl at CbBindKind.cb_bind_let (cb_advance p)
    else if cb_is_kw p "const" then cb_for_decl at CbBindKind.cb_bind_const (cb_advance p)
    else cb_for_expr_init at p

// ─── the declaration head: one declarator, then `in`/`of` or `;` ───

/// Parse ONE declarator of a `for` head and decide the form from what follows it.
///
/// One declarator, not a list: `for (var a, b in o)` is illegal, and a list parse would
/// have already consumed the comma by the time the decision is made.
#[terminating]
def cb_for_decl (at : CbSpan) (kind : CbBindKind) (p : CbP) : StmtStep :=
    if cb_is_punct p "[" then cb_for_decl_pat at kind p
    else if cb_is_punct p "{" then cb_for_decl_pat at kind p
    else
        match cb_ident_of (cb_peek p) {
            Option.some name => cb_for_decl_name at kind name (cb_advance p),
            Option.none => StmtStep.stmt_err (cb_parse_error (cb_peek_span p)
                (cb_expect_message p "a binding name")),
        }

/// A destructuring declarator in a `for` head: the pattern, then `in`/`of`
/// (no initializer) or `=` (classic -- a destructuring declarator REQUIRES an
/// initializer, exactly as at statement level).
#[terminating]
def cb_for_decl_pat (at : CbSpan) (kind : CbBindKind) (p : CbP) : StmtStep :=
    let step : PatStep := cb_parse_binding_pat p in
    match step {
        PatStep.pat_err e => StmtStep.stmt_err e,
        PatStep.pat_ok pat q => cb_for_decl_pat_after at kind pat q,
    }

#[terminating]
def cb_for_decl_pat_after (at : CbSpan) (kind : CbBindKind) (pat : CbPat) (p : CbP) : StmtStep :=
    if cb_is_kw p "in" then cb_for_in_object at (Option.some kind) pat (cb_advance p)
    else if cb_is_word p "of" then cb_for_of_iterable at (Option.some kind) pat (cb_advance p)
    else if cb_is_punct p "=" then cb_for_decl_pat_init at kind pat (cb_advance p)
    else
        StmtStep.stmt_err (cb_parse_error (cb_peek_span p)
            "a destructuring declaration needs an initializer or `in`/`of`")

#[terminating]
def cb_for_decl_pat_init (at : CbSpan) (kind : CbBindKind) (pat : CbPat) (p : CbP) : StmtStep :=
    let step : ExStep := cb_parse_assign p false in
    match step {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok v q => cb_for_decl_pat_push at kind pat v q,
    }

/// The classic head continues with the declarator-list tail, so
/// `for (var [a] = x, b = 2; ; )` keeps working.
#[terminating]
def cb_for_decl_pat_push (at : CbSpan) (kind : CbBindKind) (pat : CbPat) (v : CbExpr) (p : CbP) : StmtStep :=
    let d : CbDeclarator := { pat := pat, init := Option.some v,
        span := cb_span_from (CbExpr.span v) (CbExpr.span v) } in
    let step : DeclsStep := cb_for_decls_tail (List.cons d List.empty) p in
    match step {
        DeclsStep.decls_err e => StmtStep.stmt_err e,
        DeclsStep.decls_ok decls q => cb_for_classic_decls at kind decls q,
    }

/// After the binding name in a declaration head: `in`/`of` (no initialiser), or `=`
/// (an initialiser, which makes it classic), or a bare declarator then `;`/`,`.
#[terminating]
def cb_for_decl_name (at : CbSpan) (kind : CbBindKind) (name : String) (p : CbP)
    : StmtStep :=
    if cb_is_kw p "in" then cb_for_in_head at kind name (cb_advance p)
    else if cb_is_word p "of" then cb_for_of_head at kind name (cb_advance p)
    else cb_for_decl_more at kind name p

/// The declaration is NOT an iterator head, so it is a classic initialiser. Collect the
/// remaining declarators (commas allowed here), then require `;`.
#[terminating]
def cb_for_decl_more (at : CbSpan) (kind : CbBindKind) (name : String) (p : CbP)
    : StmtStep :=
    match cb_for_decl_build name p List.empty {
        DeclsStep.decls_err e => StmtStep.stmt_err e,
        DeclsStep.decls_ok decls q => cb_for_classic_decls at kind decls q,
    }

/// Continue the declarator list after `name` (the name is consumed, the `=` is not).
#[terminating]
def cb_for_decl_build (name : String) (p : CbP) (acc : List CbDeclarator) : DeclsStep :=
    if cb_is_punct p "=" then cb_for_decl_init name p acc
    else cb_for_decls_tail (List.cons (cb_decl_no_init name p) acc) p

#[terminating]
def cb_for_decl_init (name : String) (p : CbP) (acc : List CbDeclarator) : DeclsStep :=
    match cb_parse_assign (cb_advance p) false {
        ExStep.ex_err e => DeclsStep.decls_err e,
        ExStep.ex_ok v q => cb_for_decl_init_push name v q acc,
    }

#[terminating]
def cb_for_decl_init_push (name : String) (v : CbExpr) (p : CbP) (acc : List CbDeclarator)
    : DeclsStep :=
    let d : CbDeclarator := { pat := CbPat.cb_pat_ident name, init := Option.some v,
        span := cb_span_from (CbExpr.span v) (CbExpr.span v) } in
    cb_for_decls_tail (List.cons d acc) p

/// The rest of a classic head's declarator list: `,` continues, anything else ends it.
///
/// `of`/`in` after a COMMA is not handled here: that program is `for (var a, b in o)`,
/// which is a SyntaxError, and it falls through to the `;` requirement below so the
/// message names the `;` the spec wants rather than silently taking `in`.
#[terminating]
def cb_for_decls_tail (acc : List CbDeclarator) (p : CbP) : DeclsStep :=
    if cb_is_punct p "," then cb_for_next_decl (cb_advance p) acc
    else DeclsStep.decls_ok (List.reverse acc) p

#[terminating]
def cb_for_next_decl (p : CbP) (acc : List CbDeclarator) : DeclsStep :=
    match cb_ident_of (cb_peek p) {
        Option.some name => cb_for_decl_build name (cb_advance p) acc,
        Option.none => DeclsStep.decls_err (cb_parse_error (cb_peek_span p)
            (cb_expect_message p "a binding name")),
    }

// ─── the classic head after a declaration: `;` test `;` update `)` ───

#[terminating]
def cb_for_classic_decls (at : CbSpan) (kind : CbBindKind) (decls : List CbDeclarator)
    (p : CbP) : StmtStep :=
    cb_for_classic_dup kind at decls p

/// The duplicate check, with the list shared so the same value reaches both the check
/// and the node it goes into -- a field write on a `Copy` value is one use of the
/// binder, and `decls` read twice is an affine diagnostic (the same shape
/// `cb_stmt_var_check` has for a statement-level `var`).
#[terminating]
def cb_for_classic_dup (kind : CbBindKind) (at : CbSpan)
    (decls : List CbDeclarator) (p : CbP) : StmtStep :=
    // Same shape as `cb_stmt_var_check`: a bare alias carries the two reads.
    let d := decls in
    match cb_duplicate_decl kind d List.empty {
        Option.some e => StmtStep.stmt_err e,
        Option.none => cb_for_classic_dup_ok at kind d p,
    }

#[terminating]
def cb_for_classic_dup_ok (at : CbSpan) (kind : CbBindKind) (decls : List CbDeclarator)
    (p : CbP) : StmtStep :=
    match cb_eat_punct p ";" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q =>
            cb_for_classic_rest at (Option.some (Pair.pair kind decls)) Option.none q,
    }

// ─── the expression head, or `in`/`of` on an expression target ───

/// The head did not start with a declaration keyword. Parse an expression in *NoIn*,
/// then decide: `in`/`of` makes it an iterator loop, `;` makes it classic.
#[terminating]
def cb_for_expr_init (at : CbSpan) (p : CbP) : StmtStep :=
    match cb_parse_expr p false {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok v q => cb_for_expr_decide at v q,
    }

#[terminating]
def cb_for_expr_decide (at : CbSpan) (v : CbExpr) (p : CbP) : StmtStep :=
    if cb_is_kw p "in" then cb_for_in_target at v (cb_advance p)
    else if cb_is_word p "of" then cb_for_of_target at v (cb_advance p)
    else cb_for_expr_semi at v p

/// The expression form of a classic initialiser: `for (i = 0; ...)`. The `;` must be
/// explicit here, since the head cannot end by ASI.
#[terminating]
def cb_for_expr_semi (at : CbSpan) (v : CbExpr) (p : CbP) : StmtStep :=
    match cb_eat_punct p ";" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_for_classic_rest at Option.none (Option.some v) q,
    }

/// The classic head's tail, after the first `;`: `test ; update )`.
///
/// `test` is optional (`for (;;)`), so this uses `OptExStep`; `update` likewise. A `;` or
/// `)` ends them -- which is why the optional parser must treat those as terminators
/// rather than calling the full expression parser and getting a "expected an expression"
/// at the `;`.
///
/// `no_in` is FALSE here, and that asymmetry is the spec's: only the INITIALIZER of a
/// classic head carries `[~In]` (ES2024 14.7.4.9). The test and the update are `[+In]`, so
/// `"x" in o` is the operator in both. Passing `true` here made
/// `for (var i = 0; "x" in o; i = i + 1)` a parse error, reporting a legal program as one
/// that is wrong.
#[terminating]
def cb_for_classic_rest (at : CbSpan)
    (iv : Option (Pair CbBindKind (List CbDeclarator))) (ie : Option CbExpr) (p : CbP)
    : StmtStep :=
    match cb_for_opt_expr p false ";" {
        OptExStep.oex_err e => StmtStep.stmt_err e,
        OptExStep.oex_none q => cb_for_test_done at iv ie Option.none q,
        OptExStep.oex_some t q => cb_for_test_done at iv ie (Option.some t) q,
    }

/// After the test expression: a mandatory `;`, then the update.
#[terminating]
def cb_for_test_done (at : CbSpan)
    (iv : Option (Pair CbBindKind (List CbDeclarator))) (ie : Option CbExpr)
    (test : Option CbExpr) (p : CbP) : StmtStep :=
    match cb_eat_punct p ";" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_for_update at iv ie test q,
    }

#[terminating]
def cb_for_update (at : CbSpan)
    (iv : Option (Pair CbBindKind (List CbDeclarator))) (ie : Option CbExpr)
    (test : Option CbExpr) (p : CbP) : StmtStep :=
    match cb_for_opt_expr p false ")" {
        OptExStep.oex_err e => StmtStep.stmt_err e,
        OptExStep.oex_none q => cb_for_close at iv ie test Option.none q,
        OptExStep.oex_some u q => cb_for_close at iv ie test (Option.some u) q,
    }

/// `)` then the body.
#[terminating]
def cb_for_close (at : CbSpan)
    (iv : Option (Pair CbBindKind (List CbDeclarator))) (ie : Option CbExpr)
    (test : Option CbExpr) (update : Option CbExpr) (p : CbP) : StmtStep :=
    match cb_eat_punct p ")" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_for_body at (CbForHead.cb_for_classic iv ie test update) q,
    }

/// The body of any `for` form, then the node.
#[terminating]
def cb_for_body (at : CbSpan) (head : CbForHead) (p : CbP) : StmtStep :=
    match cb_parse_stmt p {
        StmtStep.stmt_err e => StmtStep.stmt_err e,
        StmtStep.stmt_ok body q => cb_for_build at head body q,
    }

#[terminating]
def cb_for_build (at : CbSpan) (head : CbForHead) (body : CbStmt) (p : CbP)
    : StmtStep :=
    StmtStep.stmt_ok (cb_stmt (CbStmtNode.st_for head body)
        (cb_span_from at (CbStmt.span body))) (cb_unnest p)

/// An OPTIONAL expression, in *NoIn* if `no_in`, ending at `stop` (`;` or `)`).
///
/// A `;` or `)` at the cursor is the EMPTY position (`for (;;)` / `for (i = 0; ; )`), not
/// an error, which is the whole reason this exists: `cb_parse_expr` would report
/// "expected an expression" at the `;` in the `for (;;)` head.
#[terminating]
def cb_for_opt_expr (p : CbP) (no_in : Bool) (stop : String) : OptExStep :=
    if cb_is_punct p stop then OptExStep.oex_none p
    else
        match cb_parse_expr p (Bool.not no_in) {
            ExStep.ex_err e => OptExStep.oex_err e,
            ExStep.ex_ok v q => OptExStep.oex_some v q,
        }

// ─── the iterator heads: `in` and `of` ───

/// `for (x in o)`: the target is an assignment target, which v1 only has in its
/// identifier form. A declaration head passes its kind; an expression head does not.
#[terminating]
def cb_for_in_head (at : CbSpan) (kind : CbBindKind) (name : String) (p : CbP)
    : StmtStep :=
    cb_for_in_object at (Option.some kind) (cb_pat_ident_of name) p

#[terminating]
def cb_for_of_head (at : CbSpan) (kind : CbBindKind) (name : String) (p : CbP)
    : StmtStep :=
    cb_for_of_iterable at (Option.some kind) (cb_pat_ident_of name) p

/// The expression head of a `for..in`: `v` is the target. Only an identifier is a legal
/// target in v1; anything else is a positioned error rather than a silent reparse,
/// because `for (a.b in o)` and `for ([a] in o)` are different mistakes.
#[terminating]
def cb_for_in_target (at : CbSpan) (v : CbExpr) (p : CbP) : StmtStep :=
    match cb_target_ident v {
        Option.some name => cb_for_in_object at Option.none (cb_pat_ident_of name) p,
        Option.none => StmtStep.stmt_err (cb_bad_for_target v),
    }

#[terminating]
def cb_for_of_target (at : CbSpan) (v : CbExpr) (p : CbP) : StmtStep :=
    match cb_target_ident v {
        Option.some name => cb_for_of_iterable at Option.none (cb_pat_ident_of name) p,
        Option.none => StmtStep.stmt_err (cb_bad_for_target v),
    }

/// The name an expression names, if it names one. A `.`/`[]` target needs the
/// assignment-target grammar destructuring shares (Phase 2b), so it is refused.
#[terminating]
def cb_target_ident (v : CbExpr) : Option String :=
    match cb_expr_node_of v {
        CbExprNode.ex_ident name => Option.some name,
        _ => Option.none,
    }

#[terminating]
def cb_expr_node_of (v : CbExpr) : CbExprNode := CbExpr.node v

/// A pattern for a name that is already known to be an identifier.
#[terminating]
def cb_pat_ident_of (name : String) : CbPat := CbPat.cb_pat_ident name

/// A `for..in`/`of` target that v1 cannot bind.
#[terminating]
def cb_bad_for_target (v : CbExpr) : CbError :=
    cb_unsupported_error (CbExpr.span v)
        "an assignment target other than a name is not supported yet \
(planned for a later phase)"

/// `in` object expression, then `)`.
#[terminating]
def cb_for_in_object (at : CbSpan) (kind : Option CbBindKind) (target : CbPat) (p : CbP)
    : StmtStep :=
    match cb_parse_expr p true {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok o q => cb_for_in_close at kind target o q,
    }

#[terminating]
def cb_for_in_close (at : CbSpan) (kind : Option CbBindKind) (target : CbPat)
    (obj : CbExpr) (p : CbP) : StmtStep :=
    match cb_eat_punct p ")" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_for_body at (CbForHead.cb_for_in kind target obj) q,
    }

/// `of` iterable expression. `of` binds tightest on the right, so the iterable is a full
/// AssignmentExpression -- but it is still *NoIn* inside the head.
#[terminating]
def cb_for_of_iterable (at : CbSpan) (kind : Option CbBindKind) (target : CbPat) (p : CbP)
    : StmtStep :=
    match cb_parse_assign p false {
        ExStep.ex_err e => StmtStep.stmt_err e,
        ExStep.ex_ok it q => cb_for_of_close at kind target it q,
    }

#[terminating]
def cb_for_of_close (at : CbSpan) (kind : Option CbBindKind) (target : CbPat)
    (it : CbExpr) (p : CbP) : StmtStep :=
    match cb_eat_punct p ")" {
        StStep.st_err e => StmtStep.stmt_err e,
        StStep.st_ok q => cb_for_body at (CbForHead.cb_for_of kind target it) q,
    }

// ─── the entry point ───

/// Parse an already-lexed token list into a script. `pipeline.mo` runs `cb_lex` and
/// hands the result here, which keeps this module free of a lexer dependency and lets a
/// test start from a hand-written token list.
pub def cb_parse_tokens (toks : List CbTok) : Result CbError CbScript :=
    cb_parse_program (cb_p_of_tokens toks) List.empty

#[terminating]
def cb_parse_program (p : CbP) (acc : List CbStmt) : Result CbError CbScript :=
    if cb_at_eof p then cb_program_done (List.reverse acc)
    else
        match cb_parse_stmt p {
            StmtStep.stmt_err e => Result.err e,
            StmtStep.stmt_ok s q => cb_parse_program q (List.cons s acc),
        }

/// The script, with its strictness from the directive prologue.
def cb_program_done (body : List CbStmt) : Result CbError CbScript :=
    // `body` is needed three times -- for the script, the span and the strictness -- so
    // it is cloned into two owners: one for the struct, one behind a single handle the
    // two readers share (`Shared.of` moves its argument, so it cannot be wrapped per read).
    match Clone.clone body {
        Pair.pair b_struct b_reads =>
            let shared : Shared (List CbStmt) := Shared.of b_reads in
            cb_program_of b_struct (cb_script_span_shared shared) (cb_script_strict_shared shared),
    }

def cb_program_of (body : List CbStmt) (span : CbSpan) (strict : Bool) : Result CbError CbScript :=
    let script : CbScript := { body := body, span := span, strict := strict } in
    Result.ok script

#[terminating]
def cb_script_span_shared (body : Shared (List CbStmt)) : CbSpan :=
    Shared.read_with (fn b => cb_script_span b) body

#[terminating]
def cb_script_strict_shared (body : Shared (List CbStmt)) : Bool :=
    Shared.read_with (fn b => cb_script_strict b) body

/// The span a program covers: its first statement's start to its last one's end.
#[terminating]
def cb_script_span (body : List CbStmt) : CbSpan :=
    match body {
        List.empty => CbSpan.zero 0i64,
        List.cons first rest => cb_script_span_rest (CbStmt.span first) rest,
    }

#[terminating]
def cb_script_span_rest (acc : CbSpan) (rest : List CbStmt) : CbSpan :=
    match rest {
        List.empty => CbSpan.span (CbSpan.start acc) (CbSpan.end acc),
        List.cons s more =>
            cb_script_span_rest (CbSpan.span (CbSpan.start acc) (CbSpan.end (CbStmt.span s))) more,
    }

/// Whether a program is strict: a `"use strict"` directive in its prologue.
#[terminating]
def cb_script_strict (body : List CbStmt) : Bool :=
    match body {
        List.empty => false,
        List.cons s rest => cb_directive_is_strict (cb_stmt_directive s) rest,
    }

#[terminating]
def cb_directive_is_strict (d : Option String) (rest : List CbStmt) : Bool :=
    match d {
        Option.some text => cb_directive_text text rest,
        Option.none => false,
    }

#[terminating]
def cb_directive_text (text : String) (rest : List CbStmt) : Bool :=
    if String.beq text "use strict" then true else cb_script_strict rest

/// A statement's directive text, if it has one.
def cb_stmt_directive (s : CbStmt) : Option String :=
    cb_stmt_directive_node (CbStmt.node s)

def cb_stmt_directive_node (n : CbStmtNode) : Option String :=
    match n {
        CbStmtNode.st_expr _ d => d,
        _ => Option.none,
    }
