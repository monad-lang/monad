/// The surface AST: what a program says, with a byte span on every node.
///
/// This is SYNTAX, not semantics. There is no scope resolution here, no binding
/// identifier, no distinction between a reference and a declaration name beyond
/// what the grammar itself makes: `x = 1` and `var y = 1` both hold a `String`,
/// and which one binds what is Phase 3's question. Keeping the AST free of
/// resolution is what lets the parser be a pure function of the token list.
///
/// ## A node is a span PAIR, not a span-less constructor
///
/// `CbExpr` and `CbStmt` are structs holding `span` and `node`, rather than each
/// constructor carrying a span argument. The reason is that every diagnostic
/// needs a span and almost every construction site would have to thread it:
/// `ex_binary`'s span is its left operand's start to its right operand's end, and
/// getting that wrong at one of thirty sites is the likeliest bug in a parser.
/// With the pair shape, `cb_ex` takes the node and the span at the ONE place a
/// node is made, and `CbExpr.span` is a field read.
///
/// ## Why the shapes are what they are
///
/// * `ex_logical` is distinct from `ex_binary` even though `&&`/`||`/`??` are
///   binary operators: they SHORT-CIRCUIT, so an evaluator must not evaluate the
///   right operand eagerly.
/// * `ex_num` carries `is_int` because the lexer already knows it: `typeof 1` is
///   `"number"` either way, but `Object.prototype.toString` and the integer fast
///   paths care.
/// * `ex_member` carries `computed` rather than being two constructors: `a[b]`
///   and `a.b` are the same operation with a different KEY SYNTAX.
/// * `st_var`'s `kind` is `CbBindKind`, so a `for (const x of xs)` reuses the
///   declarator shape a `const x = 1` builds.
/// * A pattern is NOT an expression: declarations, parameters and `for`-heads
///   hold `CbPat`, which is the restricted grammar. Conflating them would let the
///   parser accept `var [a.b] = c`, which the spec rejects at parse time.
///
/// ## What is deliberately absent
///
/// Classes, modules, generators, `async`/`await`, destructuring patterns and
/// optional chaining are Phase 2b. `src/parse.mo` refuses them at their own token
/// as a positioned `cb_err_unsupported`, so no node for them is ever built and
/// this file grows constructors rather than changing shape.
use lib::error {CbSpan, CbSpan.span, CbSpan.start, CbSpan.end}
use lib::string {CbStr}

// ─── small enums ───

/// `var`, `let` or `const`.
pub type CbBindKind {
    cb_bind_var,
    cb_bind_let,
    cb_bind_const,
}

pub def CbBindKind.name (k : CbBindKind) : String :=
    match k {
        CbBindKind.cb_bind_var => "var",
        CbBindKind.cb_bind_let => "let",
        CbBindKind.cb_bind_const => "const",
    }

/// Whether this kind is lexical (`let`/`const`), which is what the
/// duplicate-declaration early error keys on: `var x; var x` is legal, `let x;
/// let x` in one block is not.
pub def CbBindKind.is_lexical (k : CbBindKind) : Bool :=
    match k {
        CbBindKind.cb_bind_var => false,
        CbBindKind.cb_bind_let => true,
        CbBindKind.cb_bind_const => true,
    }

/// An assignment (or compound-assignment) operator, `=` included.
pub type CbAssignOp {
    cb_assign_set,
    cb_assign_add,
    cb_assign_sub,
    cb_assign_mul,
    cb_assign_div,
    cb_assign_mod,
    cb_assign_exp,
    cb_assign_shl,
    cb_assign_shr,
    cb_assign_ushr,
    cb_assign_and,
    cb_assign_or,
    cb_assign_xor,
    cb_assign_andand,
    cb_assign_oror,
    cb_assign_nullish,
}

pub def CbAssignOp.name (o : CbAssignOp) : String :=
    match o {
        CbAssignOp.cb_assign_set => "=",
        CbAssignOp.cb_assign_add => "+=",
        CbAssignOp.cb_assign_sub => "-=",
        CbAssignOp.cb_assign_mul => "*=",
        CbAssignOp.cb_assign_div => "/=",
        CbAssignOp.cb_assign_mod => "%=",
        CbAssignOp.cb_assign_exp => "**=",
        CbAssignOp.cb_assign_shl => "<<=",
        CbAssignOp.cb_assign_shr => ">>=",
        CbAssignOp.cb_assign_ushr => ">>>=",
        CbAssignOp.cb_assign_and => "&=",
        CbAssignOp.cb_assign_or => "|=",
        CbAssignOp.cb_assign_xor => "^=",
        CbAssignOp.cb_assign_andand => "&&=",
        CbAssignOp.cb_assign_oror => "||=",
        CbAssignOp.cb_assign_nullish => "??=",
    }

/// A binary operator. `in` and `instanceof` are here rather than being special
/// forms: they are relational for grouping, and the ONE place their identity
/// matters (a `for..in` head may not be an `in` expression) is checked by the
/// `for` parser reading the head's shape.
pub type CbBinOp {
    cb_bin_add,
    cb_bin_sub,
    cb_bin_mul,
    cb_bin_div,
    cb_bin_mod,
    cb_bin_exp,
    cb_bin_shl,
    cb_bin_shr,
    cb_bin_ushr,
    cb_bin_and,
    cb_bin_or,
    cb_bin_xor,
    cb_bin_eq,
    cb_bin_ne,
    cb_bin_strict_eq,
    cb_bin_strict_ne,
    cb_bin_lt,
    cb_bin_gt,
    cb_bin_le,
    cb_bin_ge,
    cb_bin_in,
    cb_bin_instanceof,
}

pub def CbBinOp.name (o : CbBinOp) : String :=
    match o {
        CbBinOp.cb_bin_add => "+",
        CbBinOp.cb_bin_sub => "-",
        CbBinOp.cb_bin_mul => "*",
        CbBinOp.cb_bin_div => "/",
        CbBinOp.cb_bin_mod => "%",
        CbBinOp.cb_bin_exp => "**",
        CbBinOp.cb_bin_shl => "<<",
        CbBinOp.cb_bin_shr => ">>",
        CbBinOp.cb_bin_ushr => ">>>",
        CbBinOp.cb_bin_and => "&",
        CbBinOp.cb_bin_or => "|",
        CbBinOp.cb_bin_xor => "^",
        CbBinOp.cb_bin_eq => "==",
        CbBinOp.cb_bin_ne => "!=",
        CbBinOp.cb_bin_strict_eq => "===",
        CbBinOp.cb_bin_strict_ne => "!==",
        CbBinOp.cb_bin_lt => "<",
        CbBinOp.cb_bin_gt => ">",
        CbBinOp.cb_bin_le => "<=",
        CbBinOp.cb_bin_ge => ">=",
        CbBinOp.cb_bin_in => "in",
        CbBinOp.cb_bin_instanceof => "instanceof",
    }

/// The short-circuiting operators, kept apart from `CbBinOp` because an
/// evaluator must not evaluate their right operand unconditionally.
pub type CbLogicOp {
    cb_logic_and,
    cb_logic_or,
    /// `??`, which is NOT `||`: `0 ?? 1` is `0`.
    cb_logic_nullish,
}

pub def CbLogicOp.name (o : CbLogicOp) : String :=
    match o {
        CbLogicOp.cb_logic_and => "&&",
        CbLogicOp.cb_logic_or => "||",
        CbLogicOp.cb_logic_nullish => "??",
    }

/// A prefix operator.
pub type CbUnOp {
    cb_un_typeof,
    cb_un_void,
    cb_un_delete,
    cb_un_plus,
    cb_un_neg,
    cb_un_not,
    cb_un_bitnot,
}

pub def CbUnOp.name (o : CbUnOp) : String :=
    match o {
        CbUnOp.cb_un_typeof => "typeof",
        CbUnOp.cb_un_void => "void",
        CbUnOp.cb_un_delete => "delete",
        CbUnOp.cb_un_plus => "+",
        CbUnOp.cb_un_neg => "-",
        CbUnOp.cb_un_not => "!",
        CbUnOp.cb_un_bitnot => "~",
    }

/// `++` or `--`, which exist as both a prefix and a postfix operator.
pub type CbUpdateOp {
    cb_update_inc,
    cb_update_dec,
}

pub def CbUpdateOp.name (o : CbUpdateOp) : String :=
    match o {
        CbUpdateOp.cb_update_inc => "++",
        CbUpdateOp.cb_update_dec => "--",
    }

// ─── patterns ───

/// A BINDING target: what may appear to the left of `=` in a declaration, in a
/// parameter list, in a `catch` binding, and in a `for..in`/`of` head.
///
/// Distinct from `CbExpr` on purpose: conflating the two would let the parser
/// accept `var [a.b] = c`, which the spec rejects at parse time. ASSIGNMENT
/// destructuring is `CbDest` below, not this type: the assignment-expression
/// form (`[a] = b`) landed with the cover grammar, and the for-head expression
/// form (`for ([a] of xs)`) still refuses by name at the parser.
pub type CbPat {
    cb_pat_ident (name : String),
    /// `{ a, b : c, ...rest }` -- props in source order, `rest` the `...name`.
    cb_pat_object (props : List CbPatProp) (rest : Option String),
    /// `[ a, , b = 1, ...rest ]` -- elems in source order, a hole is `none`,
    /// `rest` the `...name`.
    cb_pat_array (elems : List (Option CbPatElem)) (rest : Option String),
}

/// One property of an object pattern. Shorthand `{ a }` is key `a` binding
/// `cb_pat_ident a`; `{ a : b }` renames; `= expr` is the default, which runs
/// only when the property reads `undefined`.
pub struct CbPatProp {
    key : String,
    pat : CbPat,
    default : Option CbExpr,
}

/// One element of an array pattern; `default` is its `= expr` initializer.
pub struct CbPatElem {
    pat : CbPat,
    default : Option CbExpr,
}

/// Every name the pattern binds, in source order -- what the hoisting pass
/// declares and the duplicate-declaration early error checks.
pub def CbPat.names (p : CbPat) : List String :=
    match p {
        CbPat.cb_pat_ident name => [name],
        CbPat.cb_pat_object props rest => cb_pat_prop_names props rest,
        CbPat.cb_pat_array elems rest => cb_pat_elem_names elems rest,
    }

#[terminating]
def cb_pat_prop_names (props : List CbPatProp) (rest : Option String) : List String :=
    match props {
        List.empty => cb_pat_rest_names rest,
        List.cons p more => cb_pat_prop_names_one p more rest,
    }

#[terminating]
def cb_pat_prop_names_one (p : CbPatProp) (more : List CbPatProp) (rest : Option String) : List String :=
    match p {
        { pat, .. } => List.append (CbPat.names pat) (cb_pat_prop_names more rest),
    }

#[terminating]
def cb_pat_rest_names (rest : Option String) : List String :=
    match rest {
        Option.some n => [n],
        Option.none => [],
    }

#[terminating]
def cb_pat_elem_names (elems : List (Option CbPatElem)) (rest : Option String) : List String :=
    match elems {
        List.empty => cb_pat_rest_names rest,
        List.cons e more => cb_pat_elem_names_one e more rest,
    }

#[terminating]
def cb_pat_elem_names_one (e : Option CbPatElem) (more : List (Option CbPatElem)) (rest : Option String)
    : List String :=
    match e {
        Option.none => cb_pat_elem_names more rest,
        Option.some el => cb_pat_elem_names_some el more rest,
    }

#[terminating]
def cb_pat_elem_names_some (el : CbPatElem) (more : List (Option CbPatElem)) (rest : Option String)
    : List String :=
    match el {
        { pat, .. } => List.append (CbPat.names pat) (cb_pat_elem_names more rest),
    }

/// A pattern, for the parse render only.
pub def CbPat.render (p : CbPat) : String :=
    match p {
        CbPat.cb_pat_ident name => name,
        CbPat.cb_pat_object props rest =>
            String.concat "{ " (String.concat (render_pat_props props rest) " }"),
        CbPat.cb_pat_array elems rest =>
            String.concat "[ " (String.concat (render_pat_elems elems rest) " ]"),
    }

#[terminating]
def render_pat_props (props : List CbPatProp) (rest : Option String) : String :=
    String.concat (render_list render_pat_prop props) (render_pat_rest rest)

#[terminating]
def render_pat_prop (p : CbPatProp) : String :=
    match p {
        { key, pat, default, .. } => render_pat_prop_go key pat default,
    }

#[terminating]
def render_pat_prop_go (key : String) (pat : CbPat) (default : Option CbExpr) : String :=
    match pat {
        CbPat.cb_pat_ident n => render_pat_prop_ident key n default,
        _ => String.concat_list [key, " : ", CbPat.render pat, render_pat_default default],
    }

#[terminating]
def render_pat_prop_ident (key : String) (n : String) (default : Option CbExpr) : String :=
    if String.beq n key then String.concat key (render_pat_default default)
    else String.concat_list [key, " : ", n, render_pat_default default]

#[terminating]
def render_pat_default (default : Option CbExpr) : String :=
    match default {
        Option.some d => String.concat " = " (CbExpr.render d),
        Option.none => "",
    }

#[terminating]
def render_pat_rest (rest : Option String) : String :=
    match rest {
        Option.some n => String.concat ", ..." n,
        Option.none => "",
    }

#[terminating]
def render_pat_elems (elems : List (Option CbPatElem)) (rest : Option String) : String :=
    String.concat (render_list render_pat_elem elems) (render_pat_rest rest)

#[terminating]
def render_pat_elem (e : Option CbPatElem) : String :=
    match e {
        Option.none => "",
        Option.some el => render_pat_elem_some el,
    }

#[terminating]
def render_pat_elem_some (el : CbPatElem) : String :=
    match el {
        { pat, default, .. } => String.concat (CbPat.render pat) (render_pat_default default),
    }

// ─── assignment targets (destructuring assignment) ───

/// An ASSIGNMENT target: what may stand to the left of a plain `=` when the
/// target destructures (`[a, b] = c`, `({ x } = o)`).
///
/// Distinct from `CbPat` on purpose: a binding position binds NAMES only,
/// while an assignment target's leaf may also be a member access (`[a.b] = c`
/// writes the property), which the spec forbids in a binding position. The
/// parser builds this directly (the cover-grammar lookahead in `parse.mo`)
/// rather than reinterpreting an expression, so a cover form that is illegal
/// in value position -- the shorthand default `{ a = 1 }` -- never has to
/// parse as one.
pub type CbDest {
    cb_dest_ident (name : String),
    /// `obj.key` / `obj[key]`. The object and key are EXPRESSIONS, evaluated
    /// at write time in source order, exactly as a member assignment evaluates
    /// them.
    cb_dest_member (obj : CbExpr) (key : CbExpr) (computed : Bool),
    /// `{ a, b : c, ...rest }` -- props in source order, `rest` the `...target`.
    cb_dest_object (props : List CbDestProp) (rest : Option CbDest),
    /// `[ a, , b = 1, ...rest ]` -- elems in source order, a hole is `none`,
    /// `rest` the `...target`.
    cb_dest_array (elems : List (Option CbDestElem)) (rest : Option CbDest),
}

/// One property of an object assignment target. Shorthand `{ a }` is key `a`
/// with target `cb_dest_ident a`; `{ a : b }` renames; `= expr` is the default,
/// which runs only when the property reads `undefined`.
pub struct CbDestProp {
    key : String,
    dest : CbDest,
    default : Option CbExpr,
}

/// One element of an array assignment target; `default` is its `= expr`.
pub struct CbDestElem {
    dest : CbDest,
    default : Option CbExpr,
}

/// An assignment target, for the parse render only.
pub def CbDest.render (d : CbDest) : String :=
    match d {
        CbDest.cb_dest_ident name => name,
        CbDest.cb_dest_member obj key computed =>
            String.concat_list ["(member ", CbExpr.render obj, " ", CbExpr.render key, " ",
                if computed then "computed)" else "dot)"],
        CbDest.cb_dest_object props rest =>
            String.concat "{ " (String.concat (render_dest_props props rest) " }"),
        CbDest.cb_dest_array elems rest =>
            String.concat "[ " (String.concat (render_dest_elems elems rest) " ]"),
    }

#[terminating]
def render_dest_props (props : List CbDestProp) (rest : Option CbDest) : String :=
    String.concat (render_list render_dest_prop props) (render_dest_rest rest)

#[terminating]
def render_dest_prop (p : CbDestProp) : String :=
    match p {
        { key, dest, default, .. } => render_dest_prop_go key dest default,
    }

#[terminating]
def render_dest_prop_go (key : String) (dest : CbDest) (default : Option CbExpr) : String :=
    match dest {
        CbDest.cb_dest_ident n => render_dest_prop_ident key n default,
        _ => String.concat_list [key, " : ", CbDest.render dest, render_pat_default default],
    }

#[terminating]
def render_dest_prop_ident (key : String) (n : String) (default : Option CbExpr) : String :=
    if String.beq n key then String.concat key (render_pat_default default)
    else String.concat_list [key, " : ", n, render_pat_default default]

#[terminating]
def render_dest_rest (rest : Option CbDest) : String :=
    match rest {
        Option.some d => String.concat ", ..." (CbDest.render d),
        Option.none => "",
    }

#[terminating]
def render_dest_elems (elems : List (Option CbDestElem)) (rest : Option CbDest) : String :=
    String.concat (render_list render_dest_elem elems) (render_dest_rest rest)

#[terminating]
def render_dest_elem (e : Option CbDestElem) : String :=
    match e {
        Option.none => "",
        Option.some el => render_dest_elem_some el,
    }

#[terminating]
def render_dest_elem_some (el : CbDestElem) : String :=
    match el {
        { dest, default, .. } => String.concat (CbDest.render dest) (render_pat_default default),
    }

// ─── the expression node ───

/// What an expression IS. The span lives on `CbExpr`, not here (see the module
/// doc).
pub type CbExprNode {
    ex_ident (name : String),
    ex_this,
    ex_null,
    ex_bool (value : Bool),
    /// A numeric literal. `is_int` is the lexer's "no `.`, no exponent".
    ex_num (value : F64) (is_int : Bool),
    /// A string literal. The payload is code units (plan §4.1), so `"\uD800"` is
    /// a legal one-unit string.
    ex_str (value : CbStr),
    /// A regex literal: pattern and flags undecoded. `motes/regex` owns the
    /// grammar, not this AST.
    ex_regex (pattern : String) (flags : String),
    /// A template literal, tagged or not. `tag` is `none` for an untagged
    /// template; the QUASIS are `n + 1` and the EXPRS are `n`.
    ex_template (tag : Option CbExpr) (quasis : List CbStr) (exprs : List CbExpr),
    ex_array (items : List CbExpr),
    ex_object (props : List CbProp),
    ex_unary (op : CbUnOp) (operand : CbExpr),
    ex_update (op : CbUpdateOp) (prefix : Bool) (target : CbExpr),
    ex_binary (op : CbBinOp) (lhs : CbExpr) (rhs : CbExpr),
    ex_logical (op : CbLogicOp) (lhs : CbExpr) (rhs : CbExpr),
    /// `cond ? then : else`
    ex_cond (cond : CbExpr) (then_ : CbExpr) (else_ : CbExpr),
    ex_assign (op : CbAssignOp) (target : CbExpr) (value : CbExpr),
    /// `[a, b] = rhs` / `({ x } = rhs)` -- a destructuring assignment. Only
    /// the plain `=` form exists as this node: the spec makes a compound
    /// operator with a destructuring target an early SyntaxError, so the
    /// parser never builds one for those. The value of the expression is the
    /// right-hand side's value.
    ex_dest_assign (target : CbDest) (value : CbExpr),
    /// `a, b`, from the comma operator.
    ex_seq (items : List CbExpr),
    /// `obj.key` (`computed` false) or `obj[key]` (`computed` true). `optional`
    /// marks the `?.` form: `a?.b` answers `undefined` when `a` is nullish
    /// instead of throwing, and the short-circuit propagates outward through
    /// the rest of the same chain (an enclosing member or call in the chain
    /// also answers `undefined` without evaluating its own key or arguments).
    ex_member (obj : CbExpr) (key : CbExpr) (computed : Bool) (optional : Bool),
    /// `f(args)`, with `optional` marking `f?.(args)`: nullish `f` answers
    /// `undefined` rather than throwing a TypeError.
    ex_call (callee : CbExpr) (args : List CbExpr) (optional : Bool),
    /// `new F(args)`, and `new F` with no argument list: `args` is then empty and
    /// `parens` false, which keeps `new F()` from rendering as `new F`.
    ex_new (callee : CbExpr) (args : List CbExpr) (parens : Bool),
    /// A function expression. `name` is `none` for an anonymous one.
    ex_function (name : Option String) (params : List CbParam) (body : List CbStmt),
    /// An arrow function. The body is an EXPRESSION for `x => x + 1` and a
    /// statement list for `x => { return x; }`.
    ex_arrow (params : List CbParam) (expr_body : Option CbExpr) (block_body : List CbStmt),
    /// A class expression. `name` is `none` for an anonymous one; the name, when
    /// present, is bound inside the class body (the constructor and every method
    /// capture it), exactly as a named function expression binds its own name.
    ex_class (name : Option String) (elts : List CbClassElt),
    /// `...x`, in an argument list or an array literal.
    ex_spread (value : CbExpr),
    /// `( e )`, kept as a node rather than dropped.
    ///
    /// The spec's `??` rule ("may not be mixed with `||`/`&&` WITHOUT PARENTHESES") is
    /// unenforceable if a parenthesised group leaves no trace: `(a ?? b) || c` and
    /// `a ?? b || c` would be indistinguishable by then. A node makes the check
    /// expressible, and a render that shows it makes a golden file catch the grouping
    /// rather than only the tree's leaves.
    ex_paren (value : CbExpr),
}

/// An expression: the span it covers and what it is.
pub struct CbExpr {
    span : CbSpan,
    node : CbExprNode,
}

pub def CbExpr.span (e : CbExpr) : CbSpan := e.span

pub def CbExpr.node (e : CbExpr) : CbExprNode := e.node

pub def cb_ex (node : CbExprNode) (span : CbSpan) : CbExpr :=
    let e : CbExpr := { span := span, node := node } in e

// ─── the statement node ───

/// What a statement IS.
pub type CbStmtNode {
    /// An expression statement. `directive` is `some` for a directive-prologue
    /// entry (`"use strict"`), which is the one place an expression statement is
    /// not really an expression.
    st_expr (expr : CbExpr) (directive : Option String),
    st_var (kind : CbBindKind) (decls : List CbDeclarator),
    st_func (name : String) (params : List CbParam) (body : List CbStmt),
    st_block (body : List CbStmt),
    st_if (cond : CbExpr) (then_ : CbStmt) (else_ : Option CbStmt),
    st_while (cond : CbExpr) (body : CbStmt),
    st_do (body : CbStmt) (cond : CbExpr),
    st_for (head : CbForHead) (body : CbStmt),
    st_switch (disc : CbExpr) (cases : List CbCase),
    st_try (block : List CbStmt) (param : Option CbPat) (handler : Option (List CbStmt))
        (finalizer : Option (List CbStmt)),
    st_throw (value : CbExpr),
    st_return (value : Option CbExpr),
    st_break (label : Option String),
    st_continue (label : Option String),
    st_labeled (label : String) (body : CbStmt),
    /// `class C { … }` -- a lexical binding of the constructor, TDZ-declared by
    /// the hoisting pass like a `let`.
    st_class (name : String) (elts : List CbClassElt),
    st_empty,
    st_debugger,
}

/// A statement: the span it covers and what it is.
pub struct CbStmt {
    span : CbSpan,
    node : CbStmtNode,
}

pub def CbStmt.span (s : CbStmt) : CbSpan := s.span

pub def CbStmt.node (s : CbStmt) : CbStmtNode := s.node

pub def cb_stmt (node : CbStmtNode) (span : CbSpan) : CbStmt :=
    let s : CbStmt := { span := span, node := node } in s

// ─── the pieces of a statement ───

/// One `key: value` member of an object literal.
///
/// `key` is the name a dot-writable member has; `key_expr` is set instead for a
/// computed key (`{ [k]: v }`). Exactly one is present.
pub struct CbProp {
    key : Option String,
    key_expr : Option CbExpr,
    value : CbExpr,
    /// `true` for a shorthand `{ x }`.
    shorthand : Bool,
    span : CbSpan,
}

/// One parameter. `default` is its initializer; `rest` marks `...xs`.
pub struct CbParam {
    pat : CbPat,
    default : Option CbExpr,
    rest : Bool,
    span : CbSpan,
}

/// One element of a class body. The core form Phase 2b lands: a constructor
/// and prototype methods. `extends`/`super`, `static` elements, accessors,
/// computed names, generator/async methods and fields are refused BY NAME at
/// the parser (later phases own them), so they have no constructor here.
pub type CbClassElt {
    /// `constructor (params) { body }`. At most one per class -- a second is the
    /// parser's positioned early error.
    cb_elt_ctor (params : List CbParam) (body : List CbStmt) (span : CbSpan),
    /// `name (params) { body }` -- installed on the class's prototype object, so
    /// `new C().name()` finds it through the chain.
    cb_elt_method (name : String) (params : List CbParam) (body : List CbStmt) (span : CbSpan),
}

/// One `case` arm of a `switch`.
pub struct CbCase {
    /// `none` for `default:`.
    test : Option CbExpr,
    body : List CbStmt,
    span : CbSpan,
}

/// A `for` head: the three shapes the grammar has.
pub type CbForHead {
    /// `for (init; test; update)`. `init_var` is the declaration form, which
    /// shares `CbDeclarator` with `st_var`; `init_expr` is the expression form.
    /// At most one of the two is present, which is an invariant the `for` parser
    /// keeps by construction.
    cb_for_classic (init_var : Option (Pair CbBindKind (List CbDeclarator)))
        (init_expr : Option CbExpr)
        (test : Option CbExpr)
        (update : Option CbExpr),
    /// `for (x in obj)` / `for (var x in obj)`
    cb_for_in (kind : Option CbBindKind) (target : CbPat) (object : CbExpr),
    /// `for (x of xs)`
    cb_for_of (kind : Option CbBindKind) (target : CbPat) (iterable : CbExpr),
}

/// One `name = init` in a declaration list.
pub struct CbDeclarator {
    pat : CbPat,
    init : Option CbExpr,
    span : CbSpan,
}

/// A whole program: the statements and the span they cover.
pub struct CbScript {
    body : List CbStmt,
    span : CbSpan,
    /// Whether the whole program is strict code: a `"use strict"` directive
    /// makes it so. Every strict-mode early error reads this flag.
    strict : Bool,
}

// ─── rendering, for golden tests ───

/// A compact S-expression for the parser's golden tests, in the spirit of
/// `RxAst.render`: `(bin + (ident a) (num 1))`. Parentheses are spelled `(paren
/// e)` only where the parse TREE differs from the unparenthesised one, which is
/// what makes a golden file catch a precedence bug.
#[terminating]
pub def CbExpr.render (e : CbExpr) : String :=
    match e.node {
        CbExprNode.ex_ident name => String.concat "ident " name,
        CbExprNode.ex_this => "this",
        CbExprNode.ex_null => "null",
        CbExprNode.ex_bool b => if b then "true" else "false",
        CbExprNode.ex_num v is_int =>
            if is_int then String.concat "int " (F64.to_string v)
            else String.concat "num " (F64.to_string v),
        CbExprNode.ex_str s => "str",
        CbExprNode.ex_regex p f => String.concat "/" (String.concat p (String.concat "/" f)),
        CbExprNode.ex_template tag quasis exprs =>
            String.concat "(tmpl "
                (String.concat (render_opt_expr tag)
                    (String.concat " " (render_list CbExpr.render exprs))),
        CbExprNode.ex_array items => String.concat_list ["(arr ", render_list CbExpr.render items, ")"],
        CbExprNode.ex_object props => String.concat_list ["(obj ", render_list render_prop props, ")"],
        CbExprNode.ex_unary op operand =>
            String.concat_list ["(un ", CbUnOp.name op, " ", CbExpr.render operand, ")"],
        CbExprNode.ex_update op prefix target =>
            String.concat_list ["(upd ", CbUpdateOp.name op, if prefix then " pre " else " post ",
                CbExpr.render target, ")"],
        CbExprNode.ex_binary op lhs rhs =>
            String.concat_list ["(bin ", CbBinOp.name op, " ", CbExpr.render lhs, " ",
                CbExpr.render rhs, ")"],
        CbExprNode.ex_logical op lhs rhs =>
            String.concat_list ["(log ", CbLogicOp.name op, " ", CbExpr.render lhs, " ",
                CbExpr.render rhs, ")"],
        CbExprNode.ex_cond c t f =>
            String.concat_list ["(cond ", CbExpr.render c, " ", CbExpr.render t, " ",
                CbExpr.render f, ")"],
        CbExprNode.ex_assign op target value =>
            String.concat_list ["(assign ", CbAssignOp.name op, " ", CbExpr.render target, " ",
                CbExpr.render value, ")"],
        CbExprNode.ex_dest_assign target value =>
            String.concat_list ["(dassign ", CbDest.render target, " ", CbExpr.render value, ")"],
        CbExprNode.ex_seq items => String.concat_list ["(seq ", render_list CbExpr.render items, ")"],
        CbExprNode.ex_member obj key computed optional =>
            String.concat_list ["(", if computed then "idx " else "dot ",
                if optional then "? " else "", CbExpr.render obj, " ",
                CbExpr.render key, ")"],
        CbExprNode.ex_call callee args optional =>
            String.concat_list ["(call ", if optional then "? " else "",
                CbExpr.render callee, " ", render_list CbExpr.render args, ")"],
        CbExprNode.ex_new callee args parens =>
            String.concat_list ["(new ", CbExpr.render callee, " ",
                render_list CbExpr.render args, if parens then " )" else " noargs)"],
        CbExprNode.ex_function name params body =>
            String.concat_list ["(fn ", render_opt_name name, " [", render_list render_param params,
                "] ", render_list CbStmt.render body, ")"],
        CbExprNode.ex_arrow params expr_body block_body =>
            String.concat_list ["(arrow [", render_list render_param params, "] ",
                render_opt_expr expr_body, " ", render_list CbStmt.render block_body, ")"],
        CbExprNode.ex_class name elts =>
            String.concat_list ["(class ", render_opt_name name, " ", render_class_elts elts, ")"],
        CbExprNode.ex_spread value => String.concat_list ["(spread ", CbExpr.render value, ")"],
        CbExprNode.ex_paren value => String.concat_list ["(paren ", CbExpr.render value, ")"],
    }

#[terminating]
pub def CbStmt.render (s : CbStmt) : String :=
    match s.node {
        CbStmtNode.st_expr expr directive =>
            String.concat_list ["expr ", CbExpr.render expr,
                (match directive { Option.some d => String.concat " dir:" d, Option.none => "" })],
        CbStmtNode.st_var kind decls =>
            String.concat_list ["(", CbBindKind.name kind, " ",
                render_list render_declarator decls, ")"],
        CbStmtNode.st_func name params body =>
            String.concat_list ["(func ", name, " [", render_list render_param params, "] ",
                render_list CbStmt.render body, ")"],
        CbStmtNode.st_block body => String.concat_list ["(block ", render_list CbStmt.render body, ")"],
        CbStmtNode.st_if c t f =>
            String.concat_list ["(if ", CbExpr.render c, " ", CbStmt.render t, " ",
                match f { Option.some e => CbStmt.render e, Option.none => "_" }, ")"],
        CbStmtNode.st_while c b =>
            String.concat_list ["(while ", CbExpr.render c, " ", CbStmt.render b, ")"],
        CbStmtNode.st_do b c =>
            String.concat_list ["(do ", CbStmt.render b, " ", CbExpr.render c, ")"],
        CbStmtNode.st_for head body =>
            String.concat_list ["(for ", render_head head, " ", CbStmt.render body, ")"],
        CbStmtNode.st_switch d cases =>
            String.concat_list ["(switch ", CbExpr.render d, " ", render_list render_case cases, ")"],
        CbStmtNode.st_try block param handler finalizer =>
            String.concat_list ["(try ", render_list CbStmt.render block, " ",
                render_opt_pat param, " ", render_opt_stmts handler, " ",
                render_opt_stmts finalizer, ")"],
        CbStmtNode.st_throw v => String.concat_list ["(throw ", CbExpr.render v, ")"],
        CbStmtNode.st_return v => String.concat_list ["(return ", render_opt_expr v, ")"],
        CbStmtNode.st_break l => String.concat_list ["(break ", render_opt_name l, ")"],
        CbStmtNode.st_continue l => String.concat_list ["(continue ", render_opt_name l, ")"],
        CbStmtNode.st_labeled l b =>
            String.concat_list ["(label ", l, " ", CbStmt.render b, ")"],
        CbStmtNode.st_class name elts =>
            String.concat_list ["(class ", name, " ", render_class_elts elts, ")"],
        CbStmtNode.st_empty => "empty",
        CbStmtNode.st_debugger => "debugger",
    }

def render_opt_name (n : Option String) : String :=
    match n {
        Option.some s => s,
        Option.none => "_",
    }

/// A class body's elements, for the render only.
def render_class_elts (elts : List CbClassElt) : String :=
    render_list render_class_elt elts

def render_class_elt (e : CbClassElt) : String :=
    match e {
        CbClassElt.cb_elt_ctor params body _ =>
            String.concat_list ["(ctor [", render_list render_param params, "] ",
                render_list CbStmt.render body, ")"],
        CbClassElt.cb_elt_method name params body _ =>
            String.concat_list ["(method ", name, " [", render_list render_param params, "] ",
                render_list CbStmt.render body, ")"],
    }

def render_opt_pat (p : Option CbPat) : String :=
    match p {
        Option.some pat => CbPat.render pat,
        Option.none => "_",
    }

#[terminating]
def render_opt_expr (e : Option CbExpr) : String :=
    match e {
        Option.some x => CbExpr.render x,
        Option.none => "_",
    }

#[terminating]
def render_opt_stmts (b : Option (List CbStmt)) : String :=
    match b {
        Option.some ss => String.concat_list ["[", render_list CbStmt.render ss, "]"],
        Option.none => "_",
    }

def render_list {A : Type} (f : A -> String) (xs : List A) : String :=
    cb_render_list f xs List.empty

/// A list rendered with single spaces between elements, so `[a, b]` reads `a b` and never
/// `ab`: the separator is what makes a golden file catch a missing element.
#[terminating]
def cb_render_list {A : Type} (f : A -> String) (xs : List A) (acc : List String) : String :=
    match xs {
        List.empty => String.concat_list (List.reverse acc),
        List.cons x rest => cb_render_list f rest (List.cons (String.concat (f x) " ") acc),
    }

#[terminating]
def render_prop (p : CbProp) : String :=
    match p {
        { key, value, shorthand, .. } =>
            String.concat_list [render_opt_name key, ":", CbExpr.render value,
                if shorthand then " sh" else ""],
    }

#[terminating]
def render_param (p : CbParam) : String :=
    match p {
        { pat, default, rest, .. } =>
            String.concat_list [if rest then "..." else "", CbPat.render pat,
                match default {
                    Option.some d => String.concat "=" (CbExpr.render d),
                    Option.none => "",
                }],
    }

#[terminating]
def render_declarator (d : CbDeclarator) : String :=
    match d {
        { pat, init, .. } =>
            String.concat_list [CbPat.render pat,
                match init {
                    Option.some i => String.concat "=" (CbExpr.render i),
                    Option.none => "",
                }],
    }

#[terminating]
def render_case (c : CbCase) : String :=
    match c {
        { test, body, .. } =>
            String.concat_list ["case ", render_opt_expr test, " ", render_list CbStmt.render body],
    }

#[terminating]
def render_head (h : CbForHead) : String :=
    match h {
        CbForHead.cb_for_classic iv ie t u =>
            String.concat_list ["classic ", render_opt_var iv, " ", render_opt_expr ie, " ",
                render_opt_expr t, " ", render_opt_expr u],
        CbForHead.cb_for_in kind target obj =>
            String.concat_list ["in ", render_opt_kind kind, CbPat.render target, " ",
                CbExpr.render obj],
        CbForHead.cb_for_of kind target it =>
            String.concat_list ["of ", render_opt_kind kind, CbPat.render target, " ",
                CbExpr.render it],
    }

def render_opt_kind (k : Option CbBindKind) : String :=
    match k {
        Option.some b => String.concat (CbBindKind.name b) " ",
        Option.none => "",
    }

def render_opt_var (v : Option (Pair CbBindKind (List CbDeclarator))) : String :=
    match v {
        Option.some p => render_var_pair p,
        Option.none => "_",
    }

/// The pair arrives as a parameter so its halves are named once each (a pattern
/// binder is affine).
def render_var_pair (p : Pair CbBindKind (List CbDeclarator)) : String :=
    match p {
        Pair.pair kind decls =>
            String.concat (CbBindKind.name kind)
                (String.concat " " (render_list render_declarator decls)),
    }

/// A whole program, one statement per line.
#[terminating]
pub def CbScript.render (s : CbScript) : String :=
    String.concat_list (List.map (fn (st : CbStmt) => String.concat (CbStmt.render st) "\n") s.body)

// ─── Copy ───
//
// The AST is immutable and routinely aliased: a node is read to build its parent
// and then read again to record its span, a statement's body is walked by the
// early-error pass and again by Phase 3. So every node type is `Copy`, and the
// duplicate is the same pointer rather than a deep copy -- the type is
// Region-classified (it holds `List`s and `CbStr`, both of which are handles), so
// the alias is never freed individually. This is the same argument
// `init/src/meta.mo` makes for its `Expr`, and `#[derive Copy]` cannot be used for
// exactly that reason: its body needs `Copy` on the recursive and list fields.

pub instance Copy CbExpr {
    def copy (e : CbExpr) : Pair CbExpr CbExpr := Pair.pair e e
}

pub instance Copy CbStmt {
    def copy (s : CbStmt) : Pair CbStmt CbStmt := Pair.pair s s
}

pub instance Copy CbExprNode {
    def copy (n : CbExprNode) : Pair CbExprNode CbExprNode := Pair.pair n n
}

pub instance Copy CbStmtNode {
    def copy (n : CbStmtNode) : Pair CbStmtNode CbStmtNode := Pair.pair n n
}

pub instance Copy CbPat {
    def copy (p : CbPat) : Pair CbPat CbPat := Pair.pair p p
}

/// The same region argument as `CbPat` above: a target holds `CbExpr`s and
/// lists, all handles, so the duplicate is the right duplicate and the render
/// walks may name one twice.
pub instance Copy CbDest {
    def copy (d : CbDest) : Pair CbDest CbDest := Pair.pair d d
}

pub instance Copy CbBindKind {
    def copy (k : CbBindKind) : Pair CbBindKind CbBindKind := Pair.pair k k
}

pub instance Copy CbAssignOp {
    def copy (o : CbAssignOp) : Pair CbAssignOp CbAssignOp := Pair.pair o o
}

pub instance Copy CbBinOp {
    def copy (o : CbBinOp) : Pair CbBinOp CbBinOp := Pair.pair o o
}

pub instance Copy CbLogicOp {
    def copy (o : CbLogicOp) : Pair CbLogicOp CbLogicOp := Pair.pair o o
}

pub instance Copy CbUnOp {
    def copy (o : CbUnOp) : Pair CbUnOp CbUnOp := Pair.pair o o
}

pub instance Copy CbUpdateOp {
    def copy (o : CbUpdateOp) : Pair CbUpdateOp CbUpdateOp := Pair.pair o o
}

pub instance Copy CbProp {
    def copy (p : CbProp) : Pair CbProp CbProp := Pair.pair p p
}

pub instance Copy CbParam {
    def copy (p : CbParam) : Pair CbParam CbParam := Pair.pair p p
}

pub instance Copy CbCase {
    def copy (c : CbCase) : Pair CbCase CbCase := Pair.pair c c
}

pub instance Copy CbForHead {
    def copy (h : CbForHead) : Pair CbForHead CbForHead := Pair.pair h h
}

pub instance Copy CbDeclarator {
    def copy (d : CbDeclarator) : Pair CbDeclarator CbDeclarator := Pair.pair d d
}

pub instance Copy CbScript {
    def copy (s : CbScript) : Pair CbScript CbScript := Pair.pair s s
}

/// `Clone` alongside `Copy`: a few call sites hold an `Option CbExpr` or a
/// `List CbStmt` and need a value they can name twice, and `Clone (Option A)` is
/// the standard route. The clone is the same pointer for the same reason `Copy`'s
/// duplicate is -- this tree is immutable and Region-classified.
pub instance Clone CbExpr {
    def clone (e : CbExpr) : Pair CbExpr CbExpr := Pair.pair e e
}

pub instance Clone CbStmt {
    def clone (s : CbStmt) : Pair CbStmt CbStmt := Pair.pair s s
}

pub instance Clone CbPat {
    def clone (p : CbPat) : Pair CbPat CbPat := Pair.pair p p
}

pub instance Clone CbBindKind {
    def clone (k : CbBindKind) : Pair CbBindKind CbBindKind := Pair.pair k k
}

pub instance Clone CbDeclarator {
    def clone (d : CbDeclarator) : Pair CbDeclarator CbDeclarator := Pair.pair d d
}

pub instance Clone CbParam {
    def clone (p : CbParam) : Pair CbParam CbParam := Pair.pair p p
}

pub instance Clone CbProp {
    def clone (p : CbProp) : Pair CbProp CbProp := Pair.pair p p
}

pub instance Clone CbCase {
    def clone (c : CbCase) : Pair CbCase CbCase := Pair.pair c c
}

/// `Copy` for the small pairs the PARSER threads through its climb (a precedence and
/// an associativity). `init` declares no instance for `Pair`, and the parser reads
/// both halves at one site, so the instance lives here rather than as a `let` dance
/// at every use.
pub instance Copy (Pair I64 Bool) {
    def copy (p : Pair I64 Bool) : Pair (Pair I64 Bool) (Pair I64 Bool) := Pair.pair p p
}

/// `Copy` for the property lists and parameter lists the parser builds and then reads
/// twice (once for its span, once for its payload). `init` has no instance for `List A`
/// at a non-`Copy` element, and `CbProp` holds a `CbExpr`, so the instance is here.

/// `Copy` for the `Option` wrappers a node carries, and for the `for` head's
/// declaration pair.
///
/// `init` deliberately has no `Copy (Option A)`: a general instance would share any
/// option at all, and `Option`'s payload is not always immutable. These are
/// AST-specific and every payload is `Copy` already, so the instance is sound here
/// and nowhere else. Without them the interpreter's `for` loops cannot thread a
/// `test`/`update` expression through two arms -- an arm binder is affine, and the
/// `Option` is what is being matched.
pub instance Copy (Option CbExpr) {
    def copy (o : Option CbExpr) : Pair (Option CbExpr) (Option CbExpr) := Pair.pair o o
}

pub instance Copy (Option CbBindKind) {
    def copy (o : Option CbBindKind) : Pair (Option CbBindKind) (Option CbBindKind) :=
        Pair.pair o o
}

pub instance Copy (Option String) {
    def copy (o : Option String) : Pair (Option String) (Option String) := Pair.pair o o
}

pub instance Copy (Option (Pair CbBindKind (List CbDeclarator))) {
    def copy (o : Option (Pair CbBindKind (List CbDeclarator)))
        : Pair (Option (Pair CbBindKind (List CbDeclarator)))
            (Option (Pair CbBindKind (List CbDeclarator))) := Pair.pair o o
}
