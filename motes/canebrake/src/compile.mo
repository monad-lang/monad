/// The bytecode compiler: AST -> `CbChunk` (plan Phase 4, increment 1).
///
/// COMPILATION IS ALL-OR-NOTHING PER SCRIPT. Any construct this module does
/// not cover -- a `for` loop, a `try`, a class, a destructuring pattern, an
/// arrow, a template literal -- makes `cb_compile_script` answer `err`, and
/// the caller runs the script on the tree interpreter exactly as before.
/// That is what keeps the Phase 4 gate honest from the first increment: the
/// VM and the interpreter must agree on every script, and a script the
/// compiler cannot cover simply never reaches the VM. Coverage grows
/// construct by construct; each addition moves scripts from the interpreted
/// column to the compiled one without changing what either answers.
///
/// FUNCTION BODIES compile independently inside a compiled script: a body
/// with an unsupported construct makes the whole script fall back (the
/// all-or-nothing rule above), so a compiled script's closures all carry
/// chunks and no interpreted code ever calls a compiled closure -- which is
/// what keeps `interp.mo` and `vm.mo` from needing to import each other
/// (module cycles are rejected).
///
/// The word buffer is the mote's persistent AVL (`CbIdMap I64`): emitting is
/// an insert at `len`, and a forward jump's operand is backpatched by
/// inserting over its placeholder once the label's position is known.
use lib::ast {
    CbScript, CbStmt, CbStmtNode, CbExpr, CbExprNode, CbParam, CbPat, CbProp, CbDeclarator,
    CbBinOp, CbUnOp, CbLogicOp, CbAssignOp, CbBindKind, CbUpdateOp,
    CbStmt.node, CbExpr.node, CbExpr.span,
}
use lib::op {
    CbChunk, cb_chunk_build,
    cb_op_halt, cb_op_const_undefined, cb_op_const_null, cb_op_const_true,
    cb_op_const_false, cb_op_const_num, cb_op_const_str, cb_op_load_name,
    cb_op_store_name, cb_op_bind, cb_op_hoist_var, cb_op_pop, cb_op_dup,
    cb_op_add, cb_op_sub, cb_op_mul, cb_op_div, cb_op_mod, cb_op_lt, cb_op_gt,
    cb_op_lte, cb_op_gte, cb_op_eq, cb_op_neq, cb_op_neg, cb_op_not,
    cb_op_jump, cb_op_jump_if_false, cb_op_jump_if_true, cb_op_jump_if_not_nullish,
    cb_op_get_prop, cb_op_get_prop_static, cb_op_set_prop, cb_op_set_prop_static,
    cb_op_call, cb_op_call_method, cb_op_make_fn, cb_op_return,
    cb_op_enter_block, cb_op_leave_block, cb_op_inc, cb_op_dec,
    cb_op_make_array, cb_op_make_object, cb_op_strict_eq, cb_op_strict_ne,
    cb_op_keep, cb_op_mark, cb_op_unmark, cb_op_unwind_jump,
}
use lib::string {CbStr, cb_units_of_text, cb_str_new}
use lib::idmap {CbIdMap, cb_idmap_empty, cb_idmap_insert, cb_idmap_lookup}

/// A compiled script: the top-level chunk and the function chunks, each
/// paired with the index `cb_op_make_fn` operands refer to.
pub struct CbCompiled {
    top : CbChunk,
    functions : List (Pair I64 CbChunk),
}

/// The compiler's state. The per-chunk fields reset for every function body;
/// `functions`/`fn_count` are global to the whole script compile so that
/// `cb_op_make_fn` indices are unique across nested bodies.
pub struct CbCx {
    code : CbIdMap I64,
    len : I64,
    names : List String,
    name_count : I64,
    strings : List CbStr,
    string_count : I64,
    functions : List (Pair I64 CbChunk),
    fn_count : I64,
    vars : List String,
    hoisted : List (Pair String I64),
    next_label : I64,
    labels : List (Pair I64 I64),
    fixups : List (Pair I64 I64),
    /// Loop contexts: (break label, continue label) pairs, innermost first.
    /// A function body compiles with this EMPTY -- a break inside a function
    /// is not the enclosing loop's break.
    loops : List (Pair I64 I64),
}

/// Region-classified, the same argument `op.mo` makes for `CbChunk`: the
/// state holds handle-typed tables, and threading it linearly would need a
/// destructure-and-rebuild at every helper. The duplicate is the right one.
pub instance Copy CbCx {
    def copy (c : CbCx) : Pair CbCx CbCx := Pair.pair c c
}

def cx_new : CbCx :=
    { code := cb_idmap_empty, len := 0i64, names := List.empty, name_count := 0i64,
        strings := List.empty, string_count := 0i64, functions := List.empty,
        fn_count := 0i64, vars := List.empty, hoisted := List.empty,
        next_label := 0i64, labels := List.empty, fixups := List.empty,
        loops := List.empty }

// ─── emission ───

def cx_emit (cx : CbCx) (w : I64) : CbCx :=
    { cx with code := cb_idmap_insert cx.len w cx.code, len := cx.len + 1i64 }

def cx_emit2 (cx : CbCx) (op : I64) (a : I64) : CbCx :=
    cx_emit (cx_emit cx op) a

def cx_emit3 (cx : CbCx) (op : I64) (a : I64) (b : I64) : CbCx :=
    cx_emit (cx_emit2 cx op a) b

/// A fresh label id.
def cx_new_label (cx : CbCx) : Pair I64 CbCx :=
    Pair.pair cx.next_label { cx with next_label := cx.next_label + 1i64 }

/// Emit a jump whose target is `label`, recording the operand's position as
/// a fixup; the placeholder is backpatched when the label is defined.
def cx_emit_jump (cx : CbCx) (op : I64) (label : I64) : CbCx :=
    let cx1 : CbCx := cx_emit cx op in
    let pos : I64 := cx1.len in
    let cx2 : CbCx := cx_emit cx1 0i64 in
    { cx2 with fixups := List.cons (Pair.pair pos label) cx2.fixups }

/// Emit an unwind-jump (`break`/`continue`) whose target is `label`,
/// recording the operand's position as a fixup like any other jump.
def cx_emit_unwind_jump (cx : CbCx) (label : I64) : CbCx :=
    let cx1 : CbCx := cx_emit cx cb_op_unwind_jump in
    let pos : I64 := cx1.len in
    let cx2 : CbCx := cx_emit cx1 0i64 in
    { cx2 with fixups := List.cons (Pair.pair pos label) cx2.fixups }

/// Push a loop context: the labels a break/continue inside the body unwinds
/// to. The mark opcode at the loop's entry is what makes those jumps safe.
def cx_push_loop (cx : CbCx) (l_break : I64) (l_continue : I64) : CbCx :=
    { cx with loops := List.cons (Pair.pair l_break l_continue) cx.loops }

def cx_pop_loop (cx : CbCx) : CbCx :=
    match cx.loops {
        List.empty => cx,
        List.cons _ rest => { cx with loops := rest },
    }

def cx_define_label (cx : CbCx) (label : I64) : CbCx :=
    { cx with labels := List.cons (Pair.pair label cx.len) cx.labels }

/// Intern a name, answering its index.
def cx_add_name (cx : CbCx) (name : String) : Pair I64 CbCx :=
    Pair.pair cx.name_count
        { cx with names := List.cons name cx.names, name_count := cx.name_count + 1i64 }

/// Intern a string constant, answering its index.
def cx_add_string (cx : CbCx) (s : CbStr) : Pair I64 CbCx :=
    Pair.pair cx.string_count
        { cx with strings := List.cons s cx.strings, string_count := cx.string_count + 1i64 }

// ─── finishing a chunk ───

#[terminating]
def cx_lookup_label (labels : List (Pair I64 I64)) (label : I64) : Option I64 :=
    match labels {
        List.empty => Option.none,
        List.cons p more =>
            match p {
                Pair.pair l pos =>
                    if I64.beq l label then Option.some pos
                    else cx_lookup_label more label,
            },
    }

/// Resolve every fixup to (operand position -> target position). An
/// unresolvable label is a compiler bug; its placeholder stays 0, which the
/// VM reads as a jump to the chunk's start -- loud in testing, and the
/// differential gate catches it.
#[terminating]
def cx_resolve_fixups (fixups : List (Pair I64 I64)) (labels : List (Pair I64 I64))
    (acc : List (Pair I64 I64)) : List (Pair I64 I64) :=
    match fixups {
        List.empty => acc,
        List.cons f more =>
            match f {
                Pair.pair pos label =>
                    match Clone.clone labels {
                        Pair.pair l_look l_rec =>
                            match cx_lookup_label l_look label {
                                Option.some target =>
                                    cx_resolve_fixups more l_rec (List.cons (Pair.pair pos target) acc),
                                Option.none => cx_resolve_fixups more l_rec acc,
                            },
                    },
            },
    }

#[terminating]
def cx_substitute (resolved : List (Pair I64 I64)) (i : I64) (w : I64) : I64 :=
    match resolved {
        List.empty => w,
        List.cons r more =>
            match r {
                Pair.pair pos target =>
                    if I64.beq pos i then target else cx_substitute more i w,
            },
    }

/// The word at position `i`, with any fixup applied. A missing key is a
/// compiler bug; `-1` is not an opcode, so the VM traps loudly on it.
def cx_word_at (cx : CbCx) (resolved : List (Pair I64 I64)) (i : I64) : I64 :=
    match cb_idmap_lookup i cx.code {
        Option.some w => cx_substitute resolved i w,
        Option.none => -1i64,
    }

/// Collect the words in final order (position 0 first).
#[terminating]
def cx_collect_words (cx : CbCx) (resolved : List (Pair I64 I64)) (i : I64)
    (acc : List I64) : List I64 :=
    if I64.lt i 0i64 then acc
    else
        match Clone.clone resolved {
            Pair.pair r_look r_rec =>
                cx_collect_words cx r_rec (i - 1i64) (List.cons (cx_word_at cx r_look i) acc),
        }

/// Finish the chunk: resolve fixups, collect the words, build.
def cx_finish (cx : CbCx) (name : String) (params : List CbParam) (body : List CbStmt)
    : CbChunk :=
    let resolved : List (Pair I64 I64) := cx_resolve_fixups cx.fixups cx.labels List.empty in
    let words : List I64 := cx_collect_words cx resolved (cx.len - 1i64) List.empty in
    cb_chunk_build words 0i64 name (List.reverse cx.names) (List.reverse cx.strings) params body

// ─── the script entry ───

/// Compile a whole script. `err` means "not compilable yet" -- the caller
/// runs the interpreter, which is the all-or-nothing rule above.
#[terminating]
pub def cb_compile_script (script : CbScript) : Result String CbCompiled :=
    match script {
        { body, .. } =>
            match Clone.clone body {
                Pair.pair b_run b_keep =>
                    match cx_body cx_new b_run {
                        Result.err e => Result.err e,
                        Result.ok cx1 => cb_compile_finished cx1 b_keep,
                    },
            },
    }

/// The compiled top chunk: `op_halt` pops the folded completion value as the
/// script's result. `cx1` arrives as a parameter because a match binder cannot
/// be read twice even when its type is `Copy`.
def cb_compile_finished (cx1 : CbCx) (b_keep : List CbStmt) : Result String CbCompiled :=
    let cx2 : CbCx := cx_emit cx1 cb_op_halt in
    let top : CbChunk := cx_finish cx2 "" List.empty b_keep in
    let c : CbCompiled := { top := top, functions := cx1.functions } in
    Result.ok c

/// Compile one body (a script or a function): collect, emit the hoists, emit
/// the statements. `List` is not `Copy`, so the two passes each get their own
/// name for the same immutable tree via `Clone.clone`.
#[terminating]
def cx_body (cx : CbCx) (body : List CbStmt) : Result String CbCx :=
    match Clone.clone body {
        Pair.pair b_collect b_emit =>
            match cx_collect cx b_collect {
                Result.err e => Result.err e,
                Result.ok cx1 => cx_stmts (cx_emit_hoists cx1) b_emit,
            },
    }

/// Emit the hoisted bindings at a body's start: every `var` name bound to
/// `undefined` in the var environment, then every hoisted function
/// declaration made and bound.
def cx_emit_hoists (cx : CbCx) : CbCx :=
    cx_emit_hoisted_fns (cx_emit_vars cx cx.vars) cx.hoisted

#[terminating]
def cx_emit_vars (cx : CbCx) (vars : List String) : CbCx :=
    match vars {
        List.empty => cx,
        List.cons n more =>
            match cx_add_name cx n {
                Pair.pair idx cx1 => cx_emit_vars (cx_emit2 cx1 cb_op_hoist_var idx) more,
            },
    }

#[terminating]
def cx_emit_hoisted_fns (cx : CbCx) (hoisted : List (Pair String I64)) : CbCx :=
    match hoisted {
        List.empty => cx,
        List.cons h more =>
            match h {
                Pair.pair name fidx =>
                    match cx_add_name (cx_emit2 cx cb_op_make_fn fidx) name {
                        Pair.pair nidx cx1 =>
                            cx_emit_hoisted_fns (cx_emit3 cx1 cb_op_bind nidx 0i64) more,
                    },
            },
    }

// ─── pass 1: collect var names and function declarations ───

/// Collect what a body hoists. Function declarations are compiled here (their
/// chunks join the script's table) and recorded for the hoist emission;
/// `var` names are recorded for the undefined binds. Any statement form the
/// emitter cannot handle is an `err` here, so both passes agree.
#[terminating]
def cx_collect (cx : CbCx) (stmts : List CbStmt) : Result String CbCx :=
    match stmts {
        List.empty => Result.ok cx,
        List.cons s more =>
            match cx_collect_one cx s {
                Result.err e => Result.err e,
                Result.ok cx1 => cx_collect cx1 more,
            },
    }

#[terminating]
def cx_collect_one (cx : CbCx) (s : CbStmt) : Result String CbCx :=
    let n := CbStmt.node s in
    match n {
        CbStmtNode.st_var kind decls => cx_collect_decls cx kind decls,
        CbStmtNode.st_func name params body => cx_collect_func cx name params body,
        CbStmtNode.st_block body => cx_collect cx body,
        CbStmtNode.st_if _c t f =>
            match cx_collect cx [t] {
                Result.err e => Result.err e,
                Result.ok cx1 =>
                    match f {
                        Option.some e2 => cx_collect cx1 [e2],
                        Option.none => Result.ok cx1,
                    },
            },
        CbStmtNode.st_while _c body => cx_collect cx [body],
        CbStmtNode.st_do body _c => cx_collect cx [body],
        CbStmtNode.st_break _l => Result.ok cx,
        CbStmtNode.st_continue _l => Result.ok cx,
        CbStmtNode.st_expr _e _d => Result.ok cx,
        CbStmtNode.st_return _v => Result.ok cx,
        CbStmtNode.st_empty => Result.ok (cx_emit cx cb_op_const_undefined),
        _ => Result.err (cb_unsupported_stmt n),
    }

def cb_unsupported_stmt (n : CbStmtNode) : String :=
    String.concat "statement not compilable yet: " (cb_stmt_kind_name n)

def cb_stmt_kind_name (n : CbStmtNode) : String :=
    match n {
        CbStmtNode.st_expr _e _d => "expression",
        CbStmtNode.st_var _k _d => "var",
        CbStmtNode.st_func _n _p _b => "function",
        CbStmtNode.st_block _b => "block",
        CbStmtNode.st_if _c _t _f => "if",
        CbStmtNode.st_while _c _b => "while",
        CbStmtNode.st_do _b _c => "do-while",
        CbStmtNode.st_for _h _b => "for",
        CbStmtNode.st_switch _d _c => "switch",
        CbStmtNode.st_try _b _p _h _f => "try",
        CbStmtNode.st_throw _v => "throw",
        CbStmtNode.st_return _v => "return",
        CbStmtNode.st_break _l => "break",
        CbStmtNode.st_continue _l => "continue",
        CbStmtNode.st_labeled _l _b => "label",
        CbStmtNode.st_class _n _e => "class",
        CbStmtNode.st_empty => "empty",
        CbStmtNode.st_debugger => "debugger",
    }

#[terminating]
def cx_collect_decls (cx : CbCx) (kind : CbBindKind) (decls : List CbDeclarator)
    : Result String CbCx :=
    match decls {
        List.empty => Result.ok cx,
        List.cons d more =>
            match d {
                { pat, .. } =>
                    match pat {
                        CbPat.cb_pat_ident name =>
                            match kind {
                                CbBindKind.cb_bind_var =>
                                    cx_collect_decls { cx with vars := List.cons name cx.vars } kind more,
                                _ => cx_collect_decls cx kind more,
                            },
                        _ => Result.err "a destructuring declaration is not compilable yet",
                    },
            },
    }

/// A function declaration at a body's top level: validate the parameters,
/// compile the body, record the hoist.
#[terminating]
def cx_collect_func (cx : CbCx) (name : String) (params : List CbParam)
    (body : List CbStmt) : Result String CbCx :=
    match cx_function cx name params body {
        Result.err e => Result.err e,
        Result.ok p =>
            match p {
                Pair.pair fidx cx1 => cx_collect_func_record cx1 name fidx,
            },
    }

/// Record the hoist. `cx1` is a parameter for the same match-binder reason.
def cx_collect_func_record (cx1 : CbCx) (name : String) (fidx : I64) : Result String CbCx :=
    Result.ok { cx1 with hoisted := List.cons (Pair.pair name fidx) cx1.hoisted }

/// Every parameter must be a plain identifier with no default and no rest --
/// the VM's call binds arguments to names, and anything richer falls back.
def cx_check_params (params : List CbParam) : Result String Unit :=
    match params {
        List.empty => Result.ok unit,
        List.cons p more =>
            match p {
                { pat, default, rest, .. } =>
                    match pat {
                        CbPat.cb_pat_ident _n =>
                            if rest then Result.err "a rest parameter is not compilable yet"
                            else
                                match default {
                                    Option.some _d => Result.err "a default parameter is not compilable yet",
                                    Option.none => cx_check_params more,
                                },
                        _ => Result.err "a destructuring parameter is not compilable yet",
                    },
            },
    }

/// Compile one function body in a fresh per-chunk state that inherits the
/// script's function table, reserve its index, and add the finished chunk.
#[terminating]
def cx_function (cx : CbCx) (name : String) (params : List CbParam)
    (body : List CbStmt) : Result String (Pair I64 CbCx) :=
    match Clone.clone params {
        Pair.pair p_check p_keep =>
            match cx_check_params p_check {
                Result.err e => Result.err e,
                Result.ok _u => cx_function_go cx name p_keep body,
            },
    }

#[terminating]
def cx_function_go (cx : CbCx) (name : String) (params : List CbParam)
    (body : List CbStmt) : Result String (Pair I64 CbCx) :=
    let idx : I64 := cx.fn_count in
    let sub : CbCx :=
        { cx with code := cb_idmap_empty, len := 0i64, names := List.empty,
            name_count := 0i64, strings := List.empty, string_count := 0i64,
            vars := List.empty, hoisted := List.empty, next_label := 0i64,
            labels := List.empty, fixups := List.empty, loops := List.empty,
            fn_count := cx.fn_count + 1i64 } in
    match Clone.clone body {
        Pair.pair b_run b_keep =>
            match cx_body sub b_run {
                Result.err e => Result.err e,
                Result.ok sub2 => cx_function_finish cx sub2 idx name params b_keep,
            },
    }

/// The ok arm of a function compile: end the chunk -- a body's normal
/// completion answers `undefined`, only an explicit `return` flows out
/// (interp's `cb_body_value`) -- and register it in the script's table.
/// `sub2` is read three times, so it arrives as a parameter.
def cx_function_finish (cx : CbCx) (sub2 : CbCx) (idx : I64) (name : String)
    (params : List CbParam) (b_keep : List CbStmt) : Result String (Pair I64 CbCx) :=
    let sub3 : CbCx :=
        cx_emit (cx_emit (cx_emit sub2 cb_op_pop) cb_op_const_undefined) cb_op_return in
    let chunk : CbChunk := cx_finish sub3 name params b_keep in
    let cx2 : CbCx :=
        { cx with functions := List.cons (Pair.pair idx chunk) sub2.functions,
            fn_count := sub2.fn_count } in
    Result.ok (Pair.pair idx cx2)

// ─── pass 2: emit statements ───

/// A statement list leaves exactly ONE value on the stack: each statement
/// leaves its own, and `op_keep` folds them pairwise -- the interpreter's
/// `cb_keep_value` fold (`cb_exec_rest`). An empty list answers `undefined`.
#[terminating]
def cx_stmts (cx : CbCx) (stmts : List CbStmt) : Result String CbCx :=
    match stmts {
        List.empty => Result.ok (cx_emit cx cb_op_const_undefined),
        List.cons s more => cx_stmts_go cx s more,
    }

#[terminating]
def cx_stmts_go (cx : CbCx) (s : CbStmt) (more : List CbStmt) : Result String CbCx :=
    match cx_stmt cx s {
        Result.err e => Result.err e,
        Result.ok cx1 =>
            match more {
                List.empty => Result.ok cx1,
                List.cons s2 rest =>
                    match cx_stmts_go cx1 s2 rest {
                        Result.err e => Result.err e,
                        Result.ok cx2 => Result.ok (cx_emit cx2 cb_op_keep),
                    },
            },
    }

#[terminating]
def cx_stmt (cx : CbCx) (s : CbStmt) : Result String CbCx :=
    let n := CbStmt.node s in
    match n {
        CbStmtNode.st_expr e _d => cx_expr cx e,
        CbStmtNode.st_var kind decls =>
            match cx_stmt_decls cx kind decls {
                Result.err e => Result.err e,
                Result.ok cx1 => Result.ok (cx_emit cx1 cb_op_const_undefined),
            },
        CbStmtNode.st_func _name _params _body =>
            Result.ok (cx_emit cx cb_op_const_undefined),
        CbStmtNode.st_block body =>
            match cx_stmts (cx_emit cx cb_op_enter_block) body {
                Result.err e => Result.err e,
                Result.ok cx1 => Result.ok (cx_emit cx1 cb_op_leave_block),
            },
        CbStmtNode.st_if c t f => cx_stmt_if cx c t f,
        CbStmtNode.st_while c body => cx_stmt_while cx c body,
        CbStmtNode.st_do b c2 => cx_stmt_do cx b c2,
        CbStmtNode.st_break label => cx_stmt_break cx label,
        CbStmtNode.st_continue label => cx_stmt_continue cx label,
        CbStmtNode.st_return v =>
            match v {
                Option.some e =>
                    match cx_expr cx e {
                        Result.err err => Result.err err,
                        Result.ok cx1 => Result.ok (cx_emit cx1 cb_op_return),
                    },
                Option.none => Result.ok (cx_emit (cx_emit cx cb_op_const_undefined) cb_op_return),
            },
        CbStmtNode.st_empty => Result.ok (cx_emit cx cb_op_const_undefined),
        _ => Result.err (cb_unsupported_stmt n),
    }

#[terminating]
def cx_stmt_decls (cx : CbCx) (kind : CbBindKind) (decls : List CbDeclarator)
    : Result String CbCx :=
    match decls {
        List.empty => Result.ok cx,
        List.cons d more =>
            match cx_stmt_decl cx kind d {
                Result.err e => Result.err e,
                Result.ok cx1 => cx_stmt_decls cx1 kind more,
            },
    }

#[terminating]
def cx_stmt_decl (cx : CbCx) (kind : CbBindKind) (d : CbDeclarator) : Result String CbCx :=
    match d {
        { pat, init, .. } =>
            match pat {
                CbPat.cb_pat_ident name => cx_stmt_decl_name cx kind name init,
                _ => Result.err "a destructuring declaration is not compilable yet",
            },
    }

#[terminating]
def cx_stmt_decl_name (cx : CbCx) (kind : CbBindKind) (name : String)
    (init : Option CbExpr) : Result String CbCx :=
    match kind {
        CbBindKind.cb_bind_var =>
            match init {
                // the name was hoisted; the initializer assigns to it
                Option.some e =>
                    match cx_expr cx e {
                        Result.err err => Result.err err,
                        Result.ok cx1 =>
                            match cx_add_name cx1 name {
                                Pair.pair idx cx2 => Result.ok (cx_emit2 cx2 cb_op_store_name idx),
                            },
                    },
                Option.none => Result.ok cx,
            },
        _ =>
            match init {
                Option.some e =>
                    match cx_expr cx e {
                        Result.err err => Result.err err,
                        Result.ok cx1 => cx_bind_lexical cx1 kind name,
                    },
                Option.none => cx_bind_lexical (cx_emit cx cb_op_const_undefined) kind name,
            },
    }

def cx_bind_lexical (cx : CbCx) (kind : CbBindKind) (name : String) : Result String CbCx :=
    match cx_add_name cx name {
        Pair.pair idx cx1 =>
            let code : I64 :=
                match kind {
                    CbBindKind.cb_bind_let => 1i64,
                    _ => 2i64,
                } in
            Result.ok (cx_emit3 cx1 cb_op_bind idx code),
    }

#[terminating]
def cx_stmt_if (cx : CbCx) (c : CbExpr) (t : CbStmt) (f : Option CbStmt)
    : Result String CbCx :=
    match cx_expr cx c {
        Result.err e => Result.err e,
        Result.ok cx1 =>
            match cx_new_label cx1 {
                Pair.pair l_else cx2 =>
                    match cx_new_label cx2 {
                        Pair.pair l_end cx3 => cx_stmt_if_branches cx3 t f l_else l_end,
                    },
            },
    }

/// The two branches. The labels are parameters: a match binder cannot be read
/// twice even at `I64`, and each label is needed for a jump and a define.
def cx_stmt_if_branches (cx : CbCx) (t : CbStmt) (f : Option CbStmt)
    (l_else : I64) (l_end : I64) : Result String CbCx :=
    let cx4 : CbCx := cx_emit_jump cx cb_op_jump_if_false l_else in
    match cx_stmt cx4 t {
        Result.err e => Result.err e,
        Result.ok cx5 =>
            let cx6 : CbCx := cx_emit_jump cx5 cb_op_jump l_end in
            let cx7 : CbCx := cx_define_label cx6 l_else in
            match f {
                Option.some e2 =>
                    match cx_stmt cx7 e2 {
                        Result.err err => Result.err err,
                        Result.ok cx8 => Result.ok (cx_define_label cx8 l_end),
                    },
                Option.none =>
                    Result.ok (cx_define_label (cx_emit cx7 cb_op_const_undefined) l_end),
            },
    }

#[terminating]
def cx_stmt_while (cx : CbCx) (c : CbExpr) (body : CbStmt) : Result String CbCx :=
    match cx_new_label cx {
        Pair.pair l_top cx1 =>
            match cx_new_label cx1 {
                Pair.pair l_end cx2 => cx_stmt_while_go cx2 c body l_top l_end,
            },
    }

/// The loop proper, with the labels as parameters (the match-binder rule).
/// The mark goes down BEFORE the top label: it records the stack depth and
/// env a break/continue unwinds to, and every exit -- test-false or break --
/// lands on the `unmark` at the end label, so marks balance per loop entry.
def cx_stmt_while_go (cx : CbCx) (c : CbExpr) (body : CbStmt) (l_top : I64) (l_end : I64)
    : Result String CbCx :=
    let cx3 : CbCx := cx_emit cx cb_op_mark in
    let cx4 : CbCx := cx_define_label cx3 l_top in
    match cx_expr cx4 c {
        Result.err e => Result.err e,
        Result.ok cx5 =>
            let cx6 : CbCx := cx_emit_jump cx5 cb_op_jump_if_false l_end in
            match cx_stmt (cx_push_loop cx6 l_end l_top) body {
                Result.err err => Result.err err,
                Result.ok cx7 =>
                    let cx8 : CbCx := cx_pop_loop cx7 in
                    // a `while` discards its body's value every iteration and
                    // answers `undefined` (interp's `cb_while_go_gate`)
                    let cx9 : CbCx :=
                        cx_emit_jump (cx_emit cx8 cb_op_pop) cb_op_jump l_top in
                    // l_end points AT the `unmark`, which the `undefined`
                    // push follows: every exit -- test-false or break --
                    // lands there, so the mark pops exactly once per entry.
                    // (An `if` without `else` is the opposite shape -- its
                    // then-path jumps PAST the else code.)
                    Result.ok (cx_emit (cx_emit (cx_define_label cx9 l_end) cb_op_unmark)
                        cb_op_const_undefined),
            },
    }

/// `do body while (c)`: the body runs once before the test, and the
/// continue target is the TEST, not the body top -- the interpreter's
/// unlabeled `continue` re-tests (`cb_do_continue` -> `cb_do_test_mine`).
#[terminating]
def cx_stmt_do (cx : CbCx) (body : CbStmt) (c : CbExpr) : Result String CbCx :=
    match cx_new_label cx {
        Pair.pair l_body cx1 =>
            match cx_new_label cx1 {
                Pair.pair l_test cx2 =>
                    match cx_new_label cx2 {
                        Pair.pair l_end cx3 => cx_stmt_do_go cx3 body c l_body l_test l_end,
                    },
            },
    }

def cx_stmt_do_go (cx : CbCx) (body : CbStmt) (c : CbExpr) (l_body : I64) (l_test : I64)
    (l_end : I64) : Result String CbCx :=
    let cx4 : CbCx := cx_emit cx cb_op_mark in
    let cx5 : CbCx := cx_define_label cx4 l_body in
    match cx_stmt (cx_push_loop cx5 l_end l_test) body {
        Result.err e => Result.err e,
        Result.ok cx6 =>
            let cx7 : CbCx := cx_pop_loop cx6 in
            // the body's value is discarded, as the interpreter discards it
            let cx8 : CbCx := cx_define_label (cx_emit cx7 cb_op_pop) l_test in
            match cx_expr cx8 c {
                Result.err err => Result.err err,
                Result.ok cx9 =>
                    let cx10 : CbCx := cx_emit_jump cx9 cb_op_jump_if_true l_body in
                    // the fallthrough lands on the unmark at l_end, which the
                    // `undefined` push follows -- the loop answers `undefined`
                    // (interp's `cb_do_again`)
                    Result.ok (cx_emit (cx_emit (cx_define_label cx10 l_end) cb_op_unmark)
                        cb_op_const_undefined),
            },
    }

/// `break`/`continue` out of the innermost loop. Labeled forms stay refused
/// (labeled statements are not compilable yet); a bare break with no
/// enclosing loop is a compile error, which the all-or-nothing rule turns
/// into an interpreter fallback.
def cx_stmt_break (cx : CbCx) (label : Option String) : Result String CbCx :=
    match label {
        Option.some _ => Result.err "a labeled break is not compilable yet",
        Option.none => cx_loop_unwind cx 0i64,
    }

def cx_stmt_continue (cx : CbCx) (label : Option String) : Result String CbCx :=
    match label {
        Option.some _ => Result.err "a labeled continue is not compilable yet",
        Option.none => cx_loop_unwind cx 1i64,
    }

/// Emit the unwind-jump to the innermost loop's break (kind 0) or continue
/// (kind 1) label.
def cx_loop_unwind (cx : CbCx) (kind : I64) : Result String CbCx :=
    match cx.loops {
        List.empty =>
            Result.err "a break or continue outside a loop is not compilable yet",
        List.cons p _ =>
            match p {
                Pair.pair l_break l_continue =>
                    Result.ok (cx_emit_unwind_jump cx
                        (if I64.beq kind 0i64 then l_break else l_continue)),
            },
    }

// ─── pass 2: emit expressions ───

#[terminating]
def cx_expr (cx : CbCx) (e : CbExpr) : Result String CbCx :=
    let n := CbExpr.node e in
    match n {
        CbExprNode.ex_num v _is_int => Result.ok (cx_emit2 cx cb_op_const_num (F64.to_bits v)),
        CbExprNode.ex_str s =>
            match cx_add_string cx s {
                Pair.pair idx cx1 => Result.ok (cx_emit2 cx1 cb_op_const_str idx),
            },
        CbExprNode.ex_bool b =>
            Result.ok (cx_emit cx (if b then cb_op_const_true else cb_op_const_false)),
        CbExprNode.ex_null => Result.ok (cx_emit cx cb_op_const_null),
        CbExprNode.ex_ident name =>
            match cx_add_name cx name {
                Pair.pair idx cx1 => Result.ok (cx_emit2 cx1 cb_op_load_name idx),
            },
        CbExprNode.ex_array items => cx_expr_array cx items,
        CbExprNode.ex_object props => cx_expr_object cx props,
        CbExprNode.ex_unary op operand => cx_expr_unary cx op operand,
        CbExprNode.ex_binary op l r => cx_expr_binary cx op l r,
        CbExprNode.ex_logical op l r => cx_expr_logical cx op l r,
        CbExprNode.ex_cond c t f => cx_expr_cond cx c t f,
        CbExprNode.ex_assign op target value => cx_expr_assign cx op target value,
        CbExprNode.ex_member obj key computed optional => cx_expr_member cx obj key computed optional,
        CbExprNode.ex_call callee args optional => cx_expr_call cx callee args optional,
        CbExprNode.ex_update op prefix target => cx_expr_update cx op prefix target,
        CbExprNode.ex_paren inner => cx_expr cx inner,
        CbExprNode.ex_seq items => cx_expr_seq cx items,
        CbExprNode.ex_function name params body => cx_expr_function cx name params body,
        _ => Result.err (cb_unsupported_expr n),
    }

def cb_unsupported_expr (n : CbExprNode) : String :=
    String.concat "expression not compilable yet: " (cb_expr_kind_name n)

def cb_expr_kind_name (n : CbExprNode) : String :=
    match n {
        CbExprNode.ex_ident _n => "identifier",
        CbExprNode.ex_this => "this",
        CbExprNode.ex_null => "null",
        CbExprNode.ex_bool _b => "boolean",
        CbExprNode.ex_num _v _i => "number",
        CbExprNode.ex_str _s => "string",
        CbExprNode.ex_regex _p _f => "regex",
        CbExprNode.ex_template _t _q _e => "template",
        CbExprNode.ex_array _i => "array",
        CbExprNode.ex_object _p => "object",
        CbExprNode.ex_unary _o _e => "unary",
        CbExprNode.ex_update _o _p _t => "update",
        CbExprNode.ex_binary _o _l _r => "binary",
        CbExprNode.ex_logical _o _l _r => "logical",
        CbExprNode.ex_cond _c _t _f => "conditional",
        CbExprNode.ex_assign _o _t _v => "assign",
        CbExprNode.ex_dest_assign _t _v => "destructuring assign",
        CbExprNode.ex_seq _i => "sequence",
        CbExprNode.ex_member _o _k _c _op => "member",
        CbExprNode.ex_call _c _a _op => "call",
        CbExprNode.ex_new _c _a _p => "new",
        CbExprNode.ex_function _n _p _b => "function",
        CbExprNode.ex_arrow _p _e _b => "arrow",
        CbExprNode.ex_class _n _e => "class",
        CbExprNode.ex_spread _v => "spread",
        CbExprNode.ex_paren _v => "paren",
    }

#[terminating]
def cx_expr_array (cx : CbCx) (items : List CbExpr) : Result String CbCx :=
    match cx_expr_list cx items {
        Result.err e => Result.err e,
        Result.ok p =>
            match p {
                Pair.pair count cx1 => Result.ok (cx_emit2 cx1 cb_op_make_array count),
            },
    }

/// Compile each expression in order, answering the count. A hole (the empty
/// identifier the parser uses as an elision marker) is not compilable yet.
#[terminating]
def cx_expr_list (cx : CbCx) (items : List CbExpr) : Result String (Pair I64 CbCx) :=
    match items {
        List.empty => Result.ok (Pair.pair 0i64 cx),
        List.cons e more =>
            let n := CbExpr.node e in
            match n {
                CbExprNode.ex_ident name =>
                    if String.beq name "" then Result.err "an array hole is not compilable yet"
                    else cx_expr_list_cons cx e more,
                _ => cx_expr_list_cons cx e more,
            },
    }

#[terminating]
def cx_expr_list_cons (cx : CbCx) (e : CbExpr) (more : List CbExpr)
    : Result String (Pair I64 CbCx) :=
    match cx_expr cx e {
        Result.err err => Result.err err,
        Result.ok cx1 =>
            match cx_expr_list cx1 more {
                Result.err err => Result.err err,
                Result.ok p =>
                    match p {
                        Pair.pair count cx2 => Result.ok (Pair.pair (count + 1i64) cx2),
                    },
            },
    }

#[terminating]
def cx_expr_object (cx : CbCx) (props : List CbProp) : Result String CbCx :=
    match cx_expr_props cx props {
        Result.err e => Result.err e,
        Result.ok p =>
            match p {
                Pair.pair count cx1 => Result.ok (cx_emit2 cx1 cb_op_make_object count),
            },
    }

#[terminating]
def cx_expr_props (cx : CbCx) (props : List CbProp) : Result String (Pair I64 CbCx) :=
    match props {
        List.empty => Result.ok (Pair.pair 0i64 cx),
        List.cons p more =>
            match p {
                { key, key_expr, value, .. } =>
                    match key_expr {
                        Option.some _k => Result.err "a computed property key is not compilable yet",
                        Option.none =>
                            match key {
                                Option.some name => cx_expr_prop_key cx name value more,
                                Option.none => Result.err "a property without a key is not compilable yet",
                            },
                    },
            },
    }

/// The key test and the dispatch. `name` is read twice, so it is a parameter.
#[terminating]
def cx_expr_prop_key (cx : CbCx) (name : String) (value : CbExpr) (more : List CbProp)
    : Result String (Pair I64 CbCx) :=
    if String.beq name "..." then
        Result.err "an object spread is not compilable yet"
    else cx_expr_prop cx name value more

#[terminating]
def cx_expr_prop (cx : CbCx) (name : String) (value : CbExpr) (more : List CbProp)
    : Result String (Pair I64 CbCx) :=
    match cx_add_string cx (cb_str_new (cb_units_of_text name)) {
        Pair.pair kidx cx1 =>
            let cx2 : CbCx := cx_emit2 cx1 cb_op_const_str kidx in
            match cx_expr cx2 value {
                Result.err e => Result.err e,
                Result.ok cx3 =>
                    match cx_expr_props cx3 more {
                        Result.err err => Result.err err,
                        Result.ok p =>
                            match p {
                                Pair.pair count cx4 => Result.ok (Pair.pair (count + 1i64) cx4),
                            },
                    },
            },
    }

#[terminating]
def cx_expr_unary (cx : CbCx) (op : CbUnOp) (operand : CbExpr) : Result String CbCx :=
    match op {
        CbUnOp.cb_un_neg => cx_expr_unary1 cx operand cb_op_neg,
        CbUnOp.cb_un_not => cx_expr_unary1 cx operand cb_op_not,
        _ => Result.err (String.concat "unary operator not compilable yet: " (CbUnOp.name op)),
    }

#[terminating]
def cx_expr_unary1 (cx : CbCx) (operand : CbExpr) (op : I64) : Result String CbCx :=
    match cx_expr cx operand {
        Result.err e => Result.err e,
        Result.ok cx1 => Result.ok (cx_emit cx1 op),
    }

#[terminating]
def cx_expr_binary (cx : CbCx) (op : CbBinOp) (l : CbExpr) (r : CbExpr) : Result String CbCx :=
    match cb_bin_opcode op {
        Option.some code =>
            match cx_expr cx l {
                Result.err e => Result.err e,
                Result.ok cx1 =>
                    match cx_expr cx1 r {
                        Result.err err => Result.err err,
                        Result.ok cx2 => Result.ok (cx_emit cx2 code),
                    },
            },
        Option.none =>
            Result.err (String.concat "binary operator not compilable yet: " (CbBinOp.name op)),
    }

def cb_bin_opcode (op : CbBinOp) : Option I64 :=
    match op {
        CbBinOp.cb_bin_add => Option.some cb_op_add,
        CbBinOp.cb_bin_sub => Option.some cb_op_sub,
        CbBinOp.cb_bin_mul => Option.some cb_op_mul,
        CbBinOp.cb_bin_div => Option.some cb_op_div,
        CbBinOp.cb_bin_mod => Option.some cb_op_mod,
        CbBinOp.cb_bin_eq => Option.some cb_op_eq,
        CbBinOp.cb_bin_ne => Option.some cb_op_neq,
        CbBinOp.cb_bin_strict_eq => Option.some cb_op_strict_eq,
        CbBinOp.cb_bin_strict_ne => Option.some cb_op_strict_ne,
        CbBinOp.cb_bin_lt => Option.some cb_op_lt,
        CbBinOp.cb_bin_gt => Option.some cb_op_gt,
        CbBinOp.cb_bin_le => Option.some cb_op_lte,
        CbBinOp.cb_bin_ge => Option.some cb_op_gte,
        _ => Option.none,
    }

#[terminating]
def cx_expr_logical (cx : CbCx) (op : CbLogicOp) (l : CbExpr) (r : CbExpr)
    : Result String CbCx :=
    match cx_expr cx l {
        Result.err e => Result.err e,
        Result.ok cx1 =>
            match cx_new_label cx1 {
                Pair.pair l_end cx2 => cx_expr_logical_go cx2 op r l_end,
            },
    }

/// The short-circuit: duplicate the left value, jump over the right on the
/// absorbing test, else pop the duplicate and evaluate the right. `l_end` is
/// a parameter (the match-binder rule).
def cx_expr_logical_go (cx : CbCx) (op : CbLogicOp) (r : CbExpr) (l_end : I64)
    : Result String CbCx :=
    let cx3 : CbCx := cx_emit cx cb_op_dup in
    let cx4 : CbCx :=
        match op {
            CbLogicOp.cb_logic_and => cx_emit_jump cx3 cb_op_jump_if_false l_end,
            CbLogicOp.cb_logic_or => cx_emit_jump cx3 cb_op_jump_if_true l_end,
            CbLogicOp.cb_logic_nullish => cx_emit_jump cx3 cb_op_jump_if_not_nullish l_end,
        } in
    let cx5 : CbCx := cx_emit cx4 cb_op_pop in
    match cx_expr cx5 r {
        Result.err err => Result.err err,
        Result.ok cx6 => Result.ok (cx_define_label cx6 l_end),
    }

#[terminating]
def cx_expr_cond (cx : CbCx) (c : CbExpr) (t : CbExpr) (f : CbExpr) : Result String CbCx :=
    match cx_expr cx c {
        Result.err e => Result.err e,
        Result.ok cx1 =>
            match cx_new_label cx1 {
                Pair.pair l_else cx2 =>
                    match cx_new_label cx2 {
                        Pair.pair l_end cx3 => cx_expr_cond_branches cx3 t f l_else l_end,
                    },
            },
    }

/// The two arms, with the labels as parameters (the match-binder rule).
def cx_expr_cond_branches (cx : CbCx) (t : CbExpr) (f : CbExpr) (l_else : I64) (l_end : I64)
    : Result String CbCx :=
    let cx4 : CbCx := cx_emit_jump cx cb_op_jump_if_false l_else in
    match cx_expr cx4 t {
        Result.err err => Result.err err,
        Result.ok cx5 =>
            let cx6 : CbCx := cx_emit_jump cx5 cb_op_jump l_end in
            let cx7 : CbCx := cx_define_label cx6 l_else in
            match cx_expr cx7 f {
                Result.err err2 => Result.err err2,
                Result.ok cx8 => Result.ok (cx_define_label cx8 l_end),
            },
    }

#[terminating]
def cx_expr_assign (cx : CbCx) (op : CbAssignOp) (target : CbExpr) (value : CbExpr)
    : Result String CbCx :=
    let tn := CbExpr.node target in
    match tn {
        CbExprNode.ex_ident name => cx_expr_assign_name cx op name value,
        CbExprNode.ex_member obj key computed optional =>
            if optional then Result.err "an optional chain cannot be assigned to"
            else cx_expr_assign_member cx op obj key computed value,
        CbExprNode.ex_paren inner => cx_expr_assign cx op inner value,
        _ => Result.err "an assignment target is not compilable yet",
    }

#[terminating]
def cx_expr_assign_name (cx : CbCx) (op : CbAssignOp) (name : String) (value : CbExpr)
    : Result String CbCx :=
    match op {
        CbAssignOp.cb_assign_set =>
            match cx_expr cx value {
                Result.err e => Result.err e,
                Result.ok cx1 =>
                    match cx_add_name cx1 name {
                        // `op_store_name` consumes the value (a declaration
                        // discards its initializer); an assignment EXPRESSION
                        // duplicates first so its value survives the write.
                        Pair.pair idx cx2 =>
                            Result.ok (cx_emit2 (cx_emit cx2 cb_op_dup) cb_op_store_name idx),
                    },
            },
        _ =>
            match cb_compound_opcode op {
                Option.some code =>
                    match cx_add_name cx name {
                        Pair.pair idx cx1 => cx_expr_assign_compound cx1 idx code value,
                    },
                Option.none =>
                    Result.err (String.concat "assignment operator not compilable yet: "
                        (CbAssignOp.name op)),
            },
    }

/// `x op= v`: load, combine, store. `idx` is read twice, so it is a parameter.
def cx_expr_assign_compound (cx : CbCx) (idx : I64) (code : I64) (value : CbExpr)
    : Result String CbCx :=
    let cx2 : CbCx := cx_emit2 cx cb_op_load_name idx in
    match cx_expr cx2 value {
        Result.err e => Result.err e,
        Result.ok cx3 =>
            let cx4 : CbCx := cx_emit cx3 code in
            Result.ok (cx_emit2 (cx_emit cx4 cb_op_dup) cb_op_store_name idx),
    }

def cb_compound_opcode (op : CbAssignOp) : Option I64 :=
    match op {
        CbAssignOp.cb_assign_add => Option.some cb_op_add,
        CbAssignOp.cb_assign_sub => Option.some cb_op_sub,
        CbAssignOp.cb_assign_mul => Option.some cb_op_mul,
        CbAssignOp.cb_assign_div => Option.some cb_op_div,
        CbAssignOp.cb_assign_mod => Option.some cb_op_mod,
        _ => Option.none,
    }

#[terminating]
def cx_expr_assign_member (cx : CbCx) (op : CbAssignOp) (obj : CbExpr) (key : CbExpr)
    (computed : Bool) (value : CbExpr) : Result String CbCx :=
    match op {
        CbAssignOp.cb_assign_set =>
            match cx_expr cx obj {
                Result.err e => Result.err e,
                Result.ok cx1 => cx_expr_assign_member_rhs cx1 key computed value,
            },
        _ => Result.err "a compound member assignment is not compilable yet",
    }

#[terminating]
def cx_expr_assign_member_rhs (cx : CbCx) (key : CbExpr) (computed : Bool) (value : CbExpr)
    : Result String CbCx :=
    if computed then
        match cx_expr cx key {
            Result.err e => Result.err e,
            Result.ok cx1 =>
                match cx_expr cx1 value {
                    Result.err err => Result.err err,
                    Result.ok cx2 => Result.ok (cx_emit cx2 cb_op_set_prop),
                },
        }
    else
        let kn := CbExpr.node key in
        match kn {
            CbExprNode.ex_ident name =>
                match cx_expr cx value {
                    Result.err e => Result.err e,
                    Result.ok cx1 =>
                        match cx_add_name cx1 name {
                            Pair.pair idx cx2 => Result.ok (cx_emit2 cx2 cb_op_set_prop_static idx),
                        },
                },
            _ => Result.err "a static member key is not compilable yet",
        }

#[terminating]
def cx_expr_member (cx : CbCx) (obj : CbExpr) (key : CbExpr) (computed : Bool)
    (optional : Bool) : Result String CbCx :=
    if optional then Result.err "an optional chain is not compilable yet"
    else
        match cx_expr cx obj {
            Result.err e => Result.err e,
            Result.ok cx1 =>
                if computed then
                    match cx_expr cx1 key {
                        Result.err err => Result.err err,
                        Result.ok cx2 => Result.ok (cx_emit cx2 cb_op_get_prop),
                    }
                else
                    let kn := CbExpr.node key in
                    match kn {
                        CbExprNode.ex_ident name =>
                            match cx_add_name cx1 name {
                                Pair.pair idx cx2 => Result.ok (cx_emit2 cx2 cb_op_get_prop_static idx),
                            },
                        _ => Result.err "a static member key is not compilable yet",
                    },
        }

#[terminating]
def cx_expr_call (cx : CbCx) (callee : CbExpr) (args : List CbExpr) (optional : Bool)
    : Result String CbCx :=
    if optional then Result.err "an optional call is not compilable yet"
    else
        let cn := CbExpr.node callee in
        match cn {
            CbExprNode.ex_member obj key computed opt2 =>
                if opt2 then Result.err "an optional call is not compilable yet"
                else cx_expr_call_method cx obj key computed args,
            CbExprNode.ex_paren inner => cx_expr_call cx inner args optional,
            _ => cx_expr_call_plain cx callee args,
        }

#[terminating]
def cx_expr_call_plain (cx : CbCx) (callee : CbExpr) (args : List CbExpr)
    : Result String CbCx :=
    match cx_expr cx callee {
        Result.err e => Result.err e,
        Result.ok cx1 => cx_expr_call_args cx1 args cb_op_call,
    }

#[terminating]
def cx_expr_call_method (cx : CbCx) (obj : CbExpr) (key : CbExpr) (computed : Bool)
    (args : List CbExpr) : Result String CbCx :=
    match cx_expr cx obj {
        Result.err e => Result.err e,
        Result.ok cx1 =>
            let cx2 : CbCx := cx_emit cx1 cb_op_dup in
            if computed then
                match cx_expr cx2 key {
                    Result.err err => Result.err err,
                    Result.ok cx3 =>
                        let cx4 : CbCx := cx_emit cx3 cb_op_get_prop in
                        cx_expr_call_args cx4 args cb_op_call_method,
                }
            else
                let kn := CbExpr.node key in
                match kn {
                    CbExprNode.ex_ident name =>
                        match cx_add_name cx2 name {
                            Pair.pair idx cx3 =>
                                let cx4 : CbCx := cx_emit2 cx3 cb_op_get_prop_static idx in
                                cx_expr_call_args cx4 args cb_op_call_method,
                        },
                    _ => Result.err "a static member key is not compilable yet",
                },
    }

#[terminating]
def cx_expr_call_args (cx : CbCx) (args : List CbExpr) (op : I64) : Result String CbCx :=
    match cx_expr_list cx args {
        Result.err e => Result.err e,
        Result.ok p =>
            match p {
                Pair.pair count cx1 => Result.ok (cx_emit2 cx1 op count),
            },
    }

def cx_expr_update (cx : CbCx) (op : CbUpdateOp) (prefix : Bool) (target : CbExpr)
    : Result String CbCx :=
    let tn := CbExpr.node target in
    match tn {
        CbExprNode.ex_ident name =>
            match cx_add_name cx name {
                Pair.pair idx cx1 =>
                    let code : I64 :=
                        match op {
                            CbUpdateOp.cb_update_inc => cb_op_inc,
                            CbUpdateOp.cb_update_dec => cb_op_dec,
                        } in
                    let flag : I64 := if prefix then 1i64 else 0i64 in
                    Result.ok (cx_emit3 cx1 code idx flag),
            },
        _ => Result.err "an update target is not compilable yet",
    }

#[terminating]
def cx_expr_seq (cx : CbCx) (items : List CbExpr) : Result String CbCx :=
    match items {
        List.empty => Result.err "an empty sequence is not compilable yet",
        List.cons e more =>
            match cx_expr cx e {
                Result.err err => Result.err err,
                Result.ok cx1 => cx_expr_seq_rest cx1 more,
            },
    }

#[terminating]
def cx_expr_seq_rest (cx : CbCx) (items : List CbExpr) : Result String CbCx :=
    match items {
        List.empty => Result.ok cx,
        List.cons e more =>
            let cx1 : CbCx := cx_emit cx cb_op_pop in
            match cx_expr cx1 e {
                Result.err err => Result.err err,
                Result.ok cx2 => cx_expr_seq_rest cx2 more,
            },
    }

#[terminating]
def cx_expr_function (cx : CbCx) (name : Option String) (params : List CbParam)
    (body : List CbStmt) : Result String CbCx :=
    match name {
        Option.some _n => Result.err "a named function expression is not compilable yet",
        Option.none =>
            match cx_function cx "" params body {
                Result.err err => Result.err err,
                Result.ok p =>
                    match p {
                        Pair.pair fidx cx1 => Result.ok (cx_emit2 cx1 cb_op_make_fn fidx),
                    },
            },
    }
