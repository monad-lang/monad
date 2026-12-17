/// The style rules a linter can decide from the surface tree alone:
/// `nested_if`, `wide_positional_pattern`, `list_cons_chain` and
/// `forwarder`.
///
/// Each maps to a rule already WRITTEN DOWN in `AGENTS.md`'s Style
/// Conventions, and each ships with the default level that rule's own
/// precision justifies -- see the per-rule notes. The names deliberately
/// differ from `scripts/style_metrics.py`'s counter keys where the
/// counter measures something broader (a text scan cannot resolve a
/// scrutinee's type, the linter can), so a reader comparing the two numbers
/// is comparing a superset against a precise count rather than two claims
/// about the same thing.
///
/// WHY THE SURFACE TREE AND NOT `ParseTerm`. The linter's first rules read
/// the pre-lowering `ParseDecl` tree, because `#[...]` attributes exist
/// there. These rules do not need attributes and do need to inspect a TERM,
/// and `ParseLiteral`/`DoStmt` are private to `lang::types` -- a cross-mote
/// consumer cannot name them, let alone match on them. `lang::surface`
/// exports `Surface`, `SLiteral`, `SMatchCase` and `SStructLitField` under
/// `pub` precisely because it is the tooling interface (the compiler's own
/// `use`-completeness gate is its other consumer), so that is the tree a
/// term-walking rule reads. `MatchCase.typ_name` is the payoff: it is the
/// scrutinee's resolved inductive, which is what makes
/// `wide_positional_pattern` exact instead of a guess.

use lang::surface {DeclS, DefS, SCon, SMatchCase, SStructLitField, Surface}
use lang::types {
    DebugName, FieldPattern, Identifier, NamePath, has_attr, npath_last, show_identifier,
    show_name_path,
}
use lib::finding {FileFinding, LocatedS, located_s_decl, file_finding_of}

// ─── Rule names ────────────────────────────────────────────────────────

pub def rule_name_nested_if : String := "nested_if"

pub def rule_name_wide_positional_pattern : String := "wide_positional_pattern"

pub def rule_name_list_cons_chain : String := "list_cons_chain"

pub def rule_name_forwarder : String := "forwarder"

// ─── nested_if ─────────────────────────────────────────────────────────
//
// `AGENTS.md` style rule 4: "Avoid nested `if` -- use `match` for multi-way
// dispatch, `&&`/`||` to combine conditions."
//
// `warn`, because the rule is decidable with no judgement: an `if` in either
// arm of an `if` is exactly the shape the rule names. An `if` in the
// CONDITION is not flagged (that is a different construction, and
// `if (if a then b else c) then ...` is rare enough to be worth seeing
// rather than silencing).
//
// Reported once per DECLARATION, not once per nesting: a def with four
// nested ifs is one piece of code to fix, and four findings about it would
// be the linter counting rather than reporting.

#[partial]
pub def nested_if_findings (ls : List LocatedS) (acc : List FileFinding) : List FileFinding :=
    match ls {
        List.empty => acc,
        List.cons l rest =>
            nested_if_findings rest (List.append acc (nested_if_one l)),
    }

#[partial]
def nested_if_one (l : LocatedS) : List FileFinding :=
    match located_s_decl l {
        DeclS.def_ds d =>
            if term_has_nested_if d.term then
                List.cons (file_finding_of l (show_name_path d.name)) List.empty
            else List.empty,
        DeclS.def_macro_ds d =>
            if term_has_nested_if d.term then
                List.cons (file_finding_of l (show_name_path d.name)) List.empty
            else List.empty,
        _ => List.empty,
    }

/// Whether any `if` in `t` sits in an arm of another `if`.
#[partial]
pub def term_has_nested_if (t : Surface) : Bool :=
    match t {
        Surface.ctx _ inner => term_has_nested_if inner,
        Surface.if_ one two three =>
            if Bool.or (is_if one) (Bool.or (is_if two) (is_if three)) then true
            else term_has_nested_if_children t,
        _ => term_has_nested_if_children t,
    }

/// Whether `t` is an `if` once location wrappers are peeled.
///
/// THE `ctx` PEEL IS LOAD-BEARING, not defensive: the located lowering wraps
/// every node in `Surface.ctx`, so the arm of an `if` in source is
/// `ctx (if_ ...)` in the tree, and a bare `if_` test never matches. Measured
/// on `if x then (if y then 1 else 2) else 3`, whose surface body is
/// `lam (lam (ctx (if_ ...)))` -- the params are folded in as lambdas AND the
/// node is wrapped. Without this the rule reported nothing at all, which is
/// how the test that pins it was found to be the only thing catching a
/// silent rule.
#[partial]
def is_if (t : Surface) : Bool :=
    match t {
        Surface.if_ _ _ _ => true,
        Surface.ctx _ inner => is_if inner,
        _ => false,
    }

/// Peel location wrappers. Every node the located lowering produces is
/// `Surface.ctx`-wrapped, so a match on the bare constructor misses -- see
/// `is_if`'s note.
#[partial]
def peel_ctx (t : Surface) : Surface :=
    match t {
        Surface.ctx _ inner => peel_ctx inner,
        _ => t,
    }

/// Whether any CHILD of `t` has a nested `if`. Split from
/// `term_has_nested_if` so the `if_` arm above stays one comparison deep:
/// the checker's nested-match handling is the fragile part, not the walk.
#[partial]
def term_has_nested_if_children (t : Surface) : Bool :=
    match t {
        Surface.lam _b typ body =>
            Bool.or (term_has_nested_if typ) (term_has_nested_if body),
        Surface.pi _b arg ret =>
            Bool.or (term_has_nested_if arg) (term_has_nested_if ret),
        Surface.app f a => Bool.or (term_has_nested_if f) (term_has_nested_if a),
        Surface.quote_ inner => term_has_nested_if inner,
        Surface.ctx _loc inner => term_has_nested_if inner,
        Surface.match_ v cases =>
            Bool.or (term_has_nested_if v) (cases_have_nested_if cases),
        Surface.if_ one two three =>
            Bool.or (term_has_nested_if one)
                (Bool.or (term_has_nested_if two) (term_has_nested_if three)),
        Surface.struct_lit fields tn =>
            Bool.or (lit_fields_have_nested_if fields) (opt_has_nested_if tn),
        Surface.struct_update base fields =>
            Bool.or (term_has_nested_if base) (lit_fields_have_nested_if fields),
        Surface.con c =>
            match c {
                SCon.mk { args, .. } => args_have_nested_if args,
            },
        _ => false,
    }

#[partial]
def cases_have_nested_if (cases : List SMatchCase) : Bool :=
    match cases {
        List.empty => false,
        List.cons c rest =>
            match c {
                SMatchCase.mk { body, .. } =>
                    if term_has_nested_if body then true else cases_have_nested_if rest,
            },
    }

#[partial]
def lit_fields_have_nested_if (fields : List SStructLitField) : Bool :=
    match fields {
        List.empty => false,
        List.cons f rest =>
            match f {
                SStructLitField.mk { value, .. } =>
                    if term_has_nested_if value then true else lit_fields_have_nested_if rest,
            },
    }

def opt_has_nested_if (o : Option Surface) : Bool :=
    match o {
        Option.none => false,
        Option.some t => term_has_nested_if t,
    }

#[partial]
def args_have_nested_if (args : List (Option Surface)) : Bool :=
    match args {
        List.empty => false,
        List.cons a rest =>
            if opt_has_nested_if a then true else args_have_nested_if rest,
    }

// ─── wide_positional_pattern ───────────────────────────────────────────
//
// `AGENTS.md` style rule 2: "in match arms prefer `{ field1, field2, .. }`
// over positional. Positional is fine for multi-constructor sums."
//
// ─── HOW THE SCRUTINEE'S TYPE IS RESOLVED (and why it is not `typ_name`) ─
//
// A first version of this rule tested `SMatchCase.typ_name`, on the
// assumption that it carries the arm's resolved owner. It does not, in this
// tree, and the mistake is worth recording because it turned the rule into
// dead code that still type-checked: `typ_name` is filled in by the TYPE
// CHECKER (`lang/src/typecheck/infer.mo:4332`), and the linter never
// type-checks. At the surface stage it is `Option.none` for every arm --
// measured, not assumed.
//
// The arm's `name` alone cannot carry it either: a `struct`'s constructor is
// `mk`, so every struct in the file shares one constructor name and
// `Wide.mk p q r s` and `Narrow.mk p q` are indistinguishable by that field.
//
// What the surface tree DOES have is the enclosing def's parameter types:
// params are folded into the body as `Surface.lam` with the declared type as
// the binder's `typ`, and the scrutinee is a `Surface.var` index into exactly
// those. So this rule walks with the binder types in hand and resolves
// `match w { ... }` to `w`'s declared type. That is exact for the shape the
// style rule is about (a def destructuring its own parameter), and every other
// shape -- a match on a computed value, on a nested field, on something
// imported whose constructors this file cannot count -- answers `false`.
//
// The threshold is the metric's, so the two numbers are comparable: four or
// more binders, or two or more wildcards.
//
// `warn`: within that scope the finding is exact, which is this file's bar
// for a rule being on by default.

/// The constructors of the file's own inductives, so a scrutinee's arity is
/// answerable without a second file. `name -> arity`.
pub struct CtorArity {
    name : String,
    arity : I64,
}

#[partial]
pub def ctor_arities_of (ls : List LocatedS) (acc : List CtorArity) : List CtorArity :=
    match ls {
        List.empty => acc,
        List.cons l rest =>
            ctor_arities_of rest (List.append acc (ctor_arity_of l)),
    }

#[partial]
def ctor_arity_of (l : LocatedS) : List CtorArity :=
    match located_s_decl l {
        DeclS.inductive_ds ind =>
            List.cons (CtorArity.mk (show_name_path ind.name) (List.length ind.constructors))
                List.empty,
        DeclS.struct_ds s => List.cons (CtorArity.mk (show_identifier s.name) 1) List.empty,
        _ => List.empty,
    }

#[partial]
def arity_lookup (ars : List CtorArity) (name : String) : Option I64 :=
    match ars {
        List.empty => Option.none,
        List.cons a rest =>
            if String.beq a.name name then Option.some a.arity else arity_lookup rest name,
    }

/// Whether the type is a struct-LIKE one: declared in this file and with
/// exactly one constructor. That is rule 2's target, and it is the only
/// shape whose field names this file knows.
pub def scrutinee_is_single_ctor (ars : List CtorArity) (name : String) : Bool :=
    match arity_lookup ars name {
        Option.none => false,
        Option.some n => I64.beq n 1,
    }

/// The file's `wide_positional_pattern` findings.
#[partial]
pub def wide_pattern_findings (ars : List CtorArity) (structs : List String)
    (ls : List LocatedS) (acc : List FileFinding) : List FileFinding :=
    match ls {
        List.empty => acc,
        List.cons l rest =>
            wide_pattern_findings ars structs rest (List.append acc (wide_pattern_one ars l)),
    }

#[partial]
def wide_pattern_one (ars : List CtorArity) (l : LocatedS) : List FileFinding :=
    match located_s_decl l {
        DeclS.def_ds d =>
            if term_has_wide ars (binder_types d.term) d.term then
                List.cons (file_finding_of l (show_name_path d.name)) List.empty
            else List.empty,
        _ => List.empty,
    }

/// The declared type name of every binder a def folds in, outermost first.
/// Only a binder whose type is a plain named type contributes; anything
/// else (a function type, a literal) contributes `none` and its matches are
/// skipped.
#[partial]
pub def binder_types (t : Surface) : List (Option String) :=
    match peel_ctx t {
        Surface.lam _b typ body =>
            List.cons (type_name_of typ) (binder_types body),
        _ => List.empty,
    }

/// A declared type that is a bare name, as written.
#[partial]
def type_name_of (t : Surface) : Option String :=
    match peel_ctx t {
        Surface.var _idx dbg => dbg_name dbg,
        Surface.app f _a => type_name_of_app f,
        _ => Option.none,
    }

/// `Wide I64` has type `Wide`: the head of an application is the name that
/// matters.
#[partial]
def type_name_of_app (f : Surface) : Option String :=
    match peel_ctx f {
        Surface.var _idx dbg => dbg_name dbg,
        Surface.app g _a => type_name_of_app g,
        _ => Option.none,
    }

#[partial]
def dbg_name (dbg : DebugName) : Option String :=
    match dbg {
        DebugName.named id => Option.some (show_identifier id),
        DebugName.unnamed => Option.none,
    }

/// Whether any arm in `t` is a wide positional pattern on a struct-like
/// scrutinee, given the binder types in scope.
#[partial]
pub def term_has_wide (ars : List CtorArity) (binders : List (Option String)) (t : Surface)
    : Bool :=
    term_has_wide_at ars binders (peel_ctx t)

#[partial]
def term_has_wide_at (ars : List CtorArity) (binders : List (Option String)) (t : Surface)
    : Bool :=
    match t {
        Surface.lam _b typ body =>
            Bool.or (term_has_wide ars binders typ)
                (term_has_wide ars (List.cons (type_name_of typ) binders) body),
        Surface.match_ v cases =>
            if one_case_wide ars binders v cases then true
            else Bool.or (term_has_wide ars binders v) (wide_cases_children ars binders cases),
        _ => wide_children ars binders t,
    }

/// One arm of a match on `v`: wide, positional, and on a struct-like type.
#[partial]
def one_case_wide (ars : List CtorArity) (binders : List (Option String)) (v : Surface)
    (cases : List SMatchCase) : Bool :=
    match cases {
        List.empty => false,
        List.cons c rest =>
            if case_is_wide ars binders v c then true else one_case_wide ars binders v rest,
    }

/// `case_wide` and its two conditions, split so each is a single comparison
/// against a named helper rather than a chain of nested matches.
#[partial]
def case_is_wide (ars : List CtorArity) (binders : List (Option String)) (v : Surface)
    (c : SMatchCase) : Bool :=
    match c {
        SMatchCase.mk { args, field_pattern, .. } =>
            if field_pattern_is_some field_pattern then false
            else if Bool.not (wide_binders args) then false
            else scrutinee_is_struct ars binders v,
    }

def field_pattern_is_some (o : Option FieldPattern) : Bool :=
    match o {
        Option.none => false,
        Option.some _ => true,
    }

/// Four or more binders, or two or more wildcards -- the metric's threshold.
/// Spelled with `I64.lt` and a negation because `init::number` has
/// `I64.lt`/`I64.gt` only; there is no `I64.gte`.
#[partial]
def wide_binders (args : List Identifier) : Bool :=
    Bool.or (at_least (List.length args) 4) (at_least (wildcard_count args 0) 2)

#[partial]
def at_least (n : I64) (bound : I64) : Bool := Bool.not (I64.lt n bound)

#[partial]
def wildcard_count (args : List Identifier) (acc : I64) : I64 :=
    match args {
        List.empty => acc,
        List.cons a rest =>
            if is_wildcard a
            then wildcard_count rest (I64.add acc 1)
            else wildcard_count rest acc,
    }

def is_wildcard (a : Identifier) : Bool :=
    String.beq (show_identifier a) "_"

/// Whether the scrutinee is a binder whose declared type is struct-like in
/// this file.
#[partial]
def scrutinee_is_struct (ars : List CtorArity) (binders : List (Option String)) (v : Surface)
    : Bool :=
    match scrutinee_binder v {
        Option.none => false,
        Option.some idx => binder_type_is_struct ars binders idx,
    }

/// The binder index a scrutinee refers to, or `none` when it is not a bare
/// variable (a computed value, a field, a literal -- all skipped).
#[partial]
def scrutinee_binder (v : Surface) : Option I64 :=
    match peel_ctx v {
        Surface.var idx _dbg => Option.some idx,
        _ => Option.none,
    }

#[partial]
def binder_type_is_struct (ars : List CtorArity) (binders : List (Option String)) (idx : I64)
    : Bool :=
    match binder_at binders (I64.sub idx 1) {
        Option.none => false,
        Option.some o =>
            match o {
                Option.none => false,
                Option.some name => scrutinee_is_single_ctor ars name,
            },
    }

/// The binder type at a distance from the INNERMOST: the surface nests
/// outermost-first, so the last binder is index 0.
#[partial]
def binder_at (binders : List (Option String)) (from_end : I64) : Option (Option String) :=
    nth_opt (reverse_opts binders List.empty) from_end

#[partial]
def reverse_opts (xs : List (Option String)) (acc : List (Option String))
    : List (Option String) :=
    match xs {
        List.empty => acc,
        List.cons x rest => reverse_opts rest (List.cons x acc),
    }

#[partial]
def nth_opt (xs : List (Option String)) (n : I64) : Option (Option String) :=
    match xs {
        List.empty => Option.none,
        List.cons x rest =>
            if I64.lt n 1 then Option.some x else nth_opt rest (I64.sub n 1),
    }

/// Any non-arm child of `t` containing a wide pattern.
#[partial]
def wide_children (ars : List CtorArity) (binders : List (Option String)) (t : Surface) : Bool :=
    match t {
        Surface.app f a =>
            Bool.or (term_has_wide ars binders f) (term_has_wide ars binders a),
        Surface.quote_ inner => term_has_wide ars binders inner,
        Surface.if_ one two three =>
            Bool.or (term_has_wide ars binders one)
                (Bool.or (term_has_wide ars binders two) (term_has_wide ars binders three)),
        Surface.struct_lit fields tn =>
            Bool.or (wide_lit_fields ars binders fields) (wide_opt ars binders tn),
        Surface.struct_update base fields =>
            Bool.or (term_has_wide ars binders base) (wide_lit_fields ars binders fields),
        Surface.con c =>
            match c {
                SCon.mk { args, .. } => wide_args ars binders args,
            },
        Surface.pi _b arg ret =>
            Bool.or (term_has_wide ars binders arg) (term_has_wide ars binders ret),
        _ => false,
    }

#[partial]
def wide_cases_children (ars : List CtorArity) (binders : List (Option String))
    (cases : List SMatchCase) : Bool :=
    match cases {
        List.empty => false,
        List.cons c rest =>
            match c {
                SMatchCase.mk { body, .. } =>
                    if term_has_wide ars binders body then true
                    else wide_cases_children ars binders rest,
            },
    }

#[partial]
def wide_lit_fields (ars : List CtorArity) (binders : List (Option String))
    (fields : List SStructLitField) : Bool :=
    match fields {
        List.empty => false,
        List.cons f rest =>
            match f {
                SStructLitField.mk { value, .. } =>
                    if term_has_wide ars binders value then true
                    else wide_lit_fields ars binders rest,
            },
    }

def wide_opt (ars : List CtorArity) (binders : List (Option String)) (o : Option Surface)
    : Bool :=
    match o {
        Option.none => false,
        Option.some t => term_has_wide ars binders t,
    }

#[partial]
def wide_args (ars : List CtorArity) (binders : List (Option String))
    (args : List (Option Surface)) : Bool :=
    match args {
        List.empty => false,
        List.cons a rest =>
            if wide_opt ars binders a then true else wide_args ars binders rest,
    }

// ─── list_cons_chain ───────────────────────────────────────────────────
//
// `AGENTS.md` style rule 8: "Prefer literal syntax: `[a, b]` over
// constructor calls that spell out the data structure."
//
// `allow`, and this is the one rule in the file whose default is not about
// precision. The measurement in `plans/implementations/
// code-style-and-lint-enforcement.md` (F3) says a list literal desugars to
// `FromListLiteral.cons`/`.empty` CLASS-METHOD calls resolved through
// instance resolution, with a documented fallback to run-time class
// dispatch -- so converting a `List.cons` chain is not the no-op a
// constructor call would be, and the shape `List.cons a (List.cons b e)` is
// what you get from code that is deliberately NOT going through that
// resolution. Reporting it at `warn` would push rewrites with a cost.
//
// Detects the chain by the written spelling: a nested application whose
// callee is the name `List.cons` / `cons`. That is a TEXT-level match on a
// surface name, which is why it can only ever suggest.

pub def rule_name_list_cons_depth : I64 := 2

#[partial]
pub def list_cons_findings (ls : List LocatedS) (acc : List FileFinding) : List FileFinding :=
    match ls {
        List.empty => acc,
        List.cons l rest =>
            list_cons_findings rest (List.append acc (list_cons_one l)),
    }

#[partial]
def list_cons_one (l : LocatedS) : List FileFinding :=
    match located_s_decl l {
        DeclS.def_ds d =>
            if term_has_cons_chain d.term 0 then
                List.cons (file_finding_of l (show_name_path d.name)) List.empty
            else List.empty,
        DeclS.def_macro_ds d =>
            if term_has_cons_chain d.term 0 then
                List.cons (file_finding_of l (show_name_path d.name)) List.empty
            else List.empty,
        _ => List.empty,
    }

/// Whether `t` contains a `cons` chain, or any child that does. `ctx` is
/// peeled for the reason `is_if` records: every located node is wrapped.
#[partial]
pub def term_has_cons_chain (t : Surface) (depth : I64) : Bool :=
    term_has_cons_chain_peeled (peel_ctx t) depth

#[partial]
def term_has_cons_chain_peeled (t : Surface) (depth : I64) : Bool :=
    match t {
        Surface.app f a =>
            if cons_chain_at t
            then true
            else Bool.or (term_has_cons_chain f 0) (term_has_cons_chain a 0),
        _ => children_have_cons_chain t,
    }

/// The chain itself: an application whose callee is `cons`, and whose last
/// argument is another such application.
#[partial]
def cons_chain_at (t : Surface) : Bool :=
    match peel_ctx t {
        Surface.app f a =>
            if Bool.and (is_cons f) (is_cons a) then true
            else cons_chain_at a,
        _ => false,
    }

/// Whether `t` is a `cons` reference, or a `cons` application (whose own
/// nesting `cons_chain_at` decides).
#[partial]
def is_cons (t : Surface) : Bool :=
    match peel_ctx t {
        Surface.app f _a => is_cons f,
        Surface.var _idx dbg => name_is_cons dbg,
        Surface.ctx _ inner => is_cons inner,
        _ => false,
    }

def name_is_cons (dbg : DebugName) : Bool :=
    match dbg {
        DebugName.named id =>
            let s : String := show_identifier id in
            Bool.or (String.beq s "List.cons") (String.beq s "cons"),
        DebugName.unnamed => false,
    }

#[partial]
def children_have_cons_chain (t : Surface) : Bool :=
    match t {
        Surface.lam _b typ body =>
            Bool.or (term_has_cons_chain typ 0) (term_has_cons_chain body 0),
        Surface.pi _b arg ret =>
            Bool.or (term_has_cons_chain arg 0) (term_has_cons_chain ret 0),
        Surface.quote_ inner => term_has_cons_chain inner 0,
        Surface.ctx _loc inner => term_has_cons_chain inner 0,
        Surface.match_ v cases =>
            Bool.or (term_has_cons_chain v 0) (cons_cases_chain cases),
        Surface.if_ one two three =>
            Bool.or (term_has_cons_chain one 0)
                (Bool.or (term_has_cons_chain two 0) (term_has_cons_chain three 0)),
        Surface.struct_lit fields tn =>
            Bool.or (cons_lit_fields fields) (cons_opt tn),
        Surface.struct_update base fields =>
            Bool.or (term_has_cons_chain base 0) (cons_lit_fields fields),
        Surface.con c =>
            match c {
                SCon.mk { args, .. } => cons_args args,
            },
        _ => false,
    }

#[partial]
def cons_cases_chain (cases : List SMatchCase) : Bool :=
    match cases {
        List.empty => false,
        List.cons c rest =>
            match c {
                SMatchCase.mk { body, .. } =>
                    if term_has_cons_chain body 0 then true else cons_cases_chain rest,
            },
    }

#[partial]
def cons_lit_fields (fields : List SStructLitField) : Bool :=
    match fields {
        List.empty => false,
        List.cons f rest =>
            match f {
                SStructLitField.mk { value, .. } =>
                    if term_has_cons_chain value 0 then true else cons_lit_fields rest,
            },
    }

def cons_opt (o : Option Surface) : Bool :=
    match o {
        Option.none => false,
        Option.some t => term_has_cons_chain t 0,
    }

#[partial]
def cons_args (args : List (Option Surface)) : Bool :=
    match args {
        List.empty => false,
        List.cons a rest => if cons_opt a then true else cons_args rest,
    }

// ─── forwarder ─────────────────────────────────────────────────────────
//
// `AGENTS.md` style rule 7: "Call the standard library directly -- no
// one-line forwarder shims (`def empty := List.empty`)."
//
// The shape: a def whose body is one APPLICATION (or a bare name) of
// something that is not one of its own parameters, and whose own parameters
// are not mentioned at all. That is the shim: it adds a name and nothing
// else.
//
// A def that mentions its own parameters is not a forwarder under this
// rule even if it is one line -- `def length (xs) := List.length xs` DOES
// carry the argument, so deleting it changes the call sites' arity, and
// rule 7's own example (`def empty := List.empty`) is the zero-argument
// case. Being conservative here keeps the rule exact.
//
// `allow`: rule 7 is a style preference and a zero-argument alias is
// occasionally a deliberate readability choice (`Build.no_exe_path_error` is
// a `String` constant expressed as a nullary def). Promote it per project.

#[partial]
pub def forwarder_findings (ls : List LocatedS) (acc : List FileFinding) : List FileFinding :=
    match ls {
        List.empty => acc,
        List.cons l rest =>
            forwarder_findings rest (List.append acc (forwarder_one l)),
    }

#[partial]
def forwarder_one (l : LocatedS) : List FileFinding :=
    match located_s_decl l {
        DeclS.def_ds d =>
            if is_forwarder d then
                List.cons (file_finding_of l (show_name_path d.name)) List.empty
            else List.empty,
        _ => List.empty,
    }

/// A nullary def whose body is a bare name or a SINGLE application of one,
/// and which declares no parameters.
#[partial]
pub def is_forwarder (d : DefS) : Bool :=
    if Bool.not (List.is_empty d.params) then false
    else if has_attr (Identifier.id "native") d.attrs then false
    else if has_attr (Identifier.id "extern") d.attrs then false
    else if has_attr (Identifier.id "test") d.attrs then false
    else body_is_a_name d.term

#[partial]
def body_is_a_name (t : Surface) : Bool :=
    body_is_a_name_at (peel_ctx t)

/// A bare name, or a name applied to ONE argument. The argument count is
/// counted rather than recursed into the spine, and that distinction is a
/// real bug this replaced: `List.cons 1 (List.cons 2 ...)` is an arbitrarily
/// deep left spine of `app`, so a recursive "callee is a name" test accepted
/// ANY application chain and reported every list-building def in the corpus
/// as a nullary shim. `is_forwarder`'s own note already narrowed the rule to
/// the zero-argument shape (`def empty := List.empty`), so one argument is
/// the widest thing that can still be that shape -- and a def with arguments
/// is excluded outright by the `params` test above.
#[partial]
def body_is_a_name_at (t : Surface) : Bool :=
    match t {
        Surface.var _idx _dbg => true,
        Surface.app f a => Bool.and (is_name_head f) (is_arg a),
        _ => false,
    }

/// Whether `t` is a bare name: the callee position of a single application.
#[partial]
def is_name_head (t : Surface) : Bool :=
    match t {
        Surface.var _idx _dbg => true,
        _ => false,
    }

/// Whether `t` is an argument rather than a nested call: a literal, a name or
/// a lambda. An application here means the body is a deeper spine, which is
/// a computation and not a forwarding.
#[partial]
def is_arg (t : Surface) : Bool :=
    match t {
        Surface.app _f _a => false,
        _ => true,
    }
