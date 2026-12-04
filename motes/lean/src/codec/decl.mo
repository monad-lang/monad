/// Declarations on the wire: kernel values <-> s-expressions.
///
/// The format is ONE s-expression per declaration, one declaration per line, so
/// the replay driver can stream with `IO.read_line` and never hold a
/// multi-megabyte export in memory. That is not just thrift: the compiled
/// backend's whole-file read fails past 64 KiB, so a whole-file loader would
/// work interpreted and fail compiled -- the worst kind of divergence.
///
/// ## The schema
///
/// Every declaration starts with its kind:
///
///     (axiom  <name> (<levels>) <type>)
///     (def    <name> (<levels>) <type> <value> <hints>)
///     (thm    <name> (<levels>) <type> <value>)
///     (opaque <name> (<levels>) <type> <value>)
///     (quot   <name> (<levels>) <type> <kind>)
///     (induct <name> (<params>) (<indices>) <rec?> <refl?> (<all>) (<ctors>) <type>)
///     (ctor   <name> <induct> <cidx> <numParams> <numFields> <type>)
///     (rec    <name> (<indices>) (<motives>) (<minors>) <isK> (<all>)
///             (<rules>) <type>)
///     (rule   <ctor> <nfields> <rhs>)          -- a rule inside a recursor
///
/// Terms are:
///
///     (var <idx>)                 (sort <level>)         (const <name> (<levels>))
///     (app <f> <a>)               (lam <binder> <type> <body>)
///     (forall <binder> <type> <body>)
///     (let <name> <type> <value> <body>)
///     (lit <nat|str> <text>)      (proj <struct> <idx> <scrutinee>)
///
/// `binder` is `(name info)`; `level` is a bare numeral, a name, or
/// `(succ L)` / `(max L L)` / `(imax L L)`; `hints` is `opaque`, `abbrev`, or
/// `(regular <arity|none>)`.
///
/// ## What is IGNORED rather than rejected
///
/// Two things Lean's exporter will emit that mean nothing to typing, and
/// rejecting them would fail on every real declaration:
///
///   * `(mdata <anything> <expr>)` -- metadata (source spans, attributes). The
///     reader unwraps it and drops the payload.
///   * a `let`'s `nondep` flag -- an elaboration hint with no typing rule.
///
/// ## What IS rejected
///
/// `(fvar ...)` and `(mvar ...)`: the kernel runs after elaboration, so a free
/// variable or a metavariable reaching it is an EXPORTER BUG, and silently
/// inventing a de Bruijn index or a type for one would make the kernel agree
/// with a broken exporter. Naming the bug is the point.
///
/// Depends on `codec::sexpr` and the kernel types.
use std::list {}
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::expr {
    Expr, Literal, BinderInfo, LocalDecl, LocalContext
}
use lib::kernel::env {
    Environment, ConstantInfo, ReducibilityHints, RecursorRule, RecursorVal,
    ConstructorVal, InductiveVal, QuotKind,
    InductiveVal.name_of, InductiveVal.ty_of, InductiveVal.all_of,
    InductiveVal.ctors_of, InductiveVal.num_params_of, InductiveVal.num_indices_of,
    InductiveVal.is_rec_of, InductiveVal.is_reflexive_of,
    ConstructorVal.name_of, ConstructorVal.ty_of, ConstructorVal.induct_of,
    ConstructorVal.cidx_of, ConstructorVal.num_params_of, ConstructorVal.num_fields_of,
    RecursorVal.name_of, RecursorVal.ty_of, RecursorVal.all_of,
    RecursorVal.num_params_of, RecursorVal.num_indices_of, RecursorVal.num_motives_of,
    RecursorVal.num_minors_of, RecursorVal.rules_of, RecursorVal.is_k_of,
    RecursorRule.ctor_of, RecursorRule.nfields_of, RecursorRule.rhs_of,
    InductiveVal.mk, ConstructorVal.mk, RecursorVal.mk
}
use lib::codec::sexpr {
    Sexpr, SexprError, parse_all, SexprError.to_string, Sexpr.to_string
}

/// A decode failure: which declaration, and what went wrong.
pub struct DeclError {
    decl_name : String,
    what : String,
}

pub instance Copy DeclError {
    def copy (e : DeclError) : Pair DeclError DeclError := Pair.pair e e
}

pub def DeclError.to_string (e : DeclError) : String :=
    match e {
        { decl_name, what } =>
            String.concat "declaration " (String.concat decl_name (String.concat ": " what)),
    }

/// A constructor's decoded fields, name and induct included.
pub struct CtorAllFields {
    nm : Name,
    levels : List Name,
    induct : Name,
    cidx : I64,
    nparams : I64,
    nfields : I64,
    ty : Expr,
}

pub instance Copy CtorAllFields {
    def copy (f : CtorAllFields) : Pair CtorAllFields CtorAllFields := Pair.pair f f
}

/// A recursor's decoded fields, name included.
pub struct RecAllFields {
    nm : Name,
    levels : List Name,
    nparams : I64,
    nindices : I64,
    nmotives : I64,
    nminors : I64,
    is_k : Bool,
    all : List Name,
    rules : List RecursorRule,
    ty : Expr,
}

pub instance Copy RecAllFields {
    def copy (f : RecAllFields) : Pair RecAllFields RecAllFields := Pair.pair f f
}

/// The name/levels/type triple every declaration kind shares.
pub struct HeadFields {
    nm : Name,
    levels : List Name,
    ty : Expr,
}

pub instance Copy HeadFields {
    def copy (h : HeadFields) : Pair HeadFields HeadFields := Pair.pair h h
}

/// An inductive's decoded fields.
pub struct InductFields {
    nm : Name,
    levels : List Name,
    nparams : I64,
    nindices : I64,
    is_rec : Bool,
    is_refl : Bool,
    all : List Name,
    ctors : List Name,
    ty : Expr,
}

pub instance Copy InductFields {
    def copy (f : InductFields) : Pair InductFields InductFields := Pair.pair f f
}

/// A constructor's decoded fields beyond name and induct.
pub struct CtorFields {
    cidx : I64,
    nparams : I64,
    nfields : I64,
    ty : Expr,
}

pub instance Copy CtorFields {
    def copy (f : CtorFields) : Pair CtorFields CtorFields := Pair.pair f f
}

/// A recursor's decoded fields.
pub struct RecFields {
    nm : Name,
    nindices : I64,
    nmotives : I64,
    nminors : I64,
    is_k : Bool,
    all : List Name,
    rules : List RecursorRule,
    ty : Expr,
}

pub instance Copy RecFields {
    def copy (f : RecFields) : Pair RecFields RecFields := Pair.pair f f
}

/// Build a `DeclError` (`DeclError`'s fields are not in scope by bare name).
pub def decl_err (nm : String) (what : String) : DeclError :=
    { decl_name := nm, what := what }

// ─── Atom helpers ────────────────────────────────────────────────────

/// An atom's text, whether it was bare or quoted.
pub def atom_text (s : Sexpr) : Option (String) :=
    match s {
        sx_atom t => Option.some t,
        sx_quoted t => Option.some t,
        sx_list _ => Option.none,
    }

/// A list's items.
pub def list_items (s : Sexpr) : Option (List Sexpr) :=
    match s {
        sx_list items => Option.some items,
        sx_atom _ => Option.none,
        sx_quoted _ => Option.none,
    }

/// The `n`-th item of a list s-expression, `none` when it is not a list or is
/// too short.
pub def nth (s : Sexpr) (n : I64) : Option (Sexpr) :=
    match list_items s {
        Option.none => Option.none,
        Option.some items => List.get n items,
    }

/// The head atom of a list s-expression -- the declaration or term tag.
pub def tag_of (s : Sexpr) : Option (String) :=
    match nth s 0i64 {
        Option.none => Option.none,
        Option.some head => atom_text head,
    }

// ─── Levels ──────────────────────────────────────────────────────────

/// Decode a level: a numeral, a parameter, or `(succ|max|imax ...)`.
/// Decode a level: a numeral, a parameter, or `(succ|max|imax ...)`.
///
/// A ONE-ELEMENT list is unwrapped first, because a level is sometimes written
/// parenthesized for grouping (`((0))`), and read back as a single-element list.
#[partial]
pub def decode_level (s : Sexpr) : Option (Level) :=
    match atom_text s {
        Option.some t => Level.from_atom t,
        Option.none => decode_level_grouped s,
    }

/// A level in list form: a grouping paren, or a `succ`/`max`/`imax` node.
#[partial]
def decode_level_grouped (s : Sexpr) : Option (Level) :=
    match list_items s {
        Option.none => Option.none,
        Option.some items =>
            match I64.beq (List.length items) 1i64 {
                true => decode_level_single items,
                false => decode_level_list s,
            },
    }

/// The single element of a one-element grouping list.
#[partial]
def decode_level_single (items : List Sexpr) : Option (Level) :=
    match List.get 0i64 items {
        Option.some inner => decode_level inner,
        Option.none => Option.none,
    }

/// A level given as a list: `(succ L)`, `(max L L)`, `(imax L L)`.
#[partial]
def decode_level_list (s : Sexpr) : Option (Level) :=
    match tag_of s {
        Option.none => Option.none,
        Option.some t => decode_level_list1 s t,
    }

/// `succ`, or the `max`/`imax` cases. Split so `t` is named once.
#[partial]
def decode_level_list1 (s : Sexpr) (t : String) : Option (Level) :=
    match String.beq t "succ" {
        true => decode_level_unary s,
        false => decode_level_list2 s t,
    }

/// `max`/`imax`, after `succ` has been ruled out.
#[partial]
def decode_level_list2 (s : Sexpr) (t : String) : Option (Level) :=
    match String.beq t "max" {
        true => decode_level_binary s level_max,
        false =>
            match String.beq t "imax" {
                true => decode_level_binary s level_imax,
                false => Option.none,
            },
    }

#[partial]
def decode_level_unary (s : Sexpr) : Option (Level) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some inner =>
            match decode_level inner {
                Option.some l => Option.some (level_succ l),
                Option.none => Option.none,
            },
    }

/// Split out of `decode_level_list` because a `match` arm whose body is a
/// `match` with a continuation does not parse (AGENTS.md's advice: one def per
/// stage).
#[partial]
def decode_level_binary (s : Sexpr) (ctor : Level -> Level -> Level) : Option (Level) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some a =>
            match nth s 2i64 {
                Option.none => Option.none,
                Option.some b =>
                    match decode_level a {
                        Option.none => Option.none,
                        Option.some la =>
                            match decode_level b {
                                Option.none => Option.none,
                                Option.some lb => Option.some (ctor la lb),
                            },
                    },
            },
    }

/// Render a level back in the same schema.
#[partial]
pub def encode_level (l : Level) : Sexpr :=
    match l {
        level_zero => sx_atom "0",
        level_succ inner => level_list "succ" (List.cons (encode_level inner) List.empty),
        level_max a b => level_list "max" (List.cons (encode_level a) (List.cons (encode_level b) List.empty)),
        level_imax a b => level_list "imax" (List.cons (encode_level a) (List.cons (encode_level b) List.empty)),
        level_param name => sx_atom (Name.encode (Name.str name)),
    }

def level_list (t : String) (args : List Sexpr) : Sexpr :=
    sx_list (List.cons (sx_atom t) args)

// ─── Names ───────────────────────────────────────────────────────────

pub def decode_name (s : Sexpr) : Option (Name) :=
    match atom_text s {
        Option.some t => Option.some (Name.decode t),
        Option.none => Option.none,
    }

pub def encode_name (n : Name) : Sexpr :=
    sx_atom (Name.encode n)

// ─── BinderInfo ──────────────────────────────────────────────────────

pub def decode_binder_info (s : Sexpr) : Option (BinderInfo) :=
    match atom_text s {
        Option.some t => BinderInfo.of_string t,
        Option.none => Option.none,
    }

pub def encode_binder_info (b : BinderInfo) : Sexpr :=
    sx_atom (BinderInfo.to_string b)

// ─── Expressions ─────────────────────────────────────────────────────

/// Decode a term.
///
/// `mdata` is unwrapped and dropped here, which is the "ignore, do not reject"
/// rule the module header states -- a real export is full of it.
#[partial]
pub def decode_expr (s : Sexpr) : Option (Expr) :=
    match tag_of s {
        Option.none => Option.none,
        Option.some t => decode_expr_tagged t s,
    }

/// The term dispatch, one comparison per def so the tag is named once.
///
/// This chain of small defs is the grammar's cost: Monad's affine rule counts
/// every occurrence of a `String` binding, so `if t == "var" && ... else if t ==
/// "sort"` is ten uses of one affine value.
#[partial]
def decode_expr_tagged (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "var" {
        true => decode_expr_var s,
        false => decode_expr_tagged2 t s,
    }

#[partial]
def decode_expr_tagged2 (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "sort" {
        true => decode_expr_sort s,
        false => decode_expr_tagged3 t s,
    }

#[partial]
def decode_expr_tagged3 (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "const" {
        true => decode_expr_const s,
        false => decode_expr_tagged4 t s,
    }

#[partial]
def decode_expr_tagged4 (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "app" {
        true => decode_expr_app s,
        false => decode_expr_tagged5 t s,
    }

#[partial]
def decode_expr_tagged5 (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "lam" {
        true => decode_expr_binder s true,
        false => decode_expr_tagged6 t s,
    }

#[partial]
def decode_expr_tagged6 (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "forall" {
        true => decode_expr_binder s false,
        false => decode_expr_tagged7 t s,
    }

#[partial]
def decode_expr_tagged7 (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "let" {
        true => decode_expr_let s,
        false => decode_expr_tagged8 t s,
    }

#[partial]
def decode_expr_tagged8 (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "lit" {
        true => decode_expr_lit s,
        false => decode_expr_tagged9 t s,
    }

#[partial]
def decode_expr_tagged9 (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "proj" {
        true => decode_expr_proj s,
        false => decode_expr_tagged10 t s,
    }

#[partial]
def decode_expr_tagged10 (t : String) (s : Sexpr) : Option (Expr) :=
    match String.beq t "mdata" {
        true => decode_expr_mdata s,
        false => Option.none,
    }

#[partial]
def decode_expr_var (s : Sexpr) : Option (Expr) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some a =>
            match atom_text a {
                Option.none => Option.none,
                Option.some t =>
                    match parse_i64 t 0i64 0i64 {
                        Option.some i => Option.some (expr_var i),
                        Option.none => Option.none,
                    },
            },
    }

#[partial]
def decode_expr_sort (s : Sexpr) : Option (Expr) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some a =>
            match decode_level a {
                Option.some l => Option.some (expr_sort l),
                Option.none => Option.none,
            },
    }

#[partial]
def decode_expr_const (s : Sexpr) : Option (Expr) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some a =>
            match nth s 2i64 {
                Option.none => Option.none,
                Option.some ls =>
                    match decode_name a {
                        Option.none => Option.none,
                        Option.some nm =>
                            match decode_levels ls {
                                Option.some levels => Option.some (expr_const nm levels),
                                Option.none => Option.none,
                            },
                    },
            },
    }

/// A `let`'s `nondep` flag, if the exporter emits one, is skipped: field 2 is
/// either the flag or the type. The reader takes the LAST three items as
/// type/value/body, so both spellings decode.
#[partial]
def decode_expr_let (s : Sexpr) : Option (Expr) :=
    match list_items s {
        Option.none => Option.none,
        Option.some items =>
            let n : I64 := List.length items in
            match I64.beq n 5i64 {
                true => decode_let3 s 2i64,
                false =>
                    match I64.beq n 6i64 {
                        true => decode_let3 s 3i64,
                        false => Option.none,
                    },
            },
    }

#[partial]
def decode_let3 (s : Sexpr) (base : I64) : Option (Expr) :=
    match nth s (I64.sub base 1i64) {
        Option.none => Option.none,
        Option.some nm_s =>
            match nth s base {
                Option.none => Option.none,
                Option.some ty_s =>
                    match nth s (I64.add base 1i64) {
                        Option.none => Option.none,
                        Option.some val_s =>
                            match nth s (I64.add base 2i64) {
                                Option.none => Option.none,
                                Option.some body_s =>
                                    match decode_name nm_s {
                                        Option.none => Option.none,
                                        Option.some nm =>
                                            match decode_expr ty_s {
                                                Option.none => Option.none,
                                                Option.some ty =>
                                                    match decode_expr val_s {
                                                        Option.none => Option.none,
                                                        Option.some val =>
                                                            match decode_expr body_s {
                                                                Option.none => Option.none,
                                                                Option.some body =>
                                                                    Option.some (expr_let nm ty val body),
                                                            },
                                                    },
                                            },
                                    },
                            },
                    },
            },
    }

#[partial]
def decode_expr_app (s : Sexpr) : Option (Expr) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some f =>
            match nth s 2i64 {
                Option.none => Option.none,
                Option.some a =>
                    match decode_expr f {
                        Option.none => Option.none,
                        Option.some fe =>
                            match decode_expr a {
                                Option.none => Option.none,
                                Option.some ae => Option.some (expr_app fe ae),
                            },
                    },
            },
    }

/// `lam`/`forall`: `(<tag> (<name> <info>) <type> <body>)`.
#[partial]
def decode_expr_binder (s : Sexpr) (is_lam : Bool) : Option (Expr) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some bim =>
            match nth s 2i64 {
                Option.none => Option.none,
                Option.some ty_s =>
                    match nth s 3i64 {
                        Option.none => Option.none,
                        Option.some body_s =>
                            match decode_binder bim {
                                Option.none => Option.none,
                                Option.some pair =>
                                    match pair {
                                        Pair.pair nm info =>
                                            match decode_expr ty_s {
                                                Option.none => Option.none,
                                                Option.some ty =>
                                                    match decode_expr body_s {
                                                        Option.none => Option.none,
                                                        Option.some body =>
                                                            Option.some (build_binder is_lam nm info ty body),
                                                    },
                                            },
                                    },
                            },
                    },
            },
    }

def build_binder (is_lam : Bool) (nm : Name) (info : BinderInfo) (ty : Expr) (body : Expr) : Expr :=
    match is_lam {
        true => expr_lam nm info ty body,
        false => expr_forall nm info ty body,
    }

/// A binder's `(name info)` pair.
pub def decode_binder (s : Sexpr) : Option (Pair Name BinderInfo) :=
    match nth s 0i64 {
        Option.none => Option.none,
        Option.some nm_s =>
            match nth s 1i64 {
                Option.none => Option.none,
                Option.some info_s =>
                    match decode_name nm_s {
                        Option.none => Option.none,
                        Option.some nm =>
                            match decode_binder_info info_s {
                                Option.none => Option.none,
                                Option.some info => Option.some (Pair.pair nm info),
                            },
                    },
            },
    }

/// `(lit nat <text>)` / `(lit str <text>)`. The text may be quoted (a string
/// literal with spaces) or bare (a numeral).
#[partial]
def decode_expr_lit (s : Sexpr) : Option (Expr) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some kind_s =>
            match nth s 2i64 {
                Option.none => Option.none,
                Option.some text_s =>
                    match atom_text kind_s {
                        Option.none => Option.none,
                        Option.some kind =>
                            match atom_text text_s {
                                Option.none => Option.none,
                                Option.some text => Option.some (lit_of kind text),
                            },
                    },
            },
    }

/// A literal from its kind atom and text. A separate def because a `match` arm
/// holding a `match` with a continuation does not parse.
def lit_of (kind : String) (text : String) : Expr :=
    match String.beq kind "nat" {
        true => expr_lit (Literal.nat text),
        false => expr_lit (literal_str text),
    }

#[partial]
def decode_expr_proj (s : Sexpr) : Option (Expr) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some nm_s =>
            match nth s 2i64 {
                Option.none => Option.none,
                Option.some idx_s =>
                    match nth s 3i64 {
                        Option.none => Option.none,
                        Option.some sc_s =>
                            match decode_name nm_s {
                                Option.none => Option.none,
                                Option.some nm =>
                                    match decode_nat idx_s {
                                        Option.none => Option.none,
                                        Option.some idx =>
                                            match decode_expr sc_s {
                                                Option.none => Option.none,
                                                Option.some sc => Option.some (expr_proj nm idx sc),
                                            },
                                    },
                            },
                    },
            },
    }

/// `(mdata <payload> <expr>)`: the payload is dropped, the expression kept.
#[partial]
def decode_expr_mdata (s : Sexpr) : Option (Expr) :=
    match nth s 2i64 {
        Option.none => Option.none,
        Option.some inner => decode_expr inner,
    }

/// A list of levels.
#[partial]
pub def decode_levels (s : Sexpr) : Option (List Level) :=
    match list_items s {
        Option.none => Option.none,
        Option.some items => decode_levels_go items List.empty,
    }

#[partial]
def decode_levels_go (items : List Sexpr) (acc : List Level) : Option (List Level) :=
    match items {
        List.empty => Option.some (List.reverse acc),
        List.cons head rest =>
            match decode_level head {
                Option.none => Option.none,
                Option.some l => decode_levels_go rest (List.cons l acc),
            },
    }

/// A list of names.
#[partial]
pub def decode_names (s : Sexpr) : Option (List Name) :=
    match list_items s {
        Option.none => Option.none,
        Option.some items => decode_names_go items List.empty,
    }

#[partial]
def decode_names_go (items : List Sexpr) (acc : List Name) : Option (List Name) :=
    match items {
        List.empty => Option.some (List.reverse acc),
        List.cons head rest =>
            match decode_name head {
                Option.none => Option.none,
                Option.some nm => decode_names_go rest (List.cons nm acc),
            },
    }

// ─── Numbers ─────────────────────────────────────────────────────────

/// A non-negative integer atom.
pub def decode_nat (s : Sexpr) : Option (I64) :=
    match atom_text s {
        Option.none => Option.none,
        Option.some t => parse_i64 t 0i64 0i64,
    }

#[terminating]
def parse_i64 (t : String) (i : I64) (acc : I64) : Option (I64) :=
    match String.get t i {
        Option.none => Option.some acc,
        Option.some b =>
            let d : I64 := I64.sub (U8.to_i64 b) 48i64 in
            match I64.lt d 0i64 {
                true => Option.none,
                false =>
                    match I64.gt d 9i64 {
                        true => Option.none,
                        false => parse_i64 t (I64.add i 1i64) (I64.add (I64.mul acc 10i64) d),
                    },
            },
    }

pub def decode_bool (s : Sexpr) : Option (Bool) :=
    match atom_text s {
        Option.some t => bool_of_atom t,
        Option.none => Option.none,
    }

/// A Bool from its atom. Split out for the same grammar reason as `lit_of`.
def bool_of_atom (t : String) : Option (Bool) :=
    match String.beq t "true" {
        true => Option.some true,
        false => bool_of_atom_false t,
    }

def bool_of_atom_false (t : String) : Option (Bool) :=
    match String.beq t "false" {
        true => Option.some false,
        false =>
            match String.beq t "1" {
                true => Option.some true,
                false =>
                    match String.beq t "0" {
                        true => Option.some false,
                        false => Option.none,
                    },
            },
    }

pub def encode_bool (b : Bool) : Sexpr :=
    match b {
        true => sx_atom "true",
        false => sx_atom "false",
    }

// ─── Hints and quot kinds ────────────────────────────────────────────

/// `opaque`, `abbrev`, or `(regular <arity|none>)`.
#[partial]
pub def decode_hints (s : Sexpr) : Option (ReducibilityHints) :=
    match atom_text s {
        Option.some t => decode_hints_atom t,
        Option.none => decode_hints_regular s,
    }

#[partial]
def decode_hints_atom (t : String) : Option (ReducibilityHints) :=
    let n : I64 := if String.beq t "opaque" then 0i64 else 1i64 in
    match I64.beq n 0i64 {
        true => Option.some hints_opaque,
        false => decode_hints_atom_abbrev t,
    }

#[partial]
def decode_hints_atom_abbrev (t : String) : Option (ReducibilityHints) :=
    match String.beq t "abbrev" {
        true => Option.some hints_abbrev,
        false => Option.none,
    }

#[partial]
def decode_hints_regular (s : Sexpr) : Option (ReducibilityHints) :=
    match tag_of s {
        Option.none => Option.none,
        Option.some t =>
            match String.beq t "regular" {
                true => decode_hints_arity (nth s 1i64),
                false => Option.none,
            },
    }

#[partial]
def decode_hints_arity (a : Option Sexpr) : Option (ReducibilityHints) :=
    match a {
        Option.none => Option.none,
        Option.some item => decode_hints_arity_atom (atom_text item) (decode_nat item),
    }

/// The arity atom: `none`, or a numeral.
#[partial]
def decode_hints_arity_atom (atom_val : Option (String)) (num_val : Option I64) : Option (ReducibilityHints) :=
    match atom_val {
        Option.none => Option.none,
        Option.some t =>
            match String.beq t "none" {
                true => Option.some (hints_regular Option.none),
                false => decode_hints_arity_num num_val,
            },
    }

/// A numeral arity.
def decode_hints_arity_num (num_val : Option I64) : Option (ReducibilityHints) :=
    match num_val {
        Option.some v => Option.some (hints_regular (Option.some v)),
        Option.none => Option.none,
    }

#[partial]
pub def encode_hints (h : ReducibilityHints) : Sexpr :=
    match h {
        hints_opaque => sx_atom "opaque",
        hints_abbrev => sx_atom "abbrev",
        hints_regular arity =>
            match arity {
                Option.none => level_list "regular" (List.cons (sx_atom "none") List.empty),
                Option.some n => level_list "regular" (List.cons (sx_atom (I64.to_string n)) List.empty),
            },
    }

/// A quotient kind. The schema writes it as a BARE ATOM (`ctor`), so the atom is
/// read directly rather than through `tag_of`, which only works on a list.
pub def decode_quot_kind (s : Sexpr) : Option (QuotKind) :=
    match atom_text s {
        Option.some t => decode_quot_kind1 t,
        Option.none => Option.none,
    }

def decode_quot_kind1 (t : String) : Option (QuotKind) :=
    match String.beq t "type" {
        true => Option.some quot_type,
        false => decode_quot_kind2 t,
    }

def decode_quot_kind2 (t : String) : Option (QuotKind) :=
    match String.beq t "ctor" {
        true => Option.some quot_ctor,
        false =>
            match String.beq t "lift" {
                true => Option.some quot_lift,
                false =>
                    match String.beq t "ind" {
                        true => Option.some quot_ind,
                        false => Option.none,
                    },
            },
    }

pub def encode_quot_kind (k : QuotKind) : Sexpr :=
    match k {
        quot_type => sx_atom "type",
        quot_ctor => sx_atom "ctor",
        quot_lift => sx_atom "lift",
        quot_ind => sx_atom "ind",
    }

// ─── Declarations ────────────────────────────────────────────────────

/// Decode one declaration. The name is read first so a failure can SAY which
/// declaration it was, which is the whole benefit of decoding incrementally.
#[partial]
pub def decode_decl (s : Sexpr) : Result DeclError ConstantInfo :=
    match tag_of s {
        Option.none => Result.err (decl_err "?" "not a declaration"),
        Option.some tag => decode_decl_tagged tag s,
    }

#[partial]
def decode_decl_tagged (tag : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match nth s 1i64 {
        Option.none => Result.err (decl_err tag "missing name"),
        Option.some nm_s =>
            match atom_text nm_s {
                Option.none => Result.err (decl_err tag "declaration name is not an atom"),
                Option.some nm_text => decode_decl_body nm_text tag s,
            },
    }

/// The per-kind body, dispatched on the tag.
#[partial]
def decode_decl_body (nm_text : String) (tag : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match String.beq tag "axiom" {
        true => decode_decl_axiom nm_text s,
        false => decode_decl_body2 nm_text tag s,
    }

#[partial]
def decode_decl_body2 (nm_text : String) (tag : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match String.beq tag "def" {
        true => decode_decl_def nm_text s,
        false => decode_decl_body3 nm_text tag s,
    }

#[partial]
def decode_decl_body3 (nm_text : String) (tag : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match String.beq tag "thm" {
        true => decode_decl_thm nm_text s,
        false => decode_decl_body4 nm_text tag s,
    }

#[partial]
def decode_decl_body4 (nm_text : String) (tag : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match String.beq tag "opaque" {
        true => decode_decl_opaque nm_text s,
        false => decode_decl_body5 nm_text tag s,
    }

#[partial]
def decode_decl_body5 (nm_text : String) (tag : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match String.beq tag "quot" {
        true => decode_decl_quot nm_text s,
        false => decode_decl_body6 nm_text tag s,
    }

#[partial]
def decode_decl_body6 (nm_text : String) (tag : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match String.beq tag "induct" {
        true => decode_decl_induct nm_text s,
        false => decode_decl_body7 nm_text tag s,
    }

#[partial]
def decode_decl_body7 (nm_text : String) (tag : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match String.beq tag "ctor" {
        true => decode_decl_ctor nm_text s,
        false => decode_decl_body8 nm_text tag s,
    }

#[partial]
def decode_decl_body8 (nm_text : String) (tag : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match String.beq tag "rec" {
        true => decode_decl_rec nm_text s,
        false => Result.err (decl_err nm_text (String.concat "unknown declaration kind " tag)),
    }

/// The head every declaration shares: name, level parameters, type. The three
/// live at FIXED positions (`base` and `base+1` for levels/type) because every
/// kind's schema puts them there -- a variable-length prefix would make
/// "which item is the type?" undecidable.
#[partial]
def decode_head (nm_text : String) (s : Sexpr) (base : I64) : Result DeclError HeadFields :=
    match nth s 1i64 {
        Option.none => Result.err (decl_err nm_text "missing name"),
        Option.some nm_s =>
            match nth s base {
                Option.none => Result.err (decl_err nm_text "missing level parameters"),
                Option.some levels_s =>
                    match nth s (I64.add base 1i64) {
                        Option.none => Result.err (decl_err nm_text "missing type"),
                        Option.some ty_s =>
                            match decode_name nm_s {
                                Option.none => Result.err (decl_err nm_text "bad name"),
                                Option.some nm =>
                                    match decode_names levels_s {
                                        Option.none => Result.err (decl_err nm_text "bad level parameters"),
                                        Option.some levels =>
                                            match decode_expr ty_s {
                                                Option.none => Result.err (decl_err nm_text "bad type"),
                                                Option.some ty =>
                                                    Result.ok { nm := nm, levels := levels, ty := ty },
                                            },
                                    },
                            },
                    },
            },
    }

/// The item at `at`, as a term.
#[partial]
def decode_tail1 (nm_text : String) (s : Sexpr) (at : I64) : Result DeclError Expr :=
    match nth s at {
        Option.none => Result.err (decl_err nm_text "missing value"),
        Option.some v_s =>
            match decode_expr v_s {
                Option.none => Result.err (decl_err nm_text "bad value"),
                Option.some v => Result.ok v,
            },
    }

/// The items at `at` and `at + 1`: a value and its hints.
#[partial]
def decode_tail2 (nm_text : String) (s : Sexpr) (at : I64) : Result DeclError (Pair Expr ReducibilityHints) :=
    match nth s at {
        Option.none => Result.err (decl_err nm_text "missing value"),
        Option.some v_s =>
            match nth s (I64.add at 1i64) {
                Option.none => Result.err (decl_err nm_text "missing hints"),
                Option.some h_s =>
                    match decode_expr v_s {
                        Option.none => Result.err (decl_err nm_text "bad value"),
                        Option.some v =>
                            match decode_hints h_s {
                                Option.none => Result.err (decl_err nm_text "bad hints"),
                                Option.some h => Result.ok (Pair.pair v h),
                            },
                    },
            },
    }

/// Build a definition from its head and its (value, hints) tail.
#[partial]
def build_def (head : HeadFields) (tail : Pair Expr ReducibilityHints) : Result DeclError ConstantInfo :=
    match tail {
        Pair.pair val hints =>
            match head {
                { nm, levels, ty } => Result.ok (const_def nm levels ty val hints),
            },
    }

/// `<tag> <name> (<levels>) <type>` plus whatever the kind adds.
#[partial]
def decode_decl_axiom (nm_text : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match decode_head nm_text s 2i64 {
        Result.err e => Result.err e,
        Result.ok head =>
            match head {
                { nm, levels, ty } => Result.ok (const_axiom nm levels ty),
            },
    }

/// `<tag> <name> (<levels>) <type> <value> <hints>`.
#[partial]
def decode_decl_def (nm_text : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match decode_head nm_text s 2i64 {
        Result.err e => Result.err e,
        Result.ok head =>
            match decode_tail2 nm_text s 4i64 {
                Result.err e => Result.err e,
                Result.ok tail => build_def head tail,
            },
    }

#[partial]
def decode_decl_thm (nm_text : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match decode_head nm_text s 2i64 {
        Result.err e => Result.err e,
        Result.ok head =>
            match decode_tail1 nm_text s 4i64 {
                Result.err e => Result.err e,
                Result.ok val =>
                    match head {
                        { nm, levels, ty } => Result.ok (const_thm nm levels ty val),
                    },
            },
    }

#[partial]
def decode_decl_opaque (nm_text : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match decode_head nm_text s 2i64 {
        Result.err e => Result.err e,
        Result.ok head =>
            match decode_tail1 nm_text s 4i64 {
                Result.err e => Result.err e,
                Result.ok val =>
                    match head {
                        { nm, levels, ty } => Result.ok (const_opaque nm levels ty val),
                    },
            },
    }

/// `<tag> <name> (<levels>) <type> <kind>`.
#[partial]
def decode_decl_quot (nm_text : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match decode_head nm_text s 2i64 {
        Result.err e => Result.err e,
        Result.ok head =>
            match nth s 4i64 {
                Option.none => Result.err (decl_err nm_text "quot: missing kind"),
                Option.some k_s =>
                    match decode_quot_kind k_s {
                        Option.none => Result.err (decl_err nm_text "quot: bad kind"),
                        Option.some k =>
                            match head {
                                { nm, levels, ty } => Result.ok (const_quot nm levels ty k),
                            },
                    },
            },
    }

/// The six fields after the name: params, indices, two flags, all, ctors, then
/// the type LAST (matching `decode_head`'s "type is last" convention for the
/// kinds whose tail varies in length).
#[partial]
def decode_induct_fields (nm_text : String) (s : Sexpr) : Result DeclError InductFields :=
    match nth s 1i64 {
        Option.none => Result.err (decl_err nm_text "induct: missing name"),
        Option.some nm_s =>
            match decode_name nm_s {
                Option.none => Result.err (decl_err nm_text "induct: bad name"),
                Option.some nm => decode_induct_rest nm_text s nm,
            },
    }

#[partial]
def decode_induct_rest (nm_text : String) (s : Sexpr) (nm : Name) : Result DeclError InductFields :=
    match nth s 2i64 {
        Option.none => Result.err (decl_err nm_text "induct: missing level parameters"),
        Option.some levels_s =>
            match decode_names levels_s {
                Option.none => Result.err (decl_err nm_text "induct: bad level parameters"),
                Option.some levels => decode_induct_params nm_text s nm levels,
            },
    }

def decode_induct_params (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) : Result DeclError InductFields
    :=
    match nth s 3i64 {
        Option.none => Result.err (decl_err nm_text "induct: missing params"),
        Option.some params_s =>
            match nth s 4i64 {
                Option.none => Result.err (decl_err nm_text "induct: missing indices"),
                Option.some indices_s =>
                    match decode_nat params_s {
                        Option.none => Result.err (decl_err nm_text "induct: bad params"),
                        Option.some nparams =>
                            match decode_nat indices_s {
                                Option.none => Result.err (decl_err nm_text "induct: bad indices"),
                                Option.some nindices =>
                                    decode_induct_rest2 nm_text s nm levels nparams nindices,
                            },
                    },
            },
    }

#[partial]
def decode_induct_rest2 (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (nparams : I64) (nindices : I64)
    : Result DeclError InductFields :=
    match nth s 5i64 {
        Option.none => Result.err (decl_err nm_text "induct: missing rec flag"),
        Option.some rec_s =>
            match nth s 6i64 {
                Option.none => Result.err (decl_err nm_text "induct: missing refl flag"),
                Option.some refl_s =>
                    match decode_bool rec_s {
                        Option.none => Result.err (decl_err nm_text "induct: bad rec flag"),
                        Option.some is_rec =>
                            match decode_bool refl_s {
                                Option.none => Result.err (decl_err nm_text "induct: bad refl flag"),
                                Option.some is_refl =>
                                    decode_induct_rest3 nm_text s nm levels nparams nindices is_rec is_refl,
                            },
                    },
            },
    }

#[partial]
def decode_induct_rest3 (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (nparams : I64) (nindices : I64)
    (is_rec : Bool) (is_refl : Bool) : Result DeclError InductFields :=
    match nth s 7i64 {
        Option.none => Result.err (decl_err nm_text "induct: missing all"),
        Option.some all_s =>
            match nth s 8i64 {
                Option.none => Result.err (decl_err nm_text "induct: missing ctors"),
                Option.some ctors_s =>
                    match decode_names all_s {
                        Option.none => Result.err (decl_err nm_text "induct: bad all"),
                        Option.some all =>
                            match decode_names ctors_s {
                                Option.none => Result.err (decl_err nm_text "induct: bad ctors"),
                                Option.some ctors =>
                                    match decode_tail1 nm_text s 9i64 {
                                        Result.err e => Result.err e,
                                        Result.ok ty =>
                                            Result.ok
                                                { nm := nm,
                                                    levels := levels,
                                                    nparams := nparams,
                                                    nindices := nindices,
                                                        is_rec := is_rec,
                                                        is_refl := is_refl,
                                                        all := all,
                                                        ctors := ctors,
                                                        ty := ty },
                                    },
                            },
                    },
            },
    }

/// `<tag> <name> <induct> <cidx> <numParams> <numFields> <type>`.
#[partial]
def decode_ctor_fields (nm_text : String) (s : Sexpr) : Result DeclError CtorAllFields :=
    match nth s 1i64 {
        Option.none => Result.err (decl_err nm_text "ctor: missing name"),
        Option.some nm_s =>
            match decode_name nm_s {
                Option.none => Result.err (decl_err nm_text "ctor: bad name"),
                Option.some nm => decode_ctor_rest1 nm_text s nm,
            },
    }

#[partial]
def decode_ctor_rest1 (nm_text : String) (s : Sexpr) (nm : Name) : Result DeclError CtorAllFields :=
    match nth s 2i64 {
        Option.none => Result.err (decl_err nm_text "ctor: missing level parameters"),
        Option.some levels_s =>
            match decode_names levels_s {
                Option.none => Result.err (decl_err nm_text "ctor: bad level parameters"),
                Option.some levels => decode_ctor_levels nm_text s nm levels,
            },
    }

def decode_ctor_levels (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) : Result DeclError CtorAllFields
    :=
    match nth s 3i64 {
        Option.none => Result.err (decl_err nm_text "ctor: missing induct"),
        Option.some ind_s =>
            match decode_name ind_s {
                Option.none => Result.err (decl_err nm_text "ctor: bad induct"),
                Option.some induct => decode_ctor_rest2 nm_text s nm levels induct,
            },
    }

#[partial]
def decode_ctor_rest2 (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (induct : Name) : Result DeclError
    CtorAllFields :=
    match nth s 4i64 {
        Option.none => Result.err (decl_err nm_text "ctor: missing cidx"),
        Option.some cidx_s =>
            match nth s 5i64 {
                Option.none => Result.err (decl_err nm_text "ctor: missing numParams"),
                Option.some np_s =>
                    match nth s 6i64 {
                        Option.none => Result.err (decl_err nm_text "ctor: missing numFields"),
                        Option.some nf_s =>
                            match decode_nat cidx_s {
                                Option.none => Result.err (decl_err nm_text "ctor: bad cidx"),
                                Option.some cidx =>
                                    match decode_nat np_s {
                                        Option.none => Result.err (decl_err nm_text "ctor: bad numParams"),
                                        Option.some nparams =>
                                            match decode_nat nf_s {
                                                Option.none => Result.err (decl_err nm_text "ctor: bad numFields"),
                                                Option.some nfields =>
                                                    decode_ctor_rest3 nm_text s nm levels induct cidx nparams nfields,
                                            },
                                    },
                            },
                    },
            },
    }

#[partial]
def decode_ctor_rest3 (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (induct : Name) (cidx : I64)
    (nparams : I64) (nfields : I64) : Result DeclError CtorAllFields :=
    match decode_tail1 nm_text s 7i64 {
        Result.err e => Result.err e,
        Result.ok ty =>
            Result.ok
                { nm := nm,
                    induct := induct,
                    levels := levels,
                    cidx := cidx,
                    nparams := nparams,
                    nfields := nfields,
                    ty := ty },
    }

/// `<tag> <name> (<levels>) <numParams> (<indices>) (<motives>) (<minors)>
/// <isK> (<all>) (<rules>) <type>`.
#[partial]
def decode_rec_fields (nm_text : String) (s : Sexpr) : Result DeclError RecAllFields :=
    match nth s 1i64 {
        Option.none => Result.err (decl_err nm_text "rec: missing name"),
        Option.some nm_s =>
            match decode_name nm_s {
                Option.none => Result.err (decl_err nm_text "rec: bad name"),
                Option.some nm => decode_rec_levels nm_text s nm,
            },
    }

/// The universe parameters, then the parameter count.
#[partial]
def decode_rec_levels (nm_text : String) (s : Sexpr) (nm : Name) : Result DeclError RecAllFields :=
    match nth s 2i64 {
        Option.none => Result.err (decl_err nm_text "rec: missing level parameters"),
        Option.some levels_s =>
            match decode_names levels_s {
                Option.none => Result.err (decl_err nm_text "rec: bad level parameters"),
                Option.some levels => decode_rec_params nm_text s nm levels,
            },
    }

#[partial]
def decode_rec_params (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) : Result DeclError RecAllFields :=
    match nth s 3i64 {
        Option.none => Result.err (decl_err nm_text "rec: missing params"),
        Option.some np_s =>
            match decode_nat np_s {
                Option.none => Result.err (decl_err nm_text "rec: bad params"),
                Option.some nparams => decode_rec_indices nm_text s nm levels nparams,
            },
    }

#[partial]
def decode_rec_indices (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (nparams : I64) : Result
    DeclError RecAllFields :=
    match nth s 4i64 {
        Option.none => Result.err (decl_err nm_text "rec: missing indices"),
        Option.some nd_s =>
            match decode_nat nd_s {
                Option.none => Result.err (decl_err nm_text "rec: bad indices"),
                Option.some nindices => decode_rec_motives nm_text s nm levels nparams nindices,
            },
    }

#[partial]
def decode_rec_motives (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (nparams : I64) (nindices : I64)
    : Result DeclError RecAllFields :=
    match nth s 5i64 {
        Option.none => Result.err (decl_err nm_text "rec: missing motives"),
        Option.some mo_s =>
            match decode_nat mo_s {
                Option.none => Result.err (decl_err nm_text "rec: bad motives"),
                Option.some nmotives => decode_rec_minors nm_text s nm levels nparams nindices nmotives,
            },
    }

#[partial]
def decode_rec_minors (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (nparams : I64) (nindices : I64)
    (nmotives : I64) : Result DeclError RecAllFields :=
    match nth s 6i64 {
        Option.none => Result.err (decl_err nm_text "rec: missing minors"),
        Option.some mi_s =>
            match decode_nat mi_s {
                Option.none => Result.err (decl_err nm_text "rec: bad minors"),
                Option.some nminors => decode_rec_isk nm_text s nm levels nparams nindices nmotives nminors,
            },
    }

#[partial]
def decode_rec_isk (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (nparams : I64) (nindices : I64)
    (nmotives : I64) (nminors : I64) : Result DeclError RecAllFields :=
    match nth s 7i64 {
        Option.none => Result.err (decl_err nm_text "rec: missing isK"),
        Option.some k_s =>
            match decode_bool k_s {
                Option.none => Result.err (decl_err nm_text "rec: bad isK"),
                Option.some is_k => decode_rec_all nm_text s nm levels nparams nindices nmotives nminors is_k,
            },
    }

#[partial]
def decode_rec_all (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (nparams : I64) (nindices : I64)
    (nmotives : I64) (nminors : I64) (is_k : Bool) : Result DeclError RecAllFields :=
    match nth s 8i64 {
        Option.none => Result.err (decl_err nm_text "rec: missing all"),
        Option.some all_s =>
            match decode_names all_s {
                Option.none => Result.err (decl_err nm_text "rec: bad all"),
                Option.some all => decode_rec_rules nm_text s nm levels nparams nindices nmotives nminors is_k all,
            },
    }

#[partial]
def decode_rec_rules (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (nparams : I64) (nindices : I64)
    (nmotives : I64) (nminors : I64) (is_k : Bool) (all : List Name) : Result DeclError RecAllFields :=
    match nth s 9i64 {
        Option.none => Result.err (decl_err nm_text "rec: missing rules"),
        Option.some rules_s =>
            match decode_rules rules_s {
                Option.none => Result.err (decl_err nm_text "rec: bad rules"),
                Option.some rules => decode_rec_ty nm_text s nm levels nparams nindices nmotives nminors is_k all rules,
            },
    }

#[partial]
def decode_rec_ty (nm_text : String) (s : Sexpr) (nm : Name) (levels : List Name) (nparams : I64) (nindices : I64)
    (nmotives : I64) (nminors : I64) (is_k : Bool) (all : List Name) (rules : List RecursorRule) : Result DeclError
    RecAllFields :=
    match decode_tail1 nm_text s 10i64 {
        Result.err e => Result.err e,
        Result.ok ty =>
            Result.ok
                { nm := nm,
                    levels := levels,
                    nparams := nparams,
                    nindices := nindices,
                    nmotives := nmotives,
                    nminors := nminors,
                    is_k := is_k,
                    all := all,
                    rules := rules,
                    ty := ty },
    }

/// `<tag> <name> (<params>) (<indices>) <rec?> <refl?> (<all>) (<ctors>) <type>`.
#[partial]
def decode_decl_induct (nm_text : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match decode_induct_fields nm_text s {
        Result.err e => Result.err e,
        Result.ok f =>
            match f {
                { nm, levels, nparams, nindices, is_rec, is_refl, all, ctors, ty } =>
                    Result.ok (const_induct
                        (InductiveVal.mk nm levels ty all ctors nparams nindices is_rec is_refl)),
            },
    }

/// `<tag> <name> <induct> <cidx> <numParams> <numFields> <type>`.
#[partial]
def decode_decl_ctor (nm_text : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match decode_ctor_fields nm_text s {
        Result.err e => Result.err e,
        Result.ok f =>
            match f {
                { nm, levels, induct, cidx, nparams, nfields, ty } =>
                    Result.ok (const_ctor
                        (ConstructorVal.mk nm levels ty induct cidx nparams nfields)),
            },
    }

/// `<tag> <name> <numParams> (<indices>) (<motives>) (<minors>) <isK>
/// (<all>) (<rules>) <type>`.
#[partial]
def decode_decl_rec (nm_text : String) (s : Sexpr) : Result DeclError ConstantInfo :=
    match decode_rec_fields nm_text s {
        Result.err e => Result.err e,
        Result.ok f =>
            match f {
                { nm, levels, nparams, nindices, nmotives, nminors, is_k, all, rules, ty, .. } =>
                    Result.ok (const_rec
                        (RecursorVal.mk nm levels ty all nparams nindices nmotives nminors rules is_k)),
            },
    }

/// One recursor rule: `(rule <ctor> <nfields> <rhs>)`./// One recursor rule: `(rule <ctor> <nfields> <rhs>)`.
#[partial]
pub def decode_rule (s : Sexpr) : Option (RecursorRule) :=
    match nth s 1i64 {
        Option.none => Option.none,
        Option.some ctor_s =>
            match nth s 2i64 {
                Option.none => Option.none,
                Option.some nf_s =>
                    match nth s 3i64 {
                        Option.none => Option.none,
                        Option.some rhs_s =>
                            match decode_name ctor_s {
                                Option.none => Option.none,
                                Option.some ctor =>
                                    match decode_nat nf_s {
                                        Option.none => Option.none,
                                        Option.some nf =>
                                            match decode_expr rhs_s {
                                                Option.none => Option.none,
                                                Option.some rhs =>
                                                    Option.some
                                                        { ctor := ctor, nfields := nf, rhs := rhs },
                                            },
                                    },
                            },
                    },
            },
    }

#[partial]
pub def decode_rules (s : Sexpr) : Option (List RecursorRule) :=
    match list_items s {
        Option.none => Option.none,
        Option.some items => decode_rules_go items List.empty,
    }

#[partial]
def decode_rules_go (items : List Sexpr) (acc : List RecursorRule) : Option (List RecursorRule) :=
    match items {
        List.empty => Option.some (List.reverse acc),
        List.cons head rest =>
            match decode_rule head {
                Option.none => Option.none,
                Option.some r => decode_rules_go rest (List.cons r acc),
            },
    }

pub def encode_rule (r : RecursorRule) : Sexpr :=
    sx_list (List.cons (sx_atom "rule")
        (List.cons (encode_name r.ctor)
            (List.cons (sx_atom (I64.to_string r.nfields))
                (List.cons (encode_expr r.rhs) List.empty))))

pub def sexpr_node (t : String) (args : List Sexpr) : Sexpr :=
    sx_list (List.cons (sx_atom t) args)

pub def encode_levels (ls : List Level) : List Sexpr :=
    match ls {
        List.empty => List.empty,
        List.cons l rest => List.cons (encode_level l) (encode_levels rest),
    }

pub def encode_names (ns : List Name) : List Sexpr :=
    match ns {
        List.empty => List.empty,
        List.cons n rest => List.cons (encode_name n) (encode_names rest),
    }

pub def encode_binder_pair (nm : Name) (info : BinderInfo) : Sexpr :=
    sx_list (List.cons (encode_name nm) (List.cons (encode_binder_info info) List.empty))

def encode_literal (l : Literal) : Sexpr :=
    match l {
        literal_nat d => sexpr_node "lit" (List.cons (sx_atom "nat") (List.cons (sx_quoted d) List.empty)),
        literal_str t => sexpr_node "lit" (List.cons (sx_atom "str") (List.cons (sx_quoted t) List.empty)),
    }

pub def encode_rules (rs : List RecursorRule) : List Sexpr :=
    match rs {
        List.empty => List.empty,
        List.cons r rest => List.cons (encode_rule r) (encode_rules rest),
    }

pub def encode_rule (r : RecursorRule) : Sexpr :=
    sexpr_node "rule"
        (List.cons (encode_name (RecursorRule.ctor_of r))
            (List.cons (sx_atom (I64.to_string (RecursorRule.nfields_of r)))
                (List.cons (encode_expr (RecursorRule.rhs_of r)) List.empty)))

#[terminating]
pub def encode_expr (e : Expr) : Sexpr :=
    match e {
        expr_var i => sexpr_node "var" (List.cons (sx_atom (I64.to_string i)) List.empty),
        expr_sort u => sexpr_node "sort" (List.cons (encode_level u) List.empty),
        expr_const nm levels =>
            sexpr_node "const" (List.cons (encode_name nm) (List.cons (sx_list (encode_levels levels)) List.empty)),
        expr_app f a => sexpr_node "app" (List.cons (encode_expr f) (List.cons (encode_expr a) List.empty)),
        expr_lam nm info ty body => encode_binder "lam" nm info ty body,
        expr_forall nm info ty body => encode_binder "forall" nm info ty body,
        expr_let nm ty val body =>
            sexpr_node "let"
                (List.cons (encode_name nm)
                    (List.cons (encode_expr ty)
                        (List.cons (encode_expr val) (List.cons (encode_expr body) List.empty)))),
        expr_lit l => encode_literal l,
        expr_proj nm idx sc =>
            sexpr_node "proj"
                (List.cons (encode_name nm)
                    (List.cons (sx_atom (I64.to_string idx)) (List.cons (encode_expr sc) List.empty))),
    }

#[terminating]
def encode_binder (t : String) (nm : Name) (info : BinderInfo) (ty : Expr) (body : Expr) : Sexpr :=
    sexpr_node t
        (List.cons (encode_binder_pair nm info)
            (List.cons (encode_expr ty) (List.cons (encode_expr body) List.empty)))

def encode_head_decl (t : String) (nm : Name) (levels : List Name) (ty : Expr) (extra : List Sexpr) : Sexpr :=
    sexpr_node t
        (List.cons (encode_name nm)
            (List.cons (sx_list (encode_names levels))
                (List.cons (encode_expr ty) extra)))

pub def encode_decl (d : ConstantInfo) : Sexpr :=
    match d {
        const_axiom nm levels ty => encode_head_decl "axiom" nm levels ty List.empty,
        const_def nm levels ty val hints =>
            encode_head_decl "def" nm levels ty
                (List.cons (encode_expr val) (List.cons (encode_hints hints) List.empty)),
        const_thm nm levels ty val =>
            encode_head_decl "thm" nm levels ty (List.cons (encode_expr val) List.empty),
        const_opaque nm levels ty val =>
            encode_head_decl "opaque" nm levels ty (List.cons (encode_expr val) List.empty),
        const_quot nm levels ty kind =>
            encode_head_decl "quot" nm levels ty (List.cons (encode_quot_kind kind) List.empty),
        const_induct v => encode_induct v,
        const_ctor v => encode_ctor v,
        const_rec v => encode_rec v,
    }

/// Render an inductive's declaration.
#[partial]
def encode_induct (v : InductiveVal) : Sexpr :=
    let args : List Sexpr :=
        List.cons (encode_name (InductiveVal.name_of v))
            (List.cons (sx_list (encode_names (InductiveVal.levels_of v)))
                (List.cons (sx_atom (I64.to_string (InductiveVal.num_params_of v)))
                    (List.cons (sx_atom (I64.to_string (InductiveVal.num_indices_of v)))
                        (List.cons (encode_bool (InductiveVal.is_rec_of v))
                            (List.cons (encode_bool (InductiveVal.is_reflexive_of v))
                                (List.cons (sx_list (encode_names (InductiveVal.all_of v)))
                                    (List.cons (sx_list (encode_names (InductiveVal.ctors_of v)))
                                        (List.cons (encode_expr (InductiveVal.ty_of v)) List.empty)))))))) in
    sexpr_node "induct" args

/// Render a constructor's declaration.
#[partial]
def encode_ctor (v : ConstructorVal) : Sexpr :=
    let args : List Sexpr :=
        List.cons (encode_name (ConstructorVal.name_of v))
            (List.cons (sx_list (encode_names (ConstructorVal.levels_of v)))
                (List.cons (encode_name (ConstructorVal.induct_of v))
                    (List.cons (sx_atom (I64.to_string (ConstructorVal.cidx_of v)))
                        (List.cons (sx_atom (I64.to_string (ConstructorVal.num_params_of v)))
                            (List.cons (sx_atom (I64.to_string (ConstructorVal.num_fields_of v)))
                                (List.cons (encode_expr (ConstructorVal.ty_of v)) List.empty)))))) in
    sexpr_node "ctor" args

/// Render a recursor's declaration.
#[partial]
def encode_rec (v : RecursorVal) : Sexpr :=
    let args : List Sexpr :=
        List.cons (encode_name (RecursorVal.name_of v))
            (List.cons (sx_list (encode_names (RecursorVal.levels_of v)))
                (List.cons (sx_atom (I64.to_string (RecursorVal.num_params_of v)))
                    (List.cons (sx_atom (I64.to_string (RecursorVal.num_indices_of v)))
                        (List.cons (sx_atom (I64.to_string (RecursorVal.num_motives_of v)))
                            (List.cons (sx_atom (I64.to_string (RecursorVal.num_minors_of v)))
                                (List.cons (encode_bool (RecursorVal.is_k_of v))
                                    (List.cons (sx_list (encode_names (RecursorVal.all_of v)))
                                        (List.cons (sx_list (encode_rules (RecursorVal.rules_of v)))
                                            (List.cons (encode_expr (RecursorVal.ty_of v)) List.empty))))))))) in
    sexpr_node "rec" args
