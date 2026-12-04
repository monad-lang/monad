/// The wire format's SCHEMA: `lean4export` NDJSON into kernel values.
///
/// ## The three interning namespaces
///
/// `lean4export` does not inline names, levels or expressions. Every line
/// either DEFINES one entry at an index or REFERENCES entries defined earlier,
/// in three INDEPENDENT namespaces (`wire/lex.mo` has the byte-level story):
///
///     {"in":N, ...}   a Name       {"il":N, ...}   a Level
///     {"ie":N, ...}   an Expr      {"<decl>": ...} a declaration (no index)
///
/// So decoding is a SINGLE PASS, in file order, threading three tables. That is
/// what the format promises, and it is why the tables are `HashMap I64 V`:
/// a real export defines 4,596 expressions, and a list walk per reference would
/// be quadratic in the node count.
///
/// ## Index 0 is a SENTINEL in two of the three namespaces
///
/// Measured over all 9,078 lines of the arena corpus:
///
///   * `in` defines 1..793 and never 0; `il` defines 1..18 and never 0.
///     A reference to 0 is `Name.anonymous` / `Level.zero` respectively, and
///     `"pre": 0` is how every root name spells its prefix.
///   * `ie` DOES define 0 (4,596 entries, 0..4595). An expression index is
///     always a real node, and a reference to an undefined one is a corrupt
///     export, not a sentinel.
///
/// Getting that asymmetry wrong is silent: treating a `il` 0 as a missing entry
/// declines every export, and treating `ie` 0 as a sentinel accepts terms whose
/// head is `sort 0`. Both are recorded here because neither is guessable.
///
/// ## What is deliberately NOT trusted
///
/// The `bugs/` corpus forges declaration metadata -- `rec-k-lie`,
/// `rec-missing-ih`, `inductive-forged-all`, `orphan-ctor`, `const-level-arity`.
/// This decoder therefore only PARSES those claims; it never repairs them and
/// never infers one from another. The well-formedness pass is what compares
/// them against the shape they claim. A decoder that "filled in" a missing `all`
/// list would erase exactly the evidence that test supplies.
///
/// ## Shape of this module
///
/// Every decoder is a `do` block over `Result WireError a` (`Monad (Result E)`
/// lives in the prelude), because the alternative -- nested `match` per field --
/// is a dozen levels deep for a `lam`, and a mis-closed brace there is a parse
/// error a reader cannot see. Each `let x <- step` is one field; the failure
/// path is implicit.
///
/// Depends on `wire/lex.mo` and the kernel types.
use json::json {
    Json, Json.Number, Json.get_str, Json.get_array, Json.object_get,
    Json.get_num_i64, Json.get_bool, Json.get_object
}
use std::map {BTreeMap, Map}
use std::list {}
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::expr {Expr, BinderInfo, Literal}
use lib::kernel::env {
    ConstantInfo, ReducibilityHints, RecursorRule, RecursorVal, InductiveVal,
    ConstructorVal, QuotKind
}
use lib::wire::lex {WireError, shape}

/// The decode state: the three interning tables, threaded in file order.
///
/// One `struct` rather than three parameters because every decoder needs all
/// three (an `Expr` is built from names, levels and other exprs), and a
/// four-parameter recursive call is where an argument gets transposed.
pub struct Tables {
    names : BTreeMap I64 Name,
    levels : BTreeMap I64 Level,
    exprs : BTreeMap I64 Expr,
}

pub def Tables.empty : Tables :=
    { names := Map.empty, levels := Map.empty, exprs := Map.empty }

/// A missing table entry. The index is reported so a corrupt export points at
/// the exact reference rather than at the declaration that happened to contain
/// it.
def missing (what : String) (idx : I64) : WireError :=
    shape (String.concat what (String.concat " index " (String.concat (I64.to_string idx) " is not defined")))

// ─── Field access ────────────────────────────────────────────────────

/// A required field, by name. The key is echoed because a lean4export format
/// revision that renames one should say WHICH, not just "bad shape".
def field (o : BTreeMap String Json) (key : String) : Result WireError Json :=
    match (Json.object_get key o) {
        Option.none => Result.err (shape (String.concat "missing key " key)),
        Option.some v => Result.ok v,
    }

/// A required nested object, by name.
def field_obj (o : BTreeMap String Json) (key : String) : Result WireError (BTreeMap String Json) :=
    match (Json.object_get key o) {
        Option.none => Result.err (shape (String.concat "missing key " key)),
        Option.some v => object_of key v,
    }

/// A value read as an object, with `what` naming it in the error.
pub def object_of (what : String) (v : Json) : Result WireError (BTreeMap String Json) :=
    match (Json.get_object v) {
        Result.err e => Result.err (shape (String.concat what (String.concat ": " e))),
        Result.ok o => Result.ok o,
    }

/// A value read as an array, with `what` naming it in the error.
def array_of (what : String) (v : Json) : Result WireError (List Json) :=
    match (Json.get_array v) {
        Result.err e => Result.err (shape (String.concat what (String.concat ": " e))),
        Result.ok a => Result.ok a,
    }

/// A value read as a string, with `what` naming it in the error.
def str_of (what : String) (v : Json) : Result WireError String :=
    match (Json.get_str v) {
        Result.err e => Result.err (shape (String.concat what (String.concat ": " e))),
        Result.ok s => Result.ok s,
    }

def int_of (key : String) (v : Json) : Result WireError I64 :=
    match (Json.get_num_i64 (Result.ok (num_of v))) {
        Result.err e => Result.err (shape (String.concat key (String.concat ": " e))),
        Result.ok n => Result.ok n,
    }

/// `Json.get_num_i64` takes the `Result` its own reader produces, so a bare
/// number value has to be re-wrapped. Named once here rather than at each of
/// the dozen numeric fields.
def num_of (v : Json) : Json.Number :=
    match v {
        Json.num n => n,
        Json.null => Json.Number.int 0i64,
        Json.str _ => Json.Number.int 0i64,
        Json.bool _ => Json.Number.int 0i64,
        Json.array _ => Json.Number.int 0i64,
        Json.object _ => Json.Number.int 0i64,
    }

def field_i64 (o : BTreeMap String Json) (key : String) : Result WireError I64 := do {
    let v <- field o key;
    int_of key v
}

def field_str (o : BTreeMap String Json) (key : String) : Result WireError String := do {
    let v <- field o key;
    match (Json.get_str v) {
        Result.err e => Result.err (shape (String.concat key (String.concat ": " e))),
        Result.ok s => Result.ok s,
    }
}

def field_bool (o : BTreeMap String Json) (key : String) : Result WireError Bool := do {
    let v <- field o key;
    match (Json.get_bool v) {
        Result.err e => Result.err (shape (String.concat key (String.concat ": " e))),
        Result.ok b => Result.ok b,
    }
}

/// An array of indices. Used for `us`, `all`, `levelParams`, `ctors`.
def field_indices (o : BTreeMap String Json) (key : String) : Result WireError (List I64) := do {
    let v <- field o key;
    let xs <- array_of key v;
    indices_of xs List.empty
}

def indices_of (xs : List Json) (acc : List I64) : Result WireError (List I64) :=
    match xs {
        List.empty => Result.ok (List.reverse acc),
        List.cons x rest => do {
            let n <- int_of "index" x;
            indices_of rest (List.cons n acc)
        },
    }

/// An array of objects, for the `inductive` line's `types`/`ctors`/`recs`.
def field_objects (o : BTreeMap String Json) (key : String) : Result WireError (List (BTreeMap String Json)) := do {
    let v <- field o key;
    let xs <- array_of key v;
    objects_of key xs List.empty
}

def objects_of (what : String) (xs : List Json) (acc : List (BTreeMap String Json)) : Result WireError
    (List (BTreeMap String Json)) :=
    match xs {
        List.empty => Result.ok (List.reverse acc),
        List.cons x rest => do {
            let body <- object_of what x;
            objects_of what rest (List.cons body acc)
        },
    }

// ─── Names ───────────────────────────────────────────────────────────

/// `{"in":N,"str":{"pre":P,"str":S}}` or `{"in":N,"num":{"pre":P,"i":I}}`.
///
/// The prefix is an index into the SAME table (0 = `anonymous`), so the
/// "recursion" is a lookup, and the entry being defined is stored only after its
/// prefix resolves -- which the format guarantees.
pub def decode_name (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "str" o) {
        Option.some v => decode_name_str v idx t,
        Option.none =>
            match (Json.object_get "num" o) {
                Option.none => Result.err (shape "name line has neither str nor num"),
                Option.some v => decode_name_num v idx t,
            },
    }

def decode_name_str (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let body <- object_of "str" v;
    let pre <- field_i64 body "pre";
    let s <- field_str body "str";
    let pf <- name_at pre t;
    return store_name idx (Name.add_str pf s) t
}

def decode_name_num (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let body <- object_of "num" v;
    let pre <- field_i64 body "pre";
    let n <- field_i64 body "i";
    let pf <- name_at pre t;
    return store_name idx (Name.add_num pf (I64.to_u64 n)) t
}

/// A name reference: `Name.anonymous` at index 0, else the stored entry.
def name_at (idx : I64) (t : Tables) : Result WireError Name :=
    match (I64.beq idx 0i64) {
        true => Result.ok Name.anonymous,
        false =>
            match (Map.lookup idx t.names) {
                Option.none => Result.err (missing "name" idx),
                Option.some n => Result.ok n,
            },
    }

def store_name (idx : I64) (n : Name) (t : Tables) : Tables :=
    { names := Map.insert idx n t.names, levels := t.levels, exprs := t.exprs }

// ─── Levels ──────────────────────────────────────────────────────────

/// One of `succ` / `max` / `imax` / `param`.
pub def decode_level (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "succ" o) {
        Option.some v => decode_level_succ v idx t,
        Option.none => decode_level_rest o t idx,
    }

def decode_level_succ (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let inner <- int_of "succ" v;
    let l <- level_at inner t;
    return store_level idx (level_succ l) t
}

def decode_level_rest (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "param" o) {
        Option.some v => decode_level_param v idx t,
        Option.none => decode_level_binary o t idx,
    }

def decode_level_param (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let ni <- int_of "param" v;
    let n <- name_at ni t;
    return store_level idx (level_param (Name.encode n)) t
}

/// `max` and `imax`: both take `[a, b]`.
def decode_level_binary (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "max" o) {
        Option.some v => decode_level_pair v t idx true,
        Option.none =>
            match (Json.object_get "imax" o) {
                Option.none => Result.err (shape "level line has no succ/max/imax/param"),
                Option.some v => decode_level_pair v t idx false,
            },
    }

def decode_level_pair (v : Json) (t : Tables) (idx : I64) (is_max : Bool) : Result WireError Tables := do {
    let arr <- array_of "level" v;
    let pair <- indices_of arr List.empty;
    build_pair pair t idx is_max
}

/// The two-component check. Two defs, not one: Monad rejects a constructor
/// pattern NESTED inside another (`List.cons a (List.cons b List.empty)`), and
/// reports it as a parse error at the enclosing `match` -- so the pair is
/// destructured one `cons` at a time.
def build_pair (pair : List I64) (t : Tables) (idx : I64) (is_max : Bool) : Result WireError Tables :=
    match pair {
        List.cons a rest => build_pair_rest a rest t idx is_max,
        List.empty => Result.err bad_pair_shape,
    }

def build_pair_rest (a : I64) (rest : List I64) (t : Tables) (idx : I64) (is_max : Bool) : Result WireError Tables :=
    match rest {
        List.cons b tl =>
            match tl {
                List.empty => build_pair_levels a b t idx is_max,
                _ => Result.err bad_pair_shape,
            },
        List.empty => Result.err bad_pair_shape,
    }

def bad_pair_shape : WireError :=
    shape "max/imax needs exactly two components"

def build_pair_levels (a : I64) (b : I64) (t : Tables) (idx : I64) (is_max : Bool) : Result WireError Tables := do {
    let la <- level_at a t;
    let lb <- level_at b t;
    let built : Level := if is_max then level_max la lb else level_imax la lb;
    return store_level idx built t
}

/// A level reference: index 0 is `zero` (never defined), else the table.
def level_at (idx : I64) (t : Tables) : Result WireError Level :=
    match (I64.beq idx 0i64) {
        true => Result.ok level_zero,
        false =>
            match (Map.lookup idx t.levels) {
                Option.none => Result.err (missing "level" idx),
                Option.some l => Result.ok l,
            },
    }

def store_level (idx : I64) (l : Level) (t : Tables) : Tables :=
    { names := t.names, levels := Map.insert idx l t.levels, exprs := t.exprs }

/// A level-list field (`us`), from indices.
def levels_at (idxs : List I64) (t : Tables) (acc : List Level) : Result WireError (List Level) :=
    match idxs {
        List.empty => Result.ok (List.reverse acc),
        List.cons i rest => do {
            let l <- level_at i t;
            levels_at rest t (List.cons l acc)
        },
    }

/// A name-list field (`all`, `levelParams`), from indices.
def names_at (idxs : List I64) (t : Tables) (acc : List Name) : Result WireError (List Name) :=
    match idxs {
        List.empty => Result.ok (List.reverse acc),
        List.cons i rest => do {
            let n <- name_at i t;
            names_at rest t (List.cons n acc)
        },
    }

// ─── Expressions ─────────────────────────────────────────────────────

/// `{"ie":N, "<kind>": ...}` for the twelve expression kinds.
///
/// The dispatch is a chain of `Option` lookups because the kind is expressed as
/// a KEY rather than a tag, so there is nothing to match on until one is found.
/// `mdata` is the last arm: a line with no recognised kind at all is reported
/// there rather than silently dropped, since a dropped declaration is an
/// accepted export that was never checked.
pub def decode_expr (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "bvar" o) {
        Option.some v => decode_expr_bvar v idx t,
        Option.none => decode_expr_sort o t idx,
    }

def decode_expr_bvar (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let n <- int_of "bvar" v;
    return store_expr idx (expr_var n) t
}

def decode_expr_sort (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "sort" o) {
        Option.some v => decode_expr_sort_at v idx t,
        Option.none => decode_expr_literals o t idx,
    }

def decode_expr_sort_at (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let n <- int_of "sort" v;
    let l <- level_at n t;
    return store_expr idx (expr_sort l) t
}

def decode_expr_literals (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "natVal" o) {
        Option.some v => decode_nat_val v idx t,
        Option.none =>
            match (Json.object_get "strVal" o) {
                Option.some v => decode_str_val v idx t,
                Option.none => decode_expr_complex o t idx,
            },
    }

/// `{"natVal":"<decimal>"}`: an ARBITRARY-PRECISION numeral as a string.
///
/// A `U64` field would silently truncate, and a truncated literal is a WRONG
/// term rather than a slow one -- `Init` contains numerals past 2^64. The digits
/// are therefore kept verbatim, and `Literal.normalize_nat` canonicalizes them
/// for comparison.
def decode_nat_val (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let digits <- str_of "natVal" v;
    return store_expr idx (expr_lit (literal_nat digits)) t
}

/// A string literal. **`lean4export` writes it as a BARE string**, not an object:
///
///     {"ie":68278,"strVal":""}
///
/// This decoder used to require the nested form `{"strVal":{"strVal":"..."}}`,
/// and nothing ever matched it. The failure was silent in the worst way: the
/// `advance` step that stores expression definitions DISCARDS a decode error
/// (`Result.err _ => t`), so the literal was simply never stored, and the error
/// only surfaced one line later as `expr index N is not defined` when the
/// following `def`'s `value` pointed at it. That is the single cause of all 18
/// "declined" arena tests -- it just took a 6.5 M-line export and a 4 MB
/// bisected slice to see it.
///
/// Both spellings are accepted: the bare string is what upstream writes, and the
/// nested object is what an older revision (and one round-trip test) uses, so
/// accepting both cannot mis-decode either.
def decode_str_val (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let s <- str_val_of v;
    return store_expr idx (expr_lit (literal_str s)) t
}

/// The payload of a `strVal`, in either spelling.
def str_val_of (v : Json) : Result WireError String :=
    match v {
        str s => Result.ok s,
        object o =>
            match (Json.object_get "strVal" o) {
                Option.none => Result.err (shape "strVal object has no strVal key"),
                Option.some inner => str_of "strVal" inner,
            },
        _ => Result.err (shape "strVal is neither a string nor an object"),
    }

/// `const` / `app` / `lam` / `forallE` / `letE` / `proj` / `mdata`.
def decode_expr_complex (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "const" o) {
        Option.some v => decode_const v idx t,
        Option.none => decode_expr_complex_2 o t idx,
    }

def decode_expr_complex_2 (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "app" o) {
        Option.some v => decode_app v idx t,
        Option.none => decode_expr_binders o t idx,
    }

def decode_expr_binders (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "lam" o) {
        Option.some v => decode_binder true v idx t,
        Option.none =>
            match (Json.object_get "forallE" o) {
                Option.some v => decode_binder false v idx t,
                Option.none => decode_expr_tail o t idx,
            },
    }

def decode_expr_tail (o : BTreeMap String Json) (t : Tables) (idx : I64) : Result WireError Tables :=
    match (Json.object_get "letE" o) {
        Option.some v => decode_let v idx t,
        Option.none =>
            match (Json.object_get "proj" o) {
                Option.some v => decode_proj v idx t,
                Option.none => decode_mdata o idx t,
            },
    }

/// `{"mdata":{"expr":E,"data":{...}}}` -- TRANSPARENT.
///
/// The payload is source spans and attributes: no typing rule reads it, and the
/// arena's own parser drops it. A checker that rejected metadata would fail
/// every real export. The inner expression is therefore stored at THIS index,
/// which is also what makes `mdata` cost nothing downstream.
///
/// This is also the "no recognised kind" arm: reaching it without an `mdata` key
/// means the line is not an expression at all.
def decode_mdata (o : BTreeMap String Json) (idx : I64) (t : Tables) : Result WireError Tables :=
    match (Json.object_get "mdata" o) {
        Option.none => Result.err (shape "expr line has no recognised kind"),
        Option.some v => do {
            let body <- object_of "mdata" v;
            let inner <- field_i64 body "expr";
            let e <- expr_at inner t;
            return store_expr idx e t
        },
    }

def decode_const (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let body <- object_of "const" v;
    let ni <- field_i64 body "name";
    let us <- field_indices body "us";
    let n <- name_at ni t;
    let ls <- levels_at us t List.empty;
    return store_expr idx (expr_const n ls) t
}

def decode_app (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let body <- object_of "app" v;
    let fi <- field_i64 body "fn";
    let ai <- field_i64 body "arg";
    let f <- expr_at fi t;
    let a <- expr_at ai t;
    return store_expr idx (expr_app f a) t
}

/// `lam` and `forallE` share a shape: name, type, body, binderInfo.
def decode_binder (is_lam : Bool) (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let body <- object_of "binder" v;
    let ni <- field_i64 body "name";
    let ti <- field_i64 body "type";
    let bi <- field_i64 body "body";
    let info <- binder_info body;
    let nm <- name_at ni t;
    let ty <- expr_at ti t;
    let bd <- expr_at bi t;
    let built : Expr := if is_lam then expr_lam nm info ty bd else expr_forall nm info ty bd;
    return store_expr idx built t
}

/// `{"letE":{... "nondep":B}}`.
///
/// `nondep` is an ELABORATION hint: it says the body does not mention the
/// binder, so the binding can be erased at evaluation. The term itself carries
/// no flag, so it is read for shape and dropped -- see the plan's "`letE` with
/// `nondep: true` is erasable at eval".
def decode_let (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let body <- object_of "letE" v;
    let ni <- field_i64 body "name";
    let ti <- field_i64 body "type";
    let vi <- field_i64 body "value";
    let bi <- field_i64 body "body";
    let _nondep <- field_bool body "nondep";
    let nm <- name_at ni t;
    let ty <- expr_at ti t;
    let vl <- expr_at vi t;
    let bd <- expr_at bi t;
    return store_expr idx (expr_let nm ty vl bd) t
}

def decode_proj (v : Json) (idx : I64) (t : Tables) : Result WireError Tables := do {
    let body <- object_of "proj" v;
    let ni <- field_i64 body "typeName";
    let pi <- field_i64 body "idx";
    let si <- field_i64 body "struct";
    let nm <- name_at ni t;
    let sc <- expr_at si t;
    return store_expr idx (expr_proj nm pi sc) t
}

/// The four `binderInfo` spellings, as lean4export spells them.
def binder_info (o : BTreeMap String Json) : Result WireError BinderInfo := do {
    let s <- field_str o "binderInfo";
    if String.beq s "default" then return binder_default
    else if String.beq s "implicit" then return binder_implicit
    else if String.beq s "strictImplicit" then return binder_strict_implicit
    else if String.beq s "instImplicit" then return binder_inst_implicit
    else Result.err (shape (String.concat "unknown binderInfo " s))
}

/// An expression reference. Unlike `in`/`il`, index 0 is a REAL node here, so
/// there is no sentinel arm and a miss is always a corrupt export.
def expr_at (idx : I64) (t : Tables) : Result WireError Expr :=
    match (Map.lookup idx t.exprs) {
        Option.none => Result.err (missing "expr" idx),
        Option.some e => Result.ok e,
    }

def store_expr (idx : I64) (e : Expr) (t : Tables) : Tables :=
    { names := t.names, levels := t.levels, exprs := Map.insert idx e t.exprs }
