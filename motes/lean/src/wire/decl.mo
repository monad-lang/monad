/// The wire format's DECLARATION layer: one `lean4export` line into a
/// `ConstantInfo`.
///
/// ## One line, one declaration
///
/// A declaration line carries NO interning index -- it names its `type`,
/// `value`, `all`, `levelParams` and so on by index into the tables
/// `wire/parse.mo` maintained. So this module is pure translation: it reads
/// fields, looks indices up, and builds the `kernel/env.mo` value. It never
/// touches a table itself.
///
/// ## The nine shapes
///
///     {"axiom":  {name, levelParams, type, isUnsafe}}
///     {"def":    {name, levelParams, type, value, hints, safety, all}}
///     {"thm":    {name, levelParams, type, value, all}}
///     {"opaque": {name, levelParams, type, value, isUnsafe, all}}
///     {"quot":   {name, levelParams, type, kind}}
///     {"inductive": {types: [...], ctors: [...], recs: [...]}}
///
/// `inductive` is the odd one: it declares a whole mutual block at once, so it
/// yields a LIST of `ConstantInfo` (the type formers, then their constructors,
/// then their recursors). That ordering matters -- a recursor's type mentions
/// its constructors -- and it is the order a checker wants to add them in.
///
/// ## What is parsed for SHAPE and then dropped, and why that is safe
///
///   * `isUnsafe` -- a Lean safety marker. The kernel is the checker, not the
///     safety auditor; nothing in typing reads it.
///   * `safety` -- same (`"safe"` throughout the corpus).
///   * `all` on a `def`/`thm`/`opaque` -- the mutual block. These three shapes
///     never form one (Lean only mutualises inductives and their recursors), so
///     the field is one-element and carries no information.
///
/// ## What is parsed and KEPT, because the `bugs/` corpus lies about it
///
/// `k`, `numParams`, `numIndices`, `numMotives`, `numMinors`, each rule's
/// `nfields`/`ctor`, `cidx`, `numFields`, `all`, `numNested`, `isRec`,
/// `isReflexive`. The decoder carries every one through UNCHANGED -- it never
/// reconciles two that disagree, because the disagreement is the evidence
/// `bugs/rec-k-lie`, `bugs/rec-missing-ih`, `bugs/orphan-ctor` and
/// `bugs/inductive-forged-all` supply. Repairing one here would make those
/// tests pass for the wrong reason.
///
/// Depends on `wire/parse.mo` and the kernel types.
use json::json {Json, Json.object_get, Json.get_str}
use std::map {BTreeMap}
use std::list {}
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::expr {Expr}
use lib::kernel::env {
    ConstantInfo, ReducibilityHints, RecursorRule, RecursorVal, InductiveVal,
    ConstructorVal, QuotKind, RecursorRule.mk, InductiveVal.mk,
    ConstructorVal.mk, RecursorVal.mk
}
use lib::wire::lex {WireError, shape}
use lib::wire::parse {
    Tables, field, field_i64, field_str, field_bool, field_indices, field_objects,
    object_of, name_at, expr_at, names_at
}

/// Which declaration shape a line carries. `none` = not a declaration at all
/// (a name/level/expr line, or the `meta` header).
pub type DeclKind {
    decl_axiom,
    decl_def,
    decl_thm,
    decl_opaque,
    decl_quot,
    decl_inductive,
    decl_none,
}

/// Classify a line by its declaration key. Order is fixed and exhaustive over
/// the format; `decl_none` is the fall-through, which the caller uses to decide
/// the line was a name/level/expr instead.
pub def kind_of (o : BTreeMap String Json) : DeclKind :=
    match (Json.object_get "axiom" o) {
        Option.some _ => decl_axiom,
        Option.none => kind_no_axiom o,
    }

def kind_no_axiom (o : BTreeMap String Json) : DeclKind :=
    match (Json.object_get "def" o) {
        Option.some _ => decl_def,
        Option.none => kind_no_def o,
    }

def kind_no_def (o : BTreeMap String Json) : DeclKind :=
    match (Json.object_get "thm" o) {
        Option.some _ => decl_thm,
        Option.none => kind_no_thm o,
    }

def kind_no_thm (o : BTreeMap String Json) : DeclKind :=
    match (Json.object_get "opaque" o) {
        Option.some _ => decl_opaque,
        Option.none => kind_no_opaque o,
    }

def kind_no_opaque (o : BTreeMap String Json) : DeclKind :=
    match (Json.object_get "quot" o) {
        Option.some _ => decl_quot,
        Option.none => kind_no_quot o,
    }

def kind_no_quot (o : BTreeMap String Json) : DeclKind :=
    match (Json.object_get "inductive" o) {
        Option.some _ => decl_inductive,
        Option.none => decl_none,
    }

/// Decode a line's declaration. `Result WireError (List ConstantInfo)` because
/// `inductive` yields several; every other shape yields exactly one.
///
/// An empty list with no error means "this line was not a declaration", which
/// the replay driver treats as a name/level/expr line.
pub def decode_decl_json (o : BTreeMap String Json) (t : Tables) : Result WireError (List ConstantInfo) :=
    match kind_of o {
        decl_axiom => one (decode_axiom o t),
        decl_def => one (decode_def o t),
        decl_thm => one (decode_thm o t),
        decl_opaque => one (decode_opaque o t),
        decl_quot => one (decode_quot o t),
        decl_inductive => decode_inductive o t,
        decl_none => Result.ok List.empty,
    }

def one (r : Result WireError ConstantInfo) : Result WireError (List ConstantInfo) :=
    match r {
        Result.err e => Result.err e,
        Result.ok d => Result.ok (List.cons d List.empty),
    }

/// A declaration's own JSON body (the object under its kind key).
def body_of (o : BTreeMap String Json) (key : String) : Result WireError (BTreeMap String Json) := do {
    let v <- field o key;
    object_of key v
}

/// `name` + `levelParams` + `type`: the trio every declaration shape shares.
///
/// A struct, not a nested `Pair`: a declaration has three fields and unwrapping
/// `Pair Name (Pair (List Name) Expr)` at six call sites is six chances to
/// transpose levels and type.
pub struct DeclHead {
    head_name : Name,
    head_levels : List Name,
    head_type : Expr,
}

pub def head_of (body : BTreeMap String Json) (t : Tables) : Result WireError DeclHead := do {
    let ni <- field_i64 body "name";
    let lp <- field_indices body "levelParams";
    let ti <- field_i64 body "type";
    let nm <- name_at ni t;
    let levels <- names_at lp t List.empty;
    let ty <- expr_at ti t;
    return { head_name := nm, head_levels := levels, head_type := ty }
}

def decode_axiom (o : BTreeMap String Json) (t : Tables) : Result WireError ConstantInfo := do {
    let body <- body_of o "axiom";
    let h <- head_of body t;
    return const_axiom h.head_name h.head_levels h.head_type
}

def decode_def (o : BTreeMap String Json) (t : Tables) : Result WireError ConstantInfo := do {
    let body <- body_of o "def";
    let h <- head_of body t;
    let vi <- field_i64 body "value";
    let val <- expr_at vi t;
    let hints <- hints_of body;
    let _safety <- field_str body "safety";
    let _all <- field_indices body "all";
    return const_def h.head_name h.head_levels h.head_type val hints
}

/// `hints` is `"abbrev"`, `"opaque"`, or `{"regular": N}`. Measured over the
/// corpus: all three occur, and `regular` carries arities from 1 to 1023.
def hints_of (body : BTreeMap String Json) : Result WireError ReducibilityHints := do {
    let v <- field body "hints";
    match (Json.get_str v) {
        Result.ok str =>
            if String.beq str "abbrev" then Result.ok hints_abbrev
            else if String.beq str "opaque" then Result.ok hints_opaque
            else Result.err (shape (String.concat "unknown hints " str)),
        Result.err _ => hints_regular_of v,
    }
}

def hints_regular_of (v : Json) : Result WireError ReducibilityHints := do {
    let body <- object_of "hints" v;
    let n <- field_i64 body "regular";
    return hints_regular (Option.some n)
}

def decode_thm (o : BTreeMap String Json) (t : Tables) : Result WireError ConstantInfo := do {
    let body <- body_of o "thm";
    let h <- head_of body t;
    let vi <- field_i64 body "value";
    let val <- expr_at vi t;
    let _all <- field_indices body "all";
    return const_thm h.head_name h.head_levels h.head_type val
}

// ─── Inductive blocks ────────────────────────────────────────────────

/// One `inductive` line: types, then constructors, then recursors.
///
/// The three groups are decoded SEPARATELY and concatenated in kernel order
/// rather than interleaved per type, because a recursor's type refers to its
/// constructors and a constructor's `induct` to its type former: adding them in
/// this order means every reference is already present.
def decode_opaque (o : BTreeMap String Json) (t : Tables) : Result WireError ConstantInfo := do {
    let body <- body_of o "opaque";
    let h <- head_of body t;
    let vi <- field_i64 body "value";
    let val <- expr_at vi t;
    let _unsafe <- field_bool body "isUnsafe";
    let _all <- field_indices body "all";
    return const_opaque h.head_name h.head_levels h.head_type val
}

def decode_quot (o : BTreeMap String Json) (t : Tables) : Result WireError ConstantInfo := do {
    let body <- body_of o "quot";
    let h <- head_of body t;
    let k <- quot_kind_of body;
    return const_quot h.head_name h.head_levels h.head_type k
}

/// The four quotient primitives, spelled as the exporter spells them.
def quot_kind_of (body : BTreeMap String Json) : Result WireError QuotKind := do {
    let str <- field_str body "kind";
    if String.beq str "type" then return quot_type
    else if String.beq str "ctor" then return quot_ctor
    else if String.beq str "lift" then return quot_lift
    else if String.beq str "ind" then return quot_ind
    else Result.err (shape (String.concat "unknown quot kind " str))
}

def decode_inductive (o : BTreeMap String Json) (t : Tables) : Result WireError (List ConstantInfo) := do {
    let body <- body_of o "inductive";
    let type_bodies <- field_objects body "types";
    let ctor_bodies <- field_objects body "ctors";
    let rec_bodies <- field_objects body "recs";
    let types <- decode_types type_bodies t List.empty;
    let ctors <- decode_ctors ctor_bodies t List.empty;
    let recs <- decode_recs rec_bodies t List.empty;
    return List.append types (List.append ctors recs)
}

def decode_types (bodies : List (BTreeMap String Json)) (t : Tables) (acc : List ConstantInfo) : Result WireError
    (List ConstantInfo) :=
    match bodies {
        List.empty => Result.ok (List.reverse acc),
        List.cons b rest => do {
            let d <- decode_induct_type b t;
            decode_types rest t (List.cons d acc)
        },
    }

def decode_ctors (bodies : List (BTreeMap String Json)) (t : Tables) (acc : List ConstantInfo) : Result WireError
    (List ConstantInfo) :=
    match bodies {
        List.empty => Result.ok (List.reverse acc),
        List.cons b rest => do {
            let d <- decode_ctor b t;
            decode_ctors rest t (List.cons d acc)
        },
    }

def decode_recs (bodies : List (BTreeMap String Json)) (t : Tables) (acc : List ConstantInfo) : Result WireError
    (List ConstantInfo) :=
    match bodies {
        List.empty => Result.ok (List.reverse acc),
        List.cons b rest => do {
            let d <- decode_rec b t;
            decode_recs rest t (List.cons d acc)
        },
    }

/// A `types` entry. `ctors` and `all` are index lists into the NAME table.
/// `numParams`/`numIndices`/`isRec`/`isReflexive` are carried through as the
/// export states them -- see the module header on why they are not reconciled.
def decode_induct_type (b : BTreeMap String Json) (t : Tables) : Result WireError ConstantInfo := do {
    let ni <- field_i64 b "name";
    let lp <- field_indices b "levelParams";
    let ti <- field_i64 b "type";
    let all <- field_indices b "all";
    let ctors <- field_indices b "ctors";
    let np <- field_i64 b "numParams";
    let nidx <- field_i64 b "numIndices";
    let is_rec <- field_bool b "isRec";
    let is_refl <- field_bool b "isReflexive";
    let _nested <- field_i64 b "numNested";
    let nm <- name_at ni t;
    let levels <- names_at lp t List.empty;
    let ty <- expr_at ti t;
    let all_names <- names_at all t List.empty;
    let ctor_names <- names_at ctors t List.empty;
    let v : InductiveVal := InductiveVal.mk nm levels ty all_names ctor_names np nidx is_rec is_refl;
    return const_induct v
}

/// A `ctors` entry. `cidx` is the position in the parent's `ctors`, and it is
/// what ι uses to decide which constructor a scrutinee is -- so it is carried
/// through verbatim.
def decode_ctor (b : BTreeMap String Json) (t : Tables) : Result WireError ConstantInfo := do {
    let ni <- field_i64 b "name";
    let lp <- field_indices b "levelParams";
    let ti <- field_i64 b "type";
    let ii <- field_i64 b "induct";
    let cidx <- field_i64 b "cidx";
    let np <- field_i64 b "numParams";
    let nf <- field_i64 b "numFields";
    let _unsafe <- field_bool b "isUnsafe";
    let nm <- name_at ni t;
    let levels <- names_at lp t List.empty;
    let ty <- expr_at ti t;
    let induct <- name_at ii t;
    let v : ConstructorVal := ConstructorVal.mk nm levels ty induct cidx np nf;
    return const_ctor v
}

/// A `recs` entry: the recursor's shape plus its ι rules.
def decode_rec (b : BTreeMap String Json) (t : Tables) : Result WireError ConstantInfo := do {
    let ni <- field_i64 b "name";
    let lp <- field_indices b "levelParams";
    let ti <- field_i64 b "type";
    let all <- field_indices b "all";
    let np <- field_i64 b "numParams";
    let nidx <- field_i64 b "numIndices";
    let nmo <- field_i64 b "numMotives";
    let nmi <- field_i64 b "numMinors";
    let k <- field_bool b "k";
    let _unsafe <- field_bool b "isUnsafe";
    let rule_bodies <- field_objects b "rules";
    let nm <- name_at ni t;
    let levels <- names_at lp t List.empty;
    let ty <- expr_at ti t;
    let all_names <- names_at all t List.empty;
    let rules <- decode_rules rule_bodies t List.empty;
    let v : RecursorVal := RecursorVal.mk nm levels ty all_names np nidx nmo nmi rules k;
    return const_rec v
}

def decode_rules (bodies : List (BTreeMap String Json)) (t : Tables) (acc : List RecursorRule) : Result WireError
    (List RecursorRule) :=
    match bodies {
        List.empty => Result.ok (List.reverse acc),
        List.cons b rest => do {
            let r <- decode_rule b t;
            decode_rules rest t (List.cons r acc)
        },
    }

/// One ι rule: which constructor, how many fields it contributes to the right
/// hand side, and the right hand side itself.
def decode_rule (b : BTreeMap String Json) (t : Tables) : Result WireError RecursorRule := do {
    let ci <- field_i64 b "ctor";
    let nf <- field_i64 b "nfields";
    let ri <- field_i64 b "rhs";
    let ctor <- name_at ci t;
    let rhs <- expr_at ri t;
    return RecursorRule.mk ctor nf rhs
}
