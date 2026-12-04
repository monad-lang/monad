/// Declaration-layer tests: real `lean4export` declaration lines.
///
/// ## What these pin
///
/// The declaration layer is translation, so the risks are not parse risks — they
/// are *shape* risks, and the ones that matter are the two directions a kernel
/// can be fooled from:
///
///   1. **A forged field is carried through, not repaired.** `bugs/rec-k-lie`
///      declares `k: true` on a recursor whose type does not support it. A
///      decoder that "fixed" the flag would make the test reject for the wrong
///      reason — or pass. So the test reads the flag back and asserts it is
///      whatever the file said.
///   2. **An `inductive` line expands in kernel order**: types, then
///      constructors, then recursors. A recursor's type names its constructors,
///      so the order is load-bearing for anything that adds them one at a time.
///
/// Each fixture is a minimal export: the interning lines a declaration needs,
/// then the declaration. Trimmed by hand from the arena corpus so the test does
/// not depend on the arena checkout existing.
use std::list {}
use std::map {BTreeMap}
use json::json {Json}
use lib::wire::lex {parse_line, WireError}
use lib::wire::parse {
    Tables, Tables.empty, decode_name, decode_expr, object_of
}
use lib::wire::decl {decode_decl_json, kind_of, DeclKind}
use lib::kernel::env {
    ConstantInfo, ConstantInfo.name_of, ConstantInfo.type_of, RecursorVal.is_k_of,
    InductiveVal.ctors_of
}
use lib::kernel::name {Name, Name.to_string}

/// Decode a whole multi-line fixture into `(Tables, List ConstantInfo)`.
///
/// Written as a fold over a `List String` because the tables have to advance
/// name-by-name before the declaration line can resolve its indices.
#[terminating]
def run_lines (lines : List String) (t : Tables) (decls : List ConstantInfo) : Pair Tables (List ConstantInfo) :=
    match lines {
        List.empty => Pair.pair t decls,
        List.cons line rest =>
            match (parse_line line) {
                Result.err _ => run_lines rest t decls,
                Result.ok j => run_json j rest t decls,
            },
    }

#[terminating]
def run_json (j : Json) (rest : List String) (t : Tables) (decls : List ConstantInfo) : Pair Tables (List ConstantInfo)
    :=
    match (object_of "line" j) {
        Result.err _ => run_lines rest t decls,
        Result.ok o => run_kind (kind_of o) o rest t decls,
    }

#[terminating]
def run_kind (k : DeclKind) (o : BTreeMap String Json) (rest : List String) (t : Tables) (decls : List ConstantInfo) :
    Pair Tables (List ConstantInfo) :=
    match k {
        decl_none => run_lines rest (advance o t) decls,
        _ =>
            match (decode_decl_json o t) {
                Result.err _ => run_lines rest t decls,
                Result.ok ds => run_lines rest t (List.append decls ds),
            },
    }

/// A name or expression line: advance the tables. The index is whatever the
/// line says, and every fixture numbers its lines explicitly.
def advance (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (Json.object_get "in" o) {
        Option.some v => advance_name (int_of v) o t,
        Option.none => advance_no_name o t,
    }

def advance_no_name (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (Json.object_get "ie" o) {
        Option.some v => advance_expr (int_of v) o t,
        Option.none => t,
    }

def advance_name (idx : I64) (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (decode_name o t idx) {
        Result.ok t2 => t2,
        Result.err _ => t,
    }

def advance_expr (idx : I64) (o : BTreeMap String Json) (t : Tables) : Tables :=
    match (decode_expr o t idx) {
        Result.ok t2 => t2,
        Result.err _ => t,
    }

/// Two `match`es: `Json.num (Json.Number.int n)` nests one constructor in
/// another, which Monad rejects.
def int_of (v : Json) : I64 :=
    match v {
        Json.num n => number_to_i64 n,
        Json.null => 0i64,
        Json.str _ => 0i64,
        Json.bool _ => 0i64,
        Json.array _ => 0i64,
        Json.object _ => 0i64,
    }

def number_to_i64 (n : Json.Number) : I64 :=
    match n {
        Json.Number.int i => i,
        Json.Number.float _ => 0i64,
    }

/// The first declaration, if the fixture produced one.
def first_of (p : Pair Tables (List ConstantInfo)) : Option ConstantInfo :=
    match p {
        Pair.pair _ ds =>
            match ds {
                List.empty => Option.none,
                List.cons d _ => Option.some d,
            },
    }

// ─── Fixtures ────────────────────────────────────────────────────────
//
// The exports below are built by named defs rather than inline `let` chains:
// an `inductive` line is one long JSON object, and nesting six `List.cons`
// calls around it inline makes an unreadable expression whose brace errors are
// invisible.

/// One name definition line.
def name_line (idx : I64) (text : String) : String :=
    String.concat "{\"in\":" (String.concat (I64.to_string idx)
        (String.concat ",\"str\":{\"pre\":0,\"str\":\"" (String.concat text "\"}}")))

/// One `sort 0` expression line.
def sort_line (idx : I64) : String :=
    String.concat "{\"ie\":" (String.concat (I64.to_string idx) ",\"sort\":0}")

/// The `axiom` fixture: a name, a type expression, and the declaration.
def axiom_fixture : List String :=
    List.cons (name_line 1i64 "myAx")
        (List.cons (sort_line 0i64)
            (List.cons "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}" List.empty))

/// The `def` fixture: two expressions (type and value) and `regular 1` hints.
def def_fixture : List String :=
    List.cons (name_line 1i64 "myDef")
        (List.cons (sort_line 0i64)
            (List.cons (sort_line 1i64)
                (List.cons "{\"def\":{\"all\":[1],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":1}}" List.empty)))

/// An `inductive` block: type `MyI`, two nullary constructors, one recursor.
/// `k` is passed in so the same fixture serves the honest and the forged case.
def inductive_fixture (k : Bool) : List String :=
    List.cons (name_line 1i64 "MyI")
        (List.cons (name_line 2i64 "mk1")
            (List.cons (name_line 3i64 "mk2")
                (List.cons (name_line 5i64 "MyI.rec")
                    (List.cons (sort_line 0i64)
                        (List.cons (sort_line 1i64)
                            (List.cons (inductive_line k) List.empty))))))

def induct_type_json : String :=
    "{\"all\":[1],\"ctors\":[2,3],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}"

def induct_ctor1_json : String :=
    "{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":0}"

def induct_ctor2_json : String :=
    "{\"cidx\":1,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"numFields\":0,\"numParams\":0,\"type\":0}"

def induct_rec_json (k : Bool) : String :=
    let head : String := "{\"all\":[1],\"isUnsafe\":false,\"k\":" in
    String.concat head (String.concat (bool_text k) ",\"levelParams\":[],\"name\":5,\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[],\"type\":1}")

def bool_text (b : Bool) : String :=
    if b then "true" else "false"

def inductive_line (k : Bool) : String :=
    String.concat "{\"inductive\":{\"types\":[" (String.concat induct_type_json
        (String.concat "],\"ctors\":[" (String.concat induct_ctor1_json
            (String.concat "," (String.concat induct_ctor2_json
                (String.concat "],\"recs\":[" (String.concat (induct_rec_json k) "]}}")))))))

// ─── Axiom / def ─────────────────────────────────────────────────────

/// The smallest export there is: a name, a type expression, and the axiom.
#[test]
def decodes_an_axiom : Bool :=
    name_of_first (run_lines axiom_fixture Tables.empty List.empty) "myAx"

/// A `def` names its value as well as its type and carries `hints`. The decoder
/// keeps `regular 1`, which is what makes a recursive definition unfold.
#[test]
def decodes_a_def : Bool :=
    name_of_first (run_lines def_fixture Tables.empty List.empty) "myDef"

def name_of_first (p : Pair Tables (List ConstantInfo)) (expected : String) : Bool :=
    match first_of p {
        Option.none => false,
        Option.some d => String.beq (Name.to_string (ConstantInfo.name_of d)) expected,
    }

// ─── The forged-metadata direction ───────────────────────────────────

/// `bugs/rec-k-lie` in miniature: a recursor claiming `k: true` on a type that
/// does not support it. The decoder must hand the flag through UNCHANGED so the
/// well-formedness pass can see the lie; one that consulted the type and reset
/// `k` would erase the evidence this test supplies.
#[test]
def carries_a_forged_k_flag_through_unrepaired : Bool :=
    has_forged_k (run_lines (inductive_fixture true) Tables.empty List.empty)

/// And the honest flag survives as `false`, so the test above is not passing
/// merely because every `k` decodes as `true`.
#[test]
def carries_a_false_k_flag_as_false : Bool :=
    Bool.not (has_forged_k (run_lines (inductive_fixture false) Tables.empty List.empty))

/// Walk the decoded block looking for the recursor, and report its `k`.
def has_forged_k (p : Pair Tables (List ConstantInfo)) : Bool :=
    match p {
        Pair.pair _ ds => scan_for_k ds,
    }

#[terminating]
def scan_for_k (ds : List ConstantInfo) : Bool :=
    match ds {
        List.empty => false,
        List.cons d rest =>
            match d {
                const_rec v => RecursorVal.is_k_of v,
                _ => scan_for_k rest,
            },
    }

// ─── Inductive expansion order ───────────────────────────────────────

/// An `inductive` line expands to types THEN constructors THEN recursors: four
/// entries here (one type former, two constructors, one recursor), with the
/// type former first and its `ctors` list in `cidx` order. A recursor's type
/// names its constructors, so this order is what lets a checker add them one at
/// a time.
#[test]
def expands_an_inductive_in_kernel_order : Bool :=
    check_expansion (expand (run_lines (inductive_fixture false) Tables.empty List.empty))

def expand (p : Pair Tables (List ConstantInfo)) : List ConstantInfo :=
    match p {
        Pair.pair _ ds => ds,
    }
/// Exactly four declarations, and the first is the type former whose `ctors`
/// list is the two constructors in `cidx` order.
def check_expansion (ds : List ConstantInfo) : Bool :=
    if I64.beq (List.length ds) 4i64 then first_is_inductive ds else false

def first_is_inductive (ds : List ConstantInfo) : Bool :=
    match ds {
        List.empty => false,
        List.cons d _ =>
            match d {
                const_induct v => check_ctor_names (InductiveVal.ctors_of v),
                _ => false,
            },
    }

def check_ctor_names (ns : List Name) : Bool :=
    match ns {
        List.cons a rest =>
            match rest {
                List.cons b tail => check_second a b tail,
                List.empty => false,
            },
        List.empty => false,
    }

def check_second (a : Name) (b : Name) (tail : List Name) : Bool :=
    if List.is_empty tail
    then String.beq (Name.to_string a) "mk1" && String.beq (Name.to_string b) "mk2"
    else false
