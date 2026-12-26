/// The `json` mote's shared VALUE TYPES, and nothing else.
///
/// This module exists to break a module cycle. `json.mo` implements the writer,
/// the accessors and the serde classes, and `Json.parse` needs
/// `json/parser.mo`; the parser in turn needs `Json`, `Json.Number` and
/// `Json.ParseError` to build and reject values. So `json.mo` used
/// `lib::parser` and `json/parser.mo` used `json::json` -- a 2-cycle.
///
/// Module cycles are now rejected by both compilers, so the types live here:
/// a true LEAF with no intra-mote imports at all, which both sides can depend
/// on without depending on each other. `json.mo` re-exports these names, so
/// `use json::json {Json}` -- how `toolkit`, `lsp` and `serde_backend` reach
/// them -- keeps working unchanged.
///
/// Everything here is a TYPE plus its instances; no parsing, no serialization.
/// If a declaration needs to call something in this mote, it does not belong in
/// this file.
use std::map {BTreeMap}

// ─── Types ───

/// JSON number: either an integer or a float.
/// NOTE: the parser currently only ever produces `int` (see Json.parse_number
/// in `json.mo`) -- float parsing needs an I64/String -> F64 native conversion
/// that doesn't exist yet. The `float` variant and its serialization exist so
/// callers can construct/serialize floats manually with Json.make_num_float.
pub type Json.Number {
    int I64,
    float F64,
}

def Json.Number.beq (a b : Json.Number) : Bool :=
    match a {
        int ia => match b {
            int ib => ia == ib,
            _ => false,
        },
        float fa => match b {
            float fb => fa == fb,
            _ => false,
        }
    }

pub instance BEq Json.Number {
    def beq (a b : Json.Number) : Bool := Json.Number.beq a b
}

/// JSON value type
pub type Json {
    null,
    num (n : Json.Number),
    str (s : String),
    bool (b : Bool),
    array (a : List Json),
    object (o : BTreeMap String Json),
}

/// JSON ParseError type
pub type Json.ParseError {
    expected (e : String) (found : String),
    generic String,
}

def Json.ParseError.beq (a b : Json.ParseError) : Bool :=
    match a {
        expected e f => match b {
            expected eb fb => e == eb && f == fb,
            _ => false,
        },
        generic sa => match b {
            generic sb => sa == sb,
            _ => false
        },
        _ => false,
    }

pub instance BEq Json.ParseError {
    def beq (a b : Json.ParseError) : Bool := Json.ParseError.beq a b
}

/// ParseError to string
pub def Json.ParseError.to_string (e : Json.ParseError) : String :=
    match e {
        expected e f => "expected: " ++ e ++ " found: " ++ f,
        generic s => s
    }

/// `Json` is an immutable tree: duplicating it shares one pointer and two
/// views of the same read-only structure. Nothing linear can hide in it -- a
/// `Cell` cannot be written into a `Json` value, because the only constructors
/// are the six below and none takes one.
///
/// This is what lets `Shared (BTreeMap String Json)` be READ: `object_get`
/// answers an `Option Json`, and every reader holds a `Shared` handle whose
/// `[Copy B]` gate needs `Copy Json` to resolve.
pub instance Copy Json {
    def copy (j : Json) : Pair Json Json := Pair.pair j j
}

/// `object_get` answers an `Option Json`, and every reader holds a `Shared`
/// handle over a `BTreeMap String Json`, so the `[Copy B]` gate needs this.
///
/// CONCRETE, because a parametric `[Copy A] Copy (Option A)` is unsound on this
/// checker (its premise is not discharged -- see
/// plans/type-system/parametric-instance-premise-not-discharged.md, and the
/// worked `Copy (Option Color)` precedent in `std/src/ansi.mo`).
pub instance Copy (Option Json) {
    def copy (o : Option Json) : Pair (Option Json) (Option Json) :=
        match o {
            some j => match Copy.copy j {
                Pair.pair a b => Pair.pair (some a) (some b),
            },
            none => Pair.pair none none,
        }
}

/// `serde_backend.mo`'s `Deserializer Json` methods answer a `Result`, and
/// `de_get_field` in particular answers `Result String (Option Json)`. Each
/// method's body is a `Shared.read_with` over the payload, so the `[Copy B]`
/// gate needs this instance to resolve. Both arms are already `Copy` (`String`
/// is an immutable pointer, `Option Json` is above), so duplicating the result
/// duplicates two words and shares the value.
///
/// CONCRETE for the same reason as the two above: a parametric
/// `[Copy E, Copy A] Copy (Result E A)` does not discharge its premises on this
/// checker, so it would resolve for `Result String (Cell I64)` too.
pub instance Copy (Result String (Option Json)) {
    def copy (r : Result String (Option Json))
        : Pair (Result String (Option Json)) (Result String (Option Json)) :=
        match r {
            Result.err e => match Copy.copy e {
                Pair.pair a b => Pair.pair (Result.err a) (Result.err b),
            },
            Result.ok o => match Copy.copy o {
                Pair.pair a b => Pair.pair (Result.ok a) (Result.ok b),
            },
        }
}
