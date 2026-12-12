/// JSON parsing and serialization

// `BTreeMap`/`beq`/`empty`/`map`/`to_list` are all used throughout this
// file and are listed here like any other import — see std/map_tests.mo's
// note for the instance/dictionary-resolution claim that used to keep
// `std::map`'s import empty.
use std::map {Map, BTreeMap, BTreeMap.to_list, empty}
use std::list {List.intercalate, Show}
use init::string {}
use init::number {}
use lib::parser {Parser.parse, Parser.char_width}
// The value types live in `types.mo` -- see the `Types` section below.
use lib::types {Json, Json.Number, Json.ParseError}
open Json {
    Deserializer, Number, ParseError, Serializer, array, array_beq, array_to_string,
    beq, bool, bool_to_string, deserialize_field, deserialize_list, escape_char,
    escape_string, get_array, get_bool, get_num, get_num_i64, get_object, get_str,
    is_array, is_bool, is_null, is_num, is_object, is_str, make_array, make_bool,
    make_num_int, make_object, make_str, null, num, object, object_beq,
    object_delete, object_get, object_set, object_to_string, parse, sequence_result,
    sequence_result_cons, str, string_to_string, to_string,
}
open Json.Number {beq, float, int, to_string}

// ─── Types ───
//
// `Json`, `Json.Number` and `Json.ParseError` are declared in `types.mo`,
// together with their `BEq` instances and `ParseError.to_string`. They are
// VALUE TYPES that `json/parser.mo` also needs, and declaring them here made
// `json.mo <-> json/parser.mo` a module cycle -- now rejected by both
// compilers. `types.mo` is a leaf (no intra-mote imports), so both sides depend
// on it instead of on each other.
//
// Re-exported so `use json::json {Json}` keeps resolving for every consumer
// (`toolkit`, `lsp`, `serde_backend`). What stays in THIS file is the writer,
// the accessors, the `make_*` builders, the serde classes and the `Json.parse`
// wrapper.
//
// `Json.ParseError.to_string` is in this list because moving `ParseError` to
// `types.mo` moved its `to_string` with it (they are one declaration pair), and
// plenty of consumers import the RENDERER from HERE:
// `use json::json {Json, Json.ParseError.to_string}` appears in `motes/openai`,
// `motes/anthropic`, `motes/shuttle` (`session.mo`, `wire/openai.mo`,
// `wire/mock.mo`) and `motes/monadup`. Leaving it out made every one of those a
// `json::json declares no Json.ParseError.to_string` error. Re-exporting the
// name keeps `json::json` the surface it always was, which is the point of the
// split: the FILE moved, the PUBLIC API did not.
pub use lib::types {Json, Json.Number, Json.ParseError, Json.ParseError.to_string}

// NOTE: array/object equality is hand-rolled below (Json.array_beq / Json.object_beq)
// instead of going through the generic `[BEq A] BEq (List A)` / `BEq (Option A)`
// instances and `==`. Those generic instances don't dispatch correctly to a custom
// `A`'s BEq instance at runtime — a pre-existing evaluator limitation (see the
// similar note on `resolve_class_method_instance` in std/map.mo's HashMap instance).
// Concrete (non-generic) BEq instances, e.g. BEq I64/String/Bool used below, are fine.
pub def Json.beq (a b : Json) : Bool :=
    match a {
        null => match b {
            null => true,
            _ => false,
        },
        num na => match b {
            num nb => na == nb,
            _ => false
        },
        str sa => match b {
            str sb => sa == sb,
            _ => false
        },
        bool ba => match b {
            bool bb => ba == bb,
            _ => false
        },
        array aa => match b {
            array ab => Json.array_beq aa ab,
            _ => false
        },
        object oa => match b {
            object ob => Json.object_beq oa ob,
            _ => false
        },
    }

def Json.array_beq (a b : List Json) : Bool :=
    match a {
        List.empty => match b {
            List.empty => true,
            List.cons _ _ => false
        },
        List.cons xa ta => match b {
            List.empty => false,
            List.cons xb tb => Json.beq xa xb && Json.array_beq ta tb
        }
    }

def Json.pair_beq (a b : Pair String Json) : Bool :=
    match a {
        Pair.pair ka va => match b {
            Pair.pair kb vb => String.beq ka kb && Json.beq va vb
        }
    }

def Json.pairs_beq (a b : List (Pair String Json)) : Bool :=
    match a {
        List.empty => match b {
            List.empty => true,
            List.cons _ _ => false
        },
        List.cons pa ta => match b {
            List.empty => false,
            List.cons pb tb => Json.pair_beq pa pb && Json.pairs_beq ta tb
        }
    }

#[partial]
def Json.object_beq (a b : BTreeMap String Json) : Bool :=
    Json.pairs_beq (BTreeMap.to_list a) (BTreeMap.to_list b)

pub instance BEq Json {
    def beq (a b : Json) : Bool := Json.beq a b
}

/// Explicit BEq instance for BTreeMap String Json
pub instance BEq (BTreeMap String Json) {
    def beq (a b : BTreeMap String Json) : Bool := Json.object_beq a b
}

// ─── Parser ───
//
// The parse itself lives in `json/parser.mo`: a single-pass recursive descent
// over `String` and a byte offset. It replaced a `parsec` combinator parser
// whose input was `Text` = `List Char`, which materialized a boxed cons cell
// per byte and then tried up to five alternative parsers per value; measured
// at 5854 ms for 827 KB, against 6 ms to read the same bytes.
//
// This module keeps `Json.parse` as the public name so every consumer is
// unchanged, and this file no longer imports `parsec` at all.

pub def Json.parse (s : String) : Result Json.ParseError Json := Parser.parse s

// ─── Serializer: string escaping ───

/// One hex digit (0-15) as a character.
def hex_digit_char (n : U8) : U8 :=
    if U8.lt n 10u8 then U8.add n 48u8 else U8.add n 87u8

/// A raw control byte as `\u00XX`: JSON forbids unescaped characters
/// below 0x20, and tool output (ANSI escapes, control bytes in files)
/// reaches provider requests verbatim.
def Json.control_escape (b : U8) : String :=
    let hi : U8 := U8.div b 16u8 in
    let lo : U8 := U8.sub b (U8.mul hi 16u8) in
    String.concat "\\u00" (String.from_list [hex_digit_char hi, hex_digit_char lo])

#[partial]
def Json.escape_char (c : String) : String :=
    if String.beq "\"" c then "\\\""
    else if String.beq "\\" c then "\\\\"
    else if String.beq "\b" c then "\\b"
    else if String.beq "\f" c then "\\f"
    else if String.beq "\n" c then "\\n"
    else if String.beq "\r" c then "\\r"
    else if String.beq "\t" c then "\\t"
    else Json.escape_other c

/// The catch-all: a single raw control byte becomes `\u00XX`; every
/// other character (including all multi-byte UTF-8) passes through.
def Json.escape_other (c : String) : String :=
    match String.to_list c {
        List.cons b rest => escape_other_byte b rest c,
        List.empty => c,
    }

def escape_other_byte (b : U8) (rest : List U8) (c : String) : String :=
    match rest {
        List.empty => if U8.lt b 32u8 then Json.control_escape b else c,
        List.cons _ _ => c,
    }

/// Escape special characters in a string for JSON output. Raw control
/// bytes (0x00-0x1F) other than \b \f \n \r \t become \u00XX: a
/// provider request carrying a raw ESC from tool output is invalid JSON
/// (measured: Mistral answers HTTP 422 "Invalid control character").
///
/// THE STEP IS `utf8_char_width`, for the reason `Json.parse_string_char` records: a one-byte
/// step into a multi-byte character answered `""` for the character and then re-entered on a
/// remainder that read as end-of-input, so the escaped output stopped at the first non-ASCII
/// character. The parser's half of this bug was loud; this half is silent, because a serializer
/// has no error channel -- a truncated document and a correct one are the same shape.
///
/// THE SHAPE IS AN ACCUMULATOR, for the same reason `many0`'s is: the obvious spelling
/// `String.concat (Json.escape_char ch) (Json.escape_string rest)` puts the recursive call
/// under a `String.concat`, so it is not tail recursive and costs one native frame per
/// character -- and this string is a whole source file whenever a `didOpen` is echoed back.
/// Accumulating pieces in reverse and joining them once with `String.concat_list` makes the
/// self-call the whole body of an arm (rewritten to a loop by `codegen/tco.mo`) and keeps the
/// join to one allocation, which is what makes a 331 KB payload survive instead of aborting in
/// `GC_clear_stack_inner`. The pieces are in order; only the accumulator is reversed.
#[partial]
def Json.escape_string (input : String) : String :=
    String.concat_list (escape_string_pieces input List.empty)

#[partial]
def escape_string_pieces (input : String) (acc : List String) : List String :=
    // `String.get s 0` is an O(1) byte read; `is_empty` is
    // `String.length == 0`, a `strlen` of the whole REMAINING string on the
    // compiled backend -- once per character, i.e. quadratic over a large
    // message.
    match String.get input 0 {
        Option.none => List.reverse acc,
        Option.some _ =>
            let width : I64 := Parser.char_width input in
            let ch : String := String.slice input 0 width in
            escape_string_pieces (String.drop width input) (List.cons (Json.escape_char ch) acc),
    }

// ─── Serializer: numbers ───

def Json.Number.to_string (n : Json.Number) : String :=
    match n {
        int i => I64.to_string i,
        float f => F64.to_string f
    }

// ─── Serializer: main ───

def Json.bool_to_string (b : Bool) : String :=
    if b then "true" else "false"

def Json.string_to_string (s : String) : String :=
    String.concat "\"" (String.concat (Json.escape_string s) "\"")

#[partial]
pub def Json.to_string (j : Json) : String :=
    match j {
        null => "null",
        bool b => Json.bool_to_string b,
        num n => Json.Number.to_string n,
        str s => Json.string_to_string s,
        array a => Json.array_to_string a,
        object o => Json.object_to_string o
    }

/// Comma-joined pieces, ONE allocation: `List.intercalate` is a
/// right-nested fold that recopies the accumulated suffix at every
/// level, which made serializing a long history quadratic.
#[partial]
def Json.comma_list (ss : List String) : List String :=
    match ss {
        List.empty => List.empty,
        List.cons h rest => match rest {
            List.empty => List.cons h List.empty,
            _ => List.cons h (List.cons "," (Json.comma_list rest))
        }
    }

def Json.join_commas (ss : List String) : String :=
    String.concat_list (Json.comma_list ss)

#[partial]
def Json.array_to_string (a : List Json) : String :=
    String.concat "[" (String.concat (Json.join_commas (List.map Json.to_string a)) "]")

#[partial]
def Json.pair_to_string (p : Pair String Json) : String :=
    match p {
        Pair.pair k v => String.concat (Json.string_to_string k) (String.concat ":" (Json.to_string v))
    }

#[partial]
def Json.object_to_string (o : BTreeMap String Json) : String :=
    String.concat "{" (String.concat (Json.join_commas (List.map Json.pair_to_string (BTreeMap.to_list o))) "}")

// ─── Show instances ───

pub instance Show Json.Number {
    def show (n : Json.Number) : String := Json.Number.to_string n
}

pub instance Show Json {
    def show (j : Json) : String := Json.to_string j
}

// ─── Construction helpers ───

pub def Json.make_null : Json := null
pub def Json.make_bool (b : Bool) : Json := bool b
pub def Json.make_num_int (n : I64) : Json := num (int n)
pub def Json.make_num_float (n : F64) : Json := num (float n)
pub def Json.make_str (s : String) : Json := str s
pub def Json.make_array (a : List Json) : Json := array a
pub def Json.make_object (o : BTreeMap String Json) : Json := object o

#[partial]
def Json.object_pairs_insert (pairs : List (Pair String Json)) (acc : BTreeMap String Json) : BTreeMap String Json :=
    match pairs {
        List.empty => acc,
        List.cons p rest =>
            match p {
                Pair.pair k v => Json.object_pairs_insert rest (Map.insert k v acc),
            },
    }

/// Build an object from pairs, for callers (monadup's `doctor --json`)
/// that do not want to depend on `BTreeMap`'s constructors.
pub def Json.make_object_pairs (pairs : List (Pair String Json)) : Json :=
    Json.make_object (Json.object_pairs_insert pairs BTreeMap.empty)

// ─── Type checkers ───

def Json.is_null (j : Json) : Bool :=
    match j { null => true, _ => false }

def Json.is_bool (j : Json) : Bool :=
    match j { bool _ => true, _ => false }

def Json.is_num (j : Json) : Bool :=
    match j { num _ => true, _ => false }

def Json.is_str (j : Json) : Bool :=
    match j { str _ => true, _ => false }

def Json.is_array (j : Json) : Bool :=
    match j { array _ => true, _ => false }

def Json.is_object (j : Json) : Bool :=
    match j { object _ => true, _ => false }

// ─── Accessors ───

pub def Json.get_bool (j : Json) : Result String Bool :=
    match j { bool b => ok b, _ => err "expected bool" }

pub def Json.get_num (j : Json) : Result String Json.Number :=
    match j { num n => ok n, _ => err "expected number" }

pub def Json.get_str (j : Json) : Result String String :=
    match j { str s => ok s, _ => err "expected string" }

pub def Json.get_array (j : Json) : Result String (List Json) :=
    match j { array a => ok a, _ => err "expected array" }

pub def Json.get_object (j : Json) : Result String (BTreeMap String Json) :=
    match j { object o => ok o, _ => err "expected object" }

// ─── Object manipulation ───

pub def Json.object_get (key : String) (o : BTreeMap String Json) : Option Json :=
    Map.lookup key o

def Json.object_set (key : String) (value : Json) (o : BTreeMap String Json) : BTreeMap String Json :=
    Map.insert key value o

def Json.object_delete (key : String) (o : BTreeMap String Json) : BTreeMap String Json :=
    Map.delete key o

// ─── Serde: Serializer / Deserializer classes ───
//
// NOTE: generic container instances (e.g. `instance [Json.Serializer A] Json.Serializer
// (List A)`) work for Serializer-shaped classes, where the instance's type parameter is
// forward-inferable from the argument being serialized — used just below. They do NOT
// work for Deserializer-shaped classes, where the type parameter only appears in the
// return type (`Json -> Result String D`): resolving a generic container instance
// through an annotation-only call site still fails with an internal `UnboundVariable`
// error, confirmed via a minimal smoke test. So List deserialization is done via a
// hand-written function that takes the element deserializer as an explicit argument,
// not via a generic instance.

class Json.Serializer (S : Type) {
    def serialize (value : S) : Json
}

class Json.Deserializer (D : Type) {
    def deserialize (json : Json) : Result String D
}

pub instance Json.Serializer Bool {
    def serialize (b : Bool) : Json := Json.make_bool b
}

pub instance Json.Serializer I64 {
    def serialize (n : I64) : Json := Json.make_num_int n
}

pub instance Json.Serializer String {
    def serialize (s : String) : Json := Json.make_str s
}

pub instance Json.Deserializer Bool {
    def deserialize (j : Json) : Result String Bool := Json.get_bool j
}

pub instance Json.Deserializer String {
    def deserialize (j : Json) : Result String String := Json.get_str j
}

def Json.number_to_i64 (n : Json.Number) : Result String I64 :=
    match n {
        int i => ok i,
        float _ => err "expected integer"
    }

pub def Json.get_num_i64 (r : Result String Json.Number) : Result String I64 :=
    match r {
        ok n => Json.number_to_i64 n,
        err e => err e
    }

pub instance Json.Deserializer I64 {
    def deserialize (j : Json) : Result String I64 := Json.get_num_i64 (Json.get_num j)
}

/// List serialization: a real generic instance, not a hand-written helper — see NOTE
/// above. `A`'s dictionary is forward-inferable from `xs : List A`, so
/// `Json.Serializer.serialize` dispatches correctly both here and at call sites.
pub instance [Json.Serializer A] Json.Serializer (List A) {
    def serialize (xs : List A) : Json :=
        Json.make_array (List.map Json.Serializer.serialize xs)
}

def Json.sequence_result_cons {A : Type} (a : A) (rest : Result String (List A)) : Result String (List A) :=
    match rest {
        ok xs => ok (List.cons a xs),
        err e => err e
    }

/// Turn a `List (Result String A)` into a `Result String (List A)`, short-circuiting on
/// the first error. Deliberately unconstrained (no class methods called here) so it's
/// entirely unaffected by the generic-instance-resolution limitation noted above.
def Json.sequence_result {A : Type} (results : List (Result String A)) : Result String (List A) :=
    match results {
        List.empty => ok List.empty,
        List.cons r rest =>
            match r {
                ok a => Json.sequence_result_cons a (Json.sequence_result rest),
                err e => err e
            }
    }

/// Deserialize a `List A` given an explicit element deserializer.
///
/// The `rs` annotation is load-bearing, not style. Inside a match arm, with
/// `arr : List Json` bound from the scrutinee, the checker solves
/// `Json.sequence_result`'s own type variable from `arr`'s element type rather
/// than from `List.map`'s result, and infers `Result String (List Json)` for
/// this arm -- reported as
/// `expected ((Result String) (List Json)), found ((Result String) (List A))`.
/// Naming the intermediate gives `List.map` an expected type and the arm checks.
/// The same expression outside a match arm needs no annotation, which is what
/// localises the defect to the arm path. See
/// `plans/implementations/match-arm-typevar-solved-from-scrutinee.md`.
def Json.deserialize_list {A : Type} (deserialize_elem : Json -> Result String A) (j : Json) : Result String (List A) :=
    match Json.get_array j {
        ok arr =>
            let rs : List (Result String A) := List.map deserialize_elem arr in
            Json.sequence_result rs,
        err e => err e
    }

/// Look up a field by name in a JSON object and deserialize it via an explicit element
/// deserializer (same shape as Json.deserialize_list above, and for the same reason: a
/// `[Json.Deserializer A]`-constrained version of this function fails to type-check on
/// its own definition in this compiler — user-declared classes don't support deferred
/// constraint resolution the way builtin classes like BEq appear to).
#[partial]
def Json.deserialize_field {A : Type} (deserialize_elem : Json -> Result String A) (name : String) (obj : BTreeMap String Json) : Result String A :=
    match Map.lookup name obj {
        some j => deserialize_elem j,
        none => err (String.concat "missing field: " name)
    }

// ─── Serde: worked example (Person) ───

pub struct Person {
    name : String,
    age : I64,
}

pub instance Json.Serializer Person {
    def serialize (p : Person) : Json :=
        match p {
            mk name age =>
                Json.make_object (
                    Map.insert "name" (Json.Serializer.serialize name) (
                        Map.insert "age" (Json.Serializer.serialize age) BTreeMap.empty))
        }
}

/// Person's own field accessors are written directly against Json.get_str/get_num_i64
/// rather than through the generic Json.deserialize_field, because routing a struct's
/// several fields through it would require the checker to infer Json.deserialize_field's
/// {A : Type} across a chain of match arms purely from Person.mk's argument types — an
/// extra round of type inference this compiler isn't reliable at (see NOTE above).
/// Json.deserialize_field is still useful on its own, at a single call site with an
/// explicit result-type annotation (see test_deserialize_field_i64 below).
def Person.get_name (obj : BTreeMap String Json) : Result String String :=
    match Map.lookup "name" obj {
        some j => Json.get_str j,
        none => err "missing field: name"
    }

def Person.get_age (obj : BTreeMap String Json) : Result String I64 :=
    match Map.lookup "age" obj {
        some j => Json.get_num_i64 (Json.get_num j),
        none => err "missing field: age"
    }

def Person.deserialize_with_name (obj : BTreeMap String Json) (name : String) : Result String Person :=
    match Person.get_age obj {
        ok age => ok (Person.mk name age),
        err e => err e
    }

pub instance Json.Deserializer Person {
    def deserialize (j : Json) : Result String Person :=
        match Json.get_object j {
            ok obj =>
                // `obj` is read by the name lookup and again for the age, and a
                // `BTreeMap` has no `Copy`; one alias is the same owner under its
                // only name here.
                let m := obj in
                match Person.get_name m {
                    ok name => Person.deserialize_with_name m name,
                    err e => err e
                },
            err e => err e
        }
}

// ─── Tests: parser ───

#[test]
def test_empty_object : Bool :=
    match Json.parse "{}" {
        ok o => Json.beq o (object BTreeMap.empty),
        err e => false,
    }

#[test]
def test_parse_null : Bool :=
    match Json.parse "null" {
        ok j => Json.beq j null,
        err _ => false
    }

#[test]
def test_parse_true : Bool :=
    match Json.parse "true" {
        ok j => Json.beq j (bool true),
        err _ => false
    }

#[test]
def test_parse_false : Bool :=
    match Json.parse "false" {
        ok j => Json.beq j (bool false),
        err _ => false
    }

#[test]
def test_parse_integer : Bool :=
    match Json.parse "42" {
        ok j => Json.beq j (num (int 42)),
        err _ => false
    }

#[test]
def test_parse_negative_integer : Bool :=
    match Json.parse "-42" {
        ok j => Json.beq j (num (int (I64.neg 42))),
        err _ => false
    }

#[test]
def test_parse_string : Bool :=
    match Json.parse "\"hello\"" {
        ok j => Json.beq j (str "hello"),
        err _ => false
    }

#[test]
def test_parse_string_empty : Bool :=
    match Json.parse "\"\"" {
        ok j => Json.beq j (str ""),
        err _ => false
    }

#[test]
def test_parse_string_with_escapes : Bool :=
    match Json.parse "\"a\\nb\\tc\\\"d\"" {
        ok j => Json.beq j (str "a\nb\tc\"d"),
        err _ => false
    }

#[test]
def test_parse_empty_array : Bool :=
    match Json.parse "[]" {
        ok j => Json.beq j (array List.empty),
        err _ => false
    }

#[test]
def test_parse_array_simple : Bool :=
    match Json.parse "[1,2,3]" {
        ok j => Json.beq j (array [num (int 1), num (int 2), num (int 3)]),
        err _ => false
    }

#[test]
def test_parse_object_simple : Bool :=
    match Json.parse "{\"a\":1}" {
        ok j => Json.beq j (object (Map.insert "a" (num (int 1)) BTreeMap.empty)),
        err _ => false
    }

#[test]
def test_parse_nested_structures : Bool :=
    match Json.parse "{\"a\":[1,2],\"b\":{\"c\":true}}" {
        ok j =>
            let inner := Map.insert "c" (bool true) BTreeMap.empty in
            let expected := Map.insert "a" (array [num (int 1), num (int 2)])
                (Map.insert "b" (object inner) BTreeMap.empty) in
            Json.beq j (object expected),
        err _ => false
    }

#[test]
def test_parse_with_whitespace : Bool :=
    match Json.parse " { \"a\" : [ 1 , 2 ] } " {
        ok j => Json.beq j (object (Map.insert "a" (array [num (int 1), num (int 2)]) BTreeMap.empty)),
        err _ => false
    }

/// Regression test for a std/map.mo BTreeMap.rotate_ll/rotate_rr bug where objects
/// with 4+ keys could silently lose a member on parse (see plans/bootstrapping/
/// json-parser-serializer-plan.md for the root cause and fix).
#[test]
def test_parse_object_four_keys : Bool :=
    match Json.parse "{\"a\":1,\"b\":2,\"c\":3,\"d\":4}" {
        ok j =>
            let expected :=
                Map.insert "a" (num (int 1))
                (Map.insert "b" (num (int 2))
                    (Map.insert "c" (num (int 3))
                        (Map.insert "d" (num (int 4)) BTreeMap.empty))) in
            Json.beq j (object expected),
        err _ => false
    }

// ─── Tests: serializer ───

#[test]
def test_serialize_null : Bool :=
    Json.to_string null == "null"

#[test]
def test_serialize_bool : Bool :=
    Json.to_string (bool true) == "true" && Json.to_string (bool false) == "false"

#[test]
def test_serialize_integer : Bool :=
    Json.to_string (num (int 42)) == "42"

#[test]
def test_serialize_negative_integer : Bool :=
    Json.to_string (num (int (I64.neg 42))) == "-42"

#[test]
def test_serialize_string : Bool :=
    Json.to_string (str "hello") == "\"hello\""

#[test]
def test_serialize_string_empty : Bool :=
    Json.to_string (str "") == "\"\""

#[test]
def test_serialize_string_with_escapes : Bool :=
    Json.to_string (str "a\nb\tc\"d") == "\"a\\nb\\tc\\\"d\""

#[test]
def test_serialize_empty_array : Bool :=
    Json.to_string (array List.empty) == "[]"

#[test]
def test_serialize_array : Bool :=
    Json.to_string (array [num (int 1), num (int 2), num (int 3)]) == "[1,2,3]"

#[test]
def test_serialize_empty_object : Bool :=
    Json.to_string (object BTreeMap.empty) == "{}"

#[test]
def test_serialize_object : Bool :=
    Json.to_string (object (Map.insert "a" (num (int 1)) BTreeMap.empty)) == "{\"a\":1}"

// ─── Tests: round-trip ───

#[test]
def test_roundtrip_null : Bool :=
    match Json.parse (Json.to_string null) {
        ok j => Json.beq j null,
        err _ => false
    }

#[test]
def test_roundtrip_bool : Bool :=
    match Json.parse (Json.to_string (bool true)) {
        ok j => Json.beq j (bool true),
        err _ => false
    }

#[test]
def test_roundtrip_integer : Bool :=
    match Json.parse (Json.to_string (num (int (I64.neg 7)))) {
        ok j => Json.beq j (num (int (I64.neg 7))),
        err _ => false
    }

#[test]
def test_roundtrip_string : Bool :=
    match Json.parse (Json.to_string (str "hi\nthere")) {
        ok j => Json.beq j (str "hi\nthere"),
        err _ => false
    }

#[test]
def test_roundtrip_array : Bool :=
    let value := array [num (int 1), str "two", bool true, null] in
    match Json.parse (Json.to_string value) {
        ok j => Json.beq j value,
        err _ => false
    }

#[test]
def test_roundtrip_object : Bool :=
    let value := object (Map.insert "a" (num (int 1)) (Map.insert "b" (str "two") BTreeMap.empty)) in
    match Json.parse (Json.to_string value) {
        ok j => Json.beq j value,
        err _ => false
    }

#[test]
def test_roundtrip_nested : Bool :=
    let inner := Map.insert "c" (array [num (int 1), num (int 2)]) BTreeMap.empty in
    let value := object (Map.insert "a" (object inner) (Map.insert "b" null BTreeMap.empty)) in
    match Json.parse (Json.to_string value) {
        ok j => Json.beq j value,
        err _ => false
    }

// ─── Tests: helpers ───

#[test]
def test_escape_string : Bool :=
    Json.escape_string "a\"b\\c" == "a\\\"b\\\\c"

/// The exact `I64` an INTEGER literal parses to. `Option.none` for a float, so
/// a test that wants the integer path cannot accidentally accept a float.
def parsed_number (text : String) : Option I64 :=
    match Json.parse text {
        Result.err _ => Option.none,
        Result.ok j => match Json.get_num_i64 (Json.get_num j) {
            Result.ok n => Option.some n,
            Result.err _ => Option.none,
        },
    }

/// The double a fractional or exponent literal parses to.
def parsed_float (text : String) : Option F64 :=
    match Json.parse text {
        Result.err _ => Option.none,
        Result.ok j => match Json.get_num j {
            Result.err _ => Option.none,
            Result.ok n => match n {
                Json.Number.float f => Option.some f,
                Json.Number.int _ => Option.none,
            },
        },
    }

/// A float compared with a tolerance: `0.3` is not exactly representable, and
/// the point of the test is the VALUE, not a bit pattern.
def near (got : Option F64) (want : F64) : Bool :=
    match got {
        Option.none => false,
        // A `match` binder carries no written type, so two reads of it look
        // like a use-twice; re-bind with an annotation.
        Option.some g =>
            let f : F64 := g in
            F64.gt 0.0000001 (if F64.gt want f then want - f else f - want),
    }

/// **A fractional literal parses to its VALUE, not to its truncation.**
///
/// This test previously asserted the opposite (`"0.3"` -> `0`), on the premise
/// that the language has no `String -> F64` conversion. That premise is false:
/// `F64.bits_of_string` gives the value's IEEE-754 bit pattern and
/// `F64.of_bits` turns a pattern back into the `F64`. Truncation is also not
/// the harmless display convenience the old comment claimed --
/// `{"norm_eps": 0.00001}` became the integer ZERO, which is indistinguishable
/// from a config that really says zero.
#[test]
def test_parse_number_fraction_keeps_its_value : Bool :=
    near (parsed_float "0.3") 0.3
        && near (parsed_float "1.9") 1.9
        && near (parsed_float "-2.5") (0.0 - 2.5)
        && near (parsed_float "0.00001") 0.00001

#[test]
def test_parse_number_exponent_keeps_its_value : Bool :=
    near (parsed_float "1.5e2") 150.0
        && near (parsed_float "2e3") 2000.0
        && near (parsed_float "5E-1") 0.5

/// **An integer literal is still an EXACT integer** -- the property the double
/// route must not have cost. `9007199254740993` is 2^53 + 1, which a `F64`
/// cannot hold; it must come back as `Json.Number.int`, exactly.
#[test]
def test_parse_integer_stays_exact : Bool :=
    parsed_number "0" == Option.some 0i64
        && parsed_number "150" == Option.some 150i64
        && parsed_number "-42" == Option.some (0i64 - 42i64)
        && parsed_number "9007199254740993" == Option.some 9007199254740993i64

/// A provider model entry as Mistral returns it: the float field is what
/// made `/models` fail before the grammar was extended.
#[test]
def test_parse_provider_model_entry_with_a_float : Bool :=
    match Json.parse r#"{"id":"m","created":1746057600,"default_model_temperature":0.3,"deprecation":null,"max_context_length":131072}"# {
        Result.err _ => false,
        Result.ok j => match Json.get_object j {
            Result.err _ => false,
            Result.ok o => match Json.object_get "id" o {
                Option.none => false,
                Option.some sj => match Json.get_str sj {
                    Result.ok id => id == "m",
                    Result.err _ => false,
                },
            },
        },
    }

/// A `\uXXXX` escape decodes to its bytes, so the serializer's control
/// escaping round-trips (an ESC comes back as the byte, not six chars).
#[test]
def test_parse_unicode_escape_decodes : Bool :=
    match Json.parse "\"a\\u001bb\"" {
        Result.err _ => false,
        Result.ok j => match Json.get_str j {
            Result.err _ => false,
            Result.ok s => String.length s == 3i64,
        },
    }

#[test]
def test_parse_unicode_escape_bmp : Bool :=
    match Json.parse "\"\\u00e9\"" {
        Result.err _ => false,
        Result.ok j => match Json.get_str j {
            Result.err _ => false,
            Result.ok raw =>
                let s : String := raw in
                Bool.and (String.length s == 2i64) (String.contains s "é"),
        },
    }

/// A raw control byte (an ANSI ESC or a 0x01 from tool output) is escaped,
/// not passed through: a provider request carrying one is invalid JSON.
#[test]
def test_escape_string_escapes_control_bytes : Bool :=
    Json.escape_string (String.from_list [97u8, 1u8, 27u8, 98u8]) == "a\\u0001\\u001bb"

#[test]
def test_list_intercalate : Bool :=
    List.intercalate "," ["a", "b", "c"] == "a,b,c" &&
    List.intercalate "," (List.empty : List String) == "" &&
    List.intercalate "," ["only"] == "only"

#[test]
def test_json_type_checkers : Bool :=
    Json.is_null null &&
    Json.is_bool (bool true) &&
    Json.is_num (num (int 1)) &&
    Json.is_str (str "a") &&
    Json.is_array (array List.empty) &&
    Json.is_object (object BTreeMap.empty) &&
    Bool.not (Json.is_null (bool true))

#[test]
def test_json_accessors : Bool :=
    match Json.get_str (str "a") {
        ok s => s == "a",
        err _ => false
    } &&
    match Json.get_str (bool true) {
        ok _ => false,
        err _ => true
    }

/// Compare an Option Json against an expected value without relying on the
/// generic `BEq (Option A)` instance (see the note on Json.array_beq above).
def json_option_eq (opt : Option Json) (expected : Json) : Bool :=
    match opt {
        some j => Json.beq j expected,
        none => false
    }

def json_option_is_none (opt : Option Json) : Bool :=
    match opt {
        some _ => false,
        none => true
    }

#[test]
def test_json_object_manipulation : Bool :=
    let o1 := Json.object_set "a" (num (int 1)) BTreeMap.empty in
    let o2 := Json.object_set "b" (num (int 2)) o1 in
    let o3 := Json.object_delete "a" o2 in
    json_option_eq (Json.object_get "a" o1) (num (int 1)) &&
    json_option_is_none (Json.object_get "a" o3) &&
    json_option_eq (Json.object_get "b" o3) (num (int 2))

// ─── Tests: Serde ───

#[test]
def test_serializer_bool : Bool :=
    Json.beq (Json.Serializer.serialize true) (bool true) &&
    Json.beq (Json.Serializer.serialize false) (bool false)

#[test]
def test_serializer_i64 : Bool :=
    Json.beq (Json.Serializer.serialize (I64.neg 7)) (num (int (I64.neg 7)))

#[test]
def test_serializer_string : Bool :=
    Json.beq (Json.Serializer.serialize "hi") (str "hi")

#[test]
def test_deserializer_bool : Bool :=
    match (Json.Deserializer.deserialize (bool true) : Result String Bool) {
        ok b => b,
        err _ => false
    }

#[test]
def test_deserializer_i64 : Bool :=
    match (Json.Deserializer.deserialize (num (int 42)) : Result String I64) {
        ok n => n == 42,
        err _ => false
    }

#[test]
def test_deserializer_string : Bool :=
    match (Json.Deserializer.deserialize (str "hi") : Result String String) {
        ok s => s == "hi",
        err _ => false
    }

#[test]
def test_deserializer_i64_wrong_type : Bool :=
    match (Json.Deserializer.deserialize (str "hi") : Result String I64) {
        ok _ => false,
        err _ => true
    }

#[test]
def test_serialize_list_i64 : Bool :=
    Json.to_string (Json.Serializer.serialize [1, 2, 3]) == "[1,2,3]"

#[test]
def test_serialize_list_string : Bool :=
    Json.to_string (Json.Serializer.serialize ["a", "b"]) == "[\"a\",\"b\"]"

def json_deserialize_i64 (j : Json) : Result String I64 :=
    Json.Deserializer.deserialize j

def json_deserialize_string (j : Json) : Result String String :=
    Json.Deserializer.deserialize j

#[test]
def test_deserialize_list_i64 : Bool :=
    match Json.deserialize_list json_deserialize_i64 (array [num (int 1), num (int 2), num (int 3)]) {
        ok xs => xs == [1, 2, 3],
        err _ => false
    }

#[test]
def test_deserialize_list_string : Bool :=
    match Json.deserialize_list json_deserialize_string (array [str "a", str "b"]) {
        ok xs => xs == ["a", "b"],
        err _ => false
    }

#[test]
def test_deserialize_field_i64 : Bool :=
    let obj := Map.insert "age" (num (int 30)) BTreeMap.empty in
    match Json.deserialize_field json_deserialize_i64 "age" obj {
        ok n => n == 30,
        err _ => false
    }

#[test]
def test_deserialize_field_missing : Bool :=
    match Json.deserialize_field json_deserialize_i64 "missing" BTreeMap.empty {
        ok _ => false,
        err _ => true
    }

#[test]
def test_deserialize_list_error_short_circuits : Bool :=
    match Json.deserialize_list json_deserialize_i64 (array [num (int 1), str "bad", num (int 3)]) {
        ok _ => false,
        err _ => true
    }

#[test]
def test_person_serialize : Bool :=
    let p := Person.mk "Alice" 30 in
    Json.to_string (Json.Serializer.serialize p) == "{\"age\":30,\"name\":\"Alice\"}"

#[test]
def test_person_deserialize : Bool :=
    match Json.parse "{\"name\":\"Alice\",\"age\":30}" {
        ok j =>
            match (Json.Deserializer.deserialize j : Result String Person) {
                ok p => match p { mk name age => name == "Alice" && age == 30 },
                err _ => false
            },
        err _ => false
    }

#[test]
def test_person_deserialize_missing_field : Bool :=
    match Json.parse "{\"name\":\"Alice\"}" {
        ok j =>
            match (Json.Deserializer.deserialize j : Result String Person) {
                ok _ => false,
                err _ => true
            },
        err _ => false
    }

/// A two-byte character inside a JSON string -- which is `café` in a comment, or any
/// accented word. `String.slice`/`String.drop` are byte-oriented and answer "" at a
/// non-boundary index, so a one-byte step in `Json.parse_string_char` took the character
/// as "" and left a remainder that read as end-of-input: this used to fail with
/// `expected }, found ` -- an EMPTY `found`, which is the collapsed remainder rather than
/// the text it could not read. Non-ASCII is not an edge case here; the LSP parses whole
/// source files as JSON string payloads and this corpus's comments are full of it.
#[test]
def test_parse_a_string_with_a_two_byte_character : Bool :=
    match Json.parse "{\"x\":\"café\"}" {
        ok j => Json.to_string j == "{\"x\":\"café\"}",
        err _ => false
    }

/// The three-byte case: an em dash, which this corpus's comments are full of.
#[test]
def test_parse_a_string_with_a_three_byte_character : Bool :=
    match Json.parse "{\"x\":\"a—b\"}" {
        ok j => Json.to_string j == "{\"x\":\"a—b\"}",
        err _ => false
    }

/// The serializer's half of the same defect, which has no error channel and so was SILENT:
/// `Json.escape_string` stopped at the first non-ASCII character, and a truncated document
/// is the same shape as a correct one. A round trip is the assertion because truncation is
/// only visible against the input.
#[test]
def test_a_round_trip_preserves_a_non_ascii_string : Bool :=
    match Json.parse (Json.to_string (Json.str "café — naïve")) {
        ok j => Json.to_string j == "\"café — naïve\"",
        err _ => false
    }

#[test]
def test_person_roundtrip : Bool :=
    let p := Person.mk "Bob" 25 in
    match Json.parse (Json.to_string (Json.Serializer.serialize p)) {
        ok j =>
            match (Json.Deserializer.deserialize j : Result String Person) {
                ok p2 => match p2 { mk name age => name == "Bob" && age == 25 },
                err _ => false
            },
        err _ => false
    }
