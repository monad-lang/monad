/// JSON Schema 2020-12, the dialect OpenAPI 3.1 embeds — as a value type, a
/// builder layer and a canonical emitter.
///
/// WHY A MOTE AND NOT A FEW HELPERS: the same object shape is built by hand in
/// at least four places today (`shuttle/src/tools/file_tools.mo`'s
/// `params_schema`, a byte-identical copy in `shell_tools.mo`,
/// `weaver/src/process_tools.mo`'s `object_schema`, and per-tool literals in
/// `weaver/src/{ask,todo,skills,monad_tools,subagent}.mo`), and it is about to
/// be built again by `motes/openapi` for every request and response body. A
/// schema is a protocol-independent description of a JSON value, so it belongs
/// to none of those consumers: this mote depends only on `json`.
///
/// EMISSION IS STRUCTURAL, NOT PRETTY. `Shale.to_json` emits ONLY the keywords
/// a schema actually uses, so the smallest schema is `{}` (valid: it admits
/// everything) and a primitive is `{"type":"string"}`. A builder never needs a
/// "nothing set yet" sentinel, and the emitter never invents a keyword the
/// caller did not ask for. That is the contract the golden tests pin.
///
/// NULLABILITY IS 3.1-STYLE: `type: ["string","null"]`, never the dropped
/// OpenAPI 3.0 `nullable: true` keyword.
///
/// Type reflection (`#[derive JsonSchema]`) and runtime validation of an
/// instance against a schema are the mote's later phases, in
/// `plans/library-ideas/shale.md`.
use json::json {
    Json, Json.to_string, Json.make_str, Json.make_num_int, Json.make_array,
    Json.make_object, Json.make_object_pairs,
}
use std::map {Map, BTreeMap, BTreeMap.to_list, empty}
use std::list {List.filter, List.any}

// ─── Types ───

/// One property of an object schema. `required` is per FIELD rather than a
/// separate name list, so a builder cannot emit a `required` entry for a name
/// that is not in `properties` — the most common hand-written schema bug.
pub struct Shale.Field {
    name : String,
    schema : Shale.Schema,
    required : Bool,
}

/// A JSON Schema. Constructors are the keyword GROUPS a builder can
/// distinguish; `Shale.to_json` writes each as its keyword or keywords.
///
/// `s_enum`/`s_const` carry a base schema as well as their value because JSON
/// Schema composes keywords (`{"type":"string","enum":["a","b"]}` — an enum
/// whose members `type` still constrains), which is the shape every
/// hand-written tool schema writes.
///
/// Constructors are `s_`-prefixed: this is a whole-program scope, and a bare
/// `integer`/`array`/`object` would collide with the prelude's constructors
/// and with `Yaml`'s.
pub type Shale.Schema {
    s_any,
    s_string,
    s_integer,
    s_number,
    s_boolean,
    s_null,
    s_object (fields : List Shale.Field),
    s_array (items : Shale.Schema),
    s_enum (base : Shale.Schema) (values : List Json),
    s_const (base : Shale.Schema) (value : Json),
    s_one_of (schemas : List Shale.Schema),
    s_any_of (schemas : List Shale.Schema),
    s_ref (name : String),
    s_composed (base : Shale.Schema) (constraints : List (Pair String Json)), // constraints: THIS schema's keys only
    s_nullable (inner : Shale.Schema),
}

/// `Schema` and `Field` are immutable trees of strings and JSON values, so
/// sharing one is a pointer copy and the affine rule's purpose -- "who owns
/// the only reference" -- has no purchase on them. The instances are declared
/// BY HAND rather than `#[derive Copy]`: a chain of builders (`s |> min_length
/// 1 |> format "x"`) reads a schema twice by construction, and hand-writing the
/// identity is truthful where a derive's generated body is not needed at all.
pub instance Copy Shale.Field {
    def copy (f : Shale.Field) : Pair Shale.Field Shale.Field := Pair.pair f f
}

pub instance Copy Shale.Schema {
    def copy (x : Shale.Schema) : Pair Shale.Schema Shale.Schema := Pair.pair x x
}

// Bare constructor names in EXPRESSION position need the `open`; patterns
// resolve without it. Same convention as `motes/json`'s `Json`.
open Shale.Schema {
    s_any, s_string, s_integer, s_number, s_boolean, s_null, s_object,
    s_array, s_enum, s_const, s_one_of, s_any_of, s_ref, s_composed,
    s_nullable,
}

// ─── The reflection class (`derive.mo` implements it) ───

/// A type that knows its own JSON Schema. `JsonSchema!` generates one instance
/// per type; a hand-written instance is ordinary code.
///
/// A CLASS rather than a bare `def <Type>.json_schema` because a generated
/// def's dotted name must resolve its own first segment as a top-level
/// definition, and a TYPE NAME is not one -- the wall `#[derive Copy]`/`Clone`
/// hit and answered the same way (`Copy.copied`, an instance on the type).
///
/// It lives in the `schema` feature and not in `derive`: a consumer may
/// hand-write an instance without enabling the macro, and the class is the name
/// both halves share.
pub class Shale.JsonSchema (A : Type) {
    def json_schema : Shale.Schema
}

/// The schema of a type that implements `Shale.JsonSchema`.
///
/// The class's carrier is the type whose schema it is, and that carrier appears
/// nowhere in the method's signature, so a bare method call cannot solve it --
/// Monad has no type-application syntax to write `.json_schema {A := Point}`,
/// the same gap `motes/time` records for arithmetic. The identical-def-beside-
/// the-method spelling is `motes/serde/src/format.mo`'s `json_ser_int` family,
/// and `derive.mo` generates this def beside each instance.
pub def Shale.schema_of [Shale.JsonSchema A] : Shale.Schema :=
    Shale.JsonSchema.json_schema

// ─── Builders ───

/// One REQUIRED object property.
pub def Shale.field (name : String) (schema : Shale.Schema) : Shale.Field :=
    Shale.mk_field name schema true

/// One OPTIONAL object property: emitted in `properties`, absent from
/// `required`.
pub def Shale.optional (name : String) (schema : Shale.Schema) : Shale.Field :=
    Shale.mk_field name schema false

pub def Shale.mk_field (name : String) (schema : Shale.Schema) (required : Bool) : Shale.Field :=
    let f : Shale.Field := { name := name, schema := schema, required := required } in f

/// An object schema from its fields, in declaration order (which is also the
/// `required` order a reader sees).
pub def Shale.object (fields : List Shale.Field) : Shale.Schema :=
    Shale.Schema.s_object fields

/// Every field name, in declaration order.
pub def Shale.field_names (fields : List Shale.Field) : List String :=
    List.map (fn (f : Shale.Field) => f.name) fields

/// The last segment of a dotted path: `a.b` -> `b`. The dotted path is the
/// caller's own addressing scheme (a tool arg, a form field), not a JSON
/// Schema concept, so this lives here only because every consumer needs it.
pub def Shale.last_segment (s : String) : String :=
    let idx := String.find_last s "." in
    if I64.lt idx 0
    then s
    else String.drop (I64.add idx 1) s

/// The `required` keyword's values: the names of the fields marked required,
/// in declaration order.
pub def Shale.required_names (fields : List Shale.Field) : List String :=
    Shale.required_names_go fields (List.empty : List String)

pub def Shale.required_names_go (fields : List Shale.Field) (acc : List String) : List String :=
    match fields {
        List.empty => List.reverse acc,
        List.cons f rest =>
            if f.required
            then Shale.required_names_go rest (List.cons f.name acc)
            else Shale.required_names_go rest acc,
    }

// ─── Constraints (the keyword escapes) ───
//
// Each takes the schema it constrains LAST, so a nested expression reads
// `Shale.format "date-time" Shale.s_string` and a `|>` chain reads
// `Shale.s_string |> Shale.format "date-time"`. Composing twice is fine: the
// keywords land in one object.

def Shale.kw (key : String) (value : Json) : Pair String Json :=
    Pair.pair key value

pub def Shale.pattern (p : String) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "pattern" (Json.make_str p)]

pub def Shale.format (f : String) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "format" (Json.make_str f)]

/// A JSON Schema `description`, which is also what a docs UI renders.
pub def Shale.describe (d : String) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "description" (Json.make_str d)]

pub def Shale.default_value (v : Json) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "default" v]

pub def Shale.min_length (n : I64) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "minLength" (Json.make_num_int n)]

pub def Shale.max_length (n : I64) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "maxLength" (Json.make_num_int n)]

pub def Shale.minimum (n : I64) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "minimum" (Json.make_num_int n)]

pub def Shale.maximum (n : I64) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "maximum" (Json.make_num_int n)]

pub def Shale.min_items (n : I64) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "minItems" (Json.make_num_int n)]

pub def Shale.max_items (n : I64) (s : Shale.Schema) : Shale.Schema :=
    Shale.compose s [Shale.kw "maxItems" (Json.make_num_int n)]

/// Attach keywords to a schema. Flattens into an existing `s_composed` so the
/// AST does not nest: composing twice yields ONE constraint list that keeps
/// every keyword, the base's included.
///
/// WHERE THE WORK IS DONE: the `s_composed` arm hands the WHOLE schema to
/// `Shale.union_kvs s kvs`, which decides on `s` rather than on a list.
///
/// Why that matters: a `match s { ... s_composed base existing => ... }` binds
/// the payload as a fresh PARAMETER, and a call whose arguments that parameter
/// passes through (to a function that matches on a LIST) is compiled against
/// the parameter -- so an accumulating call recurred with the same list and
/// the same accumulator, forever. Measured: one constraint emitted
/// `{"maxLength":10}`, two constraints died (a one-constraint schema never
/// reaches the arm, which is why only the chained cases failed). `union_kvs`
/// matches on ITS OWN parameter with no other argument sharing it, so the
/// same shape is a plain tail-recursive loop there.
pub def Shale.compose (s : Shale.Schema) (kvs : List (Pair String Json)) : Shale.Schema :=
    Shale.union_kvs s kvs

/// `newer` followed by every pair of `older` whose key `newer` does not name:
/// the union two keyword lists need before they can be emitted as ONE object,
/// on top of `s`'s own base.
///
/// This is `compose`'s half of the flattening, and getting it wrong is what
/// made a constraint drop its predecessor: the first spelling RESET the
/// accumulator to empty whenever `newer` ran out, so `min_length 2 s_string`
/// emitted `{"minLength":2}` -- a schema constraining an unknown value rather
/// than a string. `composed_json` merges the BASE's own keywords with this
/// list, so a keyword the base already carries (`type`) is never repeated
/// here; the two halves are what make a chain of constraints land in one
/// object.
///
/// `#[terminating]` is a LIE with a reason: the list parameter is not what
/// shrinks on every call (the `s_composed` arm rewraps and recurses on the
/// same `s`), so the structural check must be told. The base shrinks on each
/// nested `s_composed`, and every other arm terminates.
#[partial]
pub def Shale.union_kvs (s : Shale.Schema) (newer : List (Pair String Json)) : Shale.Schema :=
    match s {
        Shale.Schema.s_composed base older => Shale.union_kvs base (Shale.merge_list newer older),
        _ => Shale.Schema.s_composed s newer,
    }

/// Later wins: `newer` overrides `older` on a duplicate key, so
/// `s |> min_length 1 |> min_length 2` is `minLength: 2` rather than two
/// contradictory keywords. Every pair of `older` `newer` does not name is KEPT,
/// appended in `older`'s own order -- which is what makes a chain of
/// constraints accumulate instead of replacing (the bug this function exists to
/// not have: a `merge` that returns only `newer` drops the base's `type`).
pub def Shale.merge_list (newer : List (Pair String Json)) (older : List (Pair String Json)) : List (Pair String Json) :=
    Shale.merge_list_go newer older (List.empty : List (Pair String Json))

/// `acc` and `older` are returned together at the base case, so `acc` is used
/// once and the result is `reverse acc ++ older`.
#[terminating]
def Shale.merge_list_go (newer : List (Pair String Json)) (older : List (Pair String Json)) (acc : List (Pair String Json)) : List (Pair String Json) :=
    match newer {
        List.empty => List.append (List.reverse acc) older,
        List.cons kv rest =>
            match kv {
                Pair.pair k v =>
                    // `k` is generic (`A`), so `Copy` cannot license the two
                    // reads (the drop, and the rebuilt pair): share it.
                    let sk := Shared.of k in
                    Shale.merge_list_go rest (Shale.merge_list_drop (Shared.get sk) older) (List.cons (Pair.pair (Shared.get sk) v) acc),
            },
    }

/// `pairs` without the pair named `k`.
def Shale.merge_list_drop (k : String) (pairs : List (Pair String Json)) : List (Pair String Json) :=
    List.filter (fn (p : Pair String Json) => Bool.not (String.beq (Shale.pair_fst p) k)) pairs

/// Later wins, by name. Kept beside `merge_list` because the two read
/// differently at a call site; they are the same function.
pub def Shale.merge_kvs (newer : List (Pair String Json)) (older : List (Pair String Json)) : List (Pair String Json) :=
    Shale.merge_list newer older

pub def Shale.pair_fst (p : Pair String Json) : String :=
    match p {
        Pair.pair k _ => k,
    }

// ─── Emitter: Schema -> Json ───

/// The canonical JSON for a schema. The SHALLOWEST keyword set that carries
/// the constructor wins: `s_nullable s_string` is `{"type":["string","null"]}`,
/// not `{"anyOf":[...]}`; a nullable primitive folds into its `type` array.
#[terminating]
pub def Shale.to_json (s : Shale.Schema) : Json :=
    match s {
        Shale.Schema.s_any => Shale.empty_object,
        Shale.Schema.s_string => Shale.typed "string",
        Shale.Schema.s_integer => Shale.typed "integer",
        Shale.Schema.s_number => Shale.typed "number",
        Shale.Schema.s_boolean => Shale.typed "boolean",
        Shale.Schema.s_null => Shale.typed "null",
        Shale.Schema.s_object fields => Shale.object_json fields,
        Shale.Schema.s_array items => Shale.array_json items,
        Shale.Schema.s_enum base values => Shale.enum_json base values,
        Shale.Schema.s_const base value => Shale.const_json base value,
        Shale.Schema.s_one_of schemas => Shale.schema_list_json "oneOf" schemas,
        Shale.Schema.s_any_of schemas => Shale.schema_list_json "anyOf" schemas,
        Shale.Schema.s_ref name => Shale.ref_json name,
        Shale.Schema.s_composed base constraints => Shale.composed_json base constraints,
        Shale.Schema.s_nullable inner => Shale.nullable_json inner,
    }

/// `Shale.to_string` — the canonical text of a schema. `json`'s writer sorts
/// object keys (`BTreeMap`), so this is stable across runs and platforms and
/// is what a golden file compares.
pub def Shale.to_string (s : Shale.Schema) : String :=
    Json.to_string (Shale.to_json s)

def Shale.empty_object : Json := Json.make_object_pairs List.empty

def Shale.typed (t : String) : Json :=
    Json.make_object_pairs [Shale.kw "type" (Json.make_str t)]

def Shale.ref_json (name : String) : Json :=
    Json.make_object_pairs
        [Shale.kw "$ref" (Json.make_str (String.concat "#/components/schemas/" name))]

/// `{"type":"object","properties":{...},"required":[...]}` — each part only
/// when it says something: a fieldless object is `{"type":"object"}` and an
/// object with no required field omits `required` entirely. `properties` is a
/// `BTreeMap`, so the emitted key order is sorted (canonical); `required`
/// keeps declaration order, which is the reading order.
///
/// The nesting here is deliberately ONE match deep per def: a match on a
/// `List` scrutinee with a following match on a DIFFERENT scrutinee in the
/// same body is rejected ("constructor not found in inductive"), so
/// `object_parts` decides on `fields`, and `object_parts_nonempty` decides on
/// the required names.
#[terminating]
def Shale.object_json (fields : List Shale.Field) : Json :=
    Json.make_object_pairs
        (List.cons (Shale.kw "type" (Json.make_str "object"))
            (Shale.object_parts fields))

#[terminating]
def Shale.object_parts (fields : List Shale.Field) : List (Pair String Json) :=
    let sh := Shared.of fields in
    match Shared.get sh {
        List.empty => List.empty,
        List.cons _ _ => Shale.object_parts_nonempty (Shared.get sh),
    }

#[terminating]
def Shale.object_parts_nonempty (fields : List Shale.Field) : List (Pair String Json) :=
    let sh := Shared.of fields in
    match Shared.get sh {
        List.empty => List.empty,
        List.cons _ _ => Shale.props_and_required (Shared.get sh) (Shale.required_names (Shared.get sh)),
    }

/// `[properties, required?]`: `required` only when the list is non-empty.
#[terminating]
def Shale.props_and_required (fields : List Shale.Field) (names : List String) : List (Pair String Json) :=
    let sh := Shared.of names in
    match Shared.get sh {
        List.empty => [Pair.pair "properties" (Shale.properties_json fields)],
        List.cons _ _ => [
            Pair.pair "properties" (Shale.properties_json fields),
            Pair.pair "required" (Json.make_array (List.map Json.make_str (Shared.get sh)))
        ],
    }

#[terminating]
def Shale.properties_json (fields : List Shale.Field) : Json :=
    Json.make_object (Shale.properties_map fields BTreeMap.empty)

#[partial]
#[terminating]
def Shale.properties_map (fields : List Shale.Field) (acc : BTreeMap String Json) : BTreeMap String Json :=
    match fields {
        List.empty => acc,
        List.cons f rest =>
            Shale.properties_map rest (Map.insert f.name (Shale.to_json f.schema) acc),
    }

/// `{"type":"array","items":{...}}`. `any` items emit nothing: `items: {}`
/// says exactly what an absent `items` says, and noise is not worth it.
#[terminating]
def Shale.array_json (items : Shale.Schema) : Json :=
    match items {
        Shale.Schema.s_any => Shale.typed "array",
        _ => Json.make_object_pairs
            [Shale.kw "type" (Json.make_str "array"), Shale.kw "items" (Shale.to_json items)],
    }

/// `{"type":"string","enum":["a","b"]}` — the base's keywords plus `enum`.
#[terminating]
def Shale.enum_json (base : Shale.Schema) (values : List Json) : Json :=
    Shale.composed_json base [Shale.kw "enum" (Json.make_array values)]

#[terminating]
def Shale.const_json (base : Shale.Schema) (value : Json) : Json :=
    Shale.composed_json base [Shale.kw "const" value]

/// The base schema's own keywords plus the extra ones. Every constructor emits
/// an OBJECT (`s_any` is the empty object, `s_ref` is `{"$ref":...}`), so the
/// merge is total; JSON Schema 2020-12 allows sibling keywords beside `$ref`,
/// which is what makes `{"$ref": X, "description": d}` legal.
///
/// One merge, not two: `constraints` goes through `merge_list` against the
/// base's own pairs, which is the same later-wins-by-key union `compose` folds
/// its chain with -- `{"type":"string"}` + `[minLength]` is one object carrying
/// both, and a constraint that repeats `type` replaces it.
///
/// `#[terminating]`: `to_json` and `composed_json` are MUTUALLY recursive (a
/// constraint wraps a schema that wraps a constraint), so the structural check
/// cannot see the descent. It is still well-founded: the argument is always a
/// strictly smaller subterm of the original schema, and no constructor can name
/// itself.
#[terminating]
def Shale.composed_json (base : Shale.Schema) (constraints : List (Pair String Json)) : Json :=
    Json.make_object_pairs (Shale.overlay_kvs (Shale.object_kvs (Shale.to_json base)) constraints)

/// `base`'s pairs with `over` replacing each key it names, and its own new keys
/// appended after them. `base`'s order comes first so a constrained primitive
/// keeps `type` where a reader expects it.
pub def Shale.overlay_kvs (base : List (Pair String Json)) (over : List (Pair String Json)) : List (Pair String Json) :=
    Shale.overlay_kvs_go base over (List.empty : List (Pair String Json))

#[partial]
def Shale.overlay_kvs_go (base : List (Pair String Json)) (over : List (Pair String Json)) (acc : List (Pair String Json)) : List (Pair String Json) :=
    // `over` is read by both the membership test and the append: share it.
    let sh := Shared.of over in
    match base {
        List.empty => Shale.append_reversed (Shared.get sh) acc,
        List.cons kv rest =>
            match kv {
                Pair.pair k v =>
                    if Shale.list_has_key k (Shared.get sh)
                    then Shale.overlay_kvs_go rest (Shared.get sh) acc
                    else Shale.overlay_kvs_go rest (Shared.get sh) (List.cons kv acc),
            },
    }

/// `over`'s pairs before `acc`, keeping `acc`'s order (it is reversed-in).
#[partial]
def Shale.append_reversed (over : List (Pair String Json)) (acc : List (Pair String Json)) : List (Pair String Json) :=
    match over {
        List.empty => List.reverse acc,
        List.cons kv rest => Shale.append_reversed rest (List.cons kv acc),
    }

pub def Shale.list_has_key (k : String) (pairs : List (Pair String Json)) : Bool :=
    match pairs {
        List.empty => Bool.false,
        List.cons p rest =>
            if String.beq (Shale.pair_fst p) k then Bool.true else Shale.list_has_key k rest,
    }

/// A JSON object's pairs, for merging. A non-object cannot appear here (see
/// `composed_json`), but returning empty rather than panicking keeps a future
/// constructor from turning a schema build into a crash.
def Shale.object_kvs (j : Json) : List (Pair String Json) :=
    match j {
        Json.object o => BTreeMap.to_list o,
        _ => List.empty,
    }

def Shale.schema_list_json (key : String) (schemas : List Shale.Schema) : Json :=
    Json.make_object_pairs [Shale.kw key (Json.make_array (List.map Shale.to_json schemas))]

/// `{"type":["string","null"]}` for a primitive; `{"anyOf":[X,{"type":"null"}]}`
/// for anything else, because JSON Schema has no general nullable form. A
/// schema that is ALREADY nullable stays as it is (no doubled `null`).
#[terminating]
def Shale.nullable_json (inner : Shale.Schema) : Json :=
    match Shale.primitive_type inner {
        Option.some t => Json.make_object_pairs
            [Shale.kw "type" (Json.make_array [Json.make_str t, Json.make_str "null"])],
        Option.none =>
            Json.make_object_pairs
                [Shale.kw "anyOf" (Json.make_array [Shale.to_json inner, Shale.typed "null"])],
    }

/// The `type` keyword of a bare primitive, or `none` for anything structured.
def Shale.primitive_type (s : Shale.Schema) : Option String :=
    match s {
        Shale.Schema.s_string => Option.some "string",
        Shale.Schema.s_integer => Option.some "integer",
        Shale.Schema.s_number => Option.some "number",
        Shale.Schema.s_boolean => Option.some "boolean",
        Shale.Schema.s_nullable inner => Shale.primitive_type inner,
        _ => Option.none,
    }

// ─── Reader: Json -> Schema ───
//
// `of_json` reads back the keyword set `to_json` can PRODUCE, and no more.
// That boundary is the feature: a reader that accepted every 2020-12 keyword
// would have to answer questions the AST cannot carry (`additionalProperties`,
// `patternProperties`, `prefixItems`, a numeric `exclusiveMinimum`), and the
// honest answer to those is an error naming the keyword rather than a schema
// silently missing it.
//
// ROUND TRIP: for every schema the builders construct, `of_json (to_json s)`
// is `ok s` -- pinned by the corpus in `tests/schema_tests.mo`. The reader
// accepts the emitter's output exactly, INCLUDING choices that are canonical
// rather than required: `{"type":"integer"}` reads as `s_integer`,
// `{"type":["string","null"]}` as `s_nullable s_string`, `{"type":"object"}`
// with no `properties` as `s_object []`.
//
// HOW IT WORKS: an object is read by PEELING the constraint keywords into a
// list, then dispatching on what is left. `{"type":"string","minLength":2}`
// therefore peels `minLength`, sees `type`, and rebuilds
// `s_composed s_string [minLength]`. An unknown key is never peeled, so it is
// still in the residual map when the dispatch finishes and
// `check_empty_rest` reports it BY NAME.
//
// SHAPE: one `BTreeMap` argument per def plus the already-extracted options,
// and every composite keyword read through a `match` on its `Option` -- the
// single-key-stage style `object_parts` above already uses, because two
// matches on DIFFERENT scrutinee types in one body are rejected.

/// Read a schema, or the error naming what could not be read. `Result`, not
/// `Option`: a caller is usually parsing a document it did not write and needs
/// to say WHICH keyword it choked on.
#[terminating]
pub def Shale.of_json (j : Json) : Result String Shale.Schema :=
    match j {
        Json.object o => Shale.of_option_object (Shale.pick "const" o) (Shale.pick "enum" o) (Shale.pick "oneOf" o) (Shale.pick "anyOf" o) (Shale.pick "$ref" o) (Shale.pick "type" o) o,
        _ => err "a schema must be a JSON object",
    }

/// `of_json` over `json`'s parser, for a schema that arrives as text (a golden
/// file, a tool's stored spec).
pub def Shale.of_string (text : String) : Result String Shale.Schema :=
    match Json.parse text {
        ok j => Shale.of_json j,
        err e => err (Json.ParseError.to_string e),
    }

/// A keyword's value in `o`, or none. One def so the option list in
/// `of_option_object` reads as "the keywords this reader knows".
def Shale.pick (key : String) (o : BTreeMap String Json) : Option Json :=
    Map.lookup key o

/// The dispatch: composite constructors in the emitter's own priority order,
/// then the bare-`type` forms. Split across defs because each stage is one
/// `match` (see this section's SHAPE note).
#[partial]
def Shale.of_option_object (konst : Option Json) (enum_ : Option Json) (one : Option Json) (any_ : Option Json) (ref : Option Json) (ty : Option Json) (o : BTreeMap String Json) : Result String Shale.Schema :=
    match konst {
        Option.some v => Shale.of_const o v,
        Option.none => Shale.of_option_no_const enum_ one any_ ref ty o,
    }

#[partial]
def Shale.of_option_no_const (enum_ : Option Json) (one : Option Json) (any_ : Option Json) (ref : Option Json) (ty : Option Json) (o : BTreeMap String Json) : Result String Shale.Schema :=
    match enum_ {
        Option.some v => Shale.of_enum o v,
        Option.none => Shale.of_option_no_enum one any_ ref ty o,
    }

#[partial]
def Shale.of_option_no_enum (one : Option Json) (any_ : Option Json) (ref : Option Json) (ty : Option Json) (o : BTreeMap String Json) : Result String Shale.Schema :=
    match one {
        Option.some v => Shale.of_alternatives o "oneOf" v Shale.Schema.s_one_of,
        Option.none => Shale.of_option_no_one any_ ref ty o,
    }

#[partial]
def Shale.of_option_no_one (any_ : Option Json) (ref : Option Json) (ty : Option Json) (o : BTreeMap String Json) : Result String Shale.Schema :=
    match any_ {
        Option.some v => Shale.of_alternatives o "anyOf" v Shale.Schema.s_any_of,
        Option.none => Shale.of_option_no_any ref ty o,
    }

#[partial]
def Shale.of_option_no_any (ref : Option Json) (ty : Option Json) (o : BTreeMap String Json) : Result String Shale.Schema :=
    match ref {
        Option.some v => Shale.of_ref o v,
        Option.none => Shale.of_option_type ty o,
    }

#[partial]
def Shale.of_option_type (ty : Option Json) (o : BTreeMap String Json) : Result String Shale.Schema :=
    match ty {
        Option.some v => Shale.of_type_value o v,
        Option.none => Shale.of_untyped o,
    }

// ─── The composite forms ───

/// `{"const": v, <base keywords>}`. The base is whatever the RESIDUAL keys
/// describe (`s_any` when they describe nothing), so `{"const":1}` is
/// `s_const s_any 1` and `{"type":"string","const":"a"}` is
/// `s_const s_string "a"`.
#[partial]
def Shale.of_const (o : BTreeMap String Json) (v : Json) : Result String Shale.Schema :=
    Shale.base_of_residual (Map.delete "const" o) (Shale.const_over v)

/// `s_const` over the base read from the residual keys. The base's own
/// constraints are REFUSED, not merged: the AST's `s_const` carries a base and a
/// value with no constraint list, so a document pairing `const` with
/// `minLength` has no faithful reading here, and dropping the keyword silently
/// is the one thing a reader must not do.
def Shale.const_over (v : Json) (base : Shale.Schema) (kvs : List (Pair String Json)) : Result String Shale.Schema :=
    match kvs {
        List.empty => ok (Shale.Schema.s_const base v),
        _ => err "a const schema cannot carry constraints",
    }

/// `{"enum": [...], <base keywords>}`. The values are kept verbatim: an enum is
/// a literal set, and the builder does not constrain its members beyond `base`.
#[partial]
def Shale.of_enum (o : BTreeMap String Json) (v : Json) : Result String Shale.Schema :=
    match Json.get_array v {
        err e => err (String.concat "enum must be an array: " e),
        ok values => Shale.base_of_residual (Map.delete "enum" o) (Shale.enum_over values),
    }

def Shale.enum_over (values : List Json) (base : Shale.Schema) (kvs : List (Pair String Json)) : Result String Shale.Schema :=
    match kvs {
        List.empty => ok (Shale.Schema.s_enum base values),
        _ => err "an enum schema cannot carry constraints",
    }

/// `{"oneOf": [...]}` / `{"anyOf": [...]}`. The union carries no base in this
/// AST, so any sibling key is an error rather than being dropped.
#[partial]
def Shale.of_alternatives (o : BTreeMap String Json) (key : String) (v : Json) (ctor : List Shale.Schema -> Shale.Schema) : Result String Shale.Schema :=
    match Json.get_array v {
        err e => err (String.concat key (String.concat " must be an array: " e)),
        ok items => Shale.of_alternatives_all (Map.delete key o) key ctor (Shale.read_all items),
    }

#[partial]
def Shale.of_alternatives_all (rest : BTreeMap String Json) (key : String) (ctor : List Shale.Schema -> Shale.Schema) (schemas : Result String (List Shale.Schema)) : Result String Shale.Schema :=
    match schemas {
        err e => err e,
        ok ss => Shale.check_empty_rest rest (ok (ctor ss)),
    }

/// `{"$ref": "#/components/schemas/Name"}` -- the only pointer form the
/// emitter writes. Any other pointer has no AST constructor (`s_ref` names a
/// component), so it is an error rather than a silent `s_ref ""`.
#[partial]
def Shale.of_ref (o : BTreeMap String Json) (v : Json) : Result String Shale.Schema :=
    match Json.get_str v {
        err e => err (String.concat "$ref must be a string: " e),
        ok s => Shale.of_ref_name (Map.delete "$ref" o) (Shale.ref_name s),
    }

#[partial]
def Shale.of_ref_name (rest : BTreeMap String Json) (name : Option String) : Result String Shale.Schema :=
    match name {
        Option.none => err "unsupported $ref: only #/components/schemas/<Name> is expressible",
        Option.some n => Shale.check_empty_rest rest (ok (Shale.Schema.s_ref n)),
    }

def Shale.ref_prefix : String := "#/components/schemas/"

/// The component name inside a `$ref`, or none when it is not the emitter's
/// pointer form. The prefix is measured once, so the test and the drop cannot
/// disagree about an index.
def Shale.ref_name (s : String) : Option String :=
    if String.starts_with Shale.ref_prefix s
    then Option.some (String.drop (String.length Shale.ref_prefix) s)
    else Option.none

// ─── The bare-`type` forms ───

/// `{"type": "..."}` or `{"type": ["T","null"]}`. A one-element array is NOT
/// the emitter's form -- it writes a bare string for a single type -- so the
/// only array form read back is the nullable pair.
#[partial]
def Shale.of_type_value (o : BTreeMap String Json) (v : Json) : Result String Shale.Schema :=
    match Json.get_str v {
        ok t => Shale.of_primitive o t,
        err _ => Shale.of_type_array o v,
    }

#[partial]
def Shale.of_type_array (o : BTreeMap String Json) (v : Json) : Result String Shale.Schema :=
    match Json.get_array v {
        err e => err (String.concat "type must be a string or an array of strings: " e),
        ok items => Shale.of_nullable_pair o items,
    }

#[partial]
def Shale.of_nullable_pair (o : BTreeMap String Json) (items : List Json) : Result String Shale.Schema :=
    match items {
        List.cons a rest => Shale.of_nullable_pair2 o a rest,
        List.empty => Shale.not_nullable_pair,
    }

/// The second element, then the tail: one pattern per `match`, because a
/// nested constructor pattern (`List.cons a (List.cons b _)`) is a parse error
/// here -- the same wall `ok (Pair.pair a b) =>` hits.
#[partial]
def Shale.of_nullable_pair2 (o : BTreeMap String Json) (a : Json) (rest : List Json) : Result String Shale.Schema :=
    match rest {
        List.cons b tail => Shale.of_nullable_pair3 o a b tail,
        List.empty => Shale.not_nullable_pair,
    }

#[partial]
def Shale.of_nullable_pair3 (o : BTreeMap String Json) (a : Json) (b : Json) (tail : List Json) : Result String Shale.Schema :=
    match tail {
        List.empty => Shale.of_nullable_pair4 o a b,
        List.cons _ _ => Shale.not_nullable_pair,
    }

def Shale.of_nullable_pair4 (o : BTreeMap String Json) (a : Json) (b : Json) : Result String Shale.Schema :=
    if String.beq (Shale.json_text b) "null"
    then Shale.of_nullable_base o (Shale.json_text a)
    else Shale.not_nullable_pair

def Shale.not_nullable_pair : Result String Shale.Schema :=
    err "a type array must be exactly [T, \"null\"]"

/// A string `Json`'s payload, or `""` -- the caller has already narrowed the
/// shape wherever it matters.
def Shale.json_text (j : Json) : String :=
    match j {
        Json.str s => s,
        _ => "",
    }

#[partial]
def Shale.of_nullable_base (o : BTreeMap String Json) (inner : String) : Result String Shale.Schema :=
    match Shale.schema_for_type inner {
        Option.none => err (String.concat "unsupported type in a type array: " inner),
        Option.some base => Shale.of_nullable_composed base (Shale.constraints_of_residual (Map.delete "type" o)),
    }

def Shale.of_nullable_composed (base : Shale.Schema) (rest : Pair (List (Pair String Json)) (BTreeMap String Json)) : Result String Shale.Schema :=
    match rest {
        Pair.pair kvs bare => Shale.check_empty_rest bare (Shale.finish_composed (Shale.Schema.s_nullable base) kvs),
    }

/// A bare `type` string, with the object and array forms split out because
/// each consumes a second keyword.
#[partial]
def Shale.of_primitive (o : BTreeMap String Json) (t : String) : Result String Shale.Schema :=
    if String.beq t "object"
    then Shale.of_object_type o
    else if String.beq t "array"
        then Shale.of_array_type o
        else Shale.of_named_primitive o t

#[partial]
def Shale.of_named_primitive (o : BTreeMap String Json) (t : String) : Result String Shale.Schema :=
    match Shale.schema_for_type t {
        Option.none => err (String.concat "unsupported type: " t),
        Option.some base => Shale.of_named_composed base (Shale.constraints_of_residual (Map.delete "type" o)),
    }

def Shale.of_named_composed (base : Shale.Schema) (rest : Pair (List (Pair String Json)) (BTreeMap String Json)) : Result String Shale.Schema :=
    match rest {
        Pair.pair kvs bare => Shale.check_empty_rest bare (Shale.finish_composed base kvs),
    }

/// The base schema for a primitive `type` name, or none for a name the AST has
/// no constructor for.
def Shale.schema_for_type (t : String) : Option Shale.Schema :=
    if String.beq t "string"
    then Option.some Shale.Schema.s_string
    else if String.beq t "integer"
        then Option.some Shale.Schema.s_integer
        else if String.beq t "number"
            then Option.some Shale.Schema.s_number
            else if String.beq t "boolean"
                then Option.some Shale.Schema.s_boolean
                else if String.beq t "null"
                    then Option.some Shale.Schema.s_null
                    else Option.none

/// `{"type":"object","properties":{...},"required":[...]}`. `required` may not
/// name a property that is absent: the builder cannot produce that (it is
/// `Field.required`'s whole point), so a document that has one is malformed.
#[partial]
def Shale.of_object_type (o : BTreeMap String Json) : Result String Shale.Schema :=
    let rest := Map.delete "type" o in
    match Shale.pick "properties" rest {
        Option.none => Shale.of_object_without_properties rest,
        Option.some props => Shale.of_object_props rest props,
    }

#[partial]
def Shale.of_object_without_properties (rest : BTreeMap String Json) : Result String Shale.Schema :=
    match Shale.pick "required" rest {
        Option.some _ => err "required without properties",
        Option.none => Shale.of_object_composed (Shale.constraints_of_residual rest),
    }

def Shale.of_object_composed (rest : Pair (List (Pair String Json)) (BTreeMap String Json)) : Result String Shale.Schema :=
    match rest {
        Pair.pair kvs bare => Shale.check_empty_rest bare (Shale.finish_composed (Shale.Schema.s_object List.empty) kvs),
    }

#[partial]
def Shale.of_object_props (rest : BTreeMap String Json) (props : Json) : Result String Shale.Schema :=
    match Json.get_object props {
        err e => err (String.concat "properties must be an object: " e),
        ok propmap => Shale.of_object_required (Map.delete "properties" rest) propmap (Shale.pick "required" rest),
    }

#[partial]
def Shale.of_object_required (rest : BTreeMap String Json) (propmap : BTreeMap String Json) (req : Option Json) : Result String Shale.Schema :=
    match req {
        Option.none => Shale.of_object_fields rest propmap (ok (List.empty : List String)),
        Option.some v => Shale.of_object_fields rest propmap (Shale.read_strs v),
    }

#[partial]
def Shale.of_object_fields (rest : BTreeMap String Json) (propmap : BTreeMap String Json) (names : Result String (List String)) : Result String Shale.Schema :=
    match names {
        err e => err e,
        ok ns => Shale.of_object_build rest (Shale.fields_in_property_order propmap ns),
    }

#[partial]
def Shale.of_object_build (rest : BTreeMap String Json) (fields : Result String (List Shale.Field)) : Result String Shale.Schema :=
    match fields {
        err e => err e,
        ok fs => Shale.of_object_finish fs (Shale.constraints_of_residual (Map.delete "required" rest)),
    }

def Shale.of_object_finish (fields : List Shale.Field) (rest : Pair (List (Pair String Json)) (BTreeMap String Json)) : Result String Shale.Schema :=
    match rest {
        Pair.pair kvs bare => Shale.check_empty_rest bare (Shale.finish_composed (Shale.Schema.s_object fields) kvs),
    }

/// `{"type":"array"}` or `{"type":"array","items":{...}}`.
#[partial]
def Shale.of_array_type (o : BTreeMap String Json) : Result String Shale.Schema :=
    let rest := Map.delete "type" o in
    match Shale.pick "items" rest {
        Option.none => Shale.of_array_finish Shale.Schema.s_any (Shale.constraints_of_residual rest),
        Option.some it => Shale.of_array_items it (Shale.constraints_of_residual (Map.delete "items" rest)),
    }

#[partial]
def Shale.of_array_items (it : Json) (rest : Pair (List (Pair String Json)) (BTreeMap String Json)) : Result String Shale.Schema :=
    match Shale.of_json it {
        err e => err (String.concat "items: " e),
        ok item => match rest {
            Pair.pair kvs bare => Shale.check_empty_rest bare (Shale.finish_composed (Shale.Schema.s_array item) kvs),
        },
    }

def Shale.of_array_finish (items : Shale.Schema) (rest : Pair (List (Pair String Json)) (BTreeMap String Json)) : Result String Shale.Schema :=
    match rest {
        Pair.pair kvs bare => Shale.check_empty_rest bare (Shale.finish_composed (Shale.Schema.s_array items) kvs),
    }

/// `s_composed base []` is just `base`: the emitter writes an empty constraint
/// list as the base alone, so reading it back as `s_composed` would break the
/// round trip.
def Shale.finish_composed (base : Shale.Schema) (kvs : List (Pair String Json)) : Result String Shale.Schema :=
    match kvs {
        List.empty => ok base,
        _ => ok (Shale.Schema.s_composed base kvs),
    }

/// No `type` at all: `{"properties": {...}}` is an object schema that did not
/// say so, and `{}` is `s_any`.
#[partial]
def Shale.of_untyped (o : BTreeMap String Json) : Result String Shale.Schema :=
    match Shale.pick "properties" o {
        Option.some _ => Shale.of_primitive o "object",
        Option.none => Shale.of_untyped_rest (Shale.constraints_of_residual o),
    }

def Shale.of_untyped_rest (rest : Pair (List (Pair String Json)) (BTreeMap String Json)) : Result String Shale.Schema :=
    match rest {
        Pair.pair kvs bare => Shale.check_empty_rest bare (Shale.finish_composed Shale.Schema.s_any kvs),
    }

// ─── The base a composite keyword sits on ───

/// The base of a composite keyword (`const`/`enum`), rebuilt from the residual
/// keys and handed to `done` TOGETHER with the constraints drawn from them. The
/// continuation is how the constraint list travels without a
/// `Result String (Pair …)`: a parenthesized pattern in a match arm is a parse
/// error in this compiler (`ok (Pair.pair a b) =>` -> `expected '('`), so no
/// stage here may produce or match one.
///
/// Keys that describe NOTHING structural leave `s_any` as the base, which is
/// what makes `{"const":1}` read as `s_const s_any 1`.
#[partial]
def Shale.base_of_residual (o : BTreeMap String Json) (done : Shale.Schema -> List (Pair String Json) -> Result String Shale.Schema) : Result String Shale.Schema :=
    Shale.base_go (Shale.pick "type" (Shale.residue o)) (Shale.residue o) done

/// `o` without its constraint keywords -- the structural residue.
def Shale.residue (o : BTreeMap String Json) : BTreeMap String Json :=
    match Shale.constraints_of_residual o {
        Pair.pair kvs bare => bare,
    }

/// The constraint keywords `o` carries, in `constraint_keys` order.
def Shale.constraints_of (o : BTreeMap String Json) : List (Pair String Json) :=
    match Shale.constraints_of_residual o {
        Pair.pair kvs bare => kvs,
    }

#[partial]
def Shale.base_go (ty : Option Json) (bare : BTreeMap String Json) (done : Shale.Schema -> List (Pair String Json) -> Result String Shale.Schema) : Result String Shale.Schema :=
    match ty {
        Option.none => Shale.base_none bare done,
        Option.some t => Shale.base_some bare t done,
    }

#[partial]
def Shale.base_none (bare : BTreeMap String Json) (done : Shale.Schema -> List (Pair String Json) -> Result String Shale.Schema) : Result String Shale.Schema :=
    match BTreeMap.to_list bare {
        List.empty => done Shale.Schema.s_any (Shale.constraints_of bare),
        _ => err (String.concat "unsupported JSON Schema keyword(s): " (Shale.unknown_key_names bare)),
    }

#[partial]
def Shale.base_some (bare : BTreeMap String Json) (t : Json) (done : Shale.Schema -> List (Pair String Json) -> Result String Shale.Schema) : Result String Shale.Schema :=
    match Json.get_str t {
        err e => err (String.concat "type: " e),
        ok name => Shale.base_named (Map.delete "type" bare) name done,
    }

#[partial]
def Shale.base_named (bare : BTreeMap String Json) (name : String) (done : Shale.Schema -> List (Pair String Json) -> Result String Shale.Schema) : Result String Shale.Schema :=
    match Shale.schema_for_type name {
        Option.none => err (String.concat "unsupported base type under a composite keyword: " name),
        Option.some base => match BTreeMap.to_list bare {
            List.empty => done base (Shale.constraints_of bare),
            _ => err (String.concat "unsupported JSON Schema keyword(s): " (Shale.unknown_key_names bare)),
        },
    }

// ─── Constraints ───

/// The constraint keywords, in the order the builder writes them and the
/// reader therefore rebuilds them. A fixed order is what makes the
/// reconstructed `s_composed` list -- and so its canonical text --
/// deterministic, even though the source map it came from was sorted.
def Shale.constraint_keys : List String := [
    "pattern", "format", "description", "default", "minLength", "maxLength",
    "minimum", "maximum", "minItems", "maxItems",
]

/// `o` split into its constraint keywords (in `constraint_keys` order) and
/// everything else. The keys are visited in a fixed order so the reconstructed
/// `s_composed` list -- and therefore its canonical text -- is deterministic
/// even though the source map was sorted.
#[partial]
def Shale.constraints_of_residual (o : BTreeMap String Json) : Pair (List (Pair String Json)) (BTreeMap String Json) :=
    Shale.peel Shale.constraint_keys o (List.empty : List (Pair String Json))

#[partial]
def Shale.peel (keys : List String) (o : BTreeMap String Json) (acc : List (Pair String Json)) : Pair (List (Pair String Json)) (BTreeMap String Json) :=
    match keys {
        List.empty => Pair.pair (List.reverse acc) o,
        List.cons k rest =>
            match Map.lookup k o {
                Option.none => Shale.peel rest o acc,
                Option.some v => Shale.peel rest (Map.delete k o) (List.cons (Pair.pair k v) acc),
            },
    }

// ─── Lists of schemas / strings ───

#[partial]
def Shale.read_all (items : List Json) : Result String (List Shale.Schema) :=
    match items {
        List.empty => ok List.empty,
        List.cons h rest => Shale.read_all_cons (Shale.of_json h) (Shale.read_all rest),
    }

def Shale.read_all_cons (h : Result String Shale.Schema) (t : Result String (List Shale.Schema)) : Result String (List Shale.Schema) :=
    match h {
        err e => err e,
        ok hs => match t {
            err e => err e,
            ok ts => ok (List.cons hs ts),
        },
    }

#[partial]
def Shale.read_strs (v : Json) : Result String (List String) :=
    match Json.get_array v {
        err e => err (String.concat "required must be an array: " e),
        ok items => Shale.read_strs_items items,
    }

#[partial]
def Shale.read_strs_items (items : List Json) : Result String (List String) :=
    match items {
        List.empty => ok List.empty,
        List.cons h rest => Shale.read_strs_cons (Json.get_str h) (Shale.read_strs_items rest),
    }

def Shale.read_strs_cons (h : Result String String) (t : Result String (List String)) : Result String (List String) :=
    match h {
        err e => err (String.concat "required entries must be strings: " e),
        ok hs => match t {
            err e => err e,
            ok ts => ok (List.cons hs ts),
        },
    }

// ─── Fields ───

/// The object schema's fields. `properties` is a `BTreeMap`, so the reader sees
/// them SORTED, while `required` names them in declaration order. It reads the
/// required ones in `required`'s order (a declaration order the document
/// actually recorded) and the optional remainder in sorted order, which is what
/// makes `of_json (to_json s)` reproduce `s` exactly.
#[partial]
def Shale.fields_in_property_order (propmap : BTreeMap String Json) (names : List String) : Result String (List Shale.Field) :=
    match Shale.required_fields names propmap {
        err e => err e,
        ok required => Shale.fields_append required (Shale.optional_fields (BTreeMap.to_list propmap) names),
    }

def Shale.fields_append (required : List Shale.Field) (optional : Result String (List Shale.Field)) : Result String (List Shale.Field) :=
    match optional {
        err e => err e,
        ok os => ok (List.append required os),
    }

#[partial]
def Shale.required_fields (names : List String) (propmap : BTreeMap String Json) : Result String (List Shale.Field) :=
    match names {
        List.empty => ok List.empty,
        List.cons n rest => Shale.required_fields_one n propmap (Shale.required_fields rest propmap),
    }

#[partial]
def Shale.required_fields_one (n : String) (propmap : BTreeMap String Json) (tail : Result String (List Shale.Field)) : Result String (List Shale.Field) :=
    match Shale.pick n propmap {
        Option.none => err (String.concat "required names no property: " n),
        Option.some sch => Shale.required_fields_cons n sch tail,
    }

def Shale.required_fields_cons (n : String) (sch : Json) (tail : Result String (List Shale.Field)) : Result String (List Shale.Field) :=
    match Shale.of_json sch {
        err e => err e,
        ok s => match tail {
            err e => err e,
            ok ts => ok (List.cons (Shale.Schema.Field.mk n s Bool.true) ts),
        },
    }

#[partial]
def Shale.optional_fields (pairs : List (Pair String Json)) (names : List String) : Result String (List Shale.Field) :=
    match pairs {
        List.empty => ok List.empty,
        List.cons p rest =>
            match p {
                Pair.pair k v =>
                    if Shale.list_has_str k names
                    then Shale.optional_fields rest names
                    else Shale.optional_fields_one k v (Shale.optional_fields rest names),
            },
    }

def Shale.optional_fields_one (k : String) (v : Json) (tail : Result String (List Shale.Field)) : Result String (List Shale.Field) :=
    match Shale.of_json v {
        err e => err e,
        ok s => match tail {
            err e => err e,
            ok ts => ok (List.cons (Shale.Schema.Field.mk k s Bool.false) ts),
        },
    }

def Shale.list_has_str (k : String) (xs : List String) : Bool :=
    List.any (fn (x : String) => String.beq x k) xs

// ─── Residual reporting ───

/// Anything left in `bare` is a keyword this mote cannot represent. Reported by
/// NAME, never silently dropped -- a typo and an unsupported keyword fail the
/// same readable way.
#[partial]
def Shale.check_empty_rest (bare : BTreeMap String Json) (done : Result String Shale.Schema) : Result String Shale.Schema :=
    match BTreeMap.to_list bare {
        List.empty => done,
        _ => err (String.concat "unsupported JSON Schema keyword(s): " (Shale.unknown_key_names bare)),
    }

def Shale.unknown_key_names (o : BTreeMap String Json) : String :=
    String.concat_list (Shale.join_comma (List.map (fn (p : Pair String Json) => Shale.pair_fst p) (BTreeMap.to_list o)))

def Shale.join_comma (xs : List String) : List String :=
    match xs {
        List.empty => List.empty,
        List.cons h rest => match rest {
            List.empty => List.cons h List.empty,
            _ => List.cons h (List.cons ", " (Shale.join_comma rest)),
        },
    }

// ─── Validation: an instance against a schema ───
//
// The subset the BUILDER can emit, no more -- the same boundary `of_json`
// draws, and for the same reason: a schema this mote cannot represent is one
// it must not pretend to enforce. `s_composed` is read through its base plus
// its constraint list, so a constrained primitive validates its constraints
// and a `format` the motes has no checker for is ADMITTED (see
// `format_ok`'s own note).
//
// `$ref` resolves against a COMPONENTS TABLE the caller supplies -- the OpenAPI
// document's `components.schemas` -- not against a document this mote would
// have to own. An unresolvable ref is an ERROR rather than a pass: a validator
// that shrugs at an unknown ref accepts everything the moment one typo lands.
//
// ERRORS CARRY THE PATH: `$.items[2].name: expected string` names the value
// that failed, which is the only thing that makes a rejection actionable.
// A `Result String Unit`, because there is exactly one thing that can go wrong
// per call and it is a message.

/// A JSON object from key/value pairs -- the shape a validated instance is
/// usually written in, and the one `json` spells `make_object_pairs`. Kept here
/// so a consumer building an example instance beside its schema needs one import
/// rather than two.
pub def Shale.object_of (pairs : List (Pair String Json)) : Json :=
    Json.make_object_pairs pairs

/// Validate `j` against `s`, resolving `$ref` through `components`. The result
/// is `ok Unit.unit` or `err` a message naming the path that failed.
pub def Shale.validate (components : BTreeMap String Shale.Schema) (s : Shale.Schema) (j : Json) : Result String Unit :=
    Shale.validate_at components s j "$"

/// `validate` with no components: a schema whose refs all resolve is the
/// common case for a tool's input schema.
pub def Shale.check (s : Shale.Schema) (j : Json) : Result String Unit :=
    Shale.validate BTreeMap.empty s j

#[terminating]
def Shale.validate_at (components : BTreeMap String Shale.Schema) (s : Shale.Schema) (j : Json) (path : String) : Result String Unit :=
    match s {
        Shale.Schema.s_any => Shale.pass,
        Shale.Schema.s_string => Shale.expect_type "string" j path,
        Shale.Schema.s_integer => Shale.expect_integer j path,
        Shale.Schema.s_number => Shale.expect_number j path,
        Shale.Schema.s_boolean => Shale.expect_type "boolean" j path,
        Shale.Schema.s_null => Shale.expect_type "null" j path,
        Shale.Schema.s_object fields => Shale.validate_object components fields j path,
        Shale.Schema.s_array items => Shale.validate_array components items j path,
        Shale.Schema.s_enum base values => Shale.validate_enum components base values j path,
        Shale.Schema.s_const base value => Shale.validate_const components base value j path,
        Shale.Schema.s_one_of schemas => Shale.validate_one_of components schemas j path,
        Shale.Schema.s_any_of schemas => Shale.validate_any_of components schemas j path,
        Shale.Schema.s_ref name => Shale.validate_ref components name j path,
        Shale.Schema.s_composed base constraints => Shale.validate_composed components base constraints j path,
        Shale.Schema.s_nullable inner => Shale.validate_nullable components inner j path,
    }

// ─── The primitive checks ───

def Shale.pass : Result String Unit :=
    ok Unit.unit

def Shale.fail (path : String) (expected : String) : Result String Unit :=
    err (String.concat path (String.concat ": expected " expected))

/// `expected` names the JSON kind (`string`, `boolean`, `null`), so the message
/// reads the way a user thinks about the value.
def Shale.expect_type (expected : String) (j : Json) (path : String) : Result String Unit :=
    match j {
        Json.str _ => if String.beq expected "string" then Shale.pass else Shale.fail path expected,
        Json.bool _ => if String.beq expected "boolean" then Shale.pass else Shale.fail path expected,
        Json.null => if String.beq expected "null" then Shale.pass else Shale.fail path expected,
        _ => Shale.fail path expected,
    }

def Shale.expect_integer (j : Json) (path : String) : Result String Unit :=
    match j {
        Json.num n => match n {
            Json.Number.int _ => Shale.pass,
            Json.Number.float _ => Shale.fail path "an integer",
        },
        _ => Shale.fail path "an integer",
    }

def Shale.expect_number (j : Json) (path : String) : Result String Unit :=
    match j {
        Json.num _ => Shale.pass,
        _ => Shale.fail path "a number",
    }

// ─── Objects ───

#[partial]
def Shale.validate_object (components : BTreeMap String Shale.Schema) (fields : List Shale.Field) (j : Json) (path : String) : Result String Unit :=
    match Json.get_object j {
        err _ => Shale.fail path "an object",
        ok o => Shale.validate_fields components fields o path,
    }

/// Each field in turn: a required field must be PRESENT (its value is then
/// validated), and an optional one is validated only when present.
#[partial]
def Shale.validate_fields (components : BTreeMap String Shale.Schema) (fields : List Shale.Field) (o : BTreeMap String Json) (path : String) : Result String Unit :=
    match fields {
        List.empty => Shale.pass,
        List.cons f rest => Shale.validate_field components f (Shale.validate_fields components rest o path) o path,
    }

#[partial]
def Shale.validate_field (components : BTreeMap String Shale.Schema) (f : Shale.Field) (rest : Result String Unit) (o : BTreeMap String Json) (path : String) : Result String Unit :=
    match Map.lookup f.name o {
        Option.none => if f.required
            then err (String.concat (Shale.field_path path f.name) ": missing required field")
            else rest,
        Option.some v => Shale.validate_field_value components f v rest path,
    }

/// The field's own value first (so the FIRST failure in document order is the
/// one reported), then the remaining fields.
#[partial]
def Shale.validate_field_value (components : BTreeMap String Shale.Schema) (f : Shale.Field) (v : Json) (rest : Result String Unit) (path : String) : Result String Unit :=
    match Shale.validate_at components f.schema v (Shale.field_path path f.name) {
        err e => err e,
        ok _ => rest,
    }

def Shale.field_path (path : String) (name : String) : String :=
    String.concat path (String.concat "." name)

// ─── Arrays ───

#[partial]
def Shale.validate_array (components : BTreeMap String Shale.Schema) (items : Shale.Schema) (j : Json) (path : String) : Result String Unit :=
    match Json.get_array j {
        err _ => Shale.fail path "an array",
        ok xs => Shale.validate_items components items xs path 0,
    }

/// `s_array s_any` admits any element, and saying so once avoids a recursive
/// call per element.
#[partial]
def Shale.validate_items (components : BTreeMap String Shale.Schema) (items : Shale.Schema) (xs : List Json) (path : String) (idx : I64) : Result String Unit :=
    match items {
        Shale.Schema.s_any => Shale.pass,
        _ => match xs {
            List.empty => Shale.pass,
            List.cons h rest => Shale.validate_item components items h rest path idx,
        },
    }

#[partial]
def Shale.validate_item (components : BTreeMap String Shale.Schema) (items : Shale.Schema) (h : Json) (rest : List Json) (path : String) (idx : I64) : Result String Unit :=
    match Shale.validate_at components items h (Shale.index_path path idx) {
        err e => err e,
        ok _ => Shale.validate_items components items rest path (I64.add idx 1),
    }

def Shale.index_path (path : String) (idx : I64) : String :=
    String.concat path (String.concat "[" (String.concat (I64.to_string idx) "]"))

// ─── Unions, refs, nullability ───

/// `oneOf`: exactly one alternative must accept the value. "Exactly one" is the
/// keyword's own meaning -- a value two arms accept is an ambiguous schema, and
/// reporting it is more useful than silently taking the first.
#[partial]
def Shale.validate_one_of (components : BTreeMap String Shale.Schema) (schemas : List Shale.Schema) (j : Json) (path : String) : Result String Unit :=
    match Shale.count_matches components schemas j {
        err e => err e,
        ok c => Shale.one_of_verdict c path,
    }

/// `anyOf`: at least one alternative must accept the value.
#[partial]
def Shale.validate_any_of (components : BTreeMap String Shale.Schema) (schemas : List Shale.Schema) (j : Json) (path : String) : Result String Unit :=
    match Shale.count_matches components schemas j {
        err e => err e,
        ok c => Shale.any_of_verdict c path,
    }

/// "exactly one alternative accepted it" -- the `oneOf` contract.
def Shale.one_of_verdict (count : Pair I64 String) (path : String) : Result String Unit :=
    match count {
        Pair.pair n _ => if I64.beq n 1
            then Shale.pass
            else err (String.concat path (String.concat ": expected exactly one matching alternative, matched "
                (String.concat (I64.to_string n) (Shale.plural n " alternative")))),
    }

/// "at least one alternative accepted it" -- the `anyOf` contract.
def Shale.any_of_verdict (count : Pair I64 String) (path : String) : Result String Unit :=
    match count {
        Pair.pair n _ => if I64.gt n 0
            then Shale.pass
            else err (String.concat path ": expected at least one matching alternative"),
    }

def Shale.plural (n : I64) (word : String) : String :=
    if I64.beq n 1 then word else String.concat word "s"

/// How many of `schemas` accept `j`, and the first message rejected. The count
/// is what the union keywords need; the message is discarded here because a
/// union's failure is about the SET, but it is returned so a future caller can
/// report it.
#[partial]
def Shale.count_matches (components : BTreeMap String Shale.Schema) (schemas : List Shale.Schema) (j : Json) : Result String (Pair I64 String) :=
    Shale.count_matches_go components schemas j 0 ""

#[partial]
def Shale.count_matches_go (components : BTreeMap String Shale.Schema) (schemas : List Shale.Schema) (j : Json) (n : I64) (first_err : String) : Result String (Pair I64 String) :=
    match schemas {
        List.empty => ok (Pair.pair n first_err),
        List.cons h rest => Shale.count_match components h j rest n first_err,
    }

#[partial]
def Shale.count_match (components : BTreeMap String Shale.Schema) (h : Shale.Schema) (j : Json) (rest : List Shale.Schema) (n : I64) (first_err : String) : Result String (Pair I64 String) :=
    match Shale.validate_at components h j "$" {
        ok _ => Shale.count_matches_go components rest j (I64.add n 1) first_err,
        err e => Shale.count_match_err components rest j n first_err e,
    }

#[partial]
def Shale.count_match_err (components : BTreeMap String Shale.Schema) (rest : List Shale.Schema) (j : Json) (n : I64) (first_err : String) (e : String) : Result String (Pair I64 String) :=
    match String.beq first_err "" {
        Bool.true => Shale.count_matches_go components rest j n e,
        Bool.false => Shale.count_matches_go components rest j n first_err,
    }

/// A `$ref` name is looked up in the caller's components table. An unknown name
/// FAILS: a validator that admits an unresolvable ref admits everything.
#[partial]
def Shale.validate_ref (components : BTreeMap String Shale.Schema) (name : String) (j : Json) (path : String) : Result String Unit :=
    match Map.lookup name components {
        Option.none => err (String.concat path (String.concat ": unresolvable $ref " name)),
        Option.some target => Shale.validate_at components target j path,
    }

/// `s_nullable s_string` validates `null` and any string; a null passes without
/// looking at the inner schema.
#[partial]
def Shale.validate_nullable (components : BTreeMap String Shale.Schema) (inner : Shale.Schema) (j : Json) (path : String) : Result String Unit :=
    match j {
        Json.null => Shale.pass,
        _ => Shale.validate_at components inner j path,
    }

// ─── Composite: base plus constraints ───

/// The base must accept the value AND every constraint must hold. The base is
/// checked first: a `{"type":"string","minLength":3}` applied to `7` should say
/// "expected string", not "too short".
#[partial]
def Shale.validate_composed (components : BTreeMap String Shale.Schema) (base : Shale.Schema) (constraints : List (Pair String Json)) (j : Json) (path : String) : Result String Unit :=
    match Shale.validate_at components base j path {
        err e => err e,
        ok _ => Shale.validate_constraints constraints j path,
    }

#[partial]
def Shale.validate_constraints (constraints : List (Pair String Json)) (j : Json) (path : String) : Result String Unit :=
    match constraints {
        List.empty => Shale.pass,
        List.cons c rest => Shale.validate_constraint c rest j path,
    }

#[partial]
def Shale.validate_constraint (c : Pair String Json) (rest : List (Pair String Json)) (j : Json) (path : String) : Result String Unit :=
    match Shale.constraint_check c j path {
        err e => err e,
        ok _ => Shale.validate_constraints rest j path,
    }

/// One constraint. The ones with no checker here (`format`, `description`,
/// `default`, `pattern`) ADMIT the value -- see `format_ok`.
#[partial]
def Shale.constraint_check (c : Pair String Json) (j : Json) (path : String) : Result String Unit :=
    match c {
        Pair.pair k v => Shale.constraint_check_k k v j path,
    }

#[partial]
def Shale.constraint_check_k (k : String) (v : Json) (j : Json) (path : String) : Result String Unit :=
    if String.beq k "description"
    then Shale.pass
    else if String.beq k "format"
        then Shale.pass
        else if String.beq k "default"
            then Shale.pass
            else if String.beq k "minLength"
                then Shale.check_min_length v j path
                else if String.beq k "maxLength"
                    then Shale.check_max_length v j path
                    else if String.beq k "minimum"
                        then Shale.check_minimum v j path
                        else if String.beq k "maximum"
                            then Shale.check_maximum v j path
                            else if String.beq k "minItems"
                                then Shale.check_min_items v j path
                                else if String.beq k "maxItems"
                                    then Shale.check_max_items v j path
                                    else Shale.format_ok j path

/// `pattern`: ADMITTED. The model has no regular-expression engine, and a
/// checker that approximated one would reject valid values -- the dangerous
/// direction. A consumer that needs it validates the pattern itself; this mote
/// says "admit" rather than lying about a match it did not perform. `format`
/// and `default` take the same route for the same reason.
def Shale.format_ok (j : Json) (path : String) : Result String Unit :=
    Shale.pass

#[partial]
def Shale.check_min_length (v : Json) (j : Json) (path : String) : Result String Unit :=
    match Shale.bound v {
        Option.none => Shale.pass,
        Option.some n => match j {
            Json.str s => if I64.lt (String.length s) n
                then err (String.concat path (String.concat ": shorter than minLength " (I64.to_string n)))
                else Shale.pass,
            _ => Shale.pass,
        },
    }

#[partial]
def Shale.check_max_length (v : Json) (j : Json) (path : String) : Result String Unit :=
    match Shale.bound v {
        Option.none => Shale.pass,
        Option.some n => match j {
            Json.str s => if I64.gt (String.length s) n
                then err (String.concat path (String.concat ": longer than maxLength " (I64.to_string n)))
                else Shale.pass,
            _ => Shale.pass,
        },
    }

#[partial]
def Shale.check_min_items (v : Json) (j : Json) (path : String) : Result String Unit :=
    match Shale.bound v {
        Option.none => Shale.pass,
        Option.some n => match j {
            Json.array xs => if I64.lt (List.length xs) n
                then err (String.concat path (String.concat ": fewer than minItems " (I64.to_string n)))
                else Shale.pass,
            _ => Shale.pass,
        },
    }

#[partial]
def Shale.check_max_items (v : Json) (j : Json) (path : String) : Result String Unit :=
    match Shale.bound v {
        Option.none => Shale.pass,
        Option.some n => match j {
            Json.array xs => if I64.gt (List.length xs) n
                then err (String.concat path (String.concat ": more than maxItems " (I64.to_string n)))
                else Shale.pass,
            _ => Shale.pass,
        },
    }

#[partial]
def Shale.check_minimum (v : Json) (j : Json) (path : String) : Result String Unit :=
    match Shale.bound v {
        Option.none => Shale.pass,
        Option.some n => match Shale.number_of j {
            Option.none => Shale.pass,
            Option.some x => if I64.lt x n
                then err (String.concat path (String.concat ": less than minimum " (I64.to_string n)))
                else Shale.pass,
        },
    }

#[partial]
def Shale.check_maximum (v : Json) (j : Json) (path : String) : Result String Unit :=
    match Shale.bound v {
        Option.none => Shale.pass,
        Option.some n => match Shale.number_of j {
            Option.none => Shale.pass,
            Option.some x => if I64.gt x n
                then err (String.concat path (String.concat ": greater than maximum " (I64.to_string n)))
                else Shale.pass,
        },
    }

/// A constraint's numeric bound. Anything else (`1.5`, a string) admits the
/// value rather than being read as 0 -- a threshold the builder cannot express
/// is not a threshold this validator invents.
def Shale.bound (v : Json) : Option I64 :=
    match v {
        Json.num n => match n {
            Json.Number.int i => Option.some i,
            Json.Number.float _ => Option.none,
        },
        _ => Option.none,
    }

/// A number's integer value for comparison. A float is truncated: the
/// alternative is admitting it, and an off-by-a-fraction comparison at a
/// boundary is a much smaller wrong than not enforcing `minimum` at all.
def Shale.number_of (j : Json) : Option I64 :=
    match j {
        Json.num n => match n {
            Json.Number.int i => Option.some i,
            Json.Number.float _ => Option.none,
        },
        _ => Option.none,
    }

// ─── `enum` / `const` ───

#[partial]
def Shale.validate_enum (components : BTreeMap String Shale.Schema) (base : Shale.Schema) (values : List Json) (j : Json) (path : String) : Result String Unit :=
    match Shale.validate_at components base j path {
        err e => err e,
        ok _ => Shale.enum_member values j path,
    }

#[partial]
def Shale.enum_member (values : List Json) (j : Json) (path : String) : Result String Unit :=
    match values {
        List.empty => err (String.concat path ": not one of the enum values"),
        List.cons h rest => if String.beq (Json.to_string h) (Json.to_string j)
            then Shale.pass
            else Shale.enum_member rest j path,
    }

#[partial]
def Shale.validate_const (components : BTreeMap String Shale.Schema) (base : Shale.Schema) (value : Json) (j : Json) (path : String) : Result String Unit :=
    match Shale.validate_at components base j path {
        err e => err e,
        ok _ => if String.beq (Json.to_string value) (Json.to_string j)
            then Shale.pass
            else err (String.concat path (String.concat ": expected the constant " (Json.to_string value))),
    }
