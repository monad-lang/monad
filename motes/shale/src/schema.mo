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
use std::list {List.filter}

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
    s_composed (base : Shale.Schema) (constraints : List (Pair String Json)),   // constraints: THIS schema's keys only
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
