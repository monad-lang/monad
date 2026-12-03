/// The golden contract for `Shale.to_string`: the canonical text of every
/// constructor, compared BYTE-FOR-BYTE.
///
/// These are not formatting tests. `Shale.to_json` emits only the keywords a
/// schema uses, `json`'s writer sorts an object's keys, and `required` keeps
/// declaration order — so the exact string IS the schema, and a change to any
/// of those three rules has to be a deliberate edit here.
use shale::schema {
    Shale.Schema, Shale.Field, Shale.to_string, Shale.to_json, Shale.field,
    Shale.optional, Shale.object, Shale.required_names, Shale.field_names,
    Shale.describe, Shale.format, Shale.pattern, Shale.min_length, Shale.max_length,
    Shale.minimum, Shale.maximum, Shale.min_items, Shale.max_items, Shale.compose,
}
use json::json {Json}

// ─── Primitives ───

#[test]
def test_any_emits_empty_object : Bool :=
    String.beq (Shale.to_string Shale.Schema.s_any) "{}"

#[test]
def test_string : Bool :=
    String.beq (Shale.to_string Shale.Schema.s_string) "{\"type\":\"string\"}"

#[test]
def test_integer : Bool :=
    String.beq (Shale.to_string Shale.Schema.s_integer) "{\"type\":\"integer\"}"

#[test]
def test_number : Bool :=
    String.beq (Shale.to_string Shale.Schema.s_number) "{\"type\":\"number\"}"

#[test]
def test_boolean : Bool :=
    String.beq (Shale.to_string Shale.Schema.s_boolean) "{\"type\":\"boolean\"}"

#[test]
def test_null : Bool :=
    String.beq (Shale.to_string Shale.Schema.s_null) "{\"type\":\"null\"}"

// ─── Objects ───

/// A fieldless object is still an object, and says only that.
#[test]
def test_zero_field_object : Bool :=
    String.beq (Shale.to_string (Shale.object [])) "{\"type\":\"object\"}"

/// The whole point of the builder: `properties` is sorted (a `BTreeMap`), and
/// `required` names ONLY the required fields, in DECLARATION order.
#[test]
def test_object_required_and_optional : Bool :=
    let s : Shale.Schema :=
        Shale.object [
            Shale.field "name" Shale.Schema.s_string,
            Shale.optional "age" Shale.Schema.s_integer,
            Shale.field "tags" (Shale.Schema.s_array Shale.Schema.s_string),
        ] in
    String.beq (Shale.to_string s)
        "{\"properties\":{\"age\":{\"type\":\"integer\"},\"name\":{\"type\":\"string\"},\"tags\":{\"items\":{\"type\":\"string\"},\"type\":\"array\"}},\"required\":[\"name\",\"tags\"],\"type\":\"object\"}"

/// An object whose fields are ALL optional omits `required` entirely rather
/// than emitting an empty array.
#[test]
def test_all_optional_object_omits_required : Bool :=
    let s : Shale.Schema :=
        Shale.object [
            Shale.optional "a" Shale.Schema.s_string,
            Shale.optional "b" Shale.Schema.s_boolean,
        ] in
    String.beq (Shale.to_string s)
        "{\"properties\":{\"a\":{\"type\":\"string\"},\"b\":{\"type\":\"boolean\"}},\"type\":\"object\"}"

/// `required` follows DECLARATION order, not the sorted order `properties`
/// happens to emit.
#[test]
def test_required_keeps_declaration_order : Bool :=
    let s : Shale.Schema :=
        Shale.object [
            Shale.field "zeta" Shale.Schema.s_string,
            Shale.field "alpha" Shale.Schema.s_string,
            Shale.optional "mid" Shale.Schema.s_string,
        ] in
    String.contains (Shale.to_string s) "\"required\":[\"zeta\",\"alpha\"]"

#[test]
def test_required_names_filters_and_orders : Bool :=
    let fields : List Shale.Field :=
        [Shale.field "b" Shale.Schema.s_string, Shale.optional "a" Shale.Schema.s_string, Shale.field "c" Shale.Schema.s_string] in
    String.beq (String.concat_list (Shale.required_names fields)) "bc"

#[test]
def test_field_names_keeps_every_field : Bool :=
    let fields : List Shale.Field :=
        [Shale.field "b" Shale.Schema.s_string, Shale.optional "a" Shale.Schema.s_string] in
    String.beq (String.concat_list (Shale.field_names fields)) "ba"

// ─── Arrays ───

#[test]
def test_array_of_string : Bool :=
    String.beq (Shale.to_string (Shale.Schema.s_array Shale.Schema.s_string))
        "{\"items\":{\"type\":\"string\"},\"type\":\"array\"}"

/// `items: {}` would say exactly what an absent `items` says, so `any` items
/// emit nothing.
#[test]
def test_array_of_any_omits_items : Bool :=
    String.beq (Shale.to_string (Shale.Schema.s_array Shale.Schema.s_any)) "{\"type\":\"array\"}"

#[test]
def test_nested_array : Bool :=
    String.beq (Shale.to_string (Shale.Schema.s_array (Shale.Schema.s_array Shale.Schema.s_integer)))
        "{\"items\":{\"items\":{\"type\":\"integer\"},\"type\":\"array\"},\"type\":\"array\"}"

// ─── Enum / const / ref ───

/// An enum keeps its base's `type` in the SAME flat object.
#[test]
def test_string_enum : Bool :=
    let s : Shale.Schema :=
        Shale.Schema.s_enum Shale.Schema.s_string [Json.make_str "draft", Json.make_str "published"] in
    String.beq (Shale.to_string s)
        "{\"enum\":[\"draft\",\"published\"],\"type\":\"string\"}"

#[test]
def test_bare_enum_without_base : Bool :=
    let s : Shale.Schema :=
        Shale.Schema.s_enum Shale.Schema.s_any [Json.make_num_int 1, Json.make_num_int 2] in
    String.beq (Shale.to_string s) "{\"enum\":[1,2]}"

#[test]
def test_const : Bool :=
    let s : Shale.Schema := Shale.Schema.s_const Shale.Schema.s_string (Json.make_str "fixed") in
    String.beq (Shale.to_string s) "{\"const\":\"fixed\",\"type\":\"string\"}"

#[test]
def test_ref_points_at_the_components_section : Bool :=
    String.beq (Shale.to_string (Shale.Schema.s_ref "Pet"))
        "{\"$ref\":\"#/components/schemas/Pet\"}"

/// 2020-12 allows sibling keywords beside `$ref`, which is how an annotated
/// reference round-trips.
#[test]
def test_ref_carries_a_description : Bool :=
    let s : Shale.Schema := Shale.describe "the pet" (Shale.Schema.s_ref "Pet") in
    String.beq (Shale.to_string s)
        "{\"$ref\":\"#/components/schemas/Pet\",\"description\":\"the pet\"}"

// ─── Combining ───

#[test]
def test_one_of : Bool :=
    String.beq (Shale.to_string (Shale.Schema.s_one_of [Shale.Schema.s_ref "Cat", Shale.Schema.s_ref "Dog"]))
        "{\"oneOf\":[{\"$ref\":\"#/components/schemas/Cat\"},{\"$ref\":\"#/components/schemas/Dog\"}]}"

#[test]
def test_any_of : Bool :=
    String.beq (Shale.to_string (Shale.Schema.s_any_of [Shale.Schema.s_string, Shale.Schema.s_integer]))
        "{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"integer\"}]}"

// ─── Constraints ───

/// A constraint composes INTO the base's own keywords: the object carries
/// `type` AND the constraint, which is the whole reason `composed_json` merges
/// rather than replaces.
#[test]
def test_constraint_composes_with_its_base : Bool :=
    let s : Shale.Schema := Shale.min_length 2 Shale.Schema.s_string in
    String.beq (Shale.to_string s) "{\"minLength\":2,\"type\":\"string\"}"

/// Composing twice FLATTENS: the AST does not nest, and the object carries
/// every keyword exactly once.
#[test]
def test_format_on_a_string : Bool :=
    let s : Shale.Schema := Shale.format "email" Shale.Schema.s_string in
    String.beq (Shale.to_string s) "{\"format\":\"email\",\"type\":\"string\"}"

/// A CHAIN accumulates: each constraint lands in the one object beside the
/// base's keywords. A merge that dropped the older list emitted only the newest
/// keyword here and lost `type` with it.
#[test]
def test_constraint_chain_accumulates : Bool :=
    let s : Shale.Schema :=
        Shale.max_length 10 (Shale.min_length 2 Shale.Schema.s_string) in
    String.beq (Shale.to_string s)
        "{\"maxLength\":10,\"minLength\":2,\"type\":\"string\"}"

/// The newer constraint wins on a duplicate key, rather than leaving two
/// contradictory keywords in one object.
/// The SAME key twice: `compose` flattens, and the newer value wins, so one
/// object carries one `minLength` (a duplicate keyword in one object is
/// undefined behaviour for most readers).
#[test]
def test_later_constraint_overrides_earlier : Bool :=
    let s : Shale.Schema := Shale.min_length 2 (Shale.min_length 1 Shale.Schema.s_string) in
    String.beq (Shale.to_string s) "{\"minLength\":2,\"type\":\"string\"}"

#[test]
def test_numeric_minimum : Bool :=
    String.beq (Shale.to_string (Shale.minimum 0 Shale.Schema.s_integer))
        "{\"minimum\":0,\"type\":\"integer\"}"

#[test]
def test_numeric_maximum : Bool :=
    String.beq (Shale.to_string (Shale.maximum 100 Shale.Schema.s_integer))
        "{\"maximum\":100,\"type\":\"integer\"}"

#[test]
def test_array_max_items : Bool :=
    String.beq (Shale.to_string (Shale.max_items 5 (Shale.Schema.s_array Shale.Schema.s_string)))
        "{\"items\":{\"type\":\"string\"},\"maxItems\":5,\"type\":\"array\"}"

#[test]
def test_array_min_items : Bool :=
    String.beq (Shale.to_string (Shale.min_items 1 (Shale.Schema.s_array Shale.Schema.s_string)))
        "{\"items\":{\"type\":\"string\"},\"minItems\":1,\"type\":\"array\"}"

#[test]
def test_pattern : Bool :=
    let s : Shale.Schema := Shale.pattern "^[a-z]+$" Shale.Schema.s_string in
    String.beq (Shale.to_string s) "{\"pattern\":\"^[a-z]+$\",\"type\":\"string\"}"

// ─── Nullability is 3.1-style ───

/// The 3.1 spelling: a nullable primitive folds `null` into its `type`
/// array. Never OpenAPI 3.0's dropped `nullable: true`.
#[test]
def test_nullable_string_uses_a_type_array : Bool :=
    String.beq (Shale.to_string (Shale.Schema.s_nullable Shale.Schema.s_string))
        "{\"type\":[\"string\",\"null\"]}"

#[test]
def test_nullable_integer : Bool :=
    String.beq (Shale.to_string (Shale.Schema.s_nullable Shale.Schema.s_integer))
        "{\"type\":[\"integer\",\"null\"]}"

/// A structured schema has no `type` to widen, so nullability is `anyOf`.
#[test]
def test_nullable_object_uses_any_of : Bool :=
    let obj : Shale.Schema := Shale.Schema.s_object [] in
    String.beq (Shale.to_string (Shale.Schema.s_nullable obj))
        "{\"anyOf\":[{\"type\":\"object\"},{\"type\":\"null\"}]}"

/// Applying it twice does not double the `null` member.
#[test]
def test_double_nullable_is_idempotent : Bool :=
    let s : Shale.Schema := Shale.Schema.s_nullable (Shale.Schema.s_nullable Shale.Schema.s_string) in
    String.beq (Shale.to_string s) "{\"type\":[\"string\",\"null\"]}"

// ─── Canonical output stability ───

/// Two independent builds of the same schema are byte-identical, which is what
/// a committed golden file relies on.
#[test]
def test_output_is_stable_across_builds : Bool :=
    let build : Unit -> String :=
        fn _ =>
            Shale.to_string
                (Shale.object [
                    Shale.field "b" Shale.Schema.s_string,
                    Shale.optional "a" Shale.Schema.s_integer
                ]) in
    String.beq (build unit) (build unit)

/// `to_json` and `to_string` agree: the text IS the canonical JSON value.
#[test]
def test_to_string_is_the_json_of_to_json : Bool :=
    let s : Shale.Schema := Shale.Schema.s_array Shale.Schema.s_boolean in
    String.beq (Shale.to_string s) (Json.to_string (Shale.to_json s))
