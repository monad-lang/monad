/// `Shale.validate` -- the gate for the subset the builder can EMIT, exercised
/// on BOTH sides. Every constructor has a value that must pass and a value that
/// must be rejected with a useful message: a validator that only ever passes is
/// indistinguishable from no validator at all.
///
/// Messages are asserted by SUBSTRING, not byte-for-byte. The path and the
/// wording are the contract (`$.inner.x`, `expected an integer`, `minLength 3`);
/// pinning the whole sentence would make a wording improvement look like a
/// regression.
use shale::schema {
    Shale.Schema, Shale.check, Shale.validate, Shale.object, Shale.field,
    Shale.optional, Shale.object_of, Shale.min_length, Shale.max_length,
    Shale.minimum, Shale.maximum, Shale.min_items, Shale.max_items,
    Shale.format, Shale.pattern,
}
use json::json {
    Json, Json.make_str, Json.make_num_int, Json.make_bool, Json.make_array,
}
use std::map {BTreeMap, Map}

// ─── Helpers ───

/// `Shale.check` succeeded.
def accepts (s : Shale.Schema) (j : Json) : Bool :=
    match Shale.check s j {
        ok _ => Bool.true,
        err _ => Bool.false,
    }

/// `Shale.check` failed with a message containing `needle`.
def rejects_because (s : Shale.Schema) (j : Json) (needle : String) : Bool :=
    match Shale.check s j {
        ok _ => Bool.false,
        err msg => String.contains msg needle,
    }

// ─── Primitives ───

#[test]
def test_validate_primitives_accept : Bool :=
    Bool.and (accepts Shale.Schema.s_string (Json.make_str "x"))
        (Bool.and (accepts Shale.Schema.s_integer (Json.make_num_int 3))
            (Bool.and
                (accepts Shale.Schema.s_boolean (Json.make_bool Bool.true))
                (accepts Shale.Schema.s_null Json.make_null)))

#[test]
def test_validate_primitives_reject : Bool :=
    Bool.and (rejects_because Shale.Schema.s_string (Json.make_num_int 3) "expected string")
        (rejects_because Shale.Schema.s_integer (Json.make_str "3") "expected an integer")

#[test]
def test_validate_boolean_rejects_a_string : Bool :=
    rejects_because Shale.Schema.s_boolean (Json.make_str "true") "expected boolean"

#[test]
def test_validate_any_accepts_everything : Bool :=
    Bool.and (accepts Shale.Schema.s_any (Json.make_num_int 1)) (accepts Shale.Schema.s_any Json.make_null)

// ─── Objects ───

#[test]
def test_validate_object_accepts_a_complete_value : Bool :=
    let s : Shale.Schema :=
        Shale.object [
            Shale.field "name" Shale.Schema.s_string,
            Shale.optional "age" Shale.Schema.s_integer,
        ] in
    accepts s (Shale.object_of [Pair.pair "name" (Json.make_str "a"), Pair.pair "age" (Json.make_num_int 3)])

/// A missing required field names the field's PATH.
#[test]
def test_validate_object_rejects_a_missing_required_field : Bool :=
    let s : Shale.Schema := Shale.object [Shale.field "name" Shale.Schema.s_string] in
    rejects_because s (Shale.object_of [Pair.pair "other" (Json.make_str "x")]) "$.name"

#[test]
def test_validate_object_rejects_a_wrong_field_type : Bool :=
    let s : Shale.Schema := Shale.object [Shale.field "count" Shale.Schema.s_integer] in
    rejects_because s (Shale.object_of [Pair.pair "count" (Json.make_str "no")]) "$.count: expected an integer"

#[test]
def test_validate_object_ignores_absent_optional_field : Bool :=
    accepts (Shale.object [Shale.optional "age" Shale.Schema.s_integer]) (Shale.object_of List.empty)

/// A nested failure carries the whole path, not just the leaf.
#[test]
def test_validate_object_reports_a_nested_path : Bool :=
    let s : Shale.Schema :=
        Shale.object [Shale.field "inner" (Shale.object [Shale.field "x" Shale.Schema.s_integer])] in
    let j : Json := Shale.object_of [Pair.pair "inner" (Shale.object_of [Pair.pair "x" (Json.make_str "no")])] in
    rejects_because s j "$.inner.x"

#[test]
def test_validate_object_rejects_a_non_object : Bool :=
    rejects_because (Shale.object []) (Json.make_str "x") "expected an object"

// ─── Arrays ───

#[test]
def test_validate_array_accepts : Bool :=
    accepts (Shale.Schema.s_array Shale.Schema.s_integer)
        (Json.make_array [Json.make_num_int 1, Json.make_num_int 2])

/// An array element's failure is reported by INDEX.
#[test]
def test_validate_array_reports_the_index : Bool :=
    rejects_because (Shale.Schema.s_array Shale.Schema.s_integer)
        (Json.make_array [Json.make_num_int 1, Json.make_str "no"]) "$[1]"

#[test]
def test_validate_array_of_any_accepts_mixed : Bool :=
    accepts (Shale.Schema.s_array Shale.Schema.s_any)
        (Json.make_array [Json.make_num_int 1, Json.make_str "x", Json.make_bool Bool.false])

#[test]
def test_validate_array_rejects_a_non_array : Bool :=
    rejects_because (Shale.Schema.s_array Shale.Schema.s_integer) (Json.make_str "x") "expected an array"

// ─── Constraints ───

#[test]
def test_validate_constraints_accept : Bool :=
    accepts (Shale.min_length 2 (Shale.max_length 4 Shale.Schema.s_string)) (Json.make_str "abc")

#[test]
def test_validate_min_length_rejects : Bool :=
    rejects_because (Shale.min_length 3 Shale.Schema.s_string) (Json.make_str "ab") "minLength 3"

#[test]
def test_validate_max_length_rejects : Bool :=
    rejects_because (Shale.max_length 2 Shale.Schema.s_string) (Json.make_str "abc") "maxLength 2"

#[test]
def test_validate_minimum_rejects : Bool :=
    rejects_because (Shale.minimum 10 Shale.Schema.s_integer) (Json.make_num_int 9) "minimum 10"

#[test]
def test_validate_maximum_rejects : Bool :=
    rejects_because (Shale.maximum 10 Shale.Schema.s_integer) (Json.make_num_int 11) "maximum 10"

#[test]
def test_validate_item_bounds_reject : Bool :=
    Bool.and
        (rejects_because (Shale.min_items 2 (Shale.Schema.s_array Shale.Schema.s_integer))
            (Json.make_array [Json.make_num_int 1]) "minItems 2")
        (rejects_because (Shale.max_items 1 (Shale.Schema.s_array Shale.Schema.s_integer))
            (Json.make_array [Json.make_num_int 1, Json.make_num_int 2]) "maxItems 1")

/// The BASE is checked before the constraints, so a wrong type says so rather
/// than complaining about a length the value never had.
#[test]
def test_validate_base_type_wins_over_constraints : Bool :=
    rejects_because (Shale.min_length 3 Shale.Schema.s_string) (Json.make_num_int 7) "expected string"

/// `format` and `pattern` ADMIT: this mote has no regular-expression engine and
/// no format checkers, and a checker that approximated one would reject valid
/// values -- the dangerous direction. Pinned so that adding a real checker is a
/// deliberate change rather than a surprise.
#[test]
def test_validate_format_and_pattern_admit : Bool :=
    Bool.and
        (accepts (Shale.format "email" Shale.Schema.s_string) (Json.make_str "not-an-email"))
        (accepts (Shale.pattern "^[0-9]+$" Shale.Schema.s_string) (Json.make_str "abc"))

// ─── Nullability ───

#[test]
def test_validate_nullable_accepts_null : Bool :=
    Bool.and
        (accepts (Shale.Schema.s_nullable Shale.Schema.s_string) Json.make_null)
        (accepts (Shale.Schema.s_nullable Shale.Schema.s_string) (Json.make_str "x"))

#[test]
def test_validate_nullable_rejects_a_wrong_inner : Bool :=
    rejects_because (Shale.Schema.s_nullable Shale.Schema.s_string) (Json.make_num_int 1) "expected string"

// ─── enum / const ───

#[test]
def test_validate_enum_accepts_a_member : Bool :=
    accepts (Shale.Schema.s_enum Shale.Schema.s_string [Json.make_str "a", Json.make_str "b"]) (Json.make_str "b")

#[test]
def test_validate_enum_rejects_a_non_member : Bool :=
    rejects_because (Shale.Schema.s_enum Shale.Schema.s_string [Json.make_str "a"]) (Json.make_str "z") "enum"

#[test]
def test_validate_const_accepts_the_value : Bool :=
    accepts (Shale.Schema.s_const Shale.Schema.s_string (Json.make_str "a")) (Json.make_str "a")

#[test]
def test_validate_const_rejects_another_value : Bool :=
    rejects_because (Shale.Schema.s_const Shale.Schema.s_string (Json.make_str "a")) (Json.make_str "b") "constant"

// ─── Unions ───

#[test]
def test_validate_one_of_accepts_exactly_one : Bool :=
    accepts (Shale.Schema.s_one_of [Shale.Schema.s_string, Shale.Schema.s_integer]) (Json.make_str "x")

/// A value TWO arms accept is an ambiguous schema, reported as such rather than
/// silently taking the first arm.
#[test]
def test_validate_one_of_rejects_two_matches : Bool :=
    rejects_because (Shale.Schema.s_one_of [Shale.Schema.s_any, Shale.Schema.s_string]) (Json.make_str "x") "exactly one"

#[test]
def test_validate_one_of_rejects_no_match : Bool :=
    rejects_because (Shale.Schema.s_one_of [Shale.Schema.s_string, Shale.Schema.s_boolean]) (Json.make_num_int 1) "exactly one"

#[test]
def test_validate_any_of_accepts_one_match : Bool :=
    accepts (Shale.Schema.s_any_of [Shale.Schema.s_string, Shale.Schema.s_boolean]) (Json.make_str "x")

#[test]
def test_validate_any_of_rejects_no_match : Bool :=
    rejects_because (Shale.Schema.s_any_of [Shale.Schema.s_string, Shale.Schema.s_boolean]) (Json.make_num_int 1) "at least one"

// ─── `$ref` against a components table ───

def components_of_thing : BTreeMap String Shale.Schema :=
    Map.insert "Thing" (Shale.object [Shale.field "id" Shale.Schema.s_string]) BTreeMap.empty

#[test]
def test_validate_ref_resolves_through_components : Bool :=
    match Shale.validate components_of_thing (Shale.Schema.s_ref "Thing")
        (Shale.object_of [Pair.pair "id" (Json.make_str "abc")]) {
        ok _ => Bool.true,
        err _ => Bool.false,
    }

#[test]
def test_validate_ref_reports_the_component_path : Bool :=
    match Shale.validate components_of_thing (Shale.Schema.s_ref "Thing")
        (Shale.object_of [Pair.pair "id" (Json.make_num_int 1)]) {
        ok _ => Bool.false,
        err msg => String.contains msg "$.id",
    }

/// An unresolvable ref FAILS rather than admitting everything: one typo would
/// otherwise disable validation for the whole subtree.
#[test]
def test_validate_ref_without_components_fails : Bool :=
    rejects_because (Shale.Schema.s_ref "Missing") (Shale.object_of List.empty) "unresolvable $ref Missing"
