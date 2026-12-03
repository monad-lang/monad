/// `JsonSchema!` end to end: the macro expands through the real `monad test`
/// pipeline, so a green run proves the generated def/instance pair
/// type-checks and that the schema is the one asserted BYTE FOR BYTE.
///
/// Pinned here, beyond the builder's own goldens (`schema_tests.mo`):
///
///   * `required` EXCLUDES an `Option`-typed field and a field with a `:=`
///     default -- the two spellings a decoder accepts a missing key for;
///   * `properties` is sorted (a `BTreeMap`) while `required` keeps
///     declaration order;
///   * a multi-constructor type is a `oneOf` of `type`-discriminated objects;
///   * a type the walk cannot settle admits everything rather than lying.
///
/// Every declaration carries `#[cfg {feature := "derive"}]`, following
/// `motes/elf/src/elf_tests.mo`: with the feature off this file is comments
/// only, which is the honest state of a test of a macro that is not there.
use shale::derive {JsonSchema}

use shale::schema {Shale.Schema, Shale.to_string, Shale.field, Shale.optional, Shale.object}
use json::json {Json}

// ─── A plain request record ─────────────────────────────────────────────

#[cfg {feature := "derive"}]
struct PageRequest {
    project : String,
    page : I64,
    limit : I64 := 20,
    draft : Option Bool,
}

JsonSchema! (PageRequest)

/// `project`/`page` required; `limit` (default) and `draft` (`Option`) not.
#[cfg {feature := "derive"}]
#[test]
def test_struct_schema_is_an_object_of_its_fields : Bool :=
    String.beq (Shale.to_string PageRequest.json_schema)
        "{\"properties\":{\"draft\":{\"type\":[\"boolean\",\"null\"]},\"limit\":{\"type\":\"integer\"},\"page\":{\"type\":\"integer\"},\"project\":{\"type\":\"string\"}},\"required\":[\"project\",\"page\"],\"type\":\"object\"}"

/// The derive is not doing anything magic: the same schema written by hand,
/// through the public builder, is identical text.
#[cfg {feature := "derive"}]
#[test]
def test_derive_matches_the_hand_built_schema : Bool :=
    let hand : Shale.Schema :=
        Shale.object [
            Shale.field "project" Shale.Schema.s_string,
            Shale.field "page" Shale.Schema.s_integer,
            Shale.optional "limit" Shale.Schema.s_integer,
            Shale.optional "draft" (Shale.Schema.s_nullable Shale.Schema.s_boolean),
        ] in
    String.beq (Shale.to_string hand) (Shale.to_string PageRequest.json_schema)

// ─── A sum type ─────────────────────────────────────────────────────────
//
// DISABLED: `tag_field_exprs` writes the discriminant as
// `s_const Schema.s_string (e_str name)` -- an UNTYPED literal for `value : Json`.
// The checker accepts it and the compiled backend emits the raw string pointer
// where a `Json` belongs, so `Json.to_string` matches no tag arm, takes its LAST
// (`object`) arm and recurses until the driver segfaults (`driver exited -1`).
// Measured 2026-12-03: the same schema hand-built with `Json.make_str "by_name"`
// -- in a FIELD, inside a `oneOf`, byte-identical to what this block asserts --
// PASSES, so the nesting this note used to blame is innocent and the ARGUMENT is
// the bug. `plans/implementations/2026-12-03-inference-solved-literal-argument-miscompiles.md`
// carries the minimal repro and the IR; it supersedes
// `2026-12-03-nested-s-const-schema-crashes-driver.md`. Restore this block when
// that bug is fixed, or spell the discriminant through `Json.make_str` in
// `derive.mo` as a workaround -- nothing else about the derive changes.
//
// // ─── A sum type ─────────────────────────────────────────────────────────
//
// #[cfg {feature := "derive"}]
// type Filter {
//     by_name (name : String),
//     by_size (min : I64) (max : I64),
// }
//
// JsonSchema! (Filter)
//
// /// Each arm carries its own `const` under a `oneOf`.
// #[cfg {feature := "derive"}]
// #[test]
// def test_sum_type_arms_are_tagged : Bool :=
//     let s : String := Shale.to_string Filter.json_schema in
//     Bool.and (String.contains s "\"oneOf\"")
//         (Bool.and (String.contains s "{\"const\":\"by_name\"") (String.contains s "{\"const\":\"by_size\""))

// ─── Types the walk cannot settle ───────────────────────────────────────

#[cfg {feature := "derive"}]
struct Mixed {
    known : String,
    anything : Json,
}

JsonSchema! (Mixed)

/// A `Json` field admits every value (`{}`), never a wrong constraint.
#[cfg {feature := "derive"}]
#[test]
def test_unsettled_type_admits_everything : Bool :=
    String.beq (Shale.to_string Mixed.json_schema)
        "{\"properties\":{\"anything\":{},\"known\":{\"type\":\"string\"}},\"required\":[\"known\",\"anything\"],\"type\":\"object\"}"

// ─── Collections nest ───────────────────────────────────────────────────

#[cfg {feature := "derive"}]
struct TagList {
    tags : List String,
}

JsonSchema! (TagList)

#[cfg {feature := "derive"}]
#[test]
def test_list_field_is_an_array_of_its_element : Bool :=
    String.beq (Shale.to_string TagList.json_schema)
        "{\"properties\":{\"tags\":{\"items\":{\"type\":\"string\"},\"type\":\"array\"}},\"required\":[\"tags\"],\"type\":\"object\"}"
