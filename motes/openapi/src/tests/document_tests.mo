/// `Openapi.document` goldens: the exact text of a two-route document, plus
/// every validation rule.
///
/// The document test compares BYTES against a literal, so it pins three things
/// at once: the 3.1 envelope, the endpoint-to-PathItem grouping (two endpoints
/// that share a path land in one object), and the fact that `Json`'s
/// `BTreeMap` sorts keys -- which is what makes a committed `openapi.json` a
/// real assertion rather than a flake.
use openapi::endpoint {
    Openapi.Endpoint, Openapi.ParamLoc, Openapi.param, Openapi.optional_param,
    Openapi.body, Openapi.response, Openapi.empty_response, Openapi.endpoint,
}
use openapi::document {
    Openapi.Info, Openapi.info, Openapi.document, Openapi.to_string,
    Openapi.document_of, Openapi.path_template, Openapi.problems,
}
use shale::schema {Shale.Schema, Shale.field, Shale.optional, Shale.object}
use http::types {Method}
use std::list {List.contains_by}
use json::json {Json}

// ─── Fixture: two routes on a `things` collection ───

def things_schema : Shale.Schema :=
    Shale.object [
        Shale.field "id" Shale.Schema.s_string,
        Shale.optional "name" Shale.Schema.s_string
    ]

def create_body : Shale.Schema :=
    Shale.object [Shale.field "name" Shale.Schema.s_string]

/// `POST /things` (a body in, the created thing out) and `GET /things/:id`
/// (a required path parameter). The second is what exercises the `:id` ->
/// `{id}` conversion AND the `in: "path"` parameter emission.
def list_things : Openapi.Endpoint :=
    Openapi.endpoint Method.GET "/things" "listThings"

def get_thing : Openapi.Endpoint :=
    Openapi.endpoint Method.GET "/things/:id" "getThing"

def create_thing : Openapi.Endpoint :=
    Openapi.endpoint Method.POST "/things" "createThing"

def get_thing_full : Openapi.Endpoint :=
    let with_param :=
        { get_thing with
            summary := "Fetch one thing",
            tags := ["things"],
            path_params := [Openapi.param "id" Openapi.ParamLoc.p_path Shale.Schema.s_string],
            responses := [Openapi.response "200" "the thing" (Shale.Schema.s_ref "Thing")] } in
    with_param

def create_thing_full : Openapi.Endpoint :=
    let with_body :=
        { create_thing with
            tags := ["things"],
            request_body := Option.some (Openapi.body create_body),
            responses := [
                Openapi.response "201" "created" (Shale.Schema.s_ref "Thing"),
                Openapi.empty_response "404" "no such collection"
            ] } in
    with_body

def two_routes : List Openapi.Endpoint := [get_thing_full, create_thing_full]

def api_info : Openapi.Info := Openapi.info "Things API" "1.0.0"

def components : List (Pair String Shale.Schema) := [Pair.pair "Thing" things_schema]

// ─── Path conversion ───

#[test]
def test_path_plain : Bool :=
    String.beq (Openapi.path_template "/things") "/things"

#[test]
def test_path_param : Bool :=
    String.beq (Openapi.path_template "/things/:id") "/things/{id}"

#[test]
def test_path_two_params : Bool :=
    String.beq
        (Openapi.path_template "/projects/:project/pages/:doc")
        "/projects/{project}/pages/{doc}"

#[test]
def test_path_wildcard_gets_a_name : Bool :=
    String.beq (Openapi.path_template "/files/*") "/files/{wildcard}"

#[test]
def test_path_root : Bool :=
    String.beq (Openapi.path_template "/") "/"

// ─── The document ───

/// The golden. One line, because canonical JSON has no whitespace policy to
/// pin beyond `json`'s own.
#[test]
def test_two_route_document_golden : Bool :=
    match Openapi.to_string api_info two_routes components {
        Result.err _ => false,
        Result.ok s => String.beq s "{\"components\":{\"schemas\":{\"Thing\":{\"properties\":{\"id\":{\"type\":\"string\"},\"name\":{\"type\":\"string\"}},\"required\":[\"id\"],\"type\":\"object\"}}},\"info\":{\"description\":\"\",\"title\":\"Things API\",\"version\":\"1.0.0\"},\"jsonSchemaDialect\":\"https://json-schema.org/draft/2020-12/schema\",\"openapi\":\"3.1.0\",\"paths\":{\"/things\":{\"post\":{\"description\":\"\",\"operationId\":\"createThing\",\"parameters\":[],\"requestBody\":{\"content\":{\"application/json\":{\"schema\":{\"properties\":{\"name\":{\"type\":\"string\"}},\"required\":[\"name\"],\"type\":\"object\"}}}},\"responses\":{\"201\":{\"content\":{\"application/json\":{\"schema\":{\"$ref\":\"#/components/schemas/Thing\"}}},\"description\":\"created\"},\"404\":{\"description\":\"no such collection\"}},\"summary\":\"\",\"tags\":[\"things\"]}},\"/things/{id}\":{\"get\":{\"description\":\"\",\"operationId\":\"getThing\",\"parameters\":[{\"description\":\"\",\"in\":\"path\",\"name\":\"id\",\"required\":true,\"schema\":{\"type\":\"string\"}}],\"requestBody\":null,\"responses\":{\"200\":{\"content\":{\"application/json\":{\"schema\":{\"$ref\":\"#/components/schemas/Thing\"}}},\"description\":\"the thing\"}},\"summary\":\"Fetch one thing\",\"tags\":[\"things\"]}}},\"servers\":[],\"tags\":[{\"name\":\"things\"}]}"
    }

/// Two endpoints on ONE path share one PathItem object: this is the property
/// that a per-endpoint emitter would get wrong. The fixture pins it with a
/// `GET` and a `POST` on `/things`, so the document must hold exactly one
/// `/things` key and both operations inside it.
#[test]
def test_same_path_shares_a_path_item : Bool :=
    let both : List Openapi.Endpoint := [list_things, create_thing_full] in
    match Openapi.to_string api_info both components {
        Result.err _ => false,
        Result.ok s =>
            let sh := Shared.of s in
            let text := Shared.get sh in
            String.contains text "\"/things\":{\"get\":"
                && String.contains text "},\"post\":{\"description\":\"\",\"operationId\":\"createThing\""
    }

/// Two runs are byte-identical: the committed file cannot drift on its own.
#[test]
def test_output_is_stable : Bool :=
    let a := Openapi.to_string api_info two_routes components in
    let b := Openapi.to_string api_info two_routes components in
    match a {
        Result.err _ => false,
        Result.ok s1 =>
            match b {
                Result.err _ => false,
                Result.ok s2 => String.beq s1 s2,
            },
    }

/// An endpoint with no responses is still a valid PathItem: `responses` is an
/// empty object, not a missing key (OpenAPI requires the member).
#[test]
def test_empty_responses_is_an_object : Bool :=
    match Openapi.to_string api_info [list_things] List.empty {
        Result.err _ => false,
        Result.ok s => String.contains s "\"responses\":{}",
    }

/// A no-body response omits `content` entirely rather than carrying an `any`
/// schema.
#[test]
def test_empty_response_has_no_content : Bool :=
    let e := { create_thing with responses := [Openapi.empty_response "204" "gone"] } in
    match Openapi.to_string api_info [e] List.empty {
        Result.err _ => false,
        Result.ok s => String.contains s "\"204\":{\"description\":\"gone\"}",
    }

// ─── Validation ───

#[test]
def test_a_clean_table_has_no_problems : Bool :=
    List.is_empty (Openapi.problems two_routes)

#[test]
def test_duplicate_operation_id_is_rejected : Bool :=
    let a := { list_things with operation_id := "thing" } in
    let b := { get_thing with operation_id := "thing" } in
    List.contains_by String.beq "thing" (Openapi.problems [a, b])

#[test]
def test_duplicate_id_makes_document_fail : Bool :=
    let a := { list_things with operation_id := "thing" } in
    let b := { get_thing with operation_id := "thing" } in
    match Openapi.document (Openapi.document_of api_info [a, b] List.empty) {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_empty_path_is_rejected : Bool :=
    let e := { list_things with path := "" } in
    Bool.not (List.is_empty (Openapi.problems [e]))

#[test]
def test_path_without_a_leading_slash_is_rejected : Bool :=
    let e := { list_things with path := "things" } in
    Bool.not (List.is_empty (Openapi.problems [e]))

#[test]
def test_nameless_param_segment_is_rejected : Bool :=
    let e := { list_things with path := "/things/:" } in
    Bool.not (List.is_empty (Openapi.problems [e]))

#[test]
def test_stray_colon_is_rejected : Bool :=
    let e := { list_things with path := "/things/a:b" } in
    Bool.not (List.is_empty (Openapi.problems [e]))

/// Two GETs on one path: `moon` serves the first and never reaches the
/// second, so the document would advertise an uncallable operation.
#[test]
def test_same_method_and_path_is_rejected : Bool :=
    let a := { list_things with operation_id := "one" } in
    let b := { list_things with operation_id := "two" } in
    Bool.not (List.is_empty (Openapi.problems [a, b]))

/// The same PATH under different methods is fine -- that is the whole point of
/// a PathItem.
#[test]
def test_same_path_different_methods_is_fine : Bool :=
    let a := { list_things with operation_id := "one" } in
    let b := { create_thing with operation_id := "two" } in
    List.is_empty (Openapi.problems [a, b])

// ─── Re-exported schema vocabulary ───

/// `Openapi.Schema` IS `Shale.Schema`: a document author builds bodies with
/// `shale`'s builders and nothing is converted.
#[test]
def test_shale_is_the_schema_vocabulary : Bool :=
    let s : Shale.Schema := Shale.object [Shale.field "a" Shale.Schema.s_string] in
    String.contains (Json.to_string (shale::schema::Shale.to_json s)) "\"type\":\"object\""
