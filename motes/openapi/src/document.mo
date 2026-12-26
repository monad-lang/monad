/// `Openapi.document`: the endpoint table rendered as an OpenAPI 3.1 document,
/// plus the validation that keeps a document honest.
///
/// CANONICAL, BY CONSTRUCTION: `paths` is keyed by the converted path, `Json`'s
/// `BTreeMap` sorts object keys, and every list this emitter writes comes from
/// a declaration order a caller controls. So two runs produce byte-identical
/// text and a committed golden file is a real assertion, not a flake.
///
/// VALIDATION IS PART OF THE GENERATOR, not a separate pass: `document` returns
/// `Result (List String) Info Openapi.Document`, and every problem it finds is
/// reported at once (an empty list means it is clean). Three checks, each one a
/// document a consumer would otherwise reject at load time:
///
///   * a duplicate `operationId` -- the id is what a generated client names its
///     method, so two operations sharing one makes the client unbuildable;
///   * an empty path or a `:`-segment with no name (`/a/:/b`) -- `moon`'s
///     router treats `:` specially and a nameless one captures nothing;
///   * two endpoints with the same METHOD and path -- one of them is
///     unreachable in `moon` (first match wins), so the document would
///     advertise an operation that can never be called.
use json::json {
    Json, Json.to_string, Json.make_str, Json.make_array, Json.make_object,
    Json.make_object_pairs,
}
use shale::schema {Shale.Schema, Shale.to_json}
use http::types {Method}
use http::wire {Wire.method_str}
use openapi::endpoint {
    Openapi.Endpoint, Openapi.Param, Openapi.ParamLoc, Openapi.ParamLoc.wire_name,
    Openapi.BodySpec, Openapi.ResponseSpec, Openapi.param_name,
}
use std::list {List.any, List.contains_by, List.dedup_by,
    List.filter, List.filter_map, List.sort_by}
use std::map {Map, BTreeMap, empty}

// ─── Copy ───
//
// `Info` and `Document` are immutable values like `endpoint.mo`'s descriptors;
// the emitter reads `doc.info` from several positions. See that file's note.

pub instance Copy Openapi.Info {
    def copy (x : Openapi.Info) : Pair Openapi.Info Openapi.Info := Pair.pair x x
}

pub instance Copy Openapi.Document {
    def copy (x : Openapi.Document) : Pair Openapi.Document Openapi.Document := Pair.pair x x
}

// ─── Document identity ───

/// A document's `info` block plus its `servers`/`tags`. `version` is the API
/// version, not the OpenAPI version (which the emitter pins to "3.1.0").
pub struct Openapi.Info {
    title : String,
    version : String,
    description : String,
    servers : List String,
}

pub def Openapi.info (title : String) (version : String) : Openapi.Info :=
    Openapi.mk_info title version "" List.empty

pub def Openapi.mk_info (title : String) (version : String) (description : String)
    (servers : List String) : Openapi.Info :=
    let i : Openapi.Info :=
        { title := title, version := version, description := description, servers := servers } in
    i

/// A finished document: the endpoint table and the components every `$ref`
/// in it resolves against.
pub struct Openapi.Document {
    info : Openapi.Info,
    endpoints : List Openapi.Endpoint,
    components : List (Pair String Shale.Schema),
}

pub def Openapi.document_of (info : Openapi.Info) (endpoints : List Openapi.Endpoint)
    (components : List (Pair String Shale.Schema)) : Openapi.Document :=
    let d : Openapi.Document :=
        { info := info, endpoints := endpoints, components := components } in
    d

// ─── Validation ───

/// Every problem with `endpoints`, in declaration order. Empty means clean.
pub def Openapi.problems (endpoints : List Openapi.Endpoint) : List String :=
    // The list is read once here, so no handle is needed at all: a local alias
    // is the affine-clean way to reach an owned parameter.
    let eps := endpoints in
    List.append
        (List.append
            (Openapi.duplicate_ids eps)
            (List.filter_map Openapi.path_problem eps))
        (Openapi.duplicate_routes eps)

/// `operationId`s declared twice. Reported once per repeated id, naming both
/// paths so the fix is obvious.
def Openapi.duplicate_ids (endpoints : List Openapi.Endpoint) : List String :=
    // `dup_ids_go` reads the whole list at every step to COUNT a repeated id, so
    // it needs the list besides the tail it walks. A bare alias carries that
    // (the affine rule exempts an unannotated alias, `view-migration-state.md`
    // rule 3); no `Shared` handle is needed.
    let eps := endpoints in
    Openapi.dup_ids_go eps eps (List.empty : List String)

#[partial]
def Openapi.dup_ids_go (rest : List Openapi.Endpoint) (all : List Openapi.Endpoint) (seen : List String) : List String :=
    match rest {
        List.empty => List.reverse seen,
        List.cons e tail =>
            let eps := all in
            Openapi.dup_ids_step eps tail seen e (Openapi.count_id e.operation_id eps),
    }

#[partial]
def Openapi.dup_ids_step (all : List Openapi.Endpoint) (tail : List Openapi.Endpoint) (seen : List String) (e : Openapi.Endpoint) (n : I64) : List String :=
    let seen2 := seen in
    if I64.gt n 1
    then
        if List.contains_by String.beq e.operation_id seen2
        then Openapi.dup_ids_go tail all seen2
        else Openapi.dup_ids_go tail all (List.cons e.operation_id seen2)
    else Openapi.dup_ids_go tail all seen2

def Openapi.count_id (id : String) (endpoints : List Openapi.Endpoint) : I64 :=
    Openapi.count_id_go id endpoints 0

#[partial]
def Openapi.count_id_go (id : String) (rest : List Openapi.Endpoint) (n : I64) : I64 :=
    match rest {
        List.empty => n,
        List.cons e tail =>
            if String.beq e.operation_id id
            then Openapi.count_id_go id tail (I64.add n 1)
            else Openapi.count_id_go id tail n,
    }

/// A path that cannot be documented, as a message.
def Openapi.path_problem (e : Openapi.Endpoint) : Option String :=
    if String.is_empty e.path
    then Option.some (String.concat e.operation_id ": empty path")
    else if Bool.not (String.starts_with "/" e.path)
    then Option.some (String.concat e.operation_id
        (String.concat ": path must start with '/': " e.path))
    else if Openapi.has_nameless_segment e.path
    then Option.some (String.concat e.operation_id
        (String.concat ": path has a ':' segment with no parameter name: " e.path))
    else if Openapi.has_stray_colon e.path
    then Option.some (String.concat e.operation_id
        (String.concat ": ':' is only legal at the start of a segment: " e.path))
    else Option.none

/// `/a/:/b` -- a `:` segment with nothing after it.
def Openapi.has_nameless_segment (path : String) : Bool :=
    List.any (fn (s : String) => String.beq s ":") (String.split path "/")

/// `/a/b:c` -- a colon inside a segment. `moon` only treats a LEADING `:` as a
/// capture, so this is a literal that would silently never match a parameter.
def Openapi.has_stray_colon (path : String) : Bool :=
    List.any Openapi.segment_has_inner_colon (String.split path "/")

def Openapi.segment_has_inner_colon (segment : String) : Bool :=
    if String.starts_with ":" segment
    then String.contains (String.drop 1 segment) ":"
    else String.contains segment ":"

/// Two endpoints with the same method and path: the second is unreachable.
def Openapi.duplicate_routes (endpoints : List Openapi.Endpoint) : List String :=
    // Same shape as `duplicate_ids`: the whole list is read at every step.
    let eps := endpoints in
    Openapi.dup_routes_go eps eps (List.empty : List String)

#[partial]
def Openapi.dup_routes_go (rest : List Openapi.Endpoint) (all : List Openapi.Endpoint) (seen : List String) : List String :=
    match rest {
        List.empty => List.reverse seen,
        List.cons e tail =>
            let eps := all in
            Openapi.dup_routes_step eps tail seen (Openapi.route_key e) (Openapi.count_route e eps)
    }

#[partial]
def Openapi.dup_routes_step (all : List Openapi.Endpoint) (tail : List Openapi.Endpoint) (seen : List String) (key : String) (n : I64) : List String :=
    let seen2 := seen in
    if I64.gt n 1
    then
        if List.contains_by String.beq key seen2
        then Openapi.dup_routes_go tail all seen2
        else Openapi.dup_routes_go tail all
            (List.cons (String.concat "two endpoints on the same method and path: " key) seen2)
    else Openapi.dup_routes_go tail all seen2

def Openapi.route_key (e : Openapi.Endpoint) : String :=
    String.concat (Wire.method_str e.method) (String.concat " " e.path)

def Openapi.count_route (e : Openapi.Endpoint) (endpoints : List Openapi.Endpoint) : I64 :=
    Openapi.count_route_go (Openapi.route_key e) endpoints 0

#[partial]
def Openapi.count_route_go (key : String) (rest : List Openapi.Endpoint) (n : I64) : I64 :=
    match rest {
        List.empty => n,
        List.cons o tail =>
            if String.beq (Openapi.route_key o) key
            then Openapi.count_route_go key tail (I64.add n 1)
            else Openapi.count_route_go key tail n,
    }

// ─── Path conversion ───

/// `moon`'s `/projects/:project/pages/:doc` -> OpenAPI's
/// `/projects/{project}/pages/{doc}`. A `*` wildcard segment becomes
/// OpenAPI's `{wildcard}`, because a documented operation needs a name for
/// every position a client fills in.
/// `:project` -> `{project}`, `*` -> `{wildcard}`, literals unchanged.
///
/// The path is reassembled from the segments `String.split` produced, so the
/// separator has to be put back BETWEEN them. The split consumes every `/`,
/// including the leading one whose leftover empty segment `drop_leading_empty`
/// drops. Rejoining is therefore `"/"` prepended to the segments joined by
/// `"/"` -- NOT segments joined by `""`, which silently welds `/a/b` into
/// `/ab`. That weld was the 2026-12-03 failure, and it is an openapi bug, not
/// a compiler bug: `String.concat`, `String.concat_list`, `String.split` and
/// an explicit `concat` fold all round-trip an empty operand correctly.
pub def Openapi.path_template (path : String) : String :=
    String.concat "/" (Openapi.join_segments (List.map Openapi.segment_template (Openapi.drop_leading_empty (String.split path "/"))))

/// `["", "things"]` -> `["things"]`: the split's leading empty segment, which
/// the explicit `/` in `path_template` stands in for.
///
/// `Shared.get` hands back a borrowed VIEW, which may not be returned from
/// here; `segments` is still owned by this call, so the tail is copied out
/// with `Clone.clone` rather than leaked as a view.
pub def Openapi.drop_leading_empty (segments : List String) : List String :=
    match segments {
        List.empty => List.empty,
        List.cons s rest =>
            if String.is_empty s
            then rest
            else segments,
    }

/// Join segments with a single `/` between each, keeping every piece
/// INCLUDING empties (an empty piece still contributes its separator).
pub def Openapi.join_segments (segments : List String) : String :=
    Openapi.join_segments_go segments ""

def Openapi.join_segments_go (segments : List String) (acc : String) : String :=
    match segments {
        List.empty => acc,
        List.cons s rest =>
            Openapi.join_segments_go rest
                (if String.is_empty acc then s else String.concat acc (String.concat "/" s)),
    }

def Openapi.segment_template (segment : String) : String :=
    if String.beq segment "*"
    then "{wildcard}"
    else if String.starts_with ":" segment
    then String.concat "{" (String.concat (Openapi.param_name segment) "}")
    else segment

// ─── Emission ───

/// Render a document, or the reasons it cannot be one.
pub def Openapi.document (doc : Openapi.Document) : Result (List String) Json :=
    let problems := Openapi.problems doc.endpoints in
    if List.is_empty problems
    then Result.ok (Openapi.document_json doc)
    else Result.err problems

pub def Openapi.document_json (doc : Openapi.Document) : Json :=
    Json.make_object_pairs [
        Pair.pair "openapi" (Json.make_str "3.1.0"),
        Pair.pair "info" (Openapi.info_json doc.info),
        Pair.pair "jsonSchemaDialect" (Json.make_str "https://json-schema.org/draft/2020-12/schema"),
        Pair.pair "servers" (Openapi.servers_json doc.info.servers),
        Pair.pair "tags" (Openapi.tags_json doc.endpoints),
        Pair.pair "paths" (Openapi.paths_json doc.endpoints),
        Pair.pair "components" (Openapi.components_json doc.components)
    ]

/// `Openapi.to_string` -- canonical text, for a golden file or `monad build`'s
/// exporter (phase 5). `@1` is the info block's title, kept here so the whole
/// document is one call at a call site that only has an `Info`.
pub def Openapi.to_string (info : Openapi.Info) (endpoints : List Openapi.Endpoint) (components : List (Pair String Shale.Schema)) : Result (List String) String :=
    match Openapi.document (Openapi.document_of info endpoints components) {
        Result.err problems => Result.err problems,
        Result.ok j => Result.ok (Json.to_string j),
    }

// ─── Info / servers / tags ───

def Openapi.info_json (info : Openapi.Info) : Json :=
    Json.make_object_pairs [
        Pair.pair "title" (Json.make_str info.title),
        Pair.pair "version" (Json.make_str info.version),
        Pair.pair "description" (Json.make_str info.description)
    ]

/// `[{"url": ...}]`. A document with no server names none rather than
/// inventing a host: OpenAPI's default is `/`, which is what a `moon` dev
/// server actually serves.
def Openapi.servers_json (servers : List String) : Json :=
    Json.make_array (List.map (fn (url : String) => Json.make_object_pairs [Pair.pair "url" (Json.make_str url)]) servers)

/// Every tag an endpoint names, once each, sorted -- `tags` is a document-level
/// index, so its order must not depend on endpoint order.
def Openapi.tags_json (endpoints : List Openapi.Endpoint) : Json :=
    let all := List.flatten (List.map (fn (e : Openapi.Endpoint) => e.tags) endpoints) in
    Json.make_array
        (List.map (fn (t : String) => Json.make_object_pairs [Pair.pair "name" (Json.make_str t)])
            (List.dedup_by String.beq (List.sort_by String.lt all)))

// ─── Paths ───

/// `{"/things": {"get": {...}, "post": {...}}, ...}`: one entry per path, one
/// entry per METHOD inside it. A `PathItem` is keyed by method, so two
/// endpoints that share a path must land in the same object -- which is why
/// this groups first and renders second.
def Openapi.paths_json (endpoints : List Openapi.Endpoint) : Json :=
    let eps := endpoints in
    // `paths_map` recurses and needs the LIST at every step, so it takes the
    // value rather than a `Shared`: the recursion re-reads `keys`, never `eps`,
    // after the first pass (`Openapi.path_keys eps` is computed once, here).
    let keys := Openapi.path_keys eps in
    Json.make_object (Openapi.paths_map eps keys BTreeMap.empty)

/// Every distinct templated path, sorted, in first-declaration order per path.
def Openapi.path_keys (endpoints : List Openapi.Endpoint) : List String :=
    List.dedup_by String.beq
        (List.sort_by String.lt (List.map (fn (e : Openapi.Endpoint) => Openapi.path_template e.path) endpoints))

#[partial]
def Openapi.paths_map (endpoints : List Openapi.Endpoint) (keys : List String) (acc : BTreeMap String Json) : BTreeMap String Json :=
    match keys {
        List.empty => acc,
        List.cons k rest =>
            // `endpoints` IS the accumulator's source here and is named exactly
            // once per step, so the value can travel as itself: an unannotated
            // `let` alias re-binds it for the recursive call, and `path_item_json`
            // takes it by parameter.
            let eps := endpoints in
            let acc2 := Map.insert k (Openapi.path_item_json eps k) acc in
            Openapi.paths_map eps rest acc2,
    }

/// The methods documented on one path, in declaration order.
def Openapi.path_item_json (endpoints : List Openapi.Endpoint) (key : String) : Json :=
    let here := List.filter (fn (e : Openapi.Endpoint) => String.beq (Openapi.path_template e.path) key) endpoints in
    Json.make_object (Openapi.operations_map here BTreeMap.empty)

#[partial]
def Openapi.operations_map (endpoints : List Openapi.Endpoint) (acc : BTreeMap String Json) : BTreeMap String Json :=
    match endpoints {
        List.empty => acc,
        List.cons e rest =>
            Openapi.operations_map rest
                (Map.insert (String.to_lowercase (Wire.method_str e.method)) (Openapi.operation_json e) acc),
    }

// ─── One operation ───

def Openapi.operation_json (e : Openapi.Endpoint) : Json :=
    Json.make_object_pairs [
        Pair.pair "operationId" (Json.make_str e.operation_id),
        Pair.pair "summary" (Json.make_str e.summary),
        Pair.pair "description" (Json.make_str e.description),
        Pair.pair "tags" (Json.make_array (List.map Json.make_str e.tags)),
        Pair.pair "parameters" (Openapi.params_json e),
        Pair.pair "requestBody" (Openapi.request_body_json e.request_body),
        Pair.pair "responses" (Openapi.responses_json e.responses)
    ]

/// Path parameters first, then query, each in declaration order -- the order a
/// reader fills a form in.
def Openapi.params_json (e : Openapi.Endpoint) : Json :=
    Json.make_array
        (List.append
            (List.map Openapi.param_json e.path_params)
            (List.map Openapi.param_json e.query_params))

def Openapi.param_json (p : Openapi.Param) : Json :=
    Json.make_object_pairs [
        Pair.pair "name" (Json.make_str p.name),
        Pair.pair "in" (Json.make_str (Openapi.ParamLoc.wire_name p.loc)),
        Pair.pair "required" (Json.make_bool p.required),
        Pair.pair "description" (Json.make_str p.description),
        Pair.pair "schema" (Shale.to_json p.schema)
    ]

def Openapi.request_body_json (body : Option Openapi.BodySpec) : Json :=
    match body {
        Option.none => Json.make_null,
        Option.some b => Openapi.body_content_json b,
    }

/// One body's `content` object. A separate def so the body is an OWNED
/// parameter (a `Shared.get` view cannot be stored or handed on, which is
/// `borrowed_value_escapes`).
def Openapi.body_content_json (b : Openapi.BodySpec) : Json :=
    let ct : String := b.content_type in
    Json.make_object_pairs
        [Pair.pair "content" (Json.make_object_pairs
            [Pair.pair ct (Json.make_object_pairs [Pair.pair "schema" (Shale.to_json b.schema)])])]

def Openapi.responses_json (responses : List Openapi.ResponseSpec) : Json :=
    Json.make_object_pairs (List.map Openapi.response_pair responses)

def Openapi.response_pair (r : Openapi.ResponseSpec) : Pair String Json :=
    Pair.pair r.status (Openapi.response_body_json r)

/// A response with an empty content type is a NO-BODY response: `content` is
/// omitted rather than carrying an `any` schema, which is the OpenAPI spelling
/// for "nothing to parse".
def Openapi.response_body_json (r : Openapi.ResponseSpec) : Json :=
    if String.is_empty r.content_type
    then Json.make_object_pairs [Pair.pair "description" (Json.make_str r.description)]
    else Json.make_object_pairs [
        Pair.pair "description" (Json.make_str r.description),
        Pair.pair "content" (Json.make_object_pairs
            [Pair.pair r.content_type (Json.make_object_pairs [Pair.pair "schema" (Shale.to_json r.schema)])])
    ]

// ─── Components ───

/// `{"schemas": {...}}`, sorted by name: this is what every
/// `Shale.Schema.s_ref` points into.
def Openapi.components_json (components : List (Pair String Shale.Schema)) : Json :=
    Json.make_object_pairs
        [Pair.pair "schemas" (Json.make_object (Openapi.schema_map components BTreeMap.empty))]

#[partial]
def Openapi.schema_map (components : List (Pair String Shale.Schema)) (acc : BTreeMap String Json) : BTreeMap String Json :=
    match components {
        List.empty => acc,
        List.cons kv rest =>
            match kv {
                Pair.pair name schema =>
                    Openapi.schema_map rest (Map.insert name (Shale.to_json schema) acc),
            },
    }
