/// The endpoint descriptor: what one documented operation IS, independent of
/// how the document renders it.
///
/// `Endpoint` is deliberately a VALUE a router table can also carry (phase 2's
/// `Router.documented` pairs each with its `moon` handler), so a route and its
/// documentation come from one declaration and cannot drift silently. Nothing
/// here mentions JSON or `Json`: the rendering lives in `document.mo`, and the
/// schema vocabulary is `shale`'s (`Openapi.Schema`, re-exported).
use http::types {Method}
use shale::schema {Shale.Schema}

// ─── Types ───

/// Where a parameter lives. OpenAPI 3.1 also has `cookie` and `header`; both
/// are spelled here so a descriptor never has to be retrofitted, though phase 0
/// emits only the first two.
pub type Openapi.ParamLoc {
    p_path,
    p_query,
    p_header,
    p_cookie,
}

/// One request parameter. `name` is the MOON spelling for a path parameter
/// (`project`, matching `/projects/:project`) and the plain name otherwise.
pub struct Openapi.Param {
    name : String,
    loc : Openapi.ParamLoc,
    required : Bool,
    description : String,
    schema : Shale.Schema,
}

/// A request or response body: one content type, one schema.
pub struct Openapi.BodySpec {
    content_type : String,
    schema : Shale.Schema,
}

/// One response. `status` is a literal ("200") or a range ("2XX"), which is
/// what OpenAPI's Responses Object keys are.
pub struct Openapi.ResponseSpec {
    status : String,
    description : String,
    content_type : String,
    schema : Shale.Schema,
}

/// One documented operation.
///
/// `path` uses `moon`'s own spelling -- `/projects/:project/pages/:doc` -- and
/// is converted to OpenAPI's `{project}` at rendering time, so a descriptor is
/// written in the vocabulary the router already speaks and there is exactly one
/// place the two spellings meet.
pub struct Openapi.Endpoint {
    method : Method,
    path : String,
    operation_id : String,
    summary : String,
    description : String,
    tags : List String,
    path_params : List Openapi.Param,
    query_params : List Openapi.Param,
    request_body : Option Openapi.BodySpec,
    responses : List Openapi.ResponseSpec,
}

// ─── Copy ───
//
// Every descriptor below is an immutable value -- strings and `Shale.Schema`
// trees -- so sharing one is a pointer copy and the affine rule's purpose ("who
// owns the only reference") has no purchase on it. The instances are declared
// BY HAND for the reason `shale` documents: the identity is the whole truth
// here, and a builder reads the same value from several positions by design.

pub instance Copy Openapi.ParamLoc {
    def copy (x : Openapi.ParamLoc) : Pair Openapi.ParamLoc Openapi.ParamLoc := Pair.pair x x
}

pub instance Copy Openapi.Param {
    def copy (x : Openapi.Param) : Pair Openapi.Param Openapi.Param := Pair.pair x x
}

pub instance Copy Openapi.BodySpec {
    def copy (x : Openapi.BodySpec) : Pair Openapi.BodySpec Openapi.BodySpec := Pair.pair x x
}

pub instance Copy Openapi.ResponseSpec {
    def copy (x : Openapi.ResponseSpec) : Pair Openapi.ResponseSpec Openapi.ResponseSpec := Pair.pair x x
}

pub instance Copy Openapi.Endpoint {
    def copy (x : Openapi.Endpoint) : Pair Openapi.Endpoint Openapi.Endpoint := Pair.pair x x
}

// ─── Construction ───

pub def Openapi.param (name : String) (loc : Openapi.ParamLoc) (schema : Shale.Schema) : Openapi.Param :=
    Openapi.mk_param name loc true "" schema

pub def Openapi.optional_param (name : String) (loc : Openapi.ParamLoc) (schema : Shale.Schema) : Openapi.Param :=
    Openapi.mk_param name loc false "" schema

pub def Openapi.mk_param (name : String) (loc : Openapi.ParamLoc) (required : Bool)
    (description : String) (schema : Shale.Schema) : Openapi.Param :=
    let p : Openapi.Param :=
        { name := name, loc := loc, required := required, description := description, schema := schema } in
    p

/// A JSON body (`application/json` is the default `content_type` for both
/// bodies, since that is what a `moon` JSON API serves).
pub def Openapi.body (schema : Shale.Schema) : Openapi.BodySpec :=
    Openapi.mk_body "application/json" schema

pub def Openapi.mk_body (content_type : String) (schema : Shale.Schema) : Openapi.BodySpec :=
    let b : Openapi.BodySpec := { content_type := content_type, schema := schema } in b

/// A JSON response, `description` included because OpenAPI requires one.
pub def Openapi.response (status : String) (description : String) (schema : Shale.Schema) : Openapi.ResponseSpec :=
    Openapi.mk_response status description "application/json" schema

/// A response with no body (204, or a 30x). The emitter omits `content`
/// entirely, which is the OpenAPI way to say "no body".
pub def Openapi.empty_response (status : String) (description : String) : Openapi.ResponseSpec :=
    Openapi.mk_response status description "" Shale.Schema.s_any

pub def Openapi.mk_response (status : String) (description : String) (content_type : String)
    (schema : Shale.Schema) : Openapi.ResponseSpec :=
    let r : Openapi.ResponseSpec :=
        { status := status, description := description, content_type := content_type, schema := schema } in
    r

/// An endpoint with everything but its identity filled in: the short spelling
/// for the common case (a method, a path, an operation id, one 200).
pub def Openapi.endpoint (method : Method) (path : String) (operation_id : String) : Openapi.Endpoint :=
    let e : Openapi.Endpoint :=
        { method := method,
            path := path,
            operation_id := operation_id,
            summary := "",
            description := "",
            tags := List.empty,
            path_params := List.empty,
            query_params := List.empty,
            request_body := Option.none,
            responses := List.empty } in
    e

// ─── Pure accessors / small conversions ───

/// `:project` -> `project`; `users` -> `users`.
pub def Openapi.param_name (segment : String) : String :=
    if String.starts_with ":" segment
    then String.drop 1 segment
    else segment

pub def Openapi.ParamLoc.wire_name (loc : Openapi.ParamLoc) : String :=
    match loc {
        Openapi.ParamLoc.p_path => "path",
        Openapi.ParamLoc.p_query => "query",
        Openapi.ParamLoc.p_header => "header",
        Openapi.ParamLoc.p_cookie => "cookie",
    }
