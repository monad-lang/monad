/// `ReadArgs`/`WriteArgs`/`EditArgs` -- split from `file.mo` for the
/// same reason `message_types.mo` is split from `message.mo`: a
/// top-level function in the SAME FILE as a `reflect_type_info!`
/// invocation cannot reference a derived function (here,
/// `*.deserialize_json`) generated for a type ALSO declared in that
/// file -- "unbound variable", even though the function is real.
use json::serde_backend {derive_json_serialize, derive_json_deserialize}
use shale::derive {JsonSchema}
// The vocabulary a GENERATED body names (`shale/derive.mo`'s call-surface note).
use shale::schema {Shale.Schema}
use json::json {Json}

/// `offset`/`limit` are OPTIONAL -- `file.mo` reads them off the raw JSON with
/// defaults (1, 2000) rather than through the decoder, so `Option I64` is how
/// this file states "present and integer, or absent", and it is what makes the
/// reflected schema leave them out of `required`. `offset` is the model's
/// 1-BASED first line; `limit` is a line count.
pub struct ReadArgs {
    path : String,
    offset : Option I64,
    limit : Option I64,
}

derive_json_serialize! ReadArgs
derive_json_deserialize! ReadArgs

/// `ReadTool`'s `input_schema`, REFLECTED from the struct the decoder reads
/// (see `search_args.mo` for the rationale). The per-field prose the hand-built
/// list carried now lives in the tool's `description`, which the model reads
/// either way.
JsonSchema! (ReadArgs)

pub struct WriteArgs {
    path : String,
    content : String,
}

derive_json_serialize! WriteArgs
derive_json_deserialize! WriteArgs

JsonSchema! (WriteArgs)

/// The whole-file form. Kept for callers that rewrite a file outright and
/// for the historical `expected_content` semantics; `edit` also accepts
/// the SNIPPET form (`old_string`/`new_string`), which is what an agent
/// should use: it never has to resend the file to change three lines.
///
/// The derive marks every field required, so a snippet-form call decoded
/// through `EditArgs` reports `missing field: new_content` (three such
/// errors in one logged run). `file.mo` therefore sniffs the snippet keys
/// from the raw JSON first and only falls back to this shape.
///
/// `EditArgs.json_schema` is therefore NOT what `edit` advertises: it can
/// only describe this whole-file shape, and the snippet keys are a separate
/// contract. `file_tools.mo` reflects `WriteArgs`/`ReadArgs` and keeps this
/// tool's schema hand-written for that reason.
pub struct EditArgs {
    path : String,
    expected_content : String,
    new_content : String,
}

derive_json_serialize! EditArgs
derive_json_deserialize! EditArgs

JsonSchema! (EditArgs)
