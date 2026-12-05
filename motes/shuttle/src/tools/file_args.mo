/// `ReadArgs`/`WriteArgs`/`EditArgs` -- split from `file.mo` for the
/// same reason `message_types.mo` is split from `message.mo`: a
/// top-level function in the SAME FILE as a `reflect_type_info!`
/// invocation cannot reference a derived function (here,
/// `*.deserialize_json`) generated for a type ALSO declared in that
/// file -- "unbound variable", even though the function is real.
use json::serde_backend {derive_json_serialize, derive_json_deserialize}

pub struct ReadArgs {
    path : String,
}

derive_json_serialize! ReadArgs
derive_json_deserialize! ReadArgs

pub struct WriteArgs {
    path : String,
    content : String,
}

derive_json_serialize! WriteArgs
derive_json_deserialize! WriteArgs

/// The whole-file form. Kept for callers that rewrite a file outright and
/// for the historical `expected_content` semantics; `edit` also accepts
/// the SNIPPET form (`old_string`/`new_string`), which is what an agent
/// should use: it never has to resend the file to change three lines.
///
/// The derive marks every field required, so a snippet-form call decoded
/// through `EditArgs` reports `missing field: new_content` (three such
/// errors in one logged run). `file.mo` therefore sniffs the snippet keys
/// from the raw JSON first and only falls back to this shape.
pub struct EditArgs {
    path : String,
    expected_content : String,
    new_content : String,
}

derive_json_serialize! EditArgs
derive_json_deserialize! EditArgs
