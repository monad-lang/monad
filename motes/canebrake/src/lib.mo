// The canebrake library root -- bare `use canebrake` resolves here.
//
// Explicit re-exports of the public surface only. The engine's internal
// modules are added here as the phases land; test files under `src/tests/`
// are deliberately NOT re-exported (a `#[test]` in a file a `lib.mo` hub
// re-exports is undiscoverable -- see AGENTS.md).
pub use lib::error {
    CbSpan, CbError, CbErrorKind, cb_error,
    CbSpan.span, CbSpan.start, CbSpan.end, CbSpan.length, CbSpan.zero,
    CbError.kind, CbError.span, CbError.message, CbError.exit_code,
    CbError.render, CbError.render_message, CbError.line_col,
    CbErrorKind.name, CbErrorKind.exit_code,
}
pub use lib::string {
    CbStr, CbStr.length, CbStr.unit_at, CbStr.to_units,
    cb_units_of_text, cb_text_of_units, cb_str_new, cb_str_empty,
}
pub use lib::value {
    CbVal, cb_bool_of, cb_number, cb_number_of_i64, cb_string, cb_object,
    cb_to_int32, cb_to_uint32, cb_to_int8, cb_to_int16, cb_to_uint8, cb_to_uint16,
    cb_to_uint8_clamp, cb_strict_equals, cb_loose_equals, cb_str_equals, cb_type_error,
}
pub use lib::chunk {
    CbChunk, CbStop, cb_op_halt, cb_chunk_of_words, cb_step,
}
pub use lib::token {
    CbTok, CbTokKind, cb_tok,
    CbTok.kind, CbTok.span, CbTok.newline_before, CbTok.escaped, CbTok.is_eof,
    CbTokKind.name, CbTokKind.ends_expression, CbTokKind.is_eof,
}
pub use lib::source {
    CbSrc, cb_src_of_text, CbSrc.length, CbSrc.byte_at, CbSrc.at, CbSrc.has, CbSrc.text,
}
pub use lib::pipeline {
    CbProgram, CbHost, cb_compile, cb_compile_strict, cb_run, cb_run_reporting,
    cb_host_deny, cb_host_stdout, CbHost.write, CbHost.fuel,
}
