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
    cb_units_of_text, cb_text_of_units, cb_units_of_cp, cb_str_new, cb_str_empty,
}
pub use lib::value {
    CbVal, cb_bool_of, cb_number, cb_number_of_i64, cb_string, cb_object,
    cb_to_int32, cb_to_uint32, cb_to_int8, cb_to_int16, cb_to_uint8, cb_to_uint16,
    cb_to_uint8_clamp, cb_strict_equals, cb_loose_equals, cb_str_equals, cb_type_error,
    CbVal.is_undefined, CbVal.is_null, CbVal.is_nullish, CbVal.is_number, CbVal.is_string,
    CbVal.is_object, CbVal.is_function, CbVal.is_callable, CbVal.as_number, CbVal.as_string,
    CbVal.as_object, CbVal.type_of, CbVal.primitive_tag,
}
pub use lib::heap {
    CbCell, CbObj, CbStore, cb_store_empty, cb_store_next, cb_store_alloc, cb_store_get,
    cb_store_set, cb_store_obj, cb_store_parent, cb_store_keys, cb_store_size,
    cb_heap_object, cb_own, cb_heap_put, cb_heap_put_cell, cb_heap_delete,
    cb_heap_env, cb_env_parent, cb_env_own, cb_env_bind, cb_env_declare,
}
pub use lib::coerce {
    cb_truthy, cb_primitive_or_none, cb_to_number_prim, cb_string_to_number,
    cb_to_string_prim, cb_number_to_text, cb_int_in_radix, cb_trim_units,
    cb_loose_equals_prim, cb_normalize_text,
}
pub use lib::chunk {
    CbChunk, CbStop, cb_op_halt, cb_chunk_of_words, cb_step,
}
pub use lib::token {
    CbTok, CbTokKind, cb_tok,
    CbTok.kind, CbTok.span, CbTok.newline_before, CbTok.escaped, CbTok.is_eof,
    CbTokKind.name, CbTokKind.ends_expression, CbTokKind.is_eof,
}
pub use lib::char {
    CbCp, cb_cp, CbCp.cp, CbCp.width, cb_decode_at,
    cb_is_digit, cb_is_hex, cb_is_nonzero_digit, cb_is_ascii_space, cb_is_crlf,
    cb_is_ascii_id_start, cb_is_ascii_id_part, cb_is_letter, cb_hex_value, cb_radix_value,
    cb_cp_is_id_start, cb_cp_is_id_continue, cb_is_line_terminator_cp, cb_is_unicode_space,
    cb_is_trivia_cp, cb_cp_name, cb_cp_text,
}
pub use lib::lexer {
    CbLex, cb_lex, cb_lex_new, CbLex.pos, CbLex.saw_newline,
    cb_is_keyword, cb_keywords, cb_punctuators,
    cb_is_identifier_start_cp, cb_is_identifier_part_cp, cb_ident_kind_of,
    cb_ident_finish, cb_codepoint_escape, cb_is_line_terminator_at, cb_crlf_end,
    cb_scan_punct, cb_unexpected_text, cb_number_is_int,
}
pub use lib::source {
    CbSrc, cb_src_of_text, CbSrc.length, CbSrc.byte_at, CbSrc.at, CbSrc.has, CbSrc.text,
}
pub use lib::ast {
    CbBindKind, CbPat, CbPatProp, CbPatElem, CbAssignOp, CbBinOp, CbLogicOp, CbUnOp, CbUpdateOp,
    CbExprNode, CbExpr, CbStmtNode, CbStmt, CbProp, CbParam, CbCase, CbForHead,
    CbDeclarator, CbScript, cb_ex, cb_stmt,
    CbExpr.span, CbExpr.node, CbStmt.span, CbStmt.node,
    CbExpr.render, CbStmt.render, CbScript.render, CbPat.render, CbPat.names,
    CbBindKind.name, CbBindKind.is_lexical, CbBinOp.name, CbLogicOp.name,
    CbUnOp.name, CbUpdateOp.name, CbAssignOp.name,
}
pub use lib::parse {
    CbP, cb_max_nest, cb_parse_tokens, cb_parse_error, cb_unsupported_error,
    cb_p_of_tokens, cb_peek, cb_parse_expr, cb_tok_text,
    ExStep, ExStep.ex_ok, ExStep.ex_err,
    StStep, StStep.st_ok, StStep.st_err,
    StmtStep, StmtStep.stmt_ok, StmtStep.stmt_err,
}
pub use lib::realm {
    CbRealm, cb_realm_new, CbRealm.store, CbRealm.global, CbRealm.obj_proto,
    CbRealm.arr_proto, CbRealm.str_proto, CbRealm.num_proto, CbRealm.error_proto,
    CbRealm.with_store, cb_get_prop, cb_has_prop, cb_set_prop,
    cb_array_from, cb_array_items, cb_array_length, cb_units_str, cb_text_val,
    cb_str_text, cb_join_text, cb_join_item,
}
pub use lib::interp {
    CbRun, CbExit, cb_run_init, cb_interp_script, cb_interp_realm,
    CbRun.store, CbRun.realm, CbRun.fuel, CbRun.this_, CbRun.var_env,
    CbRun.with_store, CbRun.with_var_env, CbRun.with_this, CbRun.step,
    CbExit.value, CbExit.store, CbExit.threw, CbExit.broke, CbExit.out_of_fuel,
    CbExit.output, cb_exit_ok, cb_exit_threw, cb_env_global, cb_env_child, cb_lookup,
    CbLookup, cb_declare, cb_to_number, cb_to_string, cb_to_key, cb_to_primitive,
    cb_parse_int_text,
}
pub use lib::pipeline {
    CbProgram, CbHost, cb_compile, cb_compile_pure, cb_compile_strict, cb_run,
    cb_run_interp, cb_run_reporting, cb_run_reporting_interp, CbRunOut,
    CbRunOut.stop, CbRunOut.printed,
    cb_run_pure, cb_host_deny, cb_host_stdout, CbHost.write, CbHost.diagnose,
    CbHost.fuel,
}
pub use lib::compile {
    CbCompiled, cb_compile_script,
}
pub use lib::vm {
    cb_vm_script,
}
pub use lib::test262 {
    CbFm, CbVerdict, CbWalk, cb_test262_run, cb_fm_parse, cb_fm_text, cb_walk_zero,
    CbVerdict.cb_pass, CbVerdict.cb_fail, CbVerdict.cb_skip,
}
