// The wasmonad library root -- bare `use wasmonad` resolves here.
//
// Explicit re-exports of the public surface only. The interpreter's internal
// modules (`module`, `validate`, `store`, `exec`, ...) are added here as the
// phases land; test files under `src/tests/` are deliberately NOT re-exported
// (a `#[test]` in a file re-exported by a `lib.mo` hub is undiscoverable).
pub use lib::error {WvDecodeError, WvDecodeError.offset, WvDecodeError.message, WvDecodeError.render, WvValidateError, WvValidateError.text, wv_decode_error, wv_validate_error}
pub use lib::bytes {WvBytes, WvBytes.position, WvBytes.is_empty, wv_bytes, wv_take, wv_take_n, wv_take_cursor}
pub use lib::leb {wv_uleb, wv_sleb, wv_u32, wv_u64, wv_s32, wv_s64, wv_s33}
pub use lib::types {
    WvValType, WvRefType, WvFuncType, WvLimits, WvTableType, WvMemType, WvGlobalType,
    WvImport, WvImportKind, WvExport, WvExportKind, WvGlobal, WvElem, WvData, WvCode,
    WvModule, WvBlockType, WvInstr, WvNode, WvSeq, wv_empty_module,
}
pub use lib::instr {wv_node, wv_vec_len, wv_decode_valtype, wv_decode_reftype, wv_decode_blocktype, wv_decode_seq}
pub use lib::module {wv_decode_module}
pub use lib::validate {wv_validate_module}
pub use lib::memory {
    WvMem, wv_mem_new, WvMem.page_count, WvMem.bytes, WvMem.max_pages,
    wv_mem_in_bounds, wv_mem_load_byte, wv_mem_store_byte, wv_mem_load,
    wv_mem_store, wv_mem_init, wv_mem_copy, wv_mem_fill, wv_mem_grow,
}
pub use lib::host {WvHostConfig, wv_host_default, wv_host_known}
pub use lib::store {
    WvInstance, WvFunc, WvFuncKind, WvTable, WvCallCtx, wv_ctx_build, wv_instantiate,
    wv_export_func, wv_const_val, wv_invalid_func, wv_empty_functype,
}
