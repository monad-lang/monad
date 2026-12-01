// The wasmonad library root -- bare `use wasmonad` resolves here.
//
// Explicit re-exports of the public surface only. The interpreter's internal
// modules (`module`, `validate`, `store`, `exec`, ...) are added here as the
// phases land; test files under `src/tests/` are deliberately NOT re-exported
// (a `#[test]` in a file re-exported by a `lib.mo` hub is undiscoverable).
pub use lib::error {WvDecodeError, WvDecodeError.offset, WvDecodeError.message, WvDecodeError.render, wv_decode_error}
pub use lib::bytes {WvBytes, WvBytes.position, WvBytes.is_empty, wv_bytes, wv_take, wv_take_n, wv_take_cursor}
pub use lib::leb {wv_uleb, wv_sleb, wv_u32, wv_u64, wv_s32, wv_s64, wv_s33}
