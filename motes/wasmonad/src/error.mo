/// Errors for the wasm interpreter.
///
/// Decode errors are byte-addressed: a malformed module is a property of the
/// image, and "invalid module" without an offset is not actionable. Every
/// error here renders a single line so the runner can put it on stderr and
/// exit with the class's code.
use std::list {}

/// Why a `.wasm` image could not be decoded.
///
/// `offset` is the absolute byte position in the module image, so a caller
/// can point at the exact offending byte (the cursor carries an absolute
/// position, not a per-section one).
pub struct WvDecodeError {
    offset : I64,
    message : String,
}

pub def wv_decode_error (offset : I64) (message : String) : WvDecodeError :=
    let e : WvDecodeError := { offset := offset, message := message } in e

pub def WvDecodeError.offset (e : WvDecodeError) : I64 := e.offset

pub def WvDecodeError.message (e : WvDecodeError) : String := e.message

pub def WvDecodeError.render (e : WvDecodeError) : String :=
    match e {
        { offset, message } =>
            String.concat "decode error at byte "
                (String.concat (I64.to_string offset) (String.concat ": " message)),
    }
