/// Errors for the wasm interpreter.
///
/// Decode errors are byte-addressed: a malformed module is a property of the
/// image, and "invalid module" without an offset is not actionable. Every
/// error here renders a single line so the runner can put it on stderr and
/// exit with the class's code.
use std::list {}

def wv_trail_text (trail : List I64) : String :=
    wv_trail_text_go trail 0i64 ""

#[terminating]
def wv_trail_text_go (trail : List I64) (n : I64) (acc : String) : String :=
    if Bool.not (I64.lt n 10i64) then acc
    else
        match trail {
            List.empty => acc,
            List.cons x rest =>
                wv_trail_text_go rest (I64.add n 1i64) (String.concat acc (String.concat (I64.to_string x) " ")),
        }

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

/// Why a decoded module is not valid. `func` is -1 for a module-level rule;
/// `at` is the byte offset of the offending instruction (or 0 at module
/// scope).
pub struct WvValidateError {
    func : I64,
    at : I64,
    message : String,
}

pub def wv_validate_error (func : I64) (at : I64) (message : String) : WvValidateError :=
    let e : WvValidateError := { func := func, at := at, message := message } in e

pub def WvValidateError.text (e : WvValidateError) : String :=
    match e {
        { func, at, message } =>
            if I64.lt func 0i64 then
                String.concat "invalid module: " message
            else
                String.concat "invalid module: function "
                    (String.concat (I64.to_string func)
                        (String.concat " at byte "
                            (String.concat (I64.to_string at)
                                (String.concat ": " message)))),
    }

/// Why a validated module could not be instantiated: an unresolved import,
/// an unsupported import kind, or a segment that does not fit its memory or
/// table (an instantiation error, not a validation error).
pub struct WvLinkError {
    module_name : String,
    field_name : String,
    message : String,
}

pub def wv_link_error (module_name : String) (field_name : String) (message : String)
    : WvLinkError :=
    let e : WvLinkError :=
        { module_name := module_name, field_name := field_name, message := message } in
    e

pub def WvLinkError.text (e : WvLinkError) : String :=
    match e {
        { module_name, field_name, message } =>
            String.concat "link error: "
                (String.concat module_name
                    (String.concat "." (String.concat field_name
                        (String.concat ": " message)))),
    }

/// A runtime trap. Distinct from a decode/validation/link error: this is a
/// module the validator accepted, caught misbehaving.
pub type WvTrap {
    wv_trap_unreachable,
    wv_trap_unreachable_at (at : I64) (trail : List I64),
    wv_trap_div_zero,
    wv_trap_int_overflow,
    wv_trap_oob,
    wv_trap_indirect,
    wv_trap_indirect_at (actual : I64) (expected : I64) (func_idx : I64),
    wv_trap_undefined_element,
    wv_trap_unsupported,
    wv_trap_call_depth,
    wv_trap_host_error,
}

pub def WvTrap.text (t : WvTrap) : String :=
    match t {
        WvTrap.wv_trap_unreachable => "unreachable executed",
        WvTrap.wv_trap_unreachable_at at trail =>
            String.concat "unreachable executed at byte "
                (String.concat (I64.to_string at)
                    (String.concat " under " (wv_trail_text trail))),
        WvTrap.wv_trap_div_zero => "integer divide by zero",
        WvTrap.wv_trap_int_overflow => "integer overflow",
        WvTrap.wv_trap_oob => "out of bounds memory access",
        WvTrap.wv_trap_indirect => "indirect call type mismatch",
        WvTrap.wv_trap_indirect_at actual expected func_idx =>
            String.concat "indirect call type mismatch (actual type "
                (String.concat (I64.to_string actual)
                    (String.concat ", expected "
                        (String.concat (I64.to_string expected)
                            (String.concat ", func "
                                (String.concat (I64.to_string func_idx) ")"))))),
        WvTrap.wv_trap_undefined_element => "undefined element",
        WvTrap.wv_trap_unsupported => "instruction not supported yet",
        WvTrap.wv_trap_call_depth => "call stack exhausted",
        WvTrap.wv_trap_host_error => "host call failed",
    }
