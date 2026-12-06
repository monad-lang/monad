// The inference fixture's value type -- declarations only.
//
// No function bodies, on purpose: the Rust bootstrap host fails a file that
// mixes a `#[derive]` with ordinary defs. See `safetensors_types.mo`.

use std::derive {derive_copy}

/// The prompt the fixture was generated for, and the numbers to reproduce.
///
/// `#[derive Copy]`: every field is `Copy` (`I64` and `List F32`'s ELEMENTS
/// are, and the derive copies the list handle), and the comparison reads the
/// same fixture more than once -- the width, then the values, then the argmax.
#[derive Copy]
pub struct Expected {
    prompt : List I64,
    argmax : I64,
    logits : List F32,
}
