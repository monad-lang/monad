// The `safetensors` reader's value types -- declarations only.
//
// This file holds no function bodies on purpose, and that is load-bearing.
// Expanding a `#[derive]` re-checks the whole derive-bearing file (plus its
// use-closure) in the Rust bootstrap host's meta-capture path, and that path
// loses def-signature expected types: a file mixing derives with ordinary defs
// fails it on every struct literal and dot access (`cannot infer the type of
// { .. }`), and on a constructor reference as an `unbound variable`. Measured
// 2026-12-06: the same four declarations pass with no defs in the file and fail
// with one. See `motes/ply/src/types.mo` and `motes/tui/src/types.mo`, which
// record the same rule and the same split.
//
// The self-hosted compiler has no such limitation, so this split is purely a
// bootstrap-host accommodation -- but an unexplained one is how a later reader
// "simplifies" it back.

use std::map {BTreeMap}

// The derive backend. The compiler's unused-import analysis does not see
// macro-name dispatch as a reference, so this reads as unused -- it is not;
// removing it makes `#[derive Copy]` below fail with "macro `derive_copy` not
// found" (`motes/ply/src/types.mo` records the same trap).
use std::derive {derive_copy}

use init::buf {Buf}

/// A parsed checkpoint: every tensor's header entry plus the file's bytes.
///
/// `#[derive Copy]` for the reason `Entry` gives: a `File` is a `BTreeMap`, a
/// `Buf U8` (itself affine, but a `Buf` is a handle and the derive copies the
/// handle) and two `I64`s, and a loader reads the SAME `File` once per tensor.
/// Without this, loading 50 weights would need 50 re-parses.
#[derive Copy]
pub struct File {
    /// Tensor name -> its header entry. A `BTreeMap` rather than a `HashMap`
    /// because lookup is once per tensor at load time, not in a hot loop, and
    /// `Map.lookup` on a `BTreeMap` needs no `Hashable` instance.
    entries : BTreeMap String Entry,
    /// The whole file. Owned by the `File` rather than copied per tensor: a
    /// checkpoint must not be copied once per tensor read.
    bytes : Buf U8,
    /// `8 + header_len` -- where the payload's first byte is.
    payload_start : I64,
    /// The payload's byte count, i.e. `file_len - payload_start`.
    payload_len : I64,
}

/// One tensor's header entry.
///
/// `#[derive Copy]` because a header entry is pure data (a `String`, a
/// `List I64` and two `I64`s, all of which are `Copy` themselves) and every
/// reader wants to name one more than once -- `shape` and `tensor` both project
/// out of it, and the affine rule would otherwise force each to re-parse.
#[derive Copy]
pub struct Entry {
    /// The `dtype` exactly as the file spells it (`"F32"`, `"BF16"`, ...).
    dtype : String,
    /// The declared shape, in the file's order (row-major).
    shape : List I64,
    /// `data_offsets[0]`, relative to the payload's start.
    begin : I64,
    /// `data_offsets[1]`, exclusive.
    end : I64,
}

/// A failure, named so a caller can branch without matching on prose.
pub type Error {
    /// The file is shorter than its own header claims, or shorter than 8 bytes.
    truncated (detail : String),
    /// The header is not the JSON object the format requires.
    bad_header (detail : String),
    /// A tensor the caller asked for is absent.
    no_such_tensor (name : String),
    /// The tensor exists with a dtype this reader does not decode.
    unsupported_dtype (name : String) (dtype : String),
    /// `shape`'s product disagrees with the `data_offsets` span.
    shape_mismatch (name : String) (detail : String),
    /// The tensor's byte range leaves the payload.
    out_of_bounds (name : String) (detail : String),
}
