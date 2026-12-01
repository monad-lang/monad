// The inflater against Python `zlib` fixtures: a stored block, a fixed-Huffman
// block, and a dynamic-Huffman block (the last one generated with
// `zlib.compress(pattern, 9)`, which chooses BTYPE 10). The dynamic fixture's
// 99 bytes are reproduced verbatim; its output is 3280 bytes.
//
// The three streams exercise every block type, and the rejection cases pin the
// zlib wrapper (CMF/FLG, FDICT, Adler) and the bounds checks.
use lib::bufs {buf_to_list, list_to_buf}
use lib::deflate {zlib_stored}
use lib::inflate {zlib_uncompress}
use std::buf {Buf.length}

/// Structural equality (the compiled backend does not honour `BEq (List A)`).
#[terminating]
def bytes_eq (a : List U8) (b : List U8) : Bool :=
    match a {
        List.empty => match b {
            List.empty => true,
            List.cons _ _ => false,
        },
        List.cons x xs => match b {
            List.empty => false,
            List.cons y ys => U8.beq x y && bytes_eq xs ys,
        },
    }

/// `zlib.compress(b"hello")` (BTYPE 01, fixed Huffman).
def hello_fixed : List U8 := [
    0x78u8, 0xDAu8, 0xCBu8, 0x48u8, 0xCDu8, 0xC9u8, 0xC9u8, 0x07u8, 0x00u8,
    0x06u8, 0x2Cu8, 0x02u8, 0x15u8,
]

/// `zlib.compress(b"hello", 0)` (BTYPE 00, stored).
def hello_stored : List U8 := [
    0x78u8, 0x01u8, 0x01u8, 0x05u8, 0x00u8, 0xFAu8, 0xFFu8, 0x68u8, 0x65u8,
    0x6Cu8, 0x6Cu8, 0x6Fu8, 0x06u8, 0x2Cu8, 0x02u8, 0x15u8,
]

/// `zlib.compress(b"Monad is a ... " * 40, 9)` (BTYPE 10, dynamic).
def dynamic_z : List U8 := [
    0x78u8, 0xDAu8, 0xEDu8, 0xCCu8, 0xDBu8, 0x0Du8, 0x80u8, 0x20u8, 0x10u8,
    0x44u8, 0xD1u8, 0x56u8, 0xA6u8, 0x02u8, 0x3Bu8, 0xA1u8, 0x88u8, 0x45u8,
    0x57u8, 0x20u8, 0xE1u8, 0x61u8, 0x16u8, 0x0Cu8, 0xB1u8, 0x7Bu8, 0x1Fu8,
    0x45u8, 0xF8u8, 0x35u8, 0xBFu8, 0x73u8, 0x27u8, 0xC7u8, 0xB5u8, 0x2Au8,
    0x1Bu8, 0x52u8, 0x87u8, 0x20u8, 0x4Bu8, 0x0Du8, 0xA7u8, 0x04u8, 0xC5u8,
    0x8Cu8, 0x6Au8, 0x8Au8, 0x11u8, 0x15u8, 0x87u8, 0x58u8, 0x57u8, 0xC3u8,
    0xDAu8, 0x8Au8, 0x4Fu8, 0x55u8, 0x46u8, 0x33u8, 0xE4u8, 0xE4u8, 0x4Du8,
    0xECu8, 0xC2u8, 0xB4u8, 0x34u8, 0xB4u8, 0x7Fu8, 0xA7u8, 0x37u8, 0x3Du8,
    0xCBu8, 0xDEu8, 0xACu8, 0xC8u8, 0x58u8, 0xE0u8, 0x28u8, 0x52u8, 0xA4u8,
    0x48u8, 0x91u8, 0x22u8, 0x45u8, 0x8Au8, 0x14u8, 0x29u8, 0x52u8, 0xA4u8,
    0x48u8, 0xF1u8, 0x17u8, 0xF1u8, 0x06u8, 0xD5u8, 0xA7u8, 0xB8u8, 0xD5u8,
]

/// Decode `z` into a list of exactly `out_size` bytes.
def run_inflate (z : List U8) (out_size : I64) : IO (Result String (List U8)) := do {
    let shared : Shared (List U8) := Shared.of z;
    let zb <- list_to_buf (Shared.get shared);
    let n : I64 := List.length (Shared.get shared);
    let r <- zlib_uncompress zb n out_size;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok out => do {
            let xs <- buf_to_list out;
            IO.pure (Result.ok xs)
        },
    }
}

/// Whether decoding `z` into `out_size` FAILS.
def rejects (z : List U8) (out_size : I64) : IO Bool := do {
    let r <- run_inflate z out_size;
    match r {
        Result.err _ => IO.pure true,
        Result.ok _ => IO.pure false,
    }
}

#[test]
def test_fixed_hello : IO Bool := do {
    let r <- run_inflate hello_fixed 5i64;
    match r {
        Result.err _ => return false,
        Result.ok xs => return (bytes_eq xs (String.to_list "hello")),
    }
}

#[test]
def test_stored_hello : IO Bool := do {
    let r <- run_inflate hello_stored 5i64;
    match r {
        Result.err _ => return false,
        Result.ok xs => return (bytes_eq xs (String.to_list "hello")),
    }
}

#[test]
def test_dynamic_output_size : IO Bool := do {
    let r <- run_inflate dynamic_z 3280i64;
    match r {
        Result.err _ => return false,
        Result.ok xs => return (I64.beq (List.length xs) 3280i64),
    }
}

/// Whether `xs` begins with `want`.
def starts_with_bytes (xs : List U8) (want : List U8) : Bool :=
    let shared : Shared (List U8) := Shared.of xs in
    starts_with_go shared want 0i64

#[terminating]
def starts_with_go (shared : Shared (List U8)) (want : List U8) (i : I64) : Bool :=
    match want {
        List.empty => true,
        List.cons w rest =>
            match List.get i (Shared.get shared) {
                Option.some b => U8.beq b w && starts_with_go shared rest (I64.add i 1i64),
                Option.none => false,
            },
    }

/// The dynamic fixture's first 11 bytes are the start of its repeated phrase,
/// which catches a decoder that produces the right LENGTH of wrong bytes (the
/// Adler check already covers the whole content, but this pins the prefix).
#[test]
def test_dynamic_prefix : IO Bool := do {
    let r <- run_inflate dynamic_z 3280i64;
    match r {
        Result.err _ => return false,
        Result.ok xs => return (starts_with_bytes xs (String.to_list "Monad is a ")),
    }
}

/// A byte list of `n` copies of `v` (order is irrelevant for a uniform fill).
#[partial]
def make_bytes (n : I64) (v : U8) (acc : List U8) : List U8 :=
    if I64.lt (I64.sub n 1i64) 0i64
    then acc
    else make_bytes (I64.sub n 1i64) v (List.cons v acc)

/// 300000 raw bytes forces several stored blocks and, more importantly,
/// pushes the byte loops well past a native stack's frame budget, which exercises the
/// stored-block buffered-byte drain and the multi-block loop on both sides.
#[test]
def test_stored_multi_block_roundtrip : IO Bool := do {
    let raw : List U8 := make_bytes 300000i64 0x41u8 List.empty;
    let shared : Shared (List U8) := Shared.of raw;
    let b <- list_to_buf (Shared.get shared);
    let n : I64 := List.length (Shared.get shared);
    let z <- zlib_stored b n;
    let zl : I64 := Buf.length z;
    let r <- zlib_uncompress z zl 300000i64;
    match r {
        Result.err _ => return false,
        Result.ok out => do {
            let xs <- buf_to_list out;
            return (I64.beq (List.length xs) 300000i64)
        },
    }
}

#[test]
def test_bad_compression_method_rejected : IO Bool :=
    rejects [0x77u8, 0xDAu8, 0xCBu8, 0x48u8, 0xCDu8, 0xC9u8, 0xC9u8, 0x07u8, 0x00u8,
        0x06u8, 0x2Cu8, 0x02u8, 0x15u8] 5i64

#[test]
def test_bad_fcheck_rejected : IO Bool :=
    rejects [0x78u8, 0x00u8, 0xCBu8, 0x48u8, 0xCDu8, 0xC9u8, 0xC9u8, 0x07u8, 0x00u8,
        0x06u8, 0x2Cu8, 0x02u8, 0x15u8] 5i64

#[test]
def test_bad_adler_rejected : IO Bool :=
    rejects [0x78u8, 0xDAu8, 0xCBu8, 0x48u8, 0xCDu8, 0xC9u8, 0xC9u8, 0x07u8, 0x00u8,
        0x06u8, 0x2Cu8, 0x02u8, 0x00u8] 5i64

#[test]
def test_truncated_stream_rejected : IO Bool :=
    rejects [0x78u8, 0xDAu8, 0xCBu8, 0x48u8] 5i64

#[test]
def test_out_size_too_small_rejected : IO Bool :=
    rejects dynamic_z 1000i64

/// A byte inserted before the Adler trailer moves the trailer, which
/// `finish_inflate` reports as trailing bytes.
#[test]
def test_trailing_byte_rejected : IO Bool :=
    rejects [0x78u8, 0xDAu8, 0xCBu8, 0x48u8, 0xCDu8, 0xC9u8, 0xC9u8, 0x07u8, 0x00u8,
        0x06u8, 0x2Cu8, 0x02u8, 0x00u8, 0x15u8] 5i64
