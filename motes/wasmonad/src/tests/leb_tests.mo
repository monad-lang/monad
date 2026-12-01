/// Strict LEB128 against the spec's boundary vectors and its rejection
/// rules. These are the tests that keep the decoder from accepting a module
/// the oracle rejects (the plan's first risk).
use std::list {}

use lib::leb {wv_uleb, wv_sleb, wv_s32, wv_s33}
use lib::bytes {WvBytes, wv_bytes, WvBytes.position}

def uleb_is (bytes : List U8) (bits : I64) (expect : U64) : Bool :=
    match wv_uleb (wv_bytes bytes) bits {
        Result.err _ => false,
        Result.ok pr =>
            match pr {
                Pair.pair _ v => U64.beq v expect,
            },
    }

def uleb_fails (bytes : List U8) (bits : I64) : Bool :=
    match wv_uleb (wv_bytes bytes) bits {
        Result.err _ => true,
        Result.ok _ => false,
    }

def sleb_is (bytes : List U8) (bits : I64) (expect : I64) : Bool :=
    match wv_sleb (wv_bytes bytes) bits {
        Result.err _ => false,
        Result.ok pr =>
            match pr {
                Pair.pair _ v => I64.beq v expect,
            },
    }

def sleb_fails (bytes : List U8) (bits : I64) : Bool :=
    match wv_sleb (wv_bytes bytes) bits {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_unsigned_boundaries : Bool :=
    uleb_is [0x00u8] 32i64 0u64
        && uleb_is [0x7Fu8] 32i64 127u64
        && uleb_is [0x80u8, 0x01u8] 32i64 128u64
        && uleb_is [0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0x0Fu8] 32i64 4294967295u64
        && uleb_is [0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x08u8] 32i64 2147483648u64

#[test]
def test_unsigned_64 : Bool :=
    uleb_is
        [0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0x01u8]
        64i64
        (U64.not 0u64)

#[test]
def test_unsigned_rejections : Bool :=
    // over-wide: the fifth byte's unused high bits are set
    uleb_fails [0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0x1Fu8] 32i64
        // over-long: a continuation bit on the last permitted byte
        && uleb_fails [0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x00u8] 32i64
        // truncated
        && uleb_fails [0x80u8] 32i64
        // empty
        && uleb_fails List.empty 32i64

#[test]
def test_signed_boundaries : Bool :=
    sleb_is [0x7Fu8] 32i64 (0i64 - 1i64)
        && sleb_is [0x3Fu8] 32i64 63i64
        && sleb_is [0x40u8] 32i64 (0i64 - 64i64)
        && sleb_is [0xC0u8, 0x00u8] 32i64 64i64

#[test]
def test_signed_32_extremes : Bool :=
    sleb_is [0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x78u8] 32i64 (0i64 - 2147483648i64)
        && sleb_is [0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0x07u8] 32i64 2147483647i64

#[test]
def test_signed_64_extremes : Bool :=
    let i64_min : I64 := I64.shl 1i64 63i64 in
    let i64_max : I64 := I64.sub i64_min 1i64 in
    // i64::MIN
    sleb_is
        [0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x7Fu8]
        64i64
        i64_min
        // i64::MAX
        && sleb_is
            [0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0x00u8]
            64i64
            i64_max

#[test]
def test_signed_rejections : Bool :=
    // over-wide: the fifth byte is not a sign extension
    sleb_fails [0xFFu8, 0xFFu8, 0xFFu8, 0xFFu8, 0x4Fu8] 32i64
        // over-long
        && sleb_fails [0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x80u8, 0x00u8] 32i64
        && sleb_fails [0x80u8] 32i64

#[test]
def test_s33_block_types : Bool :=
    sleb_is [0x40u8] 33i64 (0i64 - 64i64)
        && sleb_is [0x7Fu8] 33i64 (0i64 - 1i64)
        && sleb_is [0x00u8] 33i64 0i64
        && match wv_s33 (wv_bytes [0x7Fu8]) {
            Result.err _ => false,
            Result.ok pr =>
                match pr {
                    Pair.pair _ v => I64.beq v (0i64 - 1i64),
                },
        }

#[test]
def test_cursor_advances_by_the_encoding_length : Bool :=
    match wv_uleb (wv_bytes [0x80u8, 0x01u8, 0x7Fu8]) 32i64 {
        Result.err _ => false,
        Result.ok pr =>
            match pr {
                Pair.pair next _ => I64.beq (WvBytes.position next) 2i64,
            },
    }

#[test]
def test_wv_s32_matches_wv_sleb : Bool :=
    match wv_s32 (wv_bytes [0x7Fu8]) {
        Result.err _ => false,
        Result.ok pr =>
            match pr {
                Pair.pair _ v => I64.beq v (0i64 - 1i64),
            },
    }
