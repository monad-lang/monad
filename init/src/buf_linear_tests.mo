/// Runtime tests for the pure threaded `_own` surface of `init/src/buf.mo`
/// and `init/src/bytebuf.mo`.
///
/// Ungated: the pinned nightly (`nightly-2026-12-02-7a9bd5e2`) carries every
/// `_own` target, so the ordinary sweep compiles and runs these. They pin
/// that consume-and-return threading works on a real runtime.
///
/// These are `Bool` tests (like `init/src/view_tests.mo`), not `IO Bool`:
/// the whole point of the surface is that it is pure.

use init::buf {
    Buf, Buf.copy_into_own, Buf.free_own, Buf.get_u8_own, Buf.length_own,
    Buf.new_u8_own, Buf.of_list_own, Buf.set_u8_own,
}

use init::bytebuf {
    ByteBuf.alloc_own, ByteBuf.free_own, ByteBuf.length_own,
    ByteBuf.of_string_own, ByteBuf.to_string_own, ByteBuf.truncate_own,
}

def three_u8 : List U8 := [1u8, 2u8, 3u8]

/// `length_own` closes a `Buf U8` chain: check the count and release.
def check_len_4 (p : Pair U64 (Buf U8)) : Bool :=
    match p {
        Pair.pair n b => let _ := Buf.free_own b in I64.beq (U64.to_i64 n) 4,
    }

/// Read the last element, then the length, then release -- each step
/// consumes the handle the previous one returned.
def check_last_9 (p : Pair U8 (Buf U8)) : Bool :=
    match p {
        Pair.pair w b =>
            if U8.beq w 9u8
            then check_len_4 (Buf.length_own b)
            else let _ := Buf.free_own b in false,
    }

/// `new_u8_own` -> two `set_u8_own` -> `get_u8_own` -> `length_own`, with
/// the returned handle threaded through every call. Naming the buffer twice
/// would be an affine-use error, so this test cannot even be written in the
/// old `IO Unit` shape.
#[test]
def test_u8_threaded_roundtrip : Bool :=
    let b0 := Buf.new_u8_own 4 in
    let b1 := Buf.set_u8_own b0 0 7u8 in
    let b2 := Buf.set_u8_own b1 3 9u8 in
    match Buf.get_u8_own b2 0 {
        Pair.pair v b3 =>
            if U8.beq v 7u8
            then check_last_9 (Buf.get_u8_own b3 3)
            else let _ := Buf.free_own b3 in false,
    }

/// `copy_into_own` returns BOTH handles (`Pair dst src`); the source is
/// read and the destination checked, then both are released.
def check_copy (p : Pair (Buf U8) (Buf U8)) : Bool :=
    match p {
        Pair.pair d s =>
            match Buf.get_u8_own s 0 {
                Pair.pair v s2 =>
                    match Buf.get_u8_own d 1 {
                        Pair.pair w d2 =>
                            let _ := Buf.free_own s2 in
                            let _ := Buf.free_own d2 in
                            Bool.and (U8.beq v 5u8) (U8.beq w 5u8),
                    },
            },
    }

#[test]
def test_copy_into_threads_both : Bool :=
    let s0 := Buf.new_u8_own 1 in
    let s1 := Buf.set_u8_own s0 0 5u8 in
    let d0 := Buf.new_u8_own 2 in
    check_copy (Buf.copy_into_own d0 1 s1)

/// The `ByteBuf` twin: allocate, read the length, release.
#[test]
def test_bytebuf_alloc_own : Bool :=
    let b := ByteBuf.alloc_own 8 in
    match ByteBuf.length_own b {
        Pair.pair n b2 => let _ := ByteBuf.free_own b2 in I64.beq (U64.to_i64 n) 8,
    }

/// `of_string_own` -> `length_own` -> `to_string_own`: the handle the length
/// read returns is the one the text read consumes.
#[test]
def test_bytebuf_of_string_roundtrip_own : Bool :=
    let b := ByteBuf.of_string_own "hello" in
    match ByteBuf.length_own b {
        Pair.pair n b2 =>
            match ByteBuf.to_string_own b2 (U64.to_i64 n) {
                Pair.pair s b3 => let _ := ByteBuf.free_own b3 in String.beq s "hello",
            },
    }

/// `Buf.of_list_own` records the list's length in the buffer.
#[test]
def test_buf_of_list_length_own : Bool :=
    let b := Buf.of_list_own three_u8 in
    match Buf.length_own b {
        Pair.pair n b2 => let _ := Buf.free_own b2 in I64.beq (U64.to_i64 n) 3,
    }

/// `truncate_own` returns the same handle with a shorter recorded length.
#[test]
def test_bytebuf_truncate_own : Bool :=
    let b := ByteBuf.alloc_own 8 in
    let b2 := ByteBuf.truncate_own b 3 in
    match ByteBuf.length_own b2 {
        Pair.pair n b3 => let _ := ByteBuf.free_own b3 in I64.beq (U64.to_i64 n) 3,
    }
