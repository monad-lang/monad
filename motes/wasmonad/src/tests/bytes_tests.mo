/// The byte cursor: one byte at a time, exact-length reads, sub-cursors with
/// absolute positions preserved, and truncation as an error (never a trap).
use std::list {}

use lib::bytes {
    WvBytes, WvBytes.position, WvBytes.is_empty, wv_bytes, wv_take, wv_take_n,
    wv_take_cursor,
}

#[test]
def test_empty_cursor : Bool :=
    let b : WvBytes := wv_bytes List.empty in
    match b {
        { rest, pos } => List.is_empty rest && I64.beq pos 0i64,
    }

#[test]
def test_take_advances_and_reads : Bool :=
    match wv_take (wv_bytes [7u8, 8u8]) {
        Result.err _ => false,
        Result.ok pr =>
            match pr {
                Pair.pair next raw =>
                    let byte : U8 := raw in
                    match next {
                        { rest, pos } =>
                            I64.beq (U8.to_i64 byte) 7i64 && I64.beq pos 1i64
                                && I64.beq (List.length rest) 1i64,
                    },
            },
    }

#[test]
def test_take_on_empty_is_an_error : Bool :=
    match wv_take (wv_bytes List.empty) {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_take_n_returns_bytes_in_order : Bool :=
    match wv_take_n (wv_bytes [1u8, 2u8, 3u8]) 2i64 {
        Result.err _ => false,
        Result.ok pr =>
            match pr {
                Pair.pair next taken =>
                    I64.beq (WvBytes.position next) 2i64
                        && match taken {
                            List.cons a rest =>
                                match rest {
                                    List.cons b more =>
                                        I64.beq (U8.to_i64 a) 1i64 && I64.beq (U8.to_i64 b) 2i64
                                            && List.is_empty more,
                                    List.empty => false,
                                },
                            List.empty => false,
                        },
            },
    }

#[test]
def test_take_n_short_is_an_error : Bool :=
    match wv_take_n (wv_bytes [1u8]) 2i64 {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_take_n_negative_is_an_error : Bool :=
    match wv_take_n (wv_bytes [1u8]) (0i64 - 1i64) {
        Result.err _ => true,
        Result.ok _ => false,
    }

#[test]
def test_take_cursor_keeps_absolute_positions : Bool :=
    let b : WvBytes := wv_bytes [9u8, 1u8, 2u8, 3u8] in
    match wv_take b {
        Result.err _ => false,
        Result.ok after_head =>
            match after_head {
                Pair.pair rest raw =>
                    let _head : U8 := raw in
                    match wv_take_cursor rest 2i64 {
                        Result.err _ => false,
                        Result.ok cut =>
                            match cut {
                                Pair.pair next sub =>
                                    I64.beq (WvBytes.position sub) 1i64
                                        && I64.beq (WvBytes.position next) 3i64,
                            },
                    },
            },
    }
