/// Flat linear memory: byte and multi-byte round trips (including a store
/// that straddles a page boundary), bounds, grow, copy and fill.
///
/// The buffer is a linear handle, so each helper returns `Pair result WvMem`
/// and the tests thread the handle from one assertion to the next.
use std::list {}

use lib::memory {
    WvMem, wv_mem_new, WvMem.page_count, WvMem.bytes, wv_mem_in_bounds, wv_mem_in_bounds_own,
    wv_mem_load_byte, wv_mem_store_byte, wv_mem_load, wv_mem_store, wv_mem_init,
    wv_mem_copy, wv_mem_fill, wv_mem_grow,
}

def wv_byte_is (m : WvMem) (addr : I64) (v : I64) : Pair Bool WvMem :=
    match wv_mem_load_byte m addr {
        Pair.pair b m2 => Pair.pair (I64.beq (U8.to_i64 b) v) m2,
    }

#[test]
def test_new_size : Bool :=
    I64.beq (WvMem.page_count (wv_mem_new 1i64 Option.none)) 1i64
        && I64.beq (WvMem.bytes (wv_mem_new 1i64 Option.none)) 65536i64

#[test]
def test_byte_roundtrip : Bool :=
    let m : WvMem := wv_mem_store_byte (wv_mem_new 1i64 Option.none) 5i64 0xABu8 in
    match wv_byte_is m 5i64 0xABi64 {
        Pair.pair ok1 m1 =>
            match wv_byte_is m1 6i64 0i64 {
                Pair.pair ok2 _ => Bool.and ok1 ok2,
            },
    }

#[test]
def test_word_roundtrip_little_endian : Bool :=
    let m : WvMem :=
        wv_mem_store (wv_mem_new 1i64 Option.none) 3i64 4i64 0x12345678i64 in
    match wv_mem_load m 3i64 4i64 {
        Pair.pair v m1 =>
            match wv_byte_is m1 3i64 0x78i64 {
                Pair.pair ok1 m2 =>
                    match wv_byte_is m2 6i64 0x12i64 {
                        Pair.pair ok2 _ =>
                            Bool.and (I64.beq v 0x12345678i64) (Bool.and ok1 ok2),
                    },
            },
    }

#[test]
def test_store_across_a_page_boundary : Bool :=
    let m : WvMem :=
        wv_mem_store (wv_mem_new 2i64 Option.none) 65533i64 8i64
            0x1122334455667788i64 in
    match wv_mem_load m 65533i64 8i64 {
        Pair.pair v _ => I64.beq v 0x1122334455667788i64,
    }

#[test]
def test_bounds : Bool :=
    wv_mem_in_bounds (wv_mem_new 1i64 Option.none) 65535i64 1i64
        && Bool.not (wv_mem_in_bounds (wv_mem_new 1i64 Option.none) 65536i64 1i64)
        && Bool.not (wv_mem_in_bounds (wv_mem_new 1i64 Option.none) 65535i64 2i64)
        && Bool.not (wv_mem_in_bounds (wv_mem_new 1i64 Option.none) (0i64 - 1i64) 1i64)
        && wv_mem_in_bounds (wv_mem_new 1i64 Option.none) 0i64 65536i64

#[test]
def test_grow_within_limits : Bool :=
    match wv_mem_grow (wv_mem_new 1i64 Option.none) 2i64 {
        Pair.pair m old =>
            I64.beq old 1i64 && I64.beq (WvMem.page_count m) 3i64,
    }

#[test]
def test_grow_zero_is_free : Bool :=
    match wv_mem_grow (wv_mem_new 1i64 Option.none) 0i64 {
        Pair.pair m old =>
            I64.beq old 1i64 && I64.beq (WvMem.page_count m) 1i64,
    }

#[test]
def test_grow_beyond_max_fails : Bool :=
    match wv_mem_grow (wv_mem_new 1i64 (Option.some 2i64)) 2i64 {
        Pair.pair m old =>
            I64.beq old (0i64 - 1i64) && I64.beq (WvMem.page_count m) 1i64,
    }

#[test]
def test_init_and_fill : Bool :=
    let m : WvMem := wv_mem_init (wv_mem_new 1i64 Option.none) 2i64 [65u8, 66u8, 67u8] in
    let m2 : WvMem := wv_mem_fill m 5i64 0x41i64 2i64 in
    match wv_byte_is m2 2i64 65i64 {
        Pair.pair a m3 =>
            match wv_byte_is m3 3i64 66i64 {
                Pair.pair b m4 =>
                    match wv_byte_is m4 4i64 67i64 {
                        Pair.pair c m5 =>
                            match wv_byte_is m5 5i64 65i64 {
                                Pair.pair d m6 =>
                                    match wv_byte_is m6 6i64 65i64 {
                                        Pair.pair e _ =>
                                            a && b && c && d && e,
                                    },
                            },
                    },
            },
    }

#[test]
def test_copy_is_memmove_safe : Bool :=
    // "abcd" at 0; copy 3 bytes from 0 to 1 (backward overlap) -> "aabc".
    let m : WvMem :=
        wv_mem_init (wv_mem_new 1i64 Option.none) 0i64 [97u8, 98u8, 99u8, 100u8] in
    let m2 : WvMem := wv_mem_copy m 1i64 0i64 3i64 in
    match wv_byte_is m2 0i64 97i64 {
        Pair.pair a m3 =>
            match wv_byte_is m3 1i64 97i64 {
                Pair.pair b m4 =>
                    match wv_byte_is m4 2i64 98i64 {
                        Pair.pair c m5 =>
                            match wv_byte_is m5 3i64 99i64 {
                                Pair.pair d _ => a && b && c && d,
                            },
                    },
            },
    }

#[test]
def test_copy_forward_overlap : Bool :=
    // "abcd" at 0; copy 3 bytes from 1 to 0 (forward overlap) -> "bcda".
    let m : WvMem :=
        wv_mem_init (wv_mem_new 1i64 Option.none) 0i64 [97u8, 98u8, 99u8, 100u8] in
    let m2 : WvMem := wv_mem_copy m 0i64 1i64 3i64 in
    match wv_byte_is m2 0i64 98i64 {
        Pair.pair a m3 =>
            match wv_byte_is m3 1i64 99i64 {
                Pair.pair b m4 =>
                    match wv_byte_is m4 2i64 100i64 {
                        Pair.pair c m5 =>
                            match wv_byte_is m5 3i64 100i64 {
                                Pair.pair d _ => a && b && c && d,
                            },
                    },
            },
    }

#[test]
def test_grow_preserves_bytes : Bool :=
    let m : WvMem := wv_mem_store_byte (wv_mem_new 1i64 Option.none) 7i64 0x5Au8 in
    match wv_mem_grow m 1i64 {
        Pair.pair m2 old =>
            match wv_byte_is m2 7i64 0x5Ai64 {
                Pair.pair ok m3 =>
                    match wv_mem_in_bounds_own m3 65536i64 65536i64 {
                        Pair.pair inb m4 =>
                            Bool.and (I64.beq old 1i64)
                                (Bool.and ok
                                    (Bool.and (I64.beq (WvMem.page_count m4) 2i64) inb)),
                    },
            },
    }
