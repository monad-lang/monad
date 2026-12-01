/// The paged linear memory: byte and multi-byte round trips (including a
/// store that straddles a page boundary), bounds, grow, copy and fill.
use std::list {}

use lib::memory {
    WvMem, wv_mem_new, WvMem.page_count, WvMem.bytes, wv_mem_in_bounds,
    wv_mem_load_byte, wv_mem_store_byte, wv_mem_load, wv_mem_store, wv_mem_init,
    wv_mem_copy, wv_mem_fill, wv_mem_grow,
}

def wv_byte_is (m : WvMem) (addr : I64) (v : I64) : Bool :=
    I64.beq (U8.to_i64 (wv_mem_load_byte m addr)) v

#[test]
def test_new_size : Bool :=
    let m : WvMem := wv_mem_new 1i64 in
    I64.beq (WvMem.page_count m) 1i64 && I64.beq (WvMem.bytes m) 65536i64

#[test]
def test_byte_roundtrip : Bool :=
    let m : WvMem := wv_mem_store_byte (wv_mem_new 1i64) 5i64 0xABu8 in
    I64.beq (U8.to_i64 (wv_mem_load_byte m 5i64)) 0xABi64
        && wv_byte_is m 6i64 0i64

#[test]
def test_word_roundtrip_little_endian : Bool :=
    let m : WvMem := wv_mem_store (wv_mem_new 1i64) 3i64 4i64 0x12345678i64 in
    I64.beq (wv_mem_load m 3i64 4i64) 0x12345678i64
        && wv_byte_is m 3i64 0x78i64
        && wv_byte_is m 6i64 0x12i64

#[test]
def test_store_across_a_page_boundary : Bool :=
    let m : WvMem := wv_mem_store (wv_mem_new 2i64) 65533i64 8i64 0x1122334455667788i64 in
    I64.beq (wv_mem_load m 65533i64 8i64) 0x1122334455667788i64

#[test]
def test_bounds : Bool :=
    let m : WvMem := wv_mem_new 1i64 in
    wv_mem_in_bounds m 65535i64 1i64
        && Bool.not (wv_mem_in_bounds m 65536i64 1i64)
        && Bool.not (wv_mem_in_bounds m 65535i64 2i64)
        && Bool.not (wv_mem_in_bounds m (0i64 - 1i64) 1i64)
        && wv_mem_in_bounds m 0i64 65536i64

#[test]
def test_grow_within_limits : Bool :=
    match wv_mem_grow (wv_mem_new 1i64) 2i64 Option.none {
        Pair.pair m old =>
            I64.beq old 1i64 && I64.beq (WvMem.page_count m) 3i64,
    }

#[test]
def test_grow_beyond_max_fails : Bool :=
    match wv_mem_grow (wv_mem_new 1i64) 2i64 (Option.some 2i64) {
        Pair.pair m old =>
            I64.beq old (0i64 - 1i64) && I64.beq (WvMem.page_count m) 1i64,
    }

#[test]
def test_init_and_fill : Bool :=
    let m : WvMem := wv_mem_init (wv_mem_new 1i64) 2i64 [65u8, 66u8, 67u8] in
    let m2 : WvMem := wv_mem_fill m 5i64 0x41i64 2i64 in
    wv_byte_is m2 2i64 65i64 && wv_byte_is m2 3i64 66i64 && wv_byte_is m2 4i64 67i64
        && wv_byte_is m2 5i64 65i64 && wv_byte_is m2 6i64 65i64

#[test]
def test_copy_is_memmove_safe : Bool :=
    // "abcd" at 0; copy 3 bytes from 0 to 1 -> "aabc"
    let m : WvMem := wv_mem_init (wv_mem_new 1i64) 0i64 [97u8, 98u8, 99u8, 100u8] in
    let m2 : WvMem := wv_mem_copy m 1i64 0i64 3i64 in
    wv_byte_is m2 0i64 97i64 && wv_byte_is m2 1i64 97i64
        && wv_byte_is m2 2i64 98i64 && wv_byte_is m2 3i64 99i64

#[test]
def test_grow_preserves_bytes : Bool :=
    let m : WvMem := wv_mem_store_byte (wv_mem_new 1i64) 7i64 0x5Au8 in
    match wv_mem_grow m 1i64 Option.none {
        Pair.pair m2 _ => wv_byte_is m2 7i64 0x5Ai64,
    }
