// The stored-block encoder against byte-exact fixtures.
//
// The two expected streams are what `zlib.compress(b"hello", 0)` and
// `zlib.compress(b"", 0)` produce: the 78 01 header, a stored block
// (`01 <len> <nlen> <raw>`), and the Adler-32 trailer. Comparing every byte
// (not just a decompress round-trip) pins the header, the little-endian
// length pair, and the trailer order.
use lib::bufs {buf_to_list, list_to_buf}
use lib::deflate {zlib_stored, zlib_stored_size}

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

def expected_hello : List U8 := [
    0x78u8, 0x01u8, 0x01u8, 0x05u8, 0x00u8, 0xFAu8, 0xFFu8,
    0x68u8, 0x65u8, 0x6Cu8, 0x6Cu8, 0x6Fu8, 0x06u8, 0x2Cu8, 0x02u8, 0x15u8,
]

def expected_empty : List U8 := [
    0x78u8, 0x01u8, 0x01u8, 0x00u8, 0x00u8, 0xFFu8, 0xFFu8,
    0x00u8, 0x00u8, 0x00u8, 0x01u8,
]

#[test]
def test_stored_hello_bytes : IO Bool := do {
    let b <- list_to_buf (String.to_list "hello");
    let z <- zlib_stored b 5i64;
    let xs <- buf_to_list z;
    return (bytes_eq xs expected_hello)
}

#[test]
def test_stored_empty_bytes : IO Bool := do {
    let b <- list_to_buf List.empty;
    let z <- zlib_stored b 0i64;
    let xs <- buf_to_list z;
    return (bytes_eq xs expected_empty)
}

/// Header 2 + one 5-byte block per 65535 raw bytes + trailer 4.
#[test]
def test_stored_size_multi_block : Bool :=
    I64.beq (zlib_stored_size 70000i64) 70016i64
