// CRC-32 and Adler-32 against the published test vectors.
//
// The three constants are the format's own known answers, not values recorded
// from this implementation: CRC-32("123456789") is 0xCBF43926, CRC-32("IEND")
// is the fixed 0xAE426082 that closes every PNG file, and Adler-32("Wikipedia")
// is the 0x11E60398 from the zlib documentation. Adler-32("hello") also pins
// the trailer of the `zlib.compress(b"hello")` fixture the inflate tests use.
use lib::bufs {list_to_buf}
use lib::crc {adler32_list, crc32_list, crc32_range}

#[test]
def test_crc32_of_123456789 : Bool :=
    U32.beq (crc32_list (String.to_list "123456789")) 0xCBF43926u32

#[test]
def test_crc32_of_iend : Bool :=
    U32.beq (crc32_list (String.to_list "IEND")) 0xAE426082u32

#[test]
def test_adler32_of_wikipedia : Bool :=
    U32.beq (adler32_list (String.to_list "Wikipedia")) 0x11E60398u32

#[test]
def test_adler32_of_hello : Bool :=
    U32.beq (adler32_list (String.to_list "hello")) 0x062C0215u32

/// A range that starts at a non-zero offset must cover exactly `from..to`,
/// not the prefix and not the whole buffer.
#[test]
def test_crc32_range_skips_prefix : IO Bool := do {
    let b <- list_to_buf [
        0xAAu8, 0x31u8, 0x32u8, 0x33u8, 0x34u8, 0x35u8, 0x36u8, 0x37u8, 0x38u8, 0x39u8];
    return (U32.beq (crc32_range b 1i64 10i64) 0xCBF43926u32)
}

/// An empty range is the finished register of no bytes.
#[test]
def test_crc32_range_empty : IO Bool := do {
    let b <- list_to_buf [1u8, 2u8, 3u8];
    return (U32.beq (crc32_range b 2i64 2i64) 0x00000000u32)
}
