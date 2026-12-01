// End-to-end PNG tests: decode the Python-generated fixtures (one per color
// type that differs structurally), inspect the IHDR/chunks, round-trip the
// encoder, and reject the malformed files.
use zlib {list_to_buf}
use parsec::input {Bytes}
use lib::chunk {PngHeader, PngChunk}
use png {
    PngImage, PngPixel,
    PngImage.new, PngImage.width, PngImage.height, PngImage.pixel,
    PngImage.set_pixel, PngImage.fill,
    decode, decode_bytes, encode_bytes, inspect_buf,
}

def px_is (img : PngImage) (x : I64) (y : I64) (r : I64) (g : I64) (b : I64) (a : I64) : Bool :=
    let p : PngPixel := PngImage.pixel img x y in
    I64.beq (U8.to_i64 p.r) r && I64.beq (U8.to_i64 p.g) g
        && I64.beq (U8.to_i64 p.b) b && I64.beq (U8.to_i64 p.a) a

// ─── Fixtures (generated with Python `zlib` + struct, embedded verbatim) ──

def rgb8 : List U8 := [
    0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8, 0x00u8, 0x00u8, 0x00u8, 0x0Du8,
    0x49u8, 0x48u8, 0x44u8, 0x52u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8,
    0x08u8, 0x02u8, 0x00u8, 0x00u8, 0x00u8, 0x90u8, 0x77u8, 0x53u8, 0xDEu8, 0x00u8, 0x00u8, 0x00u8,
    0x0Cu8, 0x49u8, 0x44u8, 0x41u8, 0x54u8, 0x78u8, 0xDAu8, 0x63u8, 0x60u8, 0x64u8, 0x62u8, 0x06u8,
    0x00u8, 0x00u8, 0x0Eu8, 0x00u8, 0x07u8, 0xE9u8, 0x92u8, 0x37u8, 0xD4u8, 0x00u8, 0x00u8, 0x00u8,
    0x00u8, 0x49u8, 0x45u8, 0x4Eu8, 0x44u8, 0xAEu8, 0x42u8, 0x60u8, 0x82u8,
]

def rgba8 : List U8 := [
    0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8, 0x00u8, 0x00u8, 0x00u8, 0x0Du8,
    0x49u8, 0x48u8, 0x44u8, 0x52u8, 0x00u8, 0x00u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0x00u8, 0x02u8,
    0x08u8, 0x06u8, 0x00u8, 0x00u8, 0x00u8, 0x72u8, 0xB6u8, 0x0Du8, 0x24u8, 0x00u8, 0x00u8, 0x00u8,
    0x1Au8, 0x49u8, 0x44u8, 0x41u8, 0x54u8, 0x78u8, 0xDAu8, 0x63u8, 0xE0u8, 0x12u8, 0x91u8, 0xD3u8,
    0x30u8, 0xB2u8, 0x71u8, 0x0Bu8, 0x60u8, 0x88u8, 0x4Au8, 0xC9u8, 0xABu8, 0x68u8, 0xEAu8, 0x99u8,
    0xB6u8, 0x00u8, 0x00u8, 0x21u8, 0x5Au8, 0x05u8, 0x51u8, 0x4Eu8, 0x84u8, 0xD8u8, 0xFCu8, 0x00u8,
    0x00u8, 0x00u8, 0x00u8, 0x49u8, 0x45u8, 0x4Eu8, 0x44u8, 0xAEu8, 0x42u8, 0x60u8, 0x82u8,
]

def gray8 : List U8 := [
    0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8, 0x00u8, 0x00u8, 0x00u8, 0x0Du8,
    0x49u8, 0x48u8, 0x44u8, 0x52u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8,
    0x08u8, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x3Au8, 0x7Eu8, 0x9Bu8, 0x55u8, 0x00u8, 0x00u8, 0x00u8,
    0x0Au8, 0x49u8, 0x44u8, 0x41u8, 0x54u8, 0x78u8, 0xDAu8, 0x63u8, 0x68u8, 0x00u8, 0x00u8, 0x00u8,
    0x82u8, 0x00u8, 0x81u8, 0xDAu8, 0x45u8, 0x08u8, 0x3Bu8, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x49u8,
    0x45u8, 0x4Eu8, 0x44u8, 0xAEu8, 0x42u8, 0x60u8, 0x82u8,
]

def palette : List U8 := [
    0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8, 0x00u8, 0x00u8, 0x00u8, 0x0Du8,
    0x49u8, 0x48u8, 0x44u8, 0x52u8, 0x00u8, 0x00u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8,
    0x08u8, 0x03u8, 0x00u8, 0x00u8, 0x00u8, 0xC3u8, 0xFCu8, 0x8Fu8, 0xB8u8, 0x00u8, 0x00u8, 0x00u8,
    0x06u8, 0x50u8, 0x4Cu8, 0x54u8, 0x45u8, 0xFFu8, 0x00u8, 0x00u8, 0x00u8, 0xFFu8, 0x00u8, 0xD2u8,
    0x87u8, 0xEFu8, 0x71u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8, 0x74u8, 0x52u8, 0x4Eu8, 0x53u8, 0x00u8,
    0x40u8, 0xE6u8, 0xD8u8, 0x66u8, 0x00u8, 0x00u8, 0x00u8, 0x0Bu8, 0x49u8, 0x44u8, 0x41u8, 0x54u8,
    0x78u8, 0xDAu8, 0x63u8, 0x60u8, 0x60u8, 0x04u8, 0x00u8, 0x00u8, 0x04u8, 0x00u8, 0x02u8, 0x2Cu8,
    0xDEu8, 0x48u8, 0xADu8, 0x00u8, 0x00u8, 0x00u8, 0x00u8, 0x49u8, 0x45u8, 0x4Eu8, 0x44u8, 0xAEu8,
    0x42u8, 0x60u8, 0x82u8,
]

def interlaced : List U8 := [
    0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8, 0x00u8, 0x00u8, 0x00u8, 0x0Du8,
    0x49u8, 0x48u8, 0x44u8, 0x52u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8,
    0x08u8, 0x02u8, 0x00u8, 0x00u8, 0x01u8, 0xE7u8, 0x70u8, 0x63u8, 0x48u8, 0x00u8, 0x00u8, 0x00u8,
    0x0Cu8, 0x49u8, 0x44u8, 0x41u8, 0x54u8, 0x78u8, 0xDAu8, 0x63u8, 0x60u8, 0x64u8, 0x62u8, 0x06u8,
    0x00u8, 0x00u8, 0x0Eu8, 0x00u8, 0x07u8, 0xE9u8, 0x92u8, 0x37u8, 0xD4u8, 0x00u8, 0x00u8, 0x00u8,
    0x00u8, 0x49u8, 0x45u8, 0x4Eu8, 0x44u8, 0xAEu8, 0x42u8, 0x60u8, 0x82u8,
]

def noplte : List U8 := [
    0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8, 0x00u8, 0x00u8, 0x00u8, 0x0Du8,
    0x49u8, 0x48u8, 0x44u8, 0x52u8, 0x00u8, 0x00u8, 0x00u8, 0x02u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8,
    0x08u8, 0x03u8, 0x00u8, 0x00u8, 0x00u8, 0xC3u8, 0xFCu8, 0x8Fu8, 0xB8u8, 0x00u8, 0x00u8, 0x00u8,
    0x0Bu8, 0x49u8, 0x44u8, 0x41u8, 0x54u8, 0x78u8, 0xDAu8, 0x63u8, 0x60u8, 0x60u8, 0x04u8, 0x00u8,
    0x00u8, 0x04u8, 0x00u8, 0x02u8, 0x2Cu8, 0xDEu8, 0x48u8, 0xADu8, 0x00u8, 0x00u8, 0x00u8, 0x00u8,
    0x49u8, 0x45u8, 0x4Eu8, 0x44u8, 0xAEu8, 0x42u8, 0x60u8, 0x82u8,
]

def unknowncrit : List U8 := [
    0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8, 0x00u8, 0x00u8, 0x00u8, 0x0Du8,
    0x49u8, 0x48u8, 0x44u8, 0x52u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8,
    0x08u8, 0x02u8, 0x00u8, 0x00u8, 0x00u8, 0x90u8, 0x77u8, 0x53u8, 0xDEu8, 0x00u8, 0x00u8, 0x00u8,
    0x01u8, 0x5Au8, 0x5Au8, 0x5Au8, 0x5Au8, 0x78u8, 0x6Fu8, 0x90u8, 0x28u8, 0x07u8, 0x00u8, 0x00u8,
    0x00u8, 0x0Cu8, 0x49u8, 0x44u8, 0x41u8, 0x54u8, 0x78u8, 0xDAu8, 0x63u8, 0x60u8, 0x64u8, 0x62u8,
    0x06u8, 0x00u8, 0x00u8, 0x0Eu8, 0x00u8, 0x07u8, 0xE9u8, 0x92u8, 0x37u8, 0xD4u8, 0x00u8, 0x00u8,
    0x00u8, 0x00u8, 0x49u8, 0x45u8, 0x4Eu8, 0x44u8, 0xAEu8, 0x42u8, 0x60u8, 0x82u8,
]

def badcrc : List U8 := [
    0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8, 0x00u8, 0x00u8, 0x00u8, 0x0Du8,
    0x49u8, 0x48u8, 0x44u8, 0x52u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8,
    0x08u8, 0x02u8, 0x00u8, 0x00u8, 0x00u8, 0x90u8, 0x77u8, 0x53u8, 0x21u8, 0x00u8, 0x00u8, 0x00u8,
    0x0Cu8, 0x49u8, 0x44u8, 0x41u8, 0x54u8, 0x78u8, 0xDAu8, 0x63u8, 0x60u8, 0x64u8, 0x62u8, 0x06u8,
    0x00u8, 0x00u8, 0x0Eu8, 0x00u8, 0x07u8, 0xE9u8, 0x92u8, 0x37u8, 0xD4u8, 0x00u8, 0x00u8, 0x00u8,
    0x00u8, 0x49u8, 0x45u8, 0x4Eu8, 0x44u8, 0xAEu8, 0x42u8, 0x60u8, 0x82u8,
]

def truncated : List U8 := [
    0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8, 0x00u8, 0x00u8, 0x00u8, 0x0Du8,
    0x49u8, 0x48u8, 0x44u8, 0x52u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8, 0x00u8, 0x00u8, 0x00u8, 0x01u8,
    0x08u8, 0x02u8, 0x00u8, 0x00u8, 0x00u8, 0x90u8, 0x77u8, 0x53u8, 0xDEu8, 0x00u8, 0x00u8, 0x00u8,
    0x0Cu8, 0x49u8, 0x44u8, 0x41u8, 0x54u8, 0x78u8, 0xDAu8, 0x63u8, 0x60u8, 0x64u8, 0x62u8, 0x06u8,
    0x00u8, 0x00u8, 0x0Eu8, 0x00u8, 0x07u8, 0xE9u8, 0x92u8, 0x37u8, 0xD4u8, 0x00u8, 0x00u8, 0x00u8,
    0x00u8, 0x49u8, 0x45u8, 0x4Eu8, 0x44u8,
]

// ─── Decode ──────────────────────────────────────────────────────────

def rgb8_ok (img : PngImage) : Bool :=
    I64.beq (PngImage.width img) 1i64 && I64.beq (PngImage.height img) 1i64
        && px_is img 0i64 0i64 1i64 2i64 3i64 255i64

#[test]
def test_decode_rgb8 : IO Bool := do {
    let r <- decode_bytes rgb8;
    match r {
        Result.err _ => return false,
        Result.ok img => return (rgb8_ok img),
    }
}

/// A PNG embedded between other bytes must decode from its own span.
def prefixed_rgb8 : List U8 := List.append [1u8, 2u8, 3u8] (List.append rgb8 [9u8, 9u8])

#[test]
def test_decode_sub_span : IO Bool := do {
    let b <- list_to_buf prefixed_rgb8;
    let base : Bytes := Bytes.of_buf b;
    let span : Bytes := Bytes.at base 3i64 (I64.add 3i64 (List.length rgb8));
    let r <- decode span;
    match r {
        Result.err _ => return false,
        Result.ok img => return (rgb8_ok img),
    }
}

def rgba8_ok (img : PngImage) : Bool :=
    I64.beq (PngImage.width img) 2i64 && I64.beq (PngImage.height img) 2i64
        && px_is img 0i64 0i64 10i64 20i64 30i64 40i64
        && px_is img 1i64 0i64 50i64 60i64 70i64 80i64
        && px_is img 0i64 1i64 90i64 100i64 110i64 120i64
        && px_is img 1i64 1i64 130i64 140i64 150i64 160i64

#[test]
def test_decode_rgba8 : IO Bool := do {
    let r <- decode_bytes rgba8;
    match r {
        Result.err _ => return false,
        Result.ok img => return (rgba8_ok img),
    }
}

#[test]
def test_decode_gray8 : IO Bool := do {
    let r <- decode_bytes gray8;
    match r {
        Result.err _ => return false,
        Result.ok img => return (px_is img 0i64 0i64 128i64 128i64 128i64 255i64),
    }
}

def palette_ok (img : PngImage) : Bool :=
    I64.beq (PngImage.width img) 2i64
        && px_is img 0i64 0i64 255i64 0i64 0i64 0i64
        && px_is img 1i64 0i64 0i64 255i64 0i64 255i64

#[test]
def test_decode_palette : IO Bool := do {
    let r <- decode_bytes palette;
    match r {
        Result.err _ => return false,
        Result.ok img => return (palette_ok img),
    }
}

// ─── Inspect ─────────────────────────────────────────────────────────

def inspect_ok (h : PngHeader) (cs : List PngChunk) : Bool :=
    I64.beq h.width 1i64 && I64.beq h.height 1i64 && I64.beq h.bit_depth 8i64
        && I64.beq h.color_type 2i64 && I64.beq h.interlace_method 0i64
        && I64.beq (List.length cs) 3i64

def inspect_pair (pair : Pair PngHeader (List PngChunk)) : Bool :=
    match pair {
        Pair.pair h cs => inspect_ok h cs,
    }

#[test]
def test_inspect_header : IO Bool := do {
    let b <- list_to_buf rgb8;
    let r := inspect_buf b;
    match r {
        Result.err _ => return false,
        Result.ok pair => return (inspect_pair pair),
    }
}

// ─── Round trips ─────────────────────────────────────────────────────

def setup_2x2 (img : PngImage) : IO Unit := do {
    let p0 : PngPixel := { r := 10u8, g := 20u8, b := 30u8, a := 40u8 };
    let p1 : PngPixel := { r := 50u8, g := 60u8, b := 70u8, a := 80u8 };
    let p2 : PngPixel := { r := 90u8, g := 100u8, b := 110u8, a := 120u8 };
    let p3 : PngPixel := { r := 130u8, g := 140u8, b := 150u8, a := 160u8 };
    let _ <- PngImage.set_pixel img 0i64 0i64 p0;
    let _ <- PngImage.set_pixel img 1i64 0i64 p1;
    let _ <- PngImage.set_pixel img 0i64 1i64 p2;
    PngImage.set_pixel img 1i64 1i64 p3
}

def decode_2x2 (xs : List U8) : IO Bool := do {
    let d <- decode_bytes xs;
    match d {
        Result.err _ => IO.pure false,
        Result.ok out => IO.pure (rgba8_ok out),
    }
}

#[test]
def test_encode_decode_roundtrip : IO Bool := do {
    let img <- PngImage.new 2i64 2i64;
    let _ <- setup_2x2 img;
    let r <- encode_bytes img;
    match r {
        Result.err _ => IO.pure false,
        Result.ok xs => decode_2x2 xs,
    }
}

/// 130x130 RGBA8 has a 67730-byte raw stream, so the stored encoder emits two
/// blocks; the round trip crosses that boundary.
def big_ok (img : PngImage) : Bool :=
    I64.beq (PngImage.width img) 130i64 && I64.beq (PngImage.height img) 130i64
        && px_is img 0i64 0i64 7i64 8i64 9i64 10i64
        && px_is img 129i64 129i64 7i64 8i64 9i64 10i64

def decode_big (xs : List U8) : IO Bool := do {
    let d <- decode_bytes xs;
    match d {
        Result.err _ => IO.pure false,
        Result.ok out => IO.pure (big_ok out),
    }
}

#[test]
def test_encode_decode_multi_block : IO Bool := do {
    let img <- PngImage.new 130i64 130i64;
    let px : PngPixel := { r := 7u8, g := 8u8, b := 9u8, a := 10u8 };
    let _ <- PngImage.fill img px;
    let r <- encode_bytes img;
    match r {
        Result.err _ => IO.pure false,
        Result.ok xs => decode_big xs,
    }
}

/// A 300x200 image is 240200 raw bytes -- several stored blocks, and far past
/// a native stack's frame budget if any byte loop were only mutually
/// recursive. This is the regression guard for that class of crash.
def large_ok (img : PngImage) : Bool :=
    I64.beq (PngImage.width img) 300i64 && I64.beq (PngImage.height img) 200i64
        && px_is img 0i64 0i64 11i64 22i64 33i64 44i64
        && px_is img 299i64 199i64 11i64 22i64 33i64 44i64

def decode_large (xs : List U8) : IO Bool := do {
    let d <- decode_bytes xs;
    match d {
        Result.err _ => IO.pure false,
        Result.ok out => IO.pure (large_ok out),
    }
}

#[test]
def test_encode_decode_large : IO Bool := do {
    let img <- PngImage.new 300i64 200i64;
    let px : PngPixel := { r := 11u8, g := 22u8, b := 33u8, a := 44u8 };
    let _ <- PngImage.fill img px;
    let r <- encode_bytes img;
    match r {
        Result.err _ => IO.pure false,
        Result.ok xs => decode_large xs,
    }
}

/// The encoded stream's fixed framing: signature, IHDR fields, and the IEND
/// CRC that every PNG ends with. A 1x1 zeroed image has a 5-byte raw stream,
/// a 16-byte stored zlib stream, and therefore a 73-byte file.
def encode_structure_ok (xs : List U8) : Bool :=
    let s : Shared (List U8) := Shared.of xs in
    I64.beq (List.length (Shared.get s)) 73i64
        && byte_is s 0i64 0x89i64 && byte_is s 1i64 0x50i64
        && byte_is s 24i64 8i64 && byte_is s 25i64 6i64
        && byte_is s 26i64 0i64 && byte_is s 27i64 0i64
        && byte_is s 28i64 0i64
        && byte_is s 69i64 0xAEi64 && byte_is s 70i64 0x42i64
        && byte_is s 71i64 0x60i64 && byte_is s 72i64 0x82i64

def byte_is (s : Shared (List U8)) (i : I64) (want : I64) : Bool :=
    match List.get i (Shared.get s) {
        Option.some b => I64.beq (U8.to_i64 b) want,
        Option.none => false,
    }

#[test]
def test_encode_structure : IO Bool := do {
    let img <- PngImage.new 1i64 1i64;
    let r <- encode_bytes img;
    match r {
        Result.err _ => return false,
        Result.ok xs => return (encode_structure_ok xs),
    }
}

// ─── Rejections ──────────────────────────────────────────────────────

def rejects (fixture : List U8) : IO Bool := do {
    let r <- decode_bytes fixture;
    match r {
        Result.err _ => IO.pure true,
        Result.ok _ => IO.pure false,
    }
}

#[test]
def test_bad_crc_rejected : IO Bool := rejects badcrc

#[test]
def test_truncated_rejected : IO Bool := rejects truncated

#[test]
def test_interlaced_rejected : IO Bool := do {
    let r <- decode_bytes interlaced;
    match r {
        Result.err why => return (String.contains why "interlaced"),
        Result.ok _ => return false,
    }
}

#[test]
def test_missing_plte_rejected : IO Bool := do {
    let r <- decode_bytes noplte;
    match r {
        Result.err why => return (String.contains why "PLTE"),
        Result.ok _ => return false,
    }
}

#[test]
def test_unknown_critical_rejected : IO Bool := do {
    let r <- decode_bytes unknowncrit;
    match r {
        Result.err why => return (String.contains why "unknown critical chunk ZZZZ"),
        Result.ok _ => return false,
    }
}
