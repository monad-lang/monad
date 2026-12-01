// Color-type / bit-depth expansion, one 1x1 (or 2x1 palette) case per
// supported combination. Each `raw` starts with a 0 filter byte, so the cases
// exercise `color.mo` and not the filter reverse pass. Expected pixels are
// computed from the PNG spec, not recorded from the implementation.
use zlib {buf_to_list, list_to_buf}
use parsec::input {Bytes}
use lib::chunk {PngHeader}
use lib::color {expand}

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

def ok_bytes (r : Result String (List U8)) (want : List U8) : Bool :=
    match r {
        Result.err _ => false,
        Result.ok xs => bytes_eq xs want,
    }

/// An optional span from an optional byte list.
def opt_bytes (o : Option (List U8)) : IO (Option Bytes) :=
    match o {
        Option.none => IO.pure Option.none,
        Option.some xs => do {
            let s <- list_to_buf xs;
            IO.pure (Option.some (Bytes.of_buf s))
        },
    }

def run_expand (raw : List U8) (w : I64) (h : I64) (bd : I64) (ct : I64)
    (plte : Option (List U8)) (trns : Option (List U8)) : IO (Result String (List U8)) := do {
    let shared : Shared (List U8) := Shared.of raw;
    let rb <- list_to_buf (Shared.get shared);
    let plte_b <- opt_bytes plte;
    let trns_b <- opt_bytes trns;
    let hdr : PngHeader := {
        width := w, height := h, bit_depth := bd, color_type := ct,
        compression_method := 0i64, filter_method := 0i64, interlace_method := 0i64,
    };
    let r <- expand rb hdr plte_b trns_b;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok out => do {
            let xs <- buf_to_list out;
            IO.pure (Result.ok xs)
        },
    }
}

def rgba (r : I64) (g : I64) (b : I64) (a : I64) : List U8 :=
    [U32.to_u8 (I64.to_u32 r), U32.to_u8 (I64.to_u32 g),
        U32.to_u8 (I64.to_u32 b), U32.to_u8 (I64.to_u32 a)]

#[test]
def test_gray8 : IO Bool := do {
    let r <- run_expand [0u8, 128u8] 1i64 1i64 8i64 0i64 Option.none Option.none;
    return (ok_bytes r (rgba 128i64 128i64 128i64 255i64))
}

#[test]
def test_gray1 : IO Bool := do {
    let r <- run_expand [0u8, 0x80u8] 1i64 1i64 1i64 0i64 Option.none Option.none;
    return (ok_bytes r (rgba 255i64 255i64 255i64 255i64))
}

#[test]
def test_gray2 : IO Bool := do {
    let r <- run_expand [0u8, 0x40u8] 1i64 1i64 2i64 0i64 Option.none Option.none;
    return (ok_bytes r (rgba 85i64 85i64 85i64 255i64))
}

#[test]
def test_gray4 : IO Bool := do {
    let r <- run_expand [0u8, 0x80u8] 1i64 1i64 4i64 0i64 Option.none Option.none;
    return (ok_bytes r (rgba 136i64 136i64 136i64 255i64))
}

#[test]
def test_gray16_high_byte : IO Bool := do {
    let r <- run_expand [0u8, 0x12u8, 0x34u8] 1i64 1i64 16i64 0i64 Option.none Option.none;
    return (ok_bytes r (rgba 0x12i64 0x12i64 0x12i64 255i64))
}

#[test]
def test_rgb8 : IO Bool := do {
    let r <- run_expand [0u8, 1u8, 2u8, 3u8] 1i64 1i64 8i64 2i64 Option.none Option.none;
    return (ok_bytes r (rgba 1i64 2i64 3i64 255i64))
}

#[test]
def test_rgb16_high_bytes : IO Bool := do {
    let r <- run_expand [0u8, 0x12u8, 0x34u8, 0x56u8, 0x78u8, 0x9Au8, 0xBCu8]
        1i64 1i64 16i64 2i64 Option.none Option.none;
    return (ok_bytes r (rgba 0x12i64 0x56i64 0x9Ai64 255i64))
}

#[test]
def test_gray_alpha8 : IO Bool := do {
    let r <- run_expand [0u8, 100u8, 50u8] 1i64 1i64 8i64 4i64 Option.none Option.none;
    return (ok_bytes r (rgba 100i64 100i64 100i64 50i64))
}

#[test]
def test_gray_alpha16 : IO Bool := do {
    let r <- run_expand [0u8, 0x12u8, 0x34u8, 0x56u8, 0x78u8]
        1i64 1i64 16i64 4i64 Option.none Option.none;
    return (ok_bytes r (rgba 0x12i64 0x12i64 0x12i64 0x56i64))
}

#[test]
def test_rgba8 : IO Bool := do {
    let r <- run_expand [0u8, 10u8, 20u8, 30u8, 40u8] 1i64 1i64 8i64 6i64
        Option.none Option.none;
    return (ok_bytes r (rgba 10i64 20i64 30i64 40i64))
}

#[test]
def test_rgba16_high_bytes : IO Bool := do {
    let r <- run_expand [0u8, 0x11u8, 0x22u8, 0x33u8, 0x44u8, 0x55u8, 0x66u8, 0x77u8, 0x88u8]
        1i64 1i64 16i64 6i64 Option.none Option.none;
    return (ok_bytes r (rgba 0x11i64 0x33i64 0x55i64 0x77i64))
}

def palette_rgb : List U8 := [255u8, 0u8, 0u8, 0u8, 255u8, 0u8]

#[test]
def test_palette8_with_trns : IO Bool := do {
    let r <- run_expand [0u8, 0u8, 1u8] 2i64 1i64 8i64 3i64
        (Option.some palette_rgb) (Option.some [0u8]);
    return (ok_bytes r (List.append (rgba 255i64 0i64 0i64 0i64) (rgba 0i64 255i64 0i64 255i64)))
}

#[test]
def test_palette4_packed_indices : IO Bool := do {
    let r <- run_expand [0u8, 0x01u8] 2i64 1i64 4i64 3i64
        (Option.some palette_rgb) Option.none;
    return (ok_bytes r (List.append (rgba 255i64 0i64 0i64 255i64) (rgba 0i64 255i64 0i64 255i64)))
}

#[test]
def test_trns_gray_key : IO Bool := do {
    let r <- run_expand [0u8, 0x80u8] 1i64 1i64 8i64 0i64
        Option.none (Option.some [0x00u8, 0x80u8]);
    return (ok_bytes r (rgba 128i64 128i64 128i64 0i64))
}

#[test]
def test_trns_rgb_key : IO Bool := do {
    let r <- run_expand [0u8, 1u8, 2u8, 3u8] 1i64 1i64 8i64 2i64
        Option.none (Option.some [0u8, 1u8, 0u8, 2u8, 0u8, 3u8]);
    return (ok_bytes r (rgba 1i64 2i64 3i64 0i64))
}

#[test]
def test_palette_out_of_range_rejected : IO Bool := do {
    let r <- run_expand [0u8, 5u8] 1i64 1i64 8i64 3i64
        (Option.some palette_rgb) Option.none;
    match r {
        Result.err _ => return true,
        Result.ok _ => return false,
    }
}
