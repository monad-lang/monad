// Image decoding and blitting.
//
// Two decoders (P6 PPM and QOI) and the blit that draws what they produce. Every
// fixture here is built IN MEMORY from bytes a test spells out, so a decoder failure
// names a byte rather than a file, and nothing depends on a fixture on disk.
//
// The QOI fixtures are hand-encoded against the format's own opcode table, one opcode
// per test, so a bug in one arm (say LUMA's delta accumulation) fails exactly one
// test. That is the same discipline the raster goldens follow: the expected pixel
// values were computed from the specification, not recorded from the decoder.
//
// The tests are `IO Bool` because a decode ALLOCATES a `Buf`: there is no way to build
// an image without an effect, and threading an `Image` out of one would mean an
// unwrap that cannot fail. `monad test` runs both kinds.
use std::buf {Buf, Buf.new_u8_own}
use canopy_layout {Rect}
use canopy_paint {Color, ColorBytes}
use canopy_raster {
    Canvas, Canvas.new, Canvas.pixel, Image, Image.height, Image.index, Image.pixel,
    Image.width, ImageStore, ImageStore.add, ImageStore.empty, ImageStore.find,
    blit_image, byte_at, decode, decode_ppm, decode_qoi, qoi_hash, sign2, source_coord,
    starts_with, step_color, wrap8, QoiRgba,
}

// ═══ Helpers ═══

/// A rect at the origin.
def area (w : F64) (h : F64) : Rect := { x := 0.0, y := 0.0, width := w, height := h }

/// The bytes of an ASCII string, which is all a PPM header is.
def ascii (s : String) : List U8 := String.to_list s

/// Whether a decoded pixel is exactly `(r, g, b, a)`.
def is_px (px : ColorBytes) (r : I64) (g : I64) (b : I64) (a : I64) : Bool :=
    I64.beq (U8.to_i64 px.r) r && I64.beq (U8.to_i64 px.g) g
        && I64.beq (U8.to_i64 px.b) b && I64.beq (U8.to_i64 px.a) a

/// A 2x1 P6 PPM: one red pixel, one blue.
///
/// Built by hand rather than by the writer, so a bug in `ppm.mo`'s WRITER cannot make
/// the reader look correct.
def ppm_2x1 : List U8 :=
    List.append (ascii "P6\n2 1\n255\n") (List.append [255u8, 0u8, 0u8] [0u8, 0u8, 255u8])

/// A 1x1 red P6 PPM.
def ppm_red : List U8 :=
    List.append (ascii "P6\n1 1\n255\n") [255u8, 0u8, 0u8]

/// The image inside a decode, or a 1x1 blank when the decode failed. A test that
/// wants a fixture rather than an assertion uses this; one that asserts on the decode
/// itself matches on the `Result`.
def unwrap_or_blank (r : Result String Image) : IO Image :=
    match r {
        Result.ok img => IO.pure img,
        Result.err why => blank_image,
    }

/// A 1x1 fully transparent image, so a fixture can never be missing.
def blank_image : IO Image := do {
    let b := Buf.new_u8_own 4i64;
    IO.pure (Image.of_parts 1i64 1i64 (Shared.of b))
}

/// A 1x1 opaque red image, decoded from its PPM.
def red_image : IO Image := do {
    let r <- decode_ppm ppm_red;
    unwrap_or_blank r
}

/// A 1x1 image of `c`, decoded from a PPM with that colour.
def color_image (r : I64) (g : I64) (b : I64) : IO Image := do {
    let bytes : List U8 := List.append (ascii "P6\n1 1\n255\n")
        [u8_of r, u8_of g, u8_of b];
    let got <- decode_ppm bytes;
    unwrap_or_blank got
}

// ═══ PPM ═══

#[test]
def test_a_p6_ppm_decodes_its_two_pixels : IO Bool := do {
    let r <- decode_ppm ppm_2x1;
    match r {
        Result.err why => return false,
        Result.ok img =>
            return (I64.beq (Image.width img) 2i64 && I64.beq (Image.height img) 1i64
                && is_px (Image.pixel img 0i64 0i64) 255i64 0i64 0i64 255i64
                && is_px (Image.pixel img 1i64 0i64) 0i64 0i64 255i64 255i64),
    }
}

#[test]
def test_a_ppm_header_with_extra_whitespace_still_parses : IO Bool := do {
    // The format allows any whitespace between the header's numbers, and a writer that
    // used a space instead of a newline is legal. A parser that assumed one newline
    // would read the payload one byte off and every pixel would be shifted.
    let bytes : List U8 :=
        List.append (ascii "P6 2  1\n 255 ") (List.append [1u8, 2u8, 3u8] [4u8, 5u8, 6u8]);
    let r <- decode_ppm bytes;
    match r {
        Result.err why => return false,
        Result.ok img => return is_px (Image.pixel img 1i64 0i64) 4i64 5i64 6i64 255i64,
    }
}

#[test]
def test_a_truncated_ppm_is_rejected_rather_than_read_past_its_end : IO Bool := do {
    // The header promises two pixels and only one is there: reading the second would
    // walk off the list. The decoder has to say so.
    let bytes : List U8 := List.append (ascii "P6\n2 1\n255\n") [255u8, 0u8, 0u8];
    let r <- decode_ppm bytes;
    match r {
        Result.ok _ => return false,
        Result.err why => return String.beq why "PPM payload is shorter than its header says",
    }
}

#[test]
def test_a_maxval_that_is_not_255_is_rejected : IO Bool := do {
    // A 16-bit PPM stores two bytes per channel; decoding it as 8-bit would produce an
    // image half as wide with scrambled colours, which is worse than an error.
    let bytes : List U8 :=
        List.append (ascii "P6\n1 1\n65535\n") [0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let r <- decode_ppm bytes;
    match r {
        Result.ok _ => return false,
        Result.err why =>
            return String.beq why "PPM maximum value is not 255; only 8-bit PPM is supported",
    }
}

#[test]
def test_a_p3_ppm_is_rejected : IO Bool := do {
    // P3 is the ASCII form; this decoder only reads the binary one, and silently
    // treating "3" as a pixel would produce noise.
    let r <- decode_ppm (ascii "P3\n1 1\n255\n255 0 0\n");
    match r {
        Result.ok _ => return false,
        Result.err _ => return true,
    }
}

// ═══ QOI ═══

/// A QOI header for a `w` x `h` image: magic, big-endian extents, 4 channels, sRGB.
def qoi_header (w : I64) (h : I64) : List U8 :=
    List.append (ascii "qoif")
        (List.append (be32_bytes w) (List.append (be32_bytes h) [4u8, 0u8]))

/// `v` as four big-endian bytes.
def be32_bytes (v : I64) : List U8 :=
    [u8_of (I64.div v 16777216i64), u8_of (I64.mod (I64.div v 65536i64) 256i64),
        u8_of (I64.mod (I64.div v 256i64) 256i64), u8_of (I64.mod v 256i64)]

/// The QOI end marker.
def qoi_end : List U8 := [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 1u8]

/// A complete QOI file of `w` x `h` from its opcode stream.
def qoi_file (w : I64) (h : I64) (ops : List U8) : List U8 :=
    List.append (qoi_header w h) (List.append ops qoi_end)

#[test]
def test_a_qoi_rgba_literal_decodes : IO Bool := do {
    // 0xFF then four bytes is a full literal: the simplest possible stream.
    let r <- decode_qoi (qoi_file 1i64 1i64 [255u8, 10u8, 20u8, 30u8, 40u8]);
    match r {
        Result.err why => return false,
        Result.ok img => return is_px (Image.pixel img 0i64 0i64) 10i64 20i64 30i64 40i64,
    }
}

#[test]
def test_a_qoi_rgb_literal_keeps_the_previous_alpha : IO Bool := do {
    // 0xFE is three bytes and leaves alpha alone: after an RGBA literal with alpha 40,
    // an RGB literal must keep 40 rather than resetting to 255.
    let ops : List U8 := [255u8, 10u8, 20u8, 30u8, 40u8, 254u8, 99u8, 98u8, 97u8];
    let r <- decode_qoi (qoi_file 2i64 1i64 ops);
    match r {
        Result.err why => return false,
        Result.ok img =>
            return (is_px (Image.pixel img 0i64 0i64) 10i64 20i64 30i64 40i64
                && is_px (Image.pixel img 1i64 0i64) 99i64 98i64 97i64 40i64),
    }
}

#[test]
def test_a_qoi_run_repeats_the_previous_pixel : IO Bool := do {
    // 0b11000000 is RUN with count 0 + 1 = 1: one repeat of the previous pixel.
    let ops : List U8 := [255u8, 1u8, 2u8, 3u8, 255u8, 192u8];
    let r <- decode_qoi (qoi_file 2i64 1i64 ops);
    match r {
        Result.err why => return false,
        Result.ok img =>
            return (is_px (Image.pixel img 0i64 0i64) 1i64 2i64 3i64 255i64
                && is_px (Image.pixel img 1i64 0i64) 1i64 2i64 3i64 255i64),
    }
}

#[test]
def test_a_qoi_diff_applies_its_three_deltas : IO Bool := do {
    // Start at (0,0,0,255), RGBA-literal to (10,10,10,255), then DIFF of (+1, +1, +1).
    // Each field is BIASED by two, so +1 is the nibble 3: 0b01_11_11_11 = 0x7F. (0x55
    // would be -1 per channel -- the bias is the part every hand-written fixture gets
    // wrong once.)
    let ops : List U8 := [255u8, 10u8, 10u8, 10u8, 255u8, 127u8];
    let r <- decode_qoi (qoi_file 2i64 1i64 ops);
    match r {
        Result.err why => return false,
        Result.ok img => return is_px (Image.pixel img 1i64 0i64) 11i64 11i64 11i64 255i64,
    }
}

#[test]
def test_a_qoi_diff_wraps_rather_than_clamping : IO Bool := do {
    // From 255, a +1 delta must wrap to 0. Clamping would hold it at 255 and a gradient
    // would band where the encoder expected an exact reconstruction.
    let ops : List U8 := [255u8, 255u8, 0u8, 0u8, 255u8, 127u8];
    let r <- decode_qoi (qoi_file 2i64 1i64 ops);
    match r {
        Result.err why => return false,
        Result.ok img => return is_px (Image.pixel img 1i64 0i64) 0i64 1i64 1i64 255i64,
    }
}

#[test]
def test_a_qoi_luma_applies_green_and_the_shared_deltas : IO Bool := do {
    // LUMA: a green delta of +2 (6-bit field biased by 32, so 34 = 0b100010, giving
    // tag 0b10_100010 = 0xA2), then one byte whose nibbles are `dr - vg + 8` and
    // `db - vg + 8`: 9 and 7 for dr = 3 and db = 1, so 0x97. Green lands at 102,
    // red at 103 and blue at 101.
    let ops : List U8 := [255u8, 100u8, 100u8, 100u8, 255u8, 162u8, 151u8];
    let r <- decode_qoi (qoi_file 2i64 1i64 ops);
    match r {
        Result.err why => return false,
        Result.ok img => return is_px (Image.pixel img 1i64 0i64) 103i64 102i64 101i64 255i64,
    }
}

#[test]
def test_a_qoi_index_recalls_a_slot : IO Bool := do {
    // Two literals, so each lands in the index; then 0b00 with the FIRST colour's slot.
    // The third pixel then repeats the first rather than the second.
    let ops : List U8 := [255u8, 7u8, 7u8, 7u8, 255u8, 255u8, 200u8, 200u8, 200u8, 255u8,
        u8_of (qoi_hash (mk_rgba 7i64 7i64 7i64 255i64))];
    let r <- decode_qoi (qoi_file 3i64 1i64 ops);
    match r {
        Result.err why => return false,
        Result.ok img => return is_px (Image.pixel img 2i64 0i64) 7i64 7i64 7i64 255i64,
    }
}

#[test]
def test_an_unknown_image_signature_is_rejected : IO Bool := do {
    let r <- decode (ascii "GIF89a and some bytes");
    match r {
        Result.ok _ => return false,
        Result.err why => return String.beq why "unrecognised image: expected a P6 PPM or a QOI file",
    }
}

#[test]
def test_decode_sniffs_qoi_and_ppm_without_a_filename : IO Bool := do {
    // A `canopy` app holds a NAME, not a path, so the decoder picks the format from
    // the bytes. Both must go through `decode`.
    let q <- decode (qoi_file 1i64 1i64 [255u8, 1u8, 2u8, 3u8, 255u8]);
    let p <- decode ppm_2x1;
    match q {
        Result.err why => return false,
        Result.ok qimg =>
            match p {
                Result.err why => return false,
                Result.ok pimg =>
                    return (I64.beq (Image.width qimg) 1i64 && I64.beq (Image.width pimg) 2i64),
            },
    }
}

// ═══ The pieces ═══

#[test]
def test_sign2_is_twos_complement_in_two_bits : Bool :=
    I64.beq (sign2 0i64) 0i64 && I64.beq (sign2 1i64) 1i64
        && I64.beq (sign2 2i64) (-2i64) && I64.beq (sign2 3i64) (-1i64)

#[test]
def test_wrap8_keeps_a_channel_in_range : Bool :=
    I64.beq (wrap8 256i64) 0i64 && I64.beq (wrap8 (-1i64)) 255i64 && I64.beq (wrap8 255i64) 255i64

#[test]
def test_the_qoi_hash_lands_in_the_first_64_slots : Bool :=
    let h : I64 := qoi_hash (mk_rgba 10i64 20i64 30i64 40i64) in
    Bool.not (I64.lt h 0i64) && I64.lt h 64i64

#[test]
def test_the_source_coord_centres_the_sample : Bool :=
    // Doubling: destination 0 and 1 both read source 0, 2 and 3 read source 1 -- the
    // centre projection, so an integer upscale repeats evenly instead of biasing left.
    I64.beq (source_coord 0i64 4i64 2i64) 0i64
        && I64.beq (source_coord 1i64 4i64 2i64) 0i64
        && I64.beq (source_coord 2i64 4i64 2i64) 1i64
        && I64.beq (source_coord 3i64 4i64 2i64) 1i64

// ═══ The store ═══

#[test]
def test_the_store_hands_out_fresh_handles_from_one : IO Bool := do {
    // 0 is reserved for "no image", which is what a `Primitive.image` built before a
    // file loaded carries.
    let img <- red_image;
    let first : Pair I64 ImageStore := ImageStore.add ImageStore.empty img;
    match first {
        Pair.pair h store => return I64.beq h 1i64,
    }
}

#[test]
def test_the_store_finds_what_it_was_given : IO Bool := do {
    let two <- color_image 0i64 0i64 255i64;
    let first : Pair I64 ImageStore := ImageStore.add ImageStore.empty two;
    match first {
        Pair.pair h store =>
            match ImageStore.find store h {
                Option.none => return false,
                Option.some got => return is_px (Image.pixel got 0i64 0i64) 0i64 0i64 255i64 255i64,
            },
    }
}

#[test]
def test_an_unknown_handle_finds_nothing : Bool :=
    match ImageStore.find ImageStore.empty 7i64 {
        Option.some _ => false,
        Option.none => true,
    }

// ═══ Blitting ═══

#[test]
def test_a_blit_copies_an_image_into_the_canvas : IO Bool := do {
    // A 1x1 red image into a 4x4 canvas at (1, 1): exactly one pixel changes.
    let c <- Canvas.new 4i64 4i64;
    let img <- red_image;
    let _ <- blit_image c img (at_rect 1.0 1.0 1.0 1.0);
    let hit : ColorBytes := Canvas.pixel c 1i64 1i64;
    let miss : ColorBytes := Canvas.pixel c 0i64 0i64;
    return (is_px hit 255i64 0i64 0i64 255i64 && is_px miss 0i64 0i64 0i64 0i64)
}

#[test]
def test_a_blit_scales_to_the_rect_it_is_given : IO Bool := do {
    // A 1x1 red image into a 3x2 rect is six red pixels: the scale is the caller's
    // rect, not the image's own extent.
    let c <- Canvas.new 4i64 4i64;
    let img <- red_image;
    let _ <- blit_image c img (area 3.0 2.0);
    let a : ColorBytes := Canvas.pixel c 0i64 0i64;
    let b : ColorBytes := Canvas.pixel c 2i64 1i64;
    let out : ColorBytes := Canvas.pixel c 3i64 1i64;
    return (is_px a 255i64 0i64 0i64 255i64 && is_px b 255i64 0i64 0i64 255i64
        && is_px out 0i64 0i64 0i64 0i64)
}

#[test]
def test_a_blit_does_not_erase_what_is_already_there : IO Bool := do {
    // The blit COMPOSITES, so an opaque source over an opaque destination replaces it
    // and the destination's old colour is gone -- but the region OUTSIDE the blit's
    // rect is untouched, which is what makes a partial blit safe.
    let c <- Canvas.new 4i64 4i64;
    let red <- red_image;
    let blue <- color_image 0i64 0i64 255i64;
    let _ <- blit_image c blue (at_rect 0.0 0.0 2.0 4.0);
    let _ <- blit_image c red (at_rect 0.0 0.0 2.0 2.0);
    let over : ColorBytes := Canvas.pixel c 0i64 0i64;
    let under : ColorBytes := Canvas.pixel c 0i64 3i64;
    return (is_px over 255i64 0i64 0i64 255i64 && is_px under 0i64 0i64 255i64 255i64)
}

// ═══ Fixtures ═══

def mk_rgba (r : I64) (g : I64) (b : I64) (a : I64) : QoiRgba :=
    let c : QoiRgba := { r := r, g := g, b := b, a := a } in c

/// A rect at `(x, y)` with an explicit extent.
def at_rect (x : F64) (y : F64) (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := x, y := y, width := w, height := h } in r

/// `v` in `[0, 255]` as a `U8`. There is no `U8.of_i64` in `init`, so this is the
/// narrowing spelled out -- and clamped, because a fixture that asked for 300 would
/// otherwise alias round to 44.
def u8_of (v : I64) : U8 :=
    let c : I64 := if I64.lt v 0i64 then 0i64 else if I64.gt v 255i64 then 255i64 else v in
    U32.to_u8 (I64.to_u32 c)
