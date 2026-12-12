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

// ── `Buf.blend_mask`: the coverage-mask composite ─────────────────────
//
// `canopy_raster`'s glyph blit is one call to this per glyph instead of a Monad loop
// per pixel, which took the warm frame from 33.5 to 4.4 ms. It is `IO` (not the pure
// `_own` surface) because the buffer it writes is a `(Buf U8)`, which is `Copy`
// and so offers no linear handle to launder the mutation through -- AGENTS.md's
// linear-mutation rule needs a `#[linear]` owner and there is none here.
//
// These are the arithmetic's own pins, next to the definition: the exact blend
// equation and the two fast paths. `canopy_raster`'s
// `test_the_native_blit_matches_*` is the differential against the Monad per-pixel
// path; this is the small hand-checkable version.
//
// Each test builds through the PURE `_own` surface (which threads the handle) and only
// wraps the finished buffer in a `Shared` for the blend and the read, so the affine
// rule sees one owner throughout.

use init::buf {Buf, Buf.blend_mask}
use init::shared {Shared}

/// A `w` x `h` mask whose every byte is `v`, plus the `w` x `h` pixel buffer it is
/// meant to composite into: four opaque bytes per pixel of `col`.
def mask_all (n : I64) (v : U8) : Buf U8 := mask_fill_own (Buf.new_u8_own n) n v 0i64

#[terminating]
def mask_fill_own (b : Buf U8) (n : I64) (v : U8) (i : I64) : Buf U8 :=
    if I64.lt (I64.sub n 1i64) i
    then b
    else mask_fill_own (Buf.set_u8_own b i v) n v (I64.add i 1i64)

/// A pixel buffer of `n` pixels, every one `(r, g, b, a)`.
def pixels_all (n : I64) (r : U8) (g : U8) (bl : U8) (a : U8) : Buf U8 :=
    pixel_fill_own (Buf.new_u8_own (I64.mul n 4i64)) n r g bl a 0i64

#[terminating]
def pixel_fill_own (b : Buf U8) (n : I64) (r : U8) (g : U8) (bl : U8) (a : U8)
    (i : I64) : Buf U8 :=
    if I64.lt (I64.sub n 1i64) i
    then b
    else
        let k : I64 := I64.mul i 4i64 in
        let b1 : Buf U8 := Buf.set_u8_own b k r in
        let b2 : Buf U8 := Buf.set_u8_own b1 (I64.add k 1i64) g in
        let b3 : Buf U8 := Buf.set_u8_own b2 (I64.add k 2i64) bl in
        pixel_fill_own (Buf.set_u8_own b3 (I64.add k 3i64) a) n r g bl a (I64.add i 1i64)

/// Byte `i` of the buffer, and the handle back.
///
/// A `Buf` is affine and has no `Copy`, so reading four bytes means threading
/// the handle through four reads -- `get_u8_own` is the accessor that does
/// that (`Buf U8` in, `Buf U8` out).
def byte_at (s : Buf U8) (i : I64) : Pair U8 (Buf U8) :=
    Buf.get_u8_own s i

/// Blend a 1x1 mask over `d`, then read four bytes from the result.
///
/// Written as ONE def so the handle is threaded: under M1 a `Buf` binder is
/// used exactly once, so "blend, then read" must hand `d` from the write to
/// the read rather than mention it twice in the caller.
def blend_then_bytes4 (d : Buf U8) (mask : Buf U8) (r : I64) (g : I64) (bl : I64)
    (a : I64) : IO (Pair (Pair U8 (Pair U8 (Pair U8 U8))) (Buf U8)) := do {
    // `blend_mask` hands the handle back (consume-and-return), so the read below
    // reuses the SAME binder it returned rather than the one it consumed.
    let d1 <- Buf.blend_mask d 0i64 0i64 1i64 1i64 mask r g bl a
        4i64 1i64 0i64 0i64 1i64 1i64;
    IO.pure (bytes4 d1)
}

/// Read four consecutive bytes, giving the handle back once at the end.
def bytes4 (s : Buf U8) : Pair (Pair U8 (Pair U8 (Pair U8 U8))) (Buf U8) :=
    match byte_at s 0i64 {
        Pair.pair b0 s1 => match byte_at s1 1i64 {
            Pair.pair b1 s2 => match byte_at s2 2i64 {
                Pair.pair b2 s3 => match byte_at s3 3i64 {
                    Pair.pair b3 s4 =>
                    Pair.pair (Pair.pair b0 (Pair.pair b1 (Pair.pair b2 b3))) s4,
                },
            },
        },
    }

#[test]
def test_blend_mask_composites_a_fully_covered_pixel : IO Bool := do {
    // Coverage 255 with an opaque tint overwrites outright -- the `set_pixel` fast
    // path -- so the assertion is exact rather than a tolerance.
    let mask : Buf U8 := mask_all 1i64 255u8;
    let dst : Buf U8 := pixels_all 1i64 10u8 20u8 30u8 255u8;
    // One def owns the handle end to end: blend, then read, threading `d`.
    let r <- blend_then_bytes4 dst mask 200i64 100i64 50i64 255i64;
    IO.pure (bytes4_are r 200u8 100u8 50u8 255u8)
}

/// The four bytes a `bytes4` result carries, compared against expected values.
def bytes4_are (got : Pair (Pair U8 (Pair U8 (Pair U8 U8))) (Buf U8))
    (e0 : U8) (e1 : U8) (e2 : U8) (e3 : U8) : Bool :=
    match got {
        Pair.pair px _ =>
            match px {
                Pair.pair b0 rest =>
                    match rest {
                        Pair.pair b1 rest2 =>
                            match rest2 {
                                Pair.pair b2 b3 =>
                                    Bool.and (U8.beq b0 e0)
                                        (Bool.and (U8.beq b1 e1)
                                            (Bool.and (U8.beq b2 e2) (U8.beq b3 e3))),
                            },
                    },
            },
    }

#[test]
def test_blend_mask_blends_a_half_covered_pixel : IO Bool := do {
    // Coverage 128 over an opaque destination, tint alpha 255: `a = 128/255`, so a
    // source red of 200 over a destination red of 40 gives
    // `200 * (128/255) + 40 * (1 - 128/255)` = 120.3, rounding to 120. Hand-checked
    // rather than recorded, so an equation that drifted fails here.
    let mask : Buf U8 := mask_all 1i64 128u8;
    let dst : Buf U8 := pixels_all 1i64 40u8 40u8 40u8 255u8;
    let d <- Buf.blend_mask dst 0i64 0i64 1i64 1i64 mask
        200i64 200i64 200i64 255i64 4i64 1i64 0i64 0i64 1i64 1i64;
    match byte_at d 0i64 {
        Pair.pair b0 _ => IO.pure (U8.beq b0 120u8),
    }
}

#[test]
def test_blend_mask_leaves_a_zero_coverage_pixel_alone : IO Bool := do {
    // Coverage 0 means SKIP, not "blend at alpha 0": 41 is a byte the equation would
    // move, so an untouched 41 is the discriminator.
    let mask : Buf U8 := mask_all 1i64 0u8;
    let dst : Buf U8 := pixels_all 1i64 41u8 42u8 43u8 17u8;
    let d <- Buf.blend_mask dst 0i64 0i64 1i64 1i64 mask
        255i64 255i64 255i64 255i64 4i64 1i64 0i64 0i64 1i64 1i64;
    match byte_at d 0i64 {
        Pair.pair b0 s1 =>
            match byte_at s1 3i64 {
                Pair.pair b3 _ => IO.pure (Bool.and (U8.beq b0 41u8) (U8.beq b3 17u8)),
            },
    }
}

#[test]
def test_blend_mask_respects_its_clip : IO Bool := do {
    // A one-pixel-wide clip at column 1 of a two-wide mask: column 0 must stay
    // untouched and column 1 must be written. This is what a scrolled viewport relies
    // on, and it is the case where an off-by-one writes a column it should not.
    let mask : Buf U8 := mask_all 2i64 255u8;
    let dst : Buf U8 := pixels_all 2i64 0u8 0u8 0u8 255u8;
    let d <- Buf.blend_mask dst 0i64 0i64 2i64 1i64 mask
        200i64 0i64 0i64 255i64 8i64 1i64 1i64 0i64 2i64 1i64;
    match byte_at d 0i64 {
        Pair.pair b0 s1 =>
            match byte_at s1 4i64 {
                Pair.pair b4 _ => IO.pure (Bool.and (U8.beq b0 0u8) (U8.beq b4 200u8)),
            },
    }
}
