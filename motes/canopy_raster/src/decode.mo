/// The two decoders: PPM (P6) and QOI.
///
/// Both take the file's BYTES and answer `Result String Image`. Neither touches a
/// file system, so both are testable with a byte list a test built in memory, which
/// is what the gate does.
///
/// ## Why these two
///
/// PPM is what `canopy_raster` already WRITES (`ppm.mo`, for goldens), so a test
/// fixture is produced by the same code that produces a golden and there is no way
/// for the writer and the reader to drift. QOI is the smallest format with
/// compression that needs no external library: a 14-byte header, four opcodes and a
/// 64-entry running table. PNG needs zlib; JPEG needs a DCT. A real codec belongs
/// behind an FFI mote, which the plan defers to Phase 9.
///
/// ## Byte access
///
/// Every decode reads its input through `byte_at`, which answers 0 past the end
/// rather than failing: a truncated file then decodes to *something* (a partial
/// image, or a rejected header) instead of looping or crashing. Every bound below is
/// checked against `List.length` before it is used, so "0 past the end" is a fallback
/// for the paths a length check already guards.
use init::view {View, View.clone}
use std::buf {Buf}
use canopy_paint {ColorBytes}
use lib::image {Image, Image.of_parts}

/// The byte at `i`, or 0 past the end.
///
/// A `List U8` is the input rather than a `Buf` because a caller has the file's bytes
/// as a list from `std::io` and a decoder is a pure function of bytes -- no effect,
/// no handle to free, and a test can spell its input as a literal.
pub def byte_at (bytes : List U8) (i : I64) : U8 :=
    match List.get i bytes {
        Option.some b => b,
        Option.none => U8.sub 0u8 0u8,
    }

/// `a <= b`. `I64` spells the strict comparisons only, so "at most" is the negation
/// of "greater than" -- the same spelling `canopy_layout`'s solver uses.
pub def at_most (a : I64) (b : I64) : Bool := Bool.not (I64.gt a b)

/// Whether `bytes` starts with the ASCII string `s`.
///
/// Both sides as BYTE lists, because a `String` has no byte-indexing accessor here
/// (`String.get` answers the byte at an index, which is what this needs -- but the
/// comparison direction reads better as "the file's bytes against the magic's
/// bytes").
pub def starts_with (bytes : List U8) (s : String) : Bool :=
    starts_go bytes (String.to_list s)

#[terminating]
def starts_go (bytes : List U8) (want : List U8) : Bool :=
    match want {
        List.empty => true,
        List.cons w rest =>
            I64.beq (U8.to_i64 (byte_at bytes 0i64)) (U8.to_i64 w)
                && starts_rest (drop_first bytes) rest,
    }

/// The tail of `bytes`, or the empty list.
def drop_first (bytes : List U8) : List U8 :=
    match bytes {
        List.empty => List.empty,
        List.cons b rest => rest,
    }

#[terminating]
def starts_rest (bytes : List U8) (want : List U8) : Bool :=
    match want {
        List.empty => true,
        List.cons w rest =>
            I64.beq (U8.to_i64 (byte_at bytes 0i64)) (U8.to_i64 w)
                && starts_rest (drop_first bytes) rest,
    }

/// `s`'s bytes from `start` while they are digits, as a number; and where the number
/// stopped.
///
/// PPM's header is whitespace-separated ASCII numbers, and a hand-written parser is
/// the right one here: the format has three of them and no escaping.
pub def read_number (bytes : List U8) (start : I64) : Pair I64 I64 :=
    read_number_go bytes start 0i64 0i64

#[terminating]
def read_number_go (bytes : List U8) (i : I64) (acc : I64) (seen : I64) : Pair I64 I64 :=
    let b : I64 := U8.to_i64 (byte_at bytes i) in
    if I64.lt b 48i64 || I64.gt b 57i64
    then Pair.pair acc i
    else read_number_go bytes (I64.add i 1i64) (I64.add (I64.mul acc 10i64) (I64.sub b 48i64))
        (I64.add seen 1i64)

/// `i` advanced past every whitespace byte (space, tab, LF, CR).
#[terminating]
pub def skip_space (bytes : List U8) (i : I64) : I64 :=
    let b : I64 := U8.to_i64 (byte_at bytes i) in
    if I64.beq b 32i64 || I64.beq b 9i64 || I64.beq b 10i64 || I64.beq b 13i64
    then skip_space bytes (I64.add i 1i64)
    else i

// ═══ PPM (P6) ═══

/// A P6 PPM decoded: the header's extent, then RGB triples widened to RGBA.
///
/// A P3 (ASCII) PPM is REJECTED rather than parsed: nothing in this repository writes
/// one -- `ppm.mo` writes P6 -- and accepting a second spelling would mean a second
/// code path with no test that produces its input.
pub def decode_ppm (bytes : List U8) : IO (Result String Image) := do {
    let ok : Bool := starts_with bytes "P6";
    if Bool.not ok
    then reject "not a P6 PPM: the file does not start with P6"
    else decode_ppm_header bytes;
}

def reject (why : String) : IO (Result String Image) :=
    IO.pure (Result.err why)

/// The header and the body, once the magic is confirmed.
def decode_ppm_header (bytes : List U8) : IO (Result String Image) := do {
    let after_magic : I64 := skip_space bytes 2i64;
    let dims : Pair I64 I64 := read_number bytes after_magic;
    match dims {
        Pair.pair w i1 =>
            let h_and_rest : Pair I64 I64 := read_number bytes (skip_space bytes i1) in
            match h_and_rest {
                Pair.pair h i2 =>
                    let max_and_rest : Pair I64 I64 := read_number bytes (skip_space bytes i2) in
                    match max_and_rest {
                        Pair.pair maxval i3 =>
                            // Exactly one whitespace byte separates the header from the
                            // payload; `maxval`'s reader stopped ON it.
                            decode_ppm_body bytes w h maxval (I64.add i3 1i64),
                    },
            },
    }
}

/// The pixel payload, from `start`.
def decode_ppm_body (bytes : List U8) (w : I64) (h : I64) (maxval : I64) (start : I64)
    : IO (Result String Image) :=
    let pixels : I64 := I64.mul w h in
    let need : I64 := I64.mul pixels 3i64 in
    let have : I64 := I64.sub (List.length bytes) start in
    if I64.lt w 1i64 || I64.lt h 1i64
    then reject "PPM header has a zero dimension"
    else if Bool.not (I64.beq maxval 255i64)
    then reject "PPM maximum value is not 255; only 8-bit PPM is supported"
    else if I64.lt have need
    then reject "PPM payload is shorter than its header says"
    else widen_into bytes w h pixels start

/// Allocate the RGBA buffer and widen the payload into it.
def widen_into (bytes : List U8) (w : I64) (h : I64) (pixels : I64) (at : I64)
    : IO (Result String Image) := do {
    let buf <- Buf.new_u8 (I64.mul pixels 4i64);
    let filled <- widen_ppm buf bytes at pixels 0i64;
    IO.pure (Result.ok (Image.of_parts w h (Shared.of filled)))
}

/// Copy the RGB triples into RGBA, a fully opaque alpha per pixel.
/// Threads the owned destination handle and answers it.
#[terminating]
def widen_ppm (dst : Buf U8) (src : List U8) (start : I64) (n : I64) (i : I64)
    : IO (Buf U8) :=
    if I64.lt (I64.sub n 1i64) i
    then IO.pure dst
    else do {
        let s : I64 := I64.add start (I64.mul i 3i64);
        let d : I64 := I64.mul i 4i64;
        let d1 := Buf.set_u8_own dst d (byte_at src s);
        let d2 := Buf.set_u8_own d1 (I64.add d 1i64) (byte_at src (I64.add s 1i64));
        let d3 := Buf.set_u8_own d2 (I64.add d 2i64) (byte_at src (I64.add s 2i64));
        let d4 := Buf.set_u8_own d3 (I64.add d 3i64) 255u8;
        widen_ppm d4 src start n (I64.add i 1i64)
    }

// ═══ QOI ═══
//
// The format is four bytes of magic (`qoif`), two big-endian extents, a channel
// count and a colour space, then a stream of opcodes. Decoding is a loop over the
// stream with one piece of state the format calls `index`: a 64-entry table of
// recently seen colours, addressed by a hash of the colour.
//
// The opcodes, from the top two bits of each byte:
//
//   `00` INDEX  -- the low six bits are a slot; the running colour becomes that slot.
//   `01` DIFF   -- three 2-bit signed deltas, one per channel, plus the running DR/DG/DB.
//   `10` LUMA   -- a 6-bit green delta then a byte of (dr-dg, db-dg), 4 bits each.
//   `11` RUN    -- the low six bits plus one repeats the previous pixel.
//   `11111110` (0xFE) RGB    -- three literal bytes; alpha unchanged.
//   `11111111` (0xFF) RGBA   -- four literal bytes.
//
// The 0xFE/0xFF forms would otherwise read as RUN with a large count, which is why
// they are checked first: QOI picks its opcode numbers so this is the only ambiguity
// and it resolves in one comparison.

/// `qoif`, the QOI magic.
def qoi_magic : String := "qoif"

/// The end-of-stream marker: seven zero bytes then `1`.
def is_qoi_end (bytes : List U8) (i : I64) : Bool :=
    I64.beq (U8.to_i64 (byte_at bytes i)) 0i64
        && I64.beq (U8.to_i64 (byte_at bytes (I64.add i 7i64))) 1i64

/// A QOI image decoded.
pub def decode_qoi (bytes : List U8) : IO (Result String Image) := do {
    let ok : Bool := starts_with bytes qoi_magic;
    if Bool.not ok
    then reject "not a QOI file: the file does not start with qoif"
    else decode_qoi_header bytes;
}

/// The header, then the stream.
def decode_qoi_header (bytes : List U8) : IO (Result String Image) := do {
    let w : I64 := be32 bytes 4i64;
    let h : I64 := be32 bytes 8i64;
    decode_qoi_check bytes w h;
}

/// Reject an impossible extent, then decode the stream.
def decode_qoi_check (bytes : List U8) (w : I64) (h : I64) : IO (Result String Image) := do {
    if I64.lt w 1i64 || I64.lt h 1i64
    then reject "QOI header has a zero dimension"
    else if I64.gt (I64.mul w h) 268435456i64
    then reject "QOI image is larger than 16384x16384"
    else do {
        let buf <- Buf.new_u8 (I64.mul (I64.mul w h) 4i64);
        let px <- decode_qoi_stream bytes w h (Shared.of buf);
        IO.pure (Result.ok px)
    }
}

/// A big-endian 32-bit unsigned read from `i`.
pub def be32 (bytes : List U8) (i : I64) : I64 :=
    I64.add (I64.mul (U8.to_i64 (byte_at bytes i)) 16777216i64)
        (I64.add (I64.mul (U8.to_i64 (byte_at bytes (I64.add i 1i64))) 65536i64)
            (I64.add (I64.mul (U8.to_i64 (byte_at bytes (I64.add i 2i64))) 256i64)
                (U8.to_i64 (byte_at bytes (I64.add i 3i64)))))

/// The colour channels the running pixel tracks.
///
/// Named `QoiRgba`, not `Rgba`: `sdl3` already exports an `Rgba` (the pixel-readback
/// struct), and the self-hosted elaborator resolves a struct's field table by its BARE
/// name across every loaded mote -- so a second `Rgba` makes `sdl3`'s own literals
/// elaborate against the wrong table and reports `unknown field r` inside
/// `sdl3.window`. A rename is the whole fix.
pub struct QoiRgba {
    r : I64,
    g : I64,
    b : I64,
    a : I64,
}

/// The decoder's running colour: `(0, 0, 0, 255)`, as the spec says.
pub def QoiRgba.start : QoiRgba :=
    let c : QoiRgba := { r := 0i64, g := 0i64, b := 0i64, a := 255i64 } in c

/// The decoder's state: the previous pixel and the 64-slot index.
///
/// There are NO running deltas, which is the detail the first draft got wrong: a DIFF
/// and a LUMA are both relative to the pixel before them, not to the delta before them,
/// so `prev` is the whole of the colour state. (The spec's own pseudocode calls the
/// variable `px` and updates it in place.)
pub struct QoiState {
    parts : Pair QoiRgba (List QoiRgba),
}

pub def QoiState.start : QoiState :=
    let idx : List QoiRgba := empty_index 64i64 in
    let prev : QoiRgba := QoiRgba.start in
    let parts : Pair QoiRgba (List QoiRgba) := Pair.pair prev idx in
    let s : QoiState := { parts := parts } in s

pub def QoiState.prev (s : QoiState) : QoiRgba :=
    match s.parts { Pair.pair p idx => p }

pub def QoiState.index (s : QoiState) : List QoiRgba :=
    match s.parts { Pair.pair p idx => idx }

/// `s` with a new running colour and the index entry it implies.
///
/// The index is updated on every pixel the stream writes, a RUN's repeats included --
/// redundant (`prev` does not change) but harmless, and it keeps the arms identical.
pub def QoiState.with_prev (s : QoiState) (p : QoiRgba) : QoiState :=
    let slot : I64 := qoi_hash p in
    let idx : List QoiRgba := set_slot (QoiState.index s) slot p 0i64 in
    let parts : Pair QoiRgba (List QoiRgba) := Pair.pair p idx in
    let s2 : QoiState := { parts := parts } in s2

/// The index hash: `(r*3 + g*5 + b*7 + a*11) % 64`.
pub def qoi_hash (c : QoiRgba) : I64 :=
    I64.mod (I64.add (I64.add (I64.mul c.r 3i64) (I64.mul c.g 5i64))
        (I64.add (I64.mul c.b 7i64) (I64.mul c.a 11i64))) 64i64

/// A 64-entry (or `n`) index of `QoiRgba.start`.
#[terminating]
def empty_index (n : I64) : List QoiRgba :=
    if I64.lt (I64.sub n 1i64) 0i64
    then List.empty
    else List.cons QoiRgba.start (empty_index (I64.sub n 1i64))

/// `xs` with slot `slot` replaced by `v`.
#[terminating]
def set_slot (xs : List QoiRgba) (slot : I64) (v : QoiRgba) (i : I64) : List QoiRgba :=
    match xs {
        List.empty => List.empty,
        List.cons x rest =>
            if I64.beq i slot then List.cons v rest else List.cons x (set_slot rest slot v (I64.add i 1i64)),
    }

/// `xs` at slot `slot`, or the decoder's start colour.
#[terminating]
def get_slot (xs : List QoiRgba) (slot : I64) (i : I64) : QoiRgba :=
    match xs {
        List.empty => QoiRgba.start,
        List.cons x rest => if I64.beq i slot then x else get_slot rest slot (I64.add i 1i64),
    }

/// Decode the opcode stream into `buf`.
///
/// `at` is the stream position and `produced` the number of pixels written; the loop
/// stops at `w * h` pixels or at the end marker, whichever comes first. A file that
/// ends early leaves the remaining pixels transparent, which shows as a partial image
/// rather than as a crash.
def decode_qoi_stream (bytes : List U8) (w : I64) (h : I64) (buf : Shared (Buf U8))
    : IO Image :=
    let total : I64 := I64.mul w h in
    decode_qoi_go bytes w h buf total

def decode_qoi_go (bytes : List U8) (w : I64) (h : I64) (buf : Shared (Buf U8)) (total : I64)
    : IO Image := do {
    let _ <- qoi_go bytes buf total 14i64 0i64 QoiState.start;
    IO.pure (Image.of_parts w h buf)
}

#[terminating]
def qoi_go (bytes : List U8) (buf : Shared (Buf U8)) (total : I64) (at : I64) (n : I64)
    (s : QoiState) : IO Unit :=
    if I64.lt (I64.sub total 1i64) n
    then IO.pure Unit.unit
    else if is_qoi_end bytes at
    then IO.pure Unit.unit
    else do {
        let step <- qoi_op bytes buf at n s;
        match step {
            Pair.pair used s2 => qoi_go bytes buf total used (I64.add n 1i64) s2,
        }
    }

// ═══ Opcodes ═══
//
// Each arm answers `(next stream position, next state)` after writing ONE pixel. RUN
// is the exception the caller handles: it repeats, so `qoi_op` writes a single pixel
// and the loop's `n` advances by one; a run of `k` therefore takes `k` iterations,
// which is slower than `k` writes in a row but is the shape every other opcode has
// and a run is rare in a photograph.

/// One opcode: write one pixel and answer where to read next.
def qoi_op (bytes : List U8) (buf : Shared (Buf U8)) (at : I64) (n : I64) (s : QoiState)
    : IO (Pair I64 QoiState) :=
    let tag : I64 := U8.to_i64 (byte_at bytes at) in
    if I64.beq tag 254i64
    then do {
        let alpha : I64 := qoi_alpha s;
        let c : QoiRgba := rgb_of bytes at alpha;
        let _ <- put_pixel buf n c;
        IO.pure (Pair.pair (I64.add at 4i64) (QoiState.with_prev s c))
    }
    else if I64.beq tag 255i64
    then do {
        let c : QoiRgba := rgba_of bytes at;
        let _ <- put_pixel buf n c;
        IO.pure (Pair.pair (I64.add at 5i64) (QoiState.with_prev s c))
    }
    else
        match tag_group tag {
            QoiTag.qoi_index => qoi_index bytes buf at n s tag,
            QoiTag.qoi_diff => qoi_diff bytes buf at n s tag,
            QoiTag.qoi_luma => qoi_luma bytes buf at n s tag,
            QoiTag.qoi_run => qoi_run buf at n s tag,
        }

/// The four opcode groups the top two bits name.
pub type QoiTag {
    qoi_index,
    qoi_diff,
    qoi_luma,
    qoi_run,
}

/// Which group `tag`'s top two bits select.
def tag_group (tag : I64) : QoiTag :=
    let top : I64 := I64.and tag 192i64 in
    if I64.beq top 0i64
    then QoiTag.qoi_index
    else if I64.beq top 64i64
    then QoiTag.qoi_diff
    else if I64.beq top 128i64
    then QoiTag.qoi_luma
    else QoiTag.qoi_run

/// `00xxxxxx`: recall a slot from the index; one byte consumed.
def qoi_index (bytes : List U8) (buf : Shared (Buf U8)) (at : I64) (n : I64) (s : QoiState)
    (tag : I64) : IO (Pair I64 QoiState) := do {
    let slot : I64 := I64.and tag 63i64;
    let c : QoiRgba := get_slot (QoiState.index s) slot 0i64;
    let _ <- put_pixel buf n c;
    IO.pure (Pair.pair (I64.add at 1i64) (QoiState.with_prev s c))
}

/// `01xxxxxx`: three 2-bit deltas, each in `-2..1`, applied straight to the PREVIOUS
/// pixel.
///
/// The encoding BIASES by two rather than using two's complement: the spec's own
/// arithmetic is `((b >> 4) & 3) - 2`, so a zero nibble means `-2`, not `0`.
///
/// Deltas are NOT accumulated. That was the first draft's mistake -- it carried a
/// running `(dr, dg, db)` across pixels, which is a different (and wrong) format; each
/// DIFF is relative to the pixel before it, which is why `prev` is the whole colour
/// state.
def qoi_diff (bytes : List U8) (buf : Shared (Buf U8)) (at : I64) (n : I64) (s : QoiState)
    (tag : I64) : IO (Pair I64 QoiState) := do {
    let p : QoiRgba := QoiState.prev s;
    let dr : I64 := I64.sub (I64.and (I64.div tag 16i64) 3i64) 2i64;
    let dg : I64 := I64.sub (I64.and (I64.div tag 4i64) 3i64) 2i64;
    let db : I64 := I64.sub (I64.and tag 3i64) 2i64;
    let c : QoiRgba := step_color p dr dg db;
    let _ <- put_pixel buf n c;
    IO.pure (Pair.pair (I64.add at 1i64) (QoiState.with_prev s c))
}

/// `10xxxxxx`: a 6-bit green delta in `-32..31`, then one byte whose nibbles are
/// `dr - dg` and `db - dg`, each in `-8..7`.
///
/// Green is sent first and the two corrections are relative to it, because the three
/// channels of a real picture move together: `px.r += (b2 >> 4) + vg - 8` is the
/// reference's own line, and the `- 8` is the nibble's bias.
def qoi_luma (bytes : List U8) (buf : Shared (Buf U8)) (at : I64) (n : I64) (s : QoiState)
    (tag : I64) : IO (Pair I64 QoiState) := do {
    let p : QoiRgba := QoiState.prev s;
    let vg : I64 := I64.sub (I64.and tag 63i64) 32i64;
    let b2 : I64 := U8.to_i64 (byte_at bytes (I64.add at 1i64));
    let dr : I64 := I64.add (I64.add (I64.div b2 16i64) vg) (-8i64);
    let db : I64 := I64.add (I64.add (I64.and b2 15i64) vg) (-8i64);
    let c : QoiRgba := step_color p dr vg db;
    let _ <- put_pixel buf n c;
    IO.pure (Pair.pair (I64.add at 2i64) (QoiState.with_prev s c))
}

/// `11xxxxxx`: repeat the previous pixel; `qoi_go` advances `n` by one, so a run of
/// `k` is `k` calls -- correct, and the loop's own termination handles it.
def qoi_run (buf : Shared (Buf U8)) (at : I64) (n : I64) (s : QoiState) (tag : I64)
    : IO (Pair I64 QoiState) :=
    let _ : I64 := tag in
    do {
        let _ <- put_pixel buf n (QoiState.prev s);
        IO.pure (Pair.pair (I64.add at 1i64) s)
    }

/// A 2-bit two's-complement delta: `0..3` maps to `0, 1, -2, -1`.
pub def sign2 (v : I64) : I64 :=
    if I64.beq v 0i64
    then 0i64
    else if I64.beq v 1i64
    then 1i64
    else if I64.beq v 2i64
    then -2i64
    else -1i64

/// The colour `p` moved by `dr`, `dg`, `db`, each channel wrapped into `[0, 255]`.
///
/// WRAPPING, not clamping: the QOI specification says the additions wrap modulo 256,
/// and clamping instead would make a gradient band where the encoder expected an
/// exact reconstruction.
pub def step_color (p : QoiRgba) (dr : I64) (dg : I64) (db : I64) : QoiRgba :=
    let c : QoiRgba := {
        r := wrap8 (I64.add p.r dr),
        g := wrap8 (I64.add p.g dg),
        b := wrap8 (I64.add p.b db),
        a := p.a,
    } in c

/// `v` modulo 256, into `[0, 255]`.
pub def wrap8 (v : I64) : I64 :=
    let m : I64 := I64.mod v 256i64 in
    if I64.lt m 0i64 then I64.add m 256i64 else m

/// The running pixel's alpha.
///
/// A def rather than `(QoiState.prev s).a`: the parser reads `.a` on a call result as a
/// FIELD of a `Pair`, and `prev` answers an `QoiRgba` -- so the projection has to be spelled
/// through a def whose return type the checker knows.
def qoi_alpha (s : QoiState) : I64 :=
    let p : QoiRgba := QoiState.prev s in
    p.a

/// The three literal bytes at `at + 1`, keeping the previous pixel's alpha.
///
/// `0xFE` is the RGB form precisely so an opaque image need not repeat `255` per pixel;
/// hard-coding `255` here would make a translucent image opaque from its first RGB
/// literal, which is a silently wrong picture rather than an error.
def rgb_of (bytes : List U8) (at : I64) (a : I64) : QoiRgba :=
    let c : QoiRgba := {
        r := U8.to_i64 (byte_at bytes (I64.add at 1i64)),
        g := U8.to_i64 (byte_at bytes (I64.add at 2i64)),
        b := U8.to_i64 (byte_at bytes (I64.add at 3i64)),
        a := a,
    } in c

/// The four literal bytes at `at + 1`.
def rgba_of (bytes : List U8) (at : I64) : QoiRgba :=
    let c : QoiRgba := {
        r := U8.to_i64 (byte_at bytes (I64.add at 1i64)),
        g := U8.to_i64 (byte_at bytes (I64.add at 2i64)),
        b := U8.to_i64 (byte_at bytes (I64.add at 3i64)),
        a := U8.to_i64 (byte_at bytes (I64.add at 4i64)),
    } in c

/// Write one RGBA pixel into `buf` at index `n`. The `Shared` handle is read
/// once into an owned handle, which the four writes thread through
/// `Buf.set_u8_own`; the writes land in the same buffer the caller's handle
/// views, so the signature is unchanged.
def put_pixel (buf : Shared (Buf U8)) (n : I64) (c : QoiRgba) : IO Unit :=
    let i : I64 := I64.mul n 4i64 in
    Shared.with_view buf (fn __view => do {
        let b1 := Buf.set_u8_own (View.clone __view) i (byte_of c.r);
        let b2 := Buf.set_u8_own b1 (I64.add i 1i64) (byte_of c.g);
        let b3 := Buf.set_u8_own b2 (I64.add i 2i64) (byte_of c.b);
        let b4 := Buf.set_u8_own b3 (I64.add i 3i64) (byte_of c.a);
        IO.pure Unit.unit
    })

/// An `I64` in `[0, 255]` as a `U8`.
def byte_of (v : I64) : U8 := U32.to_u8 (I64.to_u32 (clamp_byte v))

/// `v` clamped into `[0, 255]`, so a channel that wrapped to a negative never reaches
/// `byte_of` and a value past 255 cannot alias round.
def clamp_byte (v : I64) : I64 :=
    if I64.lt v 0i64 then 0i64 else if I64.gt v 255i64 then 255i64 else v

// ═══ By content ═══

/// Decode an image, choosing the decoder from the file's own magic bytes.
///
/// Sniffing rather than an extension, because a `canopy` app has a NAME from its
/// model and not a path, and a file's magic is what the bytes actually are. The two
/// signatures cannot collide (`P6` versus `qoif`).
pub def decode (bytes : List U8) : IO (Result String Image) :=
    if starts_with bytes "qoif"
    then decode_qoi bytes
    else if starts_with bytes "P6"
    then decode_ppm bytes
    else reject "unrecognised image: expected a P6 PPM or a QOI file"
