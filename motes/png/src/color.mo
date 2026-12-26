/// Expand unfiltered PNG scanlines of any supported color type and bit depth
/// into RGBA8.
///
/// Supported (non-interlaced): gray 1/2/4/8/16, RGB 8/16, palette 1/2/4/8,
/// gray+alpha 8/16, RGBA 8/16. Sub-byte samples are extracted MSB-first; gray
/// is scaled to 0..255; 16-bit samples keep their HIGH byte. Palette indices
/// read PLTE (three bytes per entry) and tRNS gives per-index alpha; gray/RGB
/// tRNS is a key color whose match becomes fully transparent.
///
/// `Option InputBytes` is not `Copy`, so the internals thread a `Copy` `PngSpan`
/// (`present` + a zero-copy `InputBytes`); the public `expand` still accepts plain
/// `Option InputBytes` and converts once.
use std::buf {Buf, Buf.get_u8, Buf.new_u8, Buf.set_u8_own}
use parsec::input {InputBytes, Input}
use lib::chunk {PngHeader}

pub struct PngRgba {
    r : U8,
    g : U8,
    b : U8,
    a : U8,
}

pub instance Copy PngRgba {
    def copy (p : PngRgba) : Pair PngRgba PngRgba := Pair.pair p p
}

/// An optional byte span that is always `Copy` (an absent one carries any
/// throwaway `InputBytes` plus `present = false`).
pub struct PngSpan {
    data : InputBytes,
    present : Bool,
}

pub instance Copy PngSpan {
    def copy (s : PngSpan) : Pair PngSpan PngSpan := Pair.pair s s
}

def span_of (o : Option InputBytes) (fallback : InputBytes) : PngSpan :=
    match o {
        Option.none =>
            let s : PngSpan := { data := fallback, present := false } in
            s,
        Option.some x =>
            let s : PngSpan := { data := x, present := true } in
            s,
    }

def span_len (s : PngSpan) : I64 :=
    if s.present then Input.input_len s.data else 0i64

/// The byte at `i`, or -1 when absent or past the end.
def span_at (s : PngSpan) (i : I64) : I64 :=
    if Bool.not s.present
    then -1i64
    else
        match Input.input_byte_at i s.data {
            Option.some b => U8.to_i64 b,
            Option.none => -1i64,
        }

/// A 16-bit big-endian value from a span, or -1 when absent/short.
def span_pair (s : PngSpan) (i : I64) : I64 :=
    let hi : I64 := span_at s i in
    let lo : I64 := span_at s (I64.add i 1i64) in
    if I64.lt hi 0i64 || I64.lt lo 0i64
    then -1i64
    else I64.add (I64.mul hi 256i64) lo

def u8_of (v : I64) : U8 := U32.to_u8 (I64.to_u32 v)

/// Channels per color type (0 for an unknown type, which `png_header_ok`
/// rejects before any expansion).
pub def png_channels (ct : I64) : I64 :=
    if I64.beq ct 0i64 then 1i64
    else if I64.beq ct 2i64 then 3i64
    else if I64.beq ct 3i64 then 1i64
    else if I64.beq ct 4i64 then 2i64
    else if I64.beq ct 6i64 then 4i64
    else 0i64

/// Payload bytes per row (excluding the filter byte).
pub def png_row_bytes (h : PngHeader) : I64 :=
    I64.div (I64.add (I64.mul (I64.mul h.width (png_channels h.color_type)) h.bit_depth) 7i64)
        8i64

/// Bytes per pixel for filtering (`max 1 (ceil(bits_per_pixel / 8))`).
pub def png_filter_bpp (h : PngHeader) : I64 :=
    let bits : I64 := I64.mul (png_channels h.color_type) h.bit_depth in
    let b : I64 := I64.div (I64.add bits 7i64) 8i64 in
    if I64.lt b 1i64 then 1i64 else b

def depth_ok (ct : I64) (bd : I64) : Bool :=
    if I64.beq ct 0i64
    then I64.beq bd 1i64 || I64.beq bd 2i64 || I64.beq bd 4i64 || I64.beq bd 8i64
        || I64.beq bd 16i64
    else if I64.beq ct 2i64
    then I64.beq bd 8i64 || I64.beq bd 16i64
    else if I64.beq ct 3i64
    then I64.beq bd 1i64 || I64.beq bd 2i64 || I64.beq bd 4i64 || I64.beq bd 8i64
    else if I64.beq ct 4i64
    then I64.beq bd 8i64 || I64.beq bd 16i64
    else if I64.beq ct 6i64
    then I64.beq bd 8i64 || I64.beq bd 16i64
    else false

/// Reject an unsupported color type/depth or compression/filter method. The
/// interlace check lives in `png.mo`, which has the user-facing message.
pub def png_header_ok (h : PngHeader) : Result String Unit :=
    if Bool.not (I64.beq h.compression_method 0i64)
    then Result.err "unsupported PNG compression method"
    else if Bool.not (I64.beq h.filter_method 0i64)
    then Result.err "unsupported PNG filter method"
    else if Bool.not (depth_ok h.color_type h.bit_depth)
    then Result.err "unsupported PNG color type / bit depth"
    else Result.ok Unit.unit

// ─── Sample access ───────────────────────────────────────────────────

/// `bd` bits at bit index `bit_index` of the row whose payload starts at
/// `row_start`, MSB-first. Only for `bd <= 8`.
def row_bit (raw : Shared (Buf U8)) (row_start : I64) (bit_index : I64) (bd : I64) : I64 :=
    let byte_i : I64 := I64.add row_start (I64.div bit_index 8i64) in
    let shift : I64 := I64.sub (I64.sub 8i64 bd) (I64.rem bit_index 8i64) in
    let byte : I64 := U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b byte_i) raw) in
    I64.and (I64.shr byte shift) (I64.sub (I64.shl 1i64 bd) 1i64)

/// A big-endian 16-bit sample at `i`.
def sample16 (raw : Shared (Buf U8)) (i : I64) : I64 :=
    I64.add (I64.mul (U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b i) raw)) 256i64)
        (U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b (I64.add i 1i64)) raw))

/// Scale a gray sample to 0..255.
def scale_gray (s : I64) (bd : I64) : I64 :=
    if I64.beq bd 1i64
    then I64.mul s 255i64
    else if I64.beq bd 2i64
    then I64.mul s 85i64
    else if I64.beq bd 4i64
    then I64.mul s 17i64
    else if I64.beq bd 8i64
    then s
    else I64.div s 256i64

// ─── Per-color-type pixels ───────────────────────────────────────────

def gray_px (raw : Shared (Buf U8)) (row : I64) (x : I64) (bd : I64) (trns : PngSpan)
    : Result String PngRgba :=
    let s : I64 :=
        if I64.lt bd 8i64 then row_bit raw row (I64.mul x bd) bd
        else if I64.beq bd 8i64 then U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b (I64.add row x)) raw)
        else sample16 raw (I64.add row (I64.mul x 2i64)) in
    let v : I64 := scale_gray s bd in
    let key : I64 := span_pair trns 0i64 in
    let a : U8 := if I64.beq key s then 0u8 else 255u8 in
    let px : PngRgba := { r := u8_of v, g := u8_of v, b := u8_of v, a := a } in
    Result.ok px

def rgb_key_matches (trns : PngSpan) (r : I64) (g : I64) (b : I64) : Bool :=
    I64.beq (span_pair trns 0i64) r
        && I64.beq (span_pair trns 2i64) g
        && I64.beq (span_pair trns 4i64) b

def rgb_px (raw : Shared (Buf U8)) (row : I64) (x : I64) (bd : I64) (trns : PngSpan)
    : Result String PngRgba :=
    if I64.beq bd 8i64
    then
        let base : I64 := I64.add row (I64.mul x 3i64) in
        let r : I64 := U8.to_i64 (Shared.read_with (fn rb => Buf.get_u8 rb base) raw) in
        let g : I64 := U8.to_i64 (Shared.read_with (fn rb => Buf.get_u8 rb (I64.add base 1i64)) raw) in
        let b : I64 := U8.to_i64 (Shared.read_with (fn rb => Buf.get_u8 rb (I64.add base 2i64)) raw) in
        let a : U8 := if rgb_key_matches trns r g b then 0u8 else 255u8 in
        let px : PngRgba := { r := u8_of r, g := u8_of g, b := u8_of b, a := a } in
        Result.ok px
    else
        let base : I64 := I64.add row (I64.mul x 6i64) in
        let rr : I64 := sample16 raw base in
        let gg : I64 := sample16 raw (I64.add base 2i64) in
        let bb : I64 := sample16 raw (I64.add base 4i64) in
        let a : U8 := if rgb_key_matches trns rr gg bb then 0u8 else 255u8 in
        let px : PngRgba := {
            r := u8_of (I64.div rr 256i64), g := u8_of (I64.div gg 256i64),
            b := u8_of (I64.div bb 256i64), a := a,
        } in
        Result.ok px

def palette_px (raw : Shared (Buf U8)) (row : I64) (x : I64) (bd : I64)
    (plte : PngSpan) (trns : PngSpan) : Result String PngRgba :=
    let idx : I64 :=
        if I64.lt bd 8i64 then row_bit raw row (I64.mul x bd) bd
        else U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b (I64.add row x)) raw) in
    let plen : I64 := span_len plte in
    if Bool.not (I64.lt (I64.add (I64.mul idx 3i64) 2i64) plen)
    then Result.err "palette index out of range"
    else
        let base : I64 := I64.mul idx 3i64 in
        let r : I64 := span_at plte base in
        let g : I64 := span_at plte (I64.add base 1i64) in
        let b : I64 := span_at plte (I64.add base 2i64) in
        let alpha : I64 := span_at trns idx in
        let a : U8 := if I64.lt alpha 0i64 then 255u8 else u8_of alpha in
        let px : PngRgba := { r := u8_of r, g := u8_of g, b := u8_of b, a := a } in
        Result.ok px

def gray_alpha_px (raw : Shared (Buf U8)) (row : I64) (x : I64) (bd : I64)
    : Result String PngRgba :=
    let stride : I64 := I64.mul 2i64 (I64.div bd 8i64) in
    let base : I64 := I64.add row (I64.mul x stride) in
    let v : I64 := U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b base) raw) in
    let a : I64 :=
        if I64.beq bd 8i64
        then U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b (I64.add base 1i64)) raw)
        else U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b (I64.add base 2i64)) raw) in
    let px : PngRgba := { r := u8_of v, g := u8_of v, b := u8_of v, a := u8_of a } in
    Result.ok px

def rgba_px (raw : Shared (Buf U8)) (row : I64) (x : I64) (bd : I64)
    : Result String PngRgba :=
    let step : I64 := I64.div bd 8i64 in
    let stride : I64 := I64.mul 4i64 step in
    let base : I64 := I64.add row (I64.mul x stride) in
    let r : I64 := U8.to_i64 (Shared.read_with (fn rb => Buf.get_u8 rb base) raw) in
    let g : I64 := U8.to_i64 (Shared.read_with (fn rb => Buf.get_u8 rb (I64.add base step)) raw) in
    let b : I64 := U8.to_i64 (Shared.read_with (fn rb => Buf.get_u8 rb (I64.add base (I64.mul 2i64 step))) raw) in
    let a : I64 := U8.to_i64 (Shared.read_with (fn rb => Buf.get_u8 rb (I64.add base (I64.mul 3i64 step))) raw) in
    let px : PngRgba := { r := u8_of r, g := u8_of g, b := u8_of b, a := u8_of a } in
    Result.ok px

/// The pixel at `(x, y)` of `raw`.
def pixel_of (raw : Shared (Buf U8)) (h : PngHeader) (plte : PngSpan) (trns : PngSpan)
    (y : I64) (x : I64) : Result String PngRgba :=
    let row : I64 := I64.add (I64.mul y (I64.add (png_row_bytes h) 1i64)) 1i64 in
    let ct : I64 := h.color_type in
    if I64.beq ct 0i64
    then gray_px raw row x h.bit_depth trns
    else if I64.beq ct 2i64
    then rgb_px raw row x h.bit_depth trns
    else if I64.beq ct 3i64
    then palette_px raw row x h.bit_depth plte trns
    else if I64.beq ct 4i64
    then gray_alpha_px raw row x h.bit_depth
    else if I64.beq ct 6i64
    then rgba_px raw row x h.bit_depth
    else Result.err "unsupported color type"

/// Write one RGBA pixel into `out` at byte offset `idx`, returning the buffer.
/// Writes thread the owned buffer (`set_u8_own`); a write through a `Shared`
/// view is untypeable, so the owned buffer flows through the expand loop and
/// is wrapped in `Shared.of` only at the public boundary.
def write_px (out : Buf U8) (idx : I64) (p : PngRgba) : Buf U8 :=
    let o1 := Buf.set_u8_own out idx p.r in
    let o2 := Buf.set_u8_own o1 (I64.add idx 1i64) p.g in
    let o3 := Buf.set_u8_own o2 (I64.add idx 2i64) p.b in
    Buf.set_u8_own o3 (I64.add idx 3i64) p.a

#[partial]
def expand_cols (out : Buf U8) (raw : Shared (Buf U8)) (h : PngHeader)
    (plte : PngSpan) (trns : PngSpan) (y : I64) (x : I64)
    : IO (Result String (Buf U8)) :=
    if I64.lt (I64.sub h.width 1i64) x
    then IO.pure (Result.ok out)
    else
        match pixel_of raw h plte trns y x {
            Result.err e => IO.pure (Result.err e),
            Result.ok px => do {
                let idx : I64 := I64.mul (I64.add (I64.mul y h.width) x) 4i64;
                let out2 := write_px out idx px;
                expand_cols out2 raw h plte trns y (I64.add x 1i64)
            },
        }

#[partial]
def expand_rows (out : Buf U8) (raw : Shared (Buf U8)) (h : PngHeader)
    (plte : PngSpan) (trns : PngSpan) (y : I64) : IO (Result String (Buf U8)) :=
    if I64.lt (I64.sub h.height 1i64) y
    then IO.pure (Result.ok out)
    else do {
        let r <- expand_cols out raw h plte trns y 0i64;
        match r {
            Result.err e => IO.pure (Result.err e),
            Result.ok out2 => expand_rows out2 raw h plte trns (I64.add y 1i64),
        }
    }

/// Expand `raw` (unfiltered scanlines) into a fresh RGBA8 buffer.
pub def expand (raw : Shared (Buf U8)) (h : PngHeader) (plte : Option InputBytes) (trns : Option InputBytes)
    : IO (Result String (Shared (Buf U8))) := do {
    let fallback : InputBytes := InputBytes.of_buf raw;
    let plte_s : PngSpan := span_of plte fallback;
    let trns_s : PngSpan := span_of trns fallback;
    let n : I64 := I64.mul (I64.mul h.width h.height) 4i64;
    let out_b <- Buf.new_u8 n;
    let r <- expand_rows out_b raw h plte_s trns_s 0i64;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok out => IO.pure (Result.ok (Shared.of out)),
    }
}
