/// A parsed font: the tables, read once, and the questions a layout pass asks.
///
/// `Font.parse` is the only entry point a caller needs. Everything it builds is a
/// pure function of the bytes it was handed, so a font parsed on one host answers
/// identically on another -- which is what makes a metric golden a test rather
/// than a snapshot of a platform.
///
/// The struct holds the `Bytes` it came from. That is deliberate: a glyph's
/// outline is decoded on demand from `glyf`, so a font's memory cost is the file
/// plus a few hundred bytes of offsets, not a decoded mesh for every glyph. The
/// cache, when one is needed, belongs to the renderer (`canopy_raster`), which
/// knows the pixel size a decoded outline was valid for.
use canopy_layout {Size, TextMetrics}
use lib::bytes {Bytes}
use lib::cmap {Cmap}
use lib::glyf {Outline, Glyf.glyph_outline}
use lib::kern {Kern}
use lib::metrics {Metrics}
use lib::sfnt {FontKind, Sfnt}

/// A parsed font file.
pub struct Font {
    bytes : Bytes,
    sfnt : Sfnt,
    metrics : Metrics,
    cmap : Cmap,
    kern : Kern,
}

/// Parse `b` as a TrueType/OpenType font. Never fails: a file that is not an sfnt
/// yields a font with no glyphs, every advance 0 and `.notdef` for every code
/// point, which is the same total posture `Sfnt.parse` takes. A caller that wants
/// to reject a bad file asks `Font.kind` first.
pub def Font.parse (b : Bytes) : Font :=
    let s : Sfnt := Sfnt.parse b in
    let m : Metrics := Metrics.parse b s in
    let c : Cmap := Cmap.parse b s m.num_glyphs in
    let k : Kern := Kern.parse b s in
    { bytes := b, sfnt := s, metrics := m, cmap := c, kern := k }

/// Which outline format the file carries.
pub def Font.kind (f : Font) : FontKind := f.sfnt.kind

/// The font's design grid, so a caller can reason in ems.
pub def Font.units_per_em (f : Font) : I64 := f.metrics.units_per_em

/// How many glyphs the font declares.
pub def Font.num_glyphs (f : Font) : I64 := Metrics.glyph_count f.metrics

/// The glyph for `cp`, or `0` (`.notdef`) when the font has no mapping.
pub def Font.glyph (f : Font) (cp : I64) : I64 := Cmap.lookup f.cmap f.bytes cp

/// `gid`'s advance in FONT UNITS -- the exact integer a metric golden pins,
/// before any scaling.
pub def Font.advance_units (f : Font) (gid : I64) : I64 :=
    Metrics.advance f.metrics f.bytes gid

/// `gid`'s advance at `px` pixels.
pub def Font.advance (f : Font) (gid : I64) (px : F64) : F64 :=
    Metrics.scale f.metrics (Font.advance_units f gid) px

/// The kerning adjustment between two adjacent glyphs, in FONT UNITS.
pub def Font.kern_units (f : Font) (left : I64) (right : I64) : I64 :=
    Kern.lookup f.kern f.bytes left right

/// `gid`'s outline, in font units.
pub def Font.outline (f : Font) (gid : I64) : Outline :=
    Glyf.glyph_outline f.bytes f.metrics gid

/// One line's height at `px`: ascender plus descender magnitude plus line gap.
pub def Font.line_height (f : Font) (px : F64) : F64 :=
    Metrics.scale f.metrics (Metrics.line_units f.metrics) px

/// The ascender at `px`, which is the distance from a line's baseline to its
/// top -- what a text baseline offset is derived from.
pub def Font.ascent (f : Font) (px : F64) : F64 :=
    Metrics.scale f.metrics (Metrics.ascender f.metrics) px

/// The descender at `px`, as a POSITIVE distance below the baseline (the table
/// stores it negative).
pub def Font.descent (f : Font) (px : F64) : F64 :=
    Metrics.scale f.metrics (I64.sub 0i64 (Metrics.descender f.metrics)) px

/// `s`'s width at `px`, one line, no kerning.
///
/// This is the function `canopy`'s layout pass calls, and it is why it lives here
/// rather than in `lib::shape`: a `size_of`-shaped question should not build a
/// positioned-glyph list to answer. `shape_width` is the same number through the
/// shaping path, for a caller that already has the run.
pub def Font.measure (f : Font) (s : String) (px : F64) : Size :=
    let w : F64 := measure_run f f.bytes s 0i64 px in
    { width := w, height := Font.line_height f px }

/// Walk `s`'s code points, summing advances. The byte walk is by UTF-8 length, so
/// a multi-byte character is one glyph rather than its bytes' worth of `.notdef`.
#[terminating]
def measure_run (f : Font) (b : Bytes) (s : String) (i : I64) (px : F64) : F64 :=
    if I64.lt (I64.sub (String.length s) 1i64) i
    then 0.0
    else
        let step : Pair I64 I64 := codepoint_at s i in
        match step {
            Pair.pair cp len =>
                let gid : I64 := Font.glyph f cp in
                let adv : F64 := Metrics.scale f.metrics (Font.advance_units f gid) px in
                adv + measure_run f b s (I64.add i len) px,
        }

/// The code point starting at byte `i`, and its UTF-8 length. A byte that is not
/// a valid lead byte decodes as itself with length 1, so a corrupt string still
/// advances rather than looping -- `String.slice`'s own boundary rule uses the
/// same probe.
pub def codepoint_at (s : String) (i : I64) : Pair I64 I64 :=
    let b0 : I64 := byte_at s i in
    if I64.lt b0 128i64
    then Pair.pair b0 1i64
    else if I64.beq (I64.and b0 0xE0i64) 0xC0i64
    then Pair.pair (I64.or (I64.shl (I64.and b0 0x1Fi64) 6i64) (I64.and (byte_at s (I64.add i 1i64)) 0x3Fi64)) 2i64
    else if I64.beq (I64.and b0 0xF0i64) 0xE0i64
    then
        Pair.pair
            (I64.or (I64.or (I64.shl (I64.and b0 0x0Fi64) 12i64)
                (I64.shl (I64.and (byte_at s (I64.add i 1i64)) 0x3Fi64) 6i64))
                (I64.and (byte_at s (I64.add i 2i64)) 0x3Fi64))
            3i64
    else
        Pair.pair
            (I64.or (I64.or (I64.shl (I64.and b0 0x07i64) 18i64)
                (I64.shl (I64.and (byte_at s (I64.add i 1i64)) 0x3Fi64) 12i64))
                (I64.or (I64.shl (I64.and (byte_at s (I64.add i 2i64)) 0x3Fi64) 6i64)
                    (I64.and (byte_at s (I64.add i 3i64)) 0x3Fi64)))
            4i64

/// `s`'s byte at `i`, or 0 past the end.
pub def byte_at (s : String) (i : I64) : I64 :=
    match String.get s i {
        Option.some v => U8.to_i64 v,
        Option.none => 0i64,
    }

/// The bytes this font was parsed from, for a caller that wants to hash or store
/// them (`canopy`'s `FontId` names a font a shell has already parsed).
pub def Font.bytes (f : Font) : Bytes := f.bytes

/// The parsed `Metrics`, for `canopy_raster`'s glyph cache, which needs the
/// design grid to decide a cache key.
pub def Font.metrics_table (f : Font) : Metrics := f.metrics

/// `f` as a `canopy_layout` measurer: the bridge a layout pass holds.
///
/// This is the ONE place `canopy_text` and `canopy` meet without depending on each
/// other. `canopy`'s `TextMetrics` is a pair of functions precisely so a shell can
/// hand it this, and `canopy_text` supplies it without importing an element model
/// -- which is why the seam is a value here rather than a class instance in either
/// mote.
///
/// Both functions are closures over `f` and its byte source, so a `TextMetrics`
/// built once measures at any pixel size and needs no re-parse per call.
pub def Font.text_metrics (f : Font) : TextMetrics :=
    let size : String -> F64 -> Size := fn (s : String) (px : F64) => Font.measure f s px in
    let lh : F64 -> F64 := fn (px : F64) => Font.line_height f px in
    { size_of := size, line_height_of := lh }
