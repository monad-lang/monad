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
use canopy_layout {Size}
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

/// `s`'s width at `px`, one line, WITH the `kern` pair adjustments the renderer's
/// shaper applies.
///
/// This is the function `canopy`'s layout pass calls. It must answer the same
/// width `shape` positions glyphs at, or a kerned run's layout box and its ink
/// disagree -- the first glyph starts at the measured origin but every later one
/// is shifted by a pair the measure pass did not count.
pub def Font.measure (f : Font) (s : String) (px : F64) : Size :=
    let w : F64 := measure_run f f.bytes s 0i64 px (-1i64) in
    { width := w, height := Font.line_height f px }

/// The advance of `s` up to byte `i`, at `px`, with the same kerning as
/// `Font.measure`. `i` must be on a UTF-8 boundary.
pub def Font.prefix_width (f : Font) (s : String) (px : F64) (i : I64) : F64 :=
    let prefix : String := String.slice s 0i64 i in
    let z : Size := Font.measure f prefix px in
    z.width

/// Walk `s`'s code points, summing advances and applying the pair adjustment
/// between `prev` and the current glyph. `prev` is `-1` at the start.
#[terminating]
def measure_run (f : Font) (b : Bytes) (s : String) (i : I64) (px : F64) (prev : I64)
    : F64 :=
    if I64.lt (I64.sub (String.length s) 1i64) i
    then 0.0
    else
        let step : Pair I64 I64 := codepoint_at s i in
        match step {
            Pair.pair cp len =>
                let gid : I64 := Font.glyph f cp in
                let adjust : I64 := if I64.lt prev 0i64 then 0i64 else Font.kern_units f prev gid in
                let adv : F64 := Metrics.scale f.metrics (Font.advance_units f gid) px in
                let kern : F64 := Metrics.scale f.metrics adjust px in
                kern + adv + measure_run f b s (I64.add i len) px gid,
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

// `Font.text_metrics` lives in `linebreak.mo`, not here: it must answer wrapping
// questions with `linebreak.wrap`, and `linebreak` already imports `font`. Declaring
// it here would be a module cycle. The def is still spelled `Font.text_metrics` and
// is re-exported from `canopy_text/lib.mo`, so callers do not notice.
