/// `head`, `hhea`, `maxp` and `hmtx`: the font-wide numbers and the per-glyph
/// advances.
///
/// The four are one module because they are one concern -- a glyph's advance and
/// the line height it sits on -- and because `hmtx`'s length depends on
/// `hhea`'s `numberOfHMetrics` and `maxp`'s `numGlyphs`. Splitting them would
/// mean three lookups for one advance.
///
/// The only non-obvious rule is `hmtx`'s tail: a font may store fewer
/// `longHorMetric` records than it has glyphs, and the remaining glyphs share
/// the LAST advance while carrying their own left side bearing. That is why
/// `Metrics.advance` reads index `min(gid, num_h_metrics - 1)` rather than
/// `gid`.
use lib::bytes {Bytes}
use lib::sfnt {Sfnt}

/// The numbers `hmtx`/`hhea`/`head`/`maxp` carry, read once per font.
pub struct Metrics {
    /// Units per em: every outline coordinate and every advance is in these, so
    /// a pixel size is `px / units_per_em * units`.
    units_per_em : I64,
    num_glyphs : I64,
    /// `hhea.numberOfHMetrics`: how many `longHorMetric` records `hmtx` starts
    /// with.
    num_h_metrics : I64,
    ascent : I64,
    descent : I64,
    line_gap : I64,
    /// `0` for a short `loca` (`offset / 2`), `1` for a long one (byte offset).
    loc_format : I64,
    hmtx_offset : I64,
    loca_offset : I64,
    glyf_offset : I64,
}

/// Read the four tables. A font missing one of them gets zeros there, which
/// every consumer treats as "no glyphs" rather than as a crash -- the same total
/// posture as `Bytes.at`. `units_per_em` is forced to at least 1 so a division
/// by it is never a division by zero.
pub def Metrics.parse (b : Bytes) (s : Sfnt) : Metrics :=
    let head : I64 := Offset.or_zero (Sfnt.find s "head") in
    let hhea : I64 := Offset.or_zero (Sfnt.find s "hhea") in
    let maxp : I64 := Offset.or_zero (Sfnt.find s "maxp") in
    let upem : I64 := Bytes.u16 b (I64.add head 18i64) in
    { units_per_em := if I64.lt upem 1i64 then 1i64 else upem,
        num_glyphs := Bytes.u16 b (I64.add maxp 4i64),
        num_h_metrics := Bytes.u16 b (I64.add hhea 34i64),
        ascent := Bytes.i16 b (I64.add hhea 4i64),
        descent := Bytes.i16 b (I64.add hhea 6i64),
        line_gap := Bytes.i16 b (I64.add hhea 8i64),
        loc_format := Bytes.i16 b (I64.add head 50i64),
        hmtx_offset := Offset.or_zero (Sfnt.find s "hmtx"),
        loca_offset := Offset.or_zero (Sfnt.find s "loca"),
        glyf_offset := Offset.or_zero (Sfnt.find s "glyf") }

/// The font grid's fields, through accessors rather than a `.` chain at the call
/// site. A dotted projection on a record-typed GLOBAL (`metrics.units_per_em` where
/// `metrics` is a top-level def) is not resolved by the bootstrap host, which reports
/// `unbound variable`; the same chain on a parameter is fine. One accessor per field
/// keeps every call site portable instead of forcing each to bind a local first.
pub def Metrics.upem (m : Metrics) : I64 := m.units_per_em
pub def Metrics.glyph_count (m : Metrics) : I64 := m.num_glyphs
pub def Metrics.h_metric_count (m : Metrics) : I64 := m.num_h_metrics
pub def Metrics.ascender (m : Metrics) : I64 := m.ascent
pub def Metrics.descender (m : Metrics) : I64 := m.descent
pub def Metrics.gap (m : Metrics) : I64 := m.line_gap
pub def Metrics.loca_format (m : Metrics) : I64 := m.loc_format

/// The advance width of glyph `gid`, in font units. The `hmtx` tail rule: past
/// `num_h_metrics` every glyph shares the last advance.
pub def Metrics.advance (m : Metrics) (b : Bytes) (gid : I64) : I64 :=
    let last : I64 := I64.sub m.num_h_metrics 1i64 in
    let i : I64 := if I64.lt last gid then last else gid in
    if I64.lt i 0i64
    then 0i64
    else Bytes.u16 b (I64.add m.hmtx_offset (I64.mul i 4i64))

/// The left side bearing of glyph `gid`, in font units. Past `num_h_metrics` the
/// bearings continue in the tail array, so the offset changes shape -- which is
/// why this is not simply `advance`'s slot plus two.
pub def Metrics.lsb (m : Metrics) (b : Bytes) (gid : I64) : I64 :=
    let last : I64 := I64.sub m.num_h_metrics 1i64 in
    if I64.lt last gid
    then
        let tail : I64 :=
            I64.add m.hmtx_offset
                (I64.add (I64.mul m.num_h_metrics 4i64)
                    (I64.mul (I64.sub gid m.num_h_metrics) 2i64)) in
        Bytes.i16 b tail
    else if I64.lt gid 0i64
    then 0i64
    else Bytes.i16 b (I64.add m.hmtx_offset (I64.add (I64.mul gid 4i64) 2i64))

/// The byte range of glyph `gid` in `glyf`, from `loca`. Both `loca` formats are
/// handled here, so no other module has to know `loc_format` exists.
pub def Metrics.glyph_range (m : Metrics) (b : Bytes) (gid : I64) : Pair I64 I64 :=
    let start : I64 := loca_at m b gid in
    let end_ : I64 := loca_at m b (I64.add gid 1i64) in
    let lo : I64 := if I64.lt end_ start then start else start in
    let hi : I64 := if I64.lt end_ start then start else end_ in
    Pair.pair lo hi

/// The absolute offset `loca[gid]` names. An out-of-range `gid` reads as the
/// table's start, which makes `glyph_range` empty rather than arbitrary.
def loca_at (m : Metrics) (b : Bytes) (gid : I64) : I64 :=
    if Bool.and (I64.lt (0 - 1i64) gid) (I64.lt gid (I64.add m.num_glyphs 1i64))
    then
        if I64.beq m.loc_format 0i64
        then I64.add m.glyf_offset (I64.mul (Bytes.u16 b (I64.add m.loca_offset (I64.mul gid 2i64))) 2i64)
        else I64.add m.glyf_offset (Bytes.u32 b (I64.add m.loca_offset (I64.mul gid 4i64)))
    else m.glyf_offset

/// Ascender plus descender magnitude plus line gap, in font units: the height a
/// line occupies. Descender is negative in `hhea`, so it is SUBTRACTED.
pub def Metrics.line_units (m : Metrics) : I64 :=
    I64.add (I64.sub m.ascent m.descent) m.line_gap

/// `units` font units at `px` pixels.
pub def Metrics.scale (m : Metrics) (units : I64) (px : F64) : F64 :=
    I64.to_f64 units * px / I64.to_f64 m.units_per_em

/// An `Option I64`'s payload, or zero -- the offset convention every table
/// reader here shares.
pub def Offset.or_zero (o : Option I64) : I64 :=
    match o {
        Option.some v => v,
        Option.none => 0i64,
    }
