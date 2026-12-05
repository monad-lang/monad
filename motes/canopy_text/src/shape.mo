/// Shaping: a string into positioned glyphs.
///
/// "Shaping" here is the v1 subset the plan scopes: one glyph per code point,
/// advances from `hmtx`, and `kern` pair adjustments. No ligatures, no contextual
/// forms, no bidi reordering, no mark positioning -- those need `GSUB`/`GPOS` and
/// Arabic/Indic tables, and they arrive in Phase 9 behind HarfBuzz.
///
/// The output shape is deliberately the FULL one rather than a string width,
/// because a renderer needs the positions and because the subset boundary is then
/// invisible to every caller: when HarfBuzz lands, `shape` starts returning
/// different glyph ids and nothing above it changes.
///
/// Positions are in PIXELS, relative to the run's origin. `Shaped.units` keeps the
/// font-unit advances too, so a metric golden can pin exact integers instead of
/// asserting on a float that only looks right at one size.
///
/// Kerning is applied to the LEFT glyph's advance, which is where a `kern` value
/// belongs: `pos[i + 1] = pos[i] + advance(gid[i]) + kern(gid[i], gid[i + 1])`.
/// The last glyph gets no adjustment, so the run's total width is the sum of its
/// advances plus every applied pair.
use lib::bytes {Bytes}
use lib::font {Font, codepoint_at}

/// One shaped glyph: which glyph, and where its origin sits.
pub struct Glyph {
    /// The font's glyph id. `0` is `.notdef`, which a renderer draws as a box.
    gid : I64,
    /// The origin's x offset from the run's start, in pixels.
    x : F64,
    /// The origin's y offset, in pixels. Always `0` in v1 (no vertical layout, no
    /// mark attachment); kept so a caller need not change when it stops being 0.
    y : F64,
    /// The advance in font units, so a golden can assert on an exact integer.
    advance_units : I64,
    /// The advance in pixels.
    advance : F64,
    /// The byte offset in the source string, for a caret or a hit test.
    byte_offset : I64,
}

/// The glyph's id.
pub def Glyph.gid (g : Glyph) : I64 := g.gid

/// The glyph's origin x, relative to the run's start.
pub def Glyph.x (g : Glyph) : F64 := g.x

/// The glyph's advance in pixels.
pub def Glyph.advance (g : Glyph) : F64 := g.advance

/// A shaped run.
pub struct Shaped {
    glyphs : List Glyph,
    /// The run's total advance in pixels.
    width : F64,
    /// The run's total advance in FONT UNITS.
    units : I64,
    /// The baseline-to-top distance at this size, so a caller drawing the run
    /// knows where to put the glyphs.
    ascent : F64,
    /// One line's height at this size.
    line_height : F64,
}

/// The run's glyphs.
pub def Shaped.glyphs (s : Shaped) : List Glyph := s.glyphs

/// The run's total width in pixels.
pub def Shaped.width (s : Shaped) : F64 := s.width

/// The run's total advance in font units.
pub def Shaped.units (s : Shaped) : I64 := s.units

/// The run's ascent in pixels.
pub def Shaped.ascent (s : Shaped) : F64 := s.ascent

/// The run's line height in pixels.
pub def Shaped.line_height (s : Shaped) : F64 := s.line_height

/// Whether two runs carry the same glyphs at the same advances -- what a shaping
/// cache compares, since `Shaped` is a plain value with no `Eq` instance.
pub def Shaped.same (a : Shaped) (b : Shaped) : Bool :=
    Bool.and (F64.beq a.width b.width)
        (Bool.and (F64.beq a.ascent b.ascent) (same_glyphs a.glyphs b.glyphs))

/// Whether two glyph lists are element-wise the same glyph at the same advance.
#[terminating]
def same_glyphs (xs : List Glyph) (ys : List Glyph) : Bool :=
    match xs {
        List.empty => match ys { List.empty => true, List.cons _ _ => false },
        List.cons x rest =>
            match ys {
                List.empty => false,
                List.cons y more =>
                    Bool.and (Bool.and (I64.beq (Glyph.gid x) (Glyph.gid y))
                        (F64.beq (Glyph.x x) (Glyph.x y)))
                        (same_glyphs rest more),
            },
    }

/// Shape `s` at `px`, kerning on.
pub def shape (f : Font) (s : String) (px : F64) : Shaped :=
    shape_go f f.bytes s 0i64 0.0 0i64 List.empty px 0i64

/// Shape `s` with kerning off, for a caller that wants the unkerned sum (a
/// monospace grid, or a test that pins advances without pair adjustments).
pub def shape_plain (f : Font) (s : String) (px : F64) : Shaped :=
    shape_plain_go f f.bytes s 0i64 0.0 0i64 List.empty px

/// Shape one line, returning only its width in pixels. The fast path a layout
/// pass uses when positions are not needed.
///
/// The `let` is required, not stylistic: a projection on a CALL result
/// (`(shape ...).width`) is an infix `.` the bootstrap host's lowering has no entry
/// for, so it reports an unsupported operator rather than a type error.
pub def shape_width (f : Font) (s : String) (px : F64) : F64 :=
    let sh : Shaped := shape f s px in
    sh.width

/// The shaping walk: accumulate glyphs with their x offsets. `prev` is the
/// previous glyph id (`-1` at the start) so a pair can be kerned when the next
/// glyph arrives, and `units` is the running total in font units.
#[terminating]
def shape_go (f : Font) (b : Bytes) (s : String) (i : I64) (x : F64) (units : I64)
    (acc : List Glyph) (px : F64) (prev : I64) : Shaped :=
    if I64.lt (I64.sub (String.length s) 1i64) i
    then finish f acc x units px
    else
        let step : Pair I64 I64 := codepoint_at s i in
        match step {
            Pair.pair cp len =>
                let gid : I64 := Font.glyph f cp in
                // The pair adjustment belongs to the glyph that ENDED just before
                // this one, so it shifts this glyph's origin and the total.
                let adjust : I64 := if I64.lt prev 0i64 then 0i64 else Font.kern_units f prev gid in
                let adv_units : I64 := Font.advance_units f gid in
                let x2 : F64 := x + scaled f adjust px in
                let g : Glyph :=
                    { gid := gid, x := x2, y := 0.0, advance_units := adv_units,
                        advance := scaled f adv_units px, byte_offset := i } in
                shape_go f b s (I64.add i len) (x2 + g.advance)
                    (I64.add (I64.add units adjust) adv_units) (List.cons g acc) px gid,
        }

/// The unkerned walk: the same accumulation with no pair adjustments.
#[terminating]
def shape_plain_go (f : Font) (b : Bytes) (s : String) (i : I64) (x : F64) (units : I64)
    (acc : List Glyph) (px : F64) : Shaped :=
    if I64.lt (I64.sub (String.length s) 1i64) i
    then finish f acc x units px
    else
        let step : Pair I64 I64 := codepoint_at s i in
        match step {
            Pair.pair cp len =>
                let gid : I64 := Font.glyph f cp in
                let adv_units : I64 := Font.advance_units f gid in
                let g : Glyph :=
                    { gid := gid, x := x, y := 0.0, advance_units := adv_units,
                        advance := scaled f adv_units px, byte_offset := i } in
                shape_plain_go f b s (I64.add i len) (x + g.advance)
                    (I64.add units adv_units) (List.cons g acc) px,
        }

/// Turn the reversed accumulator into a `Shaped`, with the run's totals. The
/// width is taken from the SUM of advances rather than from the last glyph's
/// pen position minus its own advance, because a trailing kern adjustment is
/// already folded into `units` and must be part of the run's width.
def finish (f : Font) (acc : List Glyph) (x : F64) (units : I64) (px : F64) : Shaped :=
    { glyphs := List.reverse acc,
        width := x,
        units := units,
        ascent := Font.ascent f px,
        line_height := Font.line_height f px }

/// `units` font units at `px` pixels -- `Metrics.scale` without carrying the table.
pub def scaled (f : Font) (units : I64) (px : F64) : F64 :=
    I64.to_f64 units * px / I64.to_f64 (Font.units_per_em f)
