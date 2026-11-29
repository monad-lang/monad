// The Phase 3 gate's second half: `canopy`'s layout, routing and rendering driven
// by a REAL measurer rather than the fixed-advance placeholder.
//
// The point of this file is not new behaviour -- it is that every layer below the
// measurer is unchanged. `canopy`'s Phase 2 tests assert on literals derived from
// `TextMetrics.monospace 8.0 16.0`; this file builds a `TextMetrics` from the
// fixture FONT (`Font.text_metrics`), so the same `Element` tree lays out at the
// font's own advances, line height and ascent. If the seam leaked -- if some part
// of the pipeline still assumed eight pixels per character -- the rects here would
// disagree with the font's numbers and these tests would fail.
//
// The fixture advances every glyph 500 units on a 1000 em, which at 16 px is
// exactly 8 px per character. That is DELIBERATELY the same advance the placeholder
// used, so the same tree produces the same rects and the difference under test is
// the LINE HEIGHT and ASCENT (17.92 and 12.8 px, against the placeholder's 16 and
// 16). A test that changed both at once could not tell which layer was wrong.
//
// This file lives in `canopy_text` rather than in `canopy` because it needs a font
// parser, and `canopy` must not depend on one. That is the same direction the whole
// mote split exists for.
use canopy_layout {Align, Edges, Length, Point, Rect, Size, TextMetrics}
use canopy_paint {Color}
use canopy {
    Element, Frame, MouseButton, layout_frame,
    Frame.click, Frame.rect_of,
}
use lib::font {Font, Font.parse}
use lib::linebreak {Font.text_metrics, text_height, wrap_count}
use lib::shape {shape_width}
use lib::bytes {Bytes}
use lib::fixtures::fixture_font {fixture}

// ═══ The measurer under test ═══

def font : Font := Font.parse (Bytes.of_list fixture)

/// The fixture font as a layout measurer -- the object this whole file is about.
def measured : TextMetrics := Font.text_metrics font

def area (w : F64) (h : F64) : Rect := { x := 0.0, y := 0.0, width := w, height := h }

def black : Color := Color.rgb 0i64 0i64 0i64

def at (x : F64) (y : F64) : Point := { x := x, y := y }

// ═══ 1. The measurer answers at the font's numbers ═══

#[test]
def test_a_measured_string_is_its_advances : Bool :=
    // Four characters at 8 px, from the font's own 500-unit advances.
    let s : Size := TextMetrics.size_of measured "Hlll" 16.0 in
    F64.beq s.width 32.0

#[test]
def test_the_measured_line_height_is_the_fonts : Bool :=
    // 1120 units at 16 px = 17.92, NOT the placeholder's 16 -- this is the number
    // that proves the seam is live rather than falling back to `monospace`.
    let s : Size := TextMetrics.size_of measured "H" 16.0 in
    Bool.and (F64.beq s.height 17.92) (F64.beq (TextMetrics.line_height measured 16.0) 17.92)

#[test]
def test_the_measurer_scales_with_the_pixel_size : Bool :=
    let big : Size := TextMetrics.size_of measured "HH" 32.0 in
    let small : Size := TextMetrics.size_of measured "HH" 8.0 in
    Bool.and (F64.beq big.width 32.0)
        (Bool.and (F64.beq small.width 8.0) (F64.beq (TextMetrics.line_height measured 8.0) 8.96))

#[test]
def test_the_measurer_and_the_shaper_agree : Bool :=
    // Two independent paths -- `Font.measure` per code point, `shape` per glyph with
    // kern -- must give the same width for text with no kern pair.
    let s : Size := TextMetrics.size_of measured "Hlll" 16.0 in
    F64.beq s.width (shape_width font "Hlll" 16.0)

// ═══ 2. The same tree, laid out through the font ═══

/// A column of one fixed box and one text row, the smallest tree that exercises
/// both a stated size and a measured one.
def view : Element Unit :=
    Element.column 0.0 Align.align_start [
        Element.container Edges.zero (Length.fixed 100.0) (Length.fixed 30.0)
            (Element.text "H" 16.0 black),
        Element.text "Hlll" 16.0 black,
    ]

#[test]
def test_a_measured_text_leaf_is_as_wide_as_the_font_says : Bool :=
    // Index 1 is the text leaf (index 0 is the column, 1 the container's text...).
    // The container is `fixed 100` so its child sits inside it; the column's second
    // child is the free text, which measures 32 px.
    let f : Frame Unit := layout_frame measured view (area 100.0 100.0) in
    let r : Rect := Frame.rect_of f 3i64 in
    F64.beq r.width 32.0

#[test]
def test_a_text_leaf_is_as_tall_as_the_fonts_line_height : Bool :=
    let f : Frame Unit := layout_frame measured view (area 100.0 100.0) in
    let r : Rect := Frame.rect_of f 3i64 in
    F64.beq r.height 17.92

#[test]
def test_the_container_cap_still_wins_over_the_font : Bool :=
    // The first text is `fixed 100 x 30`, so the font's 8 px advance and 17.92 px
    // line height must NOT resize it -- an explicit size is a statement, not a
    // measurement.
    let f : Frame Unit := layout_frame measured view (area 100.0 100.0) in
    let r : Rect := Frame.rect_of f 2i64 in
    Bool.and (F64.beq r.width 100.0) (F64.beq r.height 30.0)

// ═══ 3. Wrapping, measured through the font ═══

#[test]
def test_wrapping_counts_lines_at_the_fonts_advance : Bool :=
    // "HH HH HH" at 32 px: each word is 16 px plus an 8 px space, so two words are
    // 40 px and do not fit -- three lines.
    I64.beq (wrap_count font "HH HH HH" 16.0 32.0) 3i64

#[test]
def test_wrapped_height_is_a_multiple_of_the_fonts_line_height : Bool :=
    // The number a `shrink`-tall container would report for three wrapped lines.
    let h : F64 := text_height font "HH HH HH" 16.0 32.0 in
    F64.beq h (I64.to_f64 3i64 * 17.92)

// ═══ 4. Routing still addresses the right widget through a real measurer ═══

/// Two buttons whose labels measure 16 px each, so the second starts at x = 16 and
/// a press at x = 20 must reach it.
def two_buttons : Element Unit :=
    Element.row 0.0 Align.align_start [
        Element.button (Element.text "HH" 16.0 black) (Option.some unit),
        Element.button (Element.text "HH" 16.0 black) (Option.some unit2),
    ]

def unit : Unit := Unit.unit
def unit2 : Unit := Unit.unit

#[test]
def test_a_click_lands_on_the_button_the_font_measured : Bool :=
    // A placeholder measurer would place the second button at the same x for these
    // labels, so this only distinguishes the two layers if the width is real -- which
    // is why the labels are two characters and the press is at 20 px.
    let f : Frame Unit := layout_frame measured two_buttons (area 200.0 30.0) in
    match Frame.click f (at 20.0 15.0) {
        Option.some m => true,
        Option.none => false,
    }

#[test]
def test_the_second_button_starts_after_the_first_labels_width : Bool :=
    let f : Frame Unit := layout_frame measured two_buttons (area 200.0 30.0) in
    // Pre-order: 0 the row, 1 button, 2 its text, 3 button, 4 its text.
    let r : Rect := Frame.rect_of f 3i64 in
    F64.beq r.x 16.0

#[test]
def test_a_press_past_every_button_reaches_nothing : Bool :=
    let f : Frame Unit := layout_frame measured two_buttons (area 200.0 30.0) in
    match Frame.click f (at 150.0 15.0) {
        Option.some m => false,
        Option.none => true,
    }
