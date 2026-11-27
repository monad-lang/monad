// `canopy_text`'s outline and shaping goldens: the Phase 3 gate, second half.
//
// The outline expectations come from `fontTools`' `getCoordinates`/`draw` of the
// same bytes, so a mismatch here is a decoder bug rather than a font quirk. The
// composite glyph is the important one: it exercises the component record walk,
// the F2Dot14 identity transform and the offset placement, and it is the case a
// parser that only handles simple glyphs silently drops.
//
// Shaping goldens pin FONT UNITS as integers (`Shaped.units`, each glyph's
// `advance_units`) and pixels only where the division is exact: 500 units at 16 px
// on a 1000 em is 8 px, so a 3-glyph run is 24 px and a kerned pair is 24 - 0.64.
use canopy_layout {Point}
use canopy_paint {PathCmd}
use lib::bytes {Bytes, Bytes.of_list}
use lib::font {Font, Font.parse}
use lib::glyf {Outline, OutlinePoint, Outline.contours, Outline.points}
use lib::shape {
    Glyph, Shaped, Shaped.glyphs, Shaped.line_height, Shaped.units, Shaped.width,
    shape, shape_plain, shape_width,
}
use lib::paths {outline_paths, scale_paths, translate_paths}
use lib::fixtures::fixture_font {fixture}

// ═══ Helpers ═══

def font : Font := Font.parse (Bytes.of_list fixture)

/// The shape a `glyf` point list has, as `(x, y)` pairs, for a compact golden:
/// a rectangle of four on-curve corners is `[(100,0), (400,0), (400,800), (100,800)]`.
pub struct Point2 {
    x : I64,
    y : I64,
}

def pt (x : I64) (y : I64) : Point2 :=
    let p : Point2 := { x := x, y := y } in p

def pairs_of (c : List OutlinePoint) : List Point2 :=
    let _ : List OutlinePoint := c in
    pairs_go c

#[terminating]
def pairs_go (c : List OutlinePoint) : List Point2 :=
    match c {
        List.empty => List.empty,
        List.cons p rest => List.cons (pt p.x p.y) (pairs_go rest),
    }

/// Whether `xs` is exactly the corner list of the rectangle `x`-range `[left,
/// right]` and `y`-range `[bottom, top]`, in the clockwise order a TrueType glyph
/// stores: `(left, bottom)`, `(right, bottom)`, `(right, top)`, `(left, top)`.
///
/// Expressed through `List.get` rather than a nested match, because a match inside
/// a match arm is a shape the checker handles badly.
def corners_are (xs : List Point2) (left : I64) (right : I64) (bottom : I64) (top : I64)
    : Bool :=
    let n : I64 := List.length xs in
    if Bool.not (I64.beq n 4i64)
    then false
    else
        Bool.and (at_corner xs 0i64 left bottom)
            (Bool.and (at_corner xs 1i64 right bottom)
                (Bool.and (at_corner xs 2i64 right top) (at_corner xs 3i64 left top)))

/// Whether point `i` of `xs` is `(x, y)`.
def at_corner (xs : List Point2) (i : I64) (x : I64) (y : I64) : Bool :=
    match List.get i xs {
        Option.some p => Bool.and (I64.beq p.x x) (I64.beq p.y y),
        Option.none => false,
    }

/// The commands' constructor names as a string, so a golden can compare a whole
/// command list without an instance for `PathCmd`. `M`/`L`/`Q`/`C`/`Z`.
def cmd_kinds (cmds : List PathCmd) : String :=
    String.concat_list (map_kinds cmds)

#[terminating]
def map_kinds (cmds : List PathCmd) : List String :=
    match cmds {
        List.empty => List.empty,
        List.cons c rest => List.cons (kind_of c) (map_kinds rest),
    }

def kind_of (c : PathCmd) : String :=
    match c {
        PathCmd.move_to p => "M",
        PathCmd.line_to p => "L",
        PathCmd.quad_to ctrl p => "Q",
        PathCmd.cubic_to c1 c2 p => "C",
        PathCmd.close => "Z",
    }

/// The x of the `n`-th glyph's origin.
def glyph_at (s : Shaped) (n : I64) : Option Glyph :=
    list_get n (Shaped.glyphs s)

def glyph_gid (g : Glyph) : I64 := g.gid
def glyph_x (g : Glyph) : F64 := g.x
def glyph_offset (g : Glyph) : I64 := g.byte_offset
def glyph_adv_units (g : Glyph) : I64 := g.advance_units

#[terminating]
def list_get (n : I64) (xs : List Glyph) : Option Glyph :=
    match xs {
        List.empty => Option.none,
        List.cons x rest => if I64.beq n 0i64 then Option.some x else list_get (I64.sub n 1i64) rest,
    }

// ═══ 1. Simple glyph outlines ═══

#[test]
def test_H_is_a_four_corner_rectangle : Bool :=
    // fontTools: H = [(100,0), (400,0), (400,800), (100,800)].
    match Outline.contours (Font.outline font 2i64) {
        List.empty => false,
        List.cons c rest => corners_are (pairs_of c) 100i64 400i64 0i64 800i64,
    }

#[test]
def test_i_is_a_narrow_rectangle : Bool :=
    match Outline.contours (Font.outline font 3i64) {
        List.empty => false,
        List.cons c rest => corners_are (pairs_of c) 200i64 300i64 0i64 800i64,
    }

#[test]
def test_l_is_a_narrower_rectangle : Bool :=
    match Outline.contours (Font.outline font 4i64) {
        List.empty => false,
        List.cons c rest => corners_are (pairs_of c) 220i64 280i64 0i64 800i64,
    }

#[test]
def test_space_has_no_contours : Bool :=
    // An empty `loca` range is what a blank glyph looks like: no bytes at all, not
    // a glyph with zero contours.
    I64.beq (List.length (Outline.contours (Font.outline font 1i64))) 0i64

#[test]
def test_a_simple_glyph_has_exactly_one_contour : Bool :=
    I64.beq (List.length (Outline.contours (Font.outline font 2i64))) 1i64

#[test]
def test_every_point_of_a_rectangle_is_on_curve : Bool :=
    // The fixture's rectangles are line-only; if the flag decode were inverted every
    // point would come back off-curve and `outline_paths` would emit quads.
    Bool.not (any_off_curve (Outline.points (Font.outline font 2i64)))

#[terminating]
def any_off_curve (ps : List OutlinePoint) : Bool :=
    match ps {
        List.empty => false,
        List.cons p rest => if p.on then any_off_curve rest else true,
    }

// ═══ 2. Composite glyphs ═══

#[test]
def test_composite_glyph_has_both_components : Bool :=
    // "Hi" is H plus i, so two contours: the H's rectangle and the i's, offset.
    I64.beq (List.length (Outline.contours (Font.outline font 5i64))) 2i64

#[test]
def test_composite_keeps_the_base_component_in_place : Bool :=
    match Outline.contours (Font.outline font 5i64) {
        List.empty => false,
        List.cons c rest => corners_are (pairs_of c) 100i64 400i64 0i64 800i64,
    }

#[test]
def test_composite_offsets_the_second_component : Bool :=
    // The i is translated by (100, 800): its own corners are 200..300 x 0..800, so
    // the placed ones are 300..400 x 800..1600.
    match Outline.contours (Font.outline font 5i64) {
        List.empty => false,
        List.cons first_ rest =>
            match rest {
                List.empty => false,
                List.cons second _ => corners_are (pairs_of second) 300i64 400i64 800i64 1600i64,
            },
    }

#[test]
def test_a_composite_reaches_the_glyph_its_cmap_names : Bool :=
    // 'I' maps to the composite, so the font's own lookup path finds it.
    I64.beq (Font.glyph font 0x49i64) 5i64

// ═══ 3. Outlines to path commands ═══

#[test]
def test_a_rectangle_emits_move_line_line_line_close : Bool :=
    // Four on-curve corners: a move to the first, one line per remaining corner,
    // then a close. `segments_go` walks the ring INCLUDING the start point (which
    // closes the contour), so the count is 1 move + 4 lines + 1 close.
    String.beq (cmd_kinds (outline_paths (Font.outline font 2i64))) "MLLLLZ"

#[test]
def test_an_empty_outline_emits_nothing : Bool :=
    String.beq (cmd_kinds (outline_paths (Font.outline font 1i64))) ""

#[test]
def test_a_composite_emits_one_subpath_per_contour : Bool :=
    // Two rectangles: two moves and two closes.
    let kinds : String := cmd_kinds (outline_paths (Font.outline font 5i64)) in
    Bool.and (I64.beq (String.count kinds "M") 2i64) (I64.beq (String.count kinds "Z") 2i64)

#[test]
def test_scaling_maps_1000_units_to_the_pixel_size : Bool :=
    // At 16 px on a 1000 em the factor is 1/62.5, so the H's 400-unit corner is
    // 6.4 px and its 800-unit top is -12.8 (y is flipped: font units count up from
    // the baseline, screen coordinates down from the top).
    let scaled : List PathCmd := scale_paths (outline_paths (Font.outline font 2i64)) 16.0 1000i64 in
    nth_is_line scaled 2i64 6.4 (0.0 - 12.8)

/// Whether command `n` of `cmds` is a `line_to` at `(x, y)`.
def nth_is_line (cmds : List PathCmd) (n : I64) (x : F64) (y : F64) : Bool :=
    match nth_cmd n cmds {
        Option.some c =>
            match c {
                PathCmd.line_to p => Bool.and (F64.beq p.x x) (F64.beq p.y y),
                _ => false,
            },
        Option.none => false,
    }

#[terminating]
def nth_cmd (n : I64) (cmds : List PathCmd) : Option PathCmd :=
    match cmds {
        List.empty => Option.none,
        List.cons c rest => if I64.beq n 0i64 then Option.some c else nth_cmd (I64.sub n 1i64) rest,
    }

#[test]
def test_translating_moves_every_point_by_the_same_offset : Bool :=
    let base : List PathCmd := scale_paths (outline_paths (Font.outline font 2i64)) 16.0 1000i64 in
    let moved : List PathCmd := translate_paths base 10.0 20.0 in
    match nth_cmd 1i64 base {
        Option.some a =>
            match nth_cmd 1i64 moved {
                Option.some b => same_shape_shift a b 10.0 20.0,
                Option.none => false,
            },
        Option.none => false,
    }

/// Two commands of the same kind whose end points differ by `(dx, dy)`.
def same_shape_shift (a : PathCmd) (b : PathCmd) (dx : F64) (dy : F64) : Bool :=
    match PathCmd.end_point a {
        Option.some pa =>
            match PathCmd.end_point b {
                Option.some pb => Bool.and (F64.beq pb.x (pa.x + dx)) (F64.beq pb.y (pa.y + dy)),
                Option.none => false,
            },
        Option.none => false,
    }

// ═══ 4. Shaping: advances and positions ═══

#[test]
def test_an_unkerned_three_glyph_run_is_24px_at_16px : Bool :=
    // 3 * 500 units / 1000 em * 16 px = 24 px, exactly. `Hll` has no kern pairs,
    // which is why this is the plain-sum golden and `Hi` is the kerned one.
    F64.beq (shape_width font "Hll" 16.0) 24.0

#[test]
def test_advances_are_exact_in_font_units : Bool :=
    I64.beq (Shaped.units (shape_plain font "Hll" 16.0)) 1500i64

#[test]
def test_an_empty_run_is_zero_wide : Bool :=
    Bool.and (F64.beq (shape_width font "" 16.0) 0.0) (I64.beq (Shaped.units (shape font "" 16.0)) 0i64)

#[test]
def test_each_glyph_carries_its_byte_offset : Bool :=
    // The offsets let a caret or a hit test map back into the source.
    let s : Shaped := shape font "Hll" 16.0 in
    match glyph_at s 0i64 {
        Option.some g0 =>
            match glyph_at s 2i64 {
                Option.some g2 =>
                    Bool.and (I64.beq (glyph_offset g0) 0i64) (I64.beq (glyph_offset g2) 2i64),
                Option.none => false,
            },
        Option.none => false,
    }

#[test]
def test_glyphs_are_positioned_at_their_pen_advance : Bool :=
    let s : Shaped := shape_plain font "Hll" 16.0 in
    match glyph_at s 1i64 {
        Option.some g1 => F64.beq (glyph_x g1) 8.0,
        Option.none => false,
    }

#[test]
def test_a_kerned_pair_shifts_the_second_glyph_left : Bool :=
    // (H, i) kerns by -40 units = -0.64 px at 16 px, so the second glyph's origin
    // is at 8 - 0.64 rather than 8.
    let kerned : Shaped := shape font "Hi" 16.0 in
    let plain : Shaped := shape_plain font "Hi" 16.0 in
    match glyph_at kerned 1i64 {
        Option.some gk =>
            match glyph_at plain 1i64 {
                Option.some gp => Bool.and (F64.beq (glyph_x gk) 7.36) (F64.beq (glyph_x gp) 8.0),
                Option.none => false,
            },
        Option.none => false,
    }

#[test]
def test_kern_shortens_the_run_width : Bool :=
    // 1000 units - 40 kerned = 960 units = 15.36 px at 16 px.
    Bool.and (F64.beq (shape_width font "Hi" 16.0) 15.36)
        (Bool.and (F64.beq (shape_width font "Hi" 8.0) 7.68) (I64.beq (Shaped.units (shape font "Hi" 16.0)) 960i64))

#[test]
def test_an_unpaired_neighbour_does_not_kern : Bool :=
    // H then l: no pair, so the run is the plain sum.
    F64.beq (shape_width font "Hl" 16.0) 16.0

#[test]
def test_a_run_reports_the_fonts_line_height : Bool :=
    F64.beq (Shaped.line_height (shape font "H" 16.0)) 17.92

#[test]
def test_an_unmapped_character_shapes_as_notdef : Bool :=
    // 'A' is not in the fixture, so it draws .notdef -- and .notdef advances 500,
    // which is why a missing glyph is a visible box rather than a zero-width hole.
    let s : Shaped := shape font "A" 16.0 in
    match glyph_at s 0i64 {
        Option.some g => Bool.and (I64.beq (glyph_gid g) 0i64) (I64.beq (glyph_adv_units g) 500i64),
        Option.none => false,
    }

#[test]
def test_a_multibyte_character_is_one_glyph : Bool :=
    // 'é' is two UTF-8 bytes and unmapped, so it must be ONE .notdef (500 units),
    // not two.
    let s : Shaped := shape_plain font "é" 16.0 in
    Bool.and (I64.beq (List.length (Shaped.glyphs s)) 1i64) (I64.beq (Shaped.units s) 500i64)

#[test]
def test_a_space_advances_without_drawing : Bool :=
    let s : Shaped := shape_plain font " " 16.0 in
    Bool.and (F64.beq (Shaped.width s) 8.0) (I64.beq (List.length (Outline.contours (Font.outline font 1i64))) 0i64)
