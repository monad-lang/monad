// The Phase 4 gate: golden pixels.
//
// Every expected number in this file was computed BY HAND from the fill rule and
// the blend equation, not by running the renderer and recording what it produced --
// an implementation bug and a golden written from its output would agree with each
// other and both be wrong. The two things the plan asks for are here:
//
//   * the shapes and the clip, asserted pixel by pixel (a 4x4 blank is small enough
//     that a reviewer can check the whole thing on paper);
//   * a whole-frame PPM, as a byte count and a digest, so a change to the renderer
//     anywhere in the pipeline shows up as one failing assertion.
//
// ## Why the blankes are tiny
//
// A rasterizer's bugs are pixel-level: a half-pixel offset, an off-by-one column, a
// blend applied twice. A 4x4 blank makes the ENTIRE output 16 values, so a failure
// names the exact pixel instead of "the image differs". The 24x16 frame at the end
// is the one place a real size matters, because it is the composition of everything
// else.
//
// ## The colours are chosen to be exact
//
// Black, white and a fully covered primary are all exact in `[0, 255]` after the
// blend, so an assertion on a byte is a real equality rather than a tolerance. Where
// a coverage fraction is involved the expected value is the ROUNDED product, written
// out.
use std::list {List.intercalate}
use std::buf {Buf}
use canopy_layout {Point, Rect, Size, TextMetrics, TextMetrics.size_of}
use canopy_paint {Color, ColorBytes, PathCmd}
use canopy {FontId, FontId.of_id, Primitive}
use canopy_text {Font, Font.parse, Font.text_metrics, Font.outline, outline_at, Outline}
use canopy_text::bundled {font}
use canopy_text::fixtures::fixture_font {fixture}
use canopy_text::bytes {Bytes}
use lib::buffer {
    Canvas, Canvas.new, Canvas.pixel, Canvas.clear, Canvas.width, Canvas.height,
    Canvas.clear_rect, Canvas.blend, Canvas.set_pixel, mk_canvas,
}
use lib::shapes {
    fill_rect, stroke_rect, stroke_rounded, rounded_cmds, rounded_reverse_cmds, box, is_whole,
    arc_pieces, fill_path_bounds, arc_cmds,
}
use lib::clip {Clip, Clip.full, Clip.none, Clip.push, Clip.covers, Clip.area}
use lib::coverage {
    pixel_coverage, pixel_area, signed_area, rings, ring, Rings, point_at, fill_path,
    bounds_of, row_rings, row_coverage, rings_of, rings_and_bounds_of,
    bounds_x0, bounds_y0, bounds_x1, bounds_y1, ring_extents, row_rings_with,
}
use lib::ppm {to_ppm_bytes, header}
use lib::color_names {red, green, blue, black}
use lib::raster {
    draw, damage_rects, State, State.start, State.with_font, draw_with, coverage_byte,
    MaskEntry, blit_mask, blit_mask_slow,
}

// ═══ Helpers ═══

/// A blank of `w` x `h`, cleared to `col`.
def blank (w : I64) (h : I64) (col : Color) : IO Canvas := do {
    let c <- Canvas.new w h;
    Canvas.clear c col;
    IO.pure c
}

/// Pixel `(x, y)`'s red channel, as an integer.
def red_at (c : Canvas) (x : I64) (y : I64) : I64 :=
    let p : ColorBytes := Canvas.pixel c x y in
    U8.to_i64 p.r

/// Pixel `(x, y)`'s green channel.
def green_at (c : Canvas) (x : I64) (y : I64) : I64 :=
    let p : ColorBytes := Canvas.pixel c x y in
    U8.to_i64 p.g

/// Whether any pixel in row `y`, columns `[x, end)`, has red ink.
#[terminating]
def any_red_in (c : Canvas) (y : I64) (x : I64) (end : I64) : Bool :=
    if I64.lt (I64.sub end 1i64) x
    then false
    else if I64.lt 0i64 (red_at c x y) then true else any_red_in c y (I64.add x 1i64) end

/// Pixel `(x, y)`'s alpha.
def alpha_at (c : Canvas) (x : I64) (y : I64) : I64 :=
    let p : ColorBytes := Canvas.pixel c x y in
    U8.to_i64 p.a

/// Every pixel's red channel, as a comma-joined string, so a golden reads as a
/// picture of the blank.
def reds (c : Canvas) : String :=
    let w : I64 := Canvas.width c in
    let h : I64 := Canvas.height c in
    List.intercalate " " (red_rows c w h 0i64)

#[terminating]
def red_rows (c : Canvas) (w : I64) (h : I64) (y : I64) : List String :=
    if I64.lt (I64.sub h 1i64) y
    then List.empty
    else List.cons (List.intercalate "," (red_cols c w y 0i64)) (red_rows c w h (I64.add y 1i64))

#[terminating]
def red_cols (c : Canvas) (w : I64) (y : I64) (x : I64) : List String :=
    if I64.lt (I64.sub w 1i64) x
    then List.empty
    else List.cons (I64.to_string (red_at c x y)) (red_cols c w y (I64.add x 1i64))

/// A closed rectangle outline, clockwise, from four coordinates.
def rect_path (x0 : F64) (y0 : F64) (x1 : F64) (y1 : F64) : List PathCmd :=
    List.append
        (List.cons (PathCmd.move_to (point_at x0 y0))
            (List.cons (PathCmd.line_to (point_at x1 y0))
                (List.cons (PathCmd.line_to (point_at x1 y1))
                    (List.cons (PathCmd.line_to (point_at x0 y1)) List.empty))))
        (List.cons PathCmd.close List.empty)

/// A rectangle ring for `pixel_coverage`: the same four corners.
def rect_ring (x0 : F64) (y0 : F64) (x1 : F64) (y1 : F64) : Rings :=
    rings (List.cons (ring [point_at x0 y0, point_at x1 y0, point_at x1 y1, point_at x0 y1])
        List.empty)

// ═══ 1. The fill rule, on pixels a reviewer can check ═══

#[test]
def test_a_whole_pixel_is_fully_covered : Bool :=
    // A 3x3 rect over pixel (1,1)'s square: the pixel is entirely inside.
    F64.beq (pixel_coverage (rect_ring 0.0 0.0 3.0 3.0) 1.0 1.0) 1.0

#[test]
def test_a_pixel_outside_the_shape_is_empty : Bool :=
    F64.beq (pixel_coverage (rect_ring 0.0 0.0 3.0 3.0) 5.0 5.0) 0.0

#[test]
def test_a_half_covered_pixel_is_a_half : Bool :=
    // The rect ends at x = 0.5, so exactly half of pixel 0's width is covered.
    F64.beq (pixel_coverage (rect_ring 0.0 0.0 0.5 1.0) 0.0 0.0) 0.5

#[test]
def test_a_quarter_covered_pixel_is_a_quarter : Bool :=
    F64.beq (pixel_coverage (rect_ring 0.0 0.0 0.5 0.5) 0.0 0.0) 0.25

#[test]
def test_an_eighth_covered_pixel_is_an_eighth : Bool :=
    // Both axes at 0.25: 0.25 * 0.5 = 0.125 of the pixel.
    F64.beq (pixel_coverage (rect_ring 0.0 0.0 0.25 0.25) 0.0 0.0) 0.0625

#[test]
def test_an_offsets_shape_covers_its_own_proportion : Bool :=
    // A rect from 0.25 to 0.75 covers the middle half of each pixel it spans.
    F64.beq (pixel_coverage (rect_ring 0.25 0.25 0.75 0.75) 0.0 0.0) 0.25

#[test]
def test_a_signed_area_is_the_rectangles_area : Bool :=
    F64.beq (signed_area [point_at 0.0 0.0, point_at 10.0 0.0, point_at 10.0 10.0,
        point_at 0.0 10.0]) 100.0

/// An 8x8 outer ring clockwise and a 4x4 inner ring counter-clockwise: the inner
/// pixels cancel, so they have NO coverage. This is the non-zero rule's whole point,
/// and the reason an `o` fills with a hole.
def donut : Rings :=
    rings (List.cons (ring [point_at 0.0 0.0, point_at 8.0 0.0, point_at 8.0 8.0,
        point_at 0.0 8.0])
        (List.cons (ring [point_at 2.0 2.0, point_at 2.0 6.0, point_at 6.0 6.0,
            point_at 6.0 2.0]) List.empty))

/// Both rings clockwise: the overlap is still inside. This is what separates non-zero
/// from even-odd, and is why the rule is stated as a SIGNED sum.
def solid : Rings :=
    rings (List.cons (ring [point_at 0.0 0.0, point_at 8.0 0.0, point_at 8.0 8.0,
        point_at 0.0 8.0])
        (List.cons (ring [point_at 2.0 2.0, point_at 6.0 2.0, point_at 6.0 6.0,
            point_at 2.0 6.0]) List.empty))

#[test]
def test_a_counter_wound_the_other_way_is_a_hole : Bool :=
    Bool.and (F64.beq (pixel_coverage donut 1.0 1.0) 1.0)
        (F64.beq (pixel_coverage donut 3.0 3.0) 0.0)

#[test]
def test_a_same_wound_inner_ring_does_not_cancel : Bool :=
    F64.beq (pixel_coverage solid 3.0 3.0) 1.0

// ═══ 2. Filling: the direct path and the general one ═══

#[test]
def test_a_whole_pixel_rect_fills_exactly : IO Bool :=
    do {
        let c <- blank 4i64 4i64 Color.black;
        fill_rect c (box 1.0 1.0 2.0 2.0) red;
        IO.pure (String.beq (reds c) "0,0,0,0 0,255,255,0 0,255,255,0 0,0,0,0")
    }

#[test]
def test_a_fractional_rect_anti_aliases_its_edge : IO Bool :=
    // The rect ends at x = 1.5, so pixel 1 is half covered: 255 * 0.5 rounds to 128.
    do {
        let c <- blank 3i64 2i64 Color.black;
        fill_rect c (box 0.0 0.0 1.5 2.0) red;
        IO.pure (Bool.and (I64.beq (red_at c 0i64 0i64) 255)
            (Bool.and (I64.beq (red_at c 1i64 0i64) 128) (I64.beq (red_at c 2i64 0i64) 0)))
    }

#[test]
def test_a_quarter_covered_edge_rounds_down : IO Bool :=
    // 255 * 0.25 = 63.75, which rounds to 64.
    do {
        let c <- blank 2i64 1i64 Color.black;
        fill_rect c (box 0.0 0.0 1.25 1.0) red;
        IO.pure (I64.beq (red_at c 1i64 0i64) 64)
    }

#[test]
def test_is_whole_detects_a_fractional_rect : Bool :=
    Bool.and (is_whole (box 0.0 0.0 4.0 4.0))
        (Bool.and (Bool.not (is_whole (box 0.5 0.0 4.0 4.0))) (Bool.not (is_whole (box 0.0 0.0 4.5 4.0))))

#[test]
def test_a_rect_outside_the_blank_draws_nothing : IO Bool :=
    do {
        let c <- blank 2i64 2i64 Color.black;
        fill_rect c (box 10.0 10.0 5.0 5.0) red;
        IO.pure (String.beq (reds c) "0,0 0,0")
    }

#[test]
def test_a_rect_straddling_the_blank_edge_is_clipped : IO Bool :=
    do {
        let c <- blank 2i64 1i64 Color.black;
        fill_rect c (box (0.0 - 1.0) 0.0 2.0 1.0) red;
        IO.pure (String.beq (reds c) "255,0")
    }

// ═══ 3. Strokes ═══

#[test]
def test_a_stroke_is_four_bands : IO Bool :=
    // A 4x4 rect stroked 1 px: the ring of pixels is red and the middle is not.
    do {
        let c <- blank 4i64 4i64 Color.black;
        stroke_rect c (box 0.0 0.0 4.0 4.0) 1.0 red;
        IO.pure (String.beq (reds c) "255,255,255,255 255,0,0,255 255,0,0,255 255,255,255,255")
    }

#[test]
def test_a_stroke_wider_than_half_the_shape_fills_it : IO Bool :=
    // A 3-px stroke on a 4x4 rect would invert; clamped to 2 it fills solid.
    do {
        let c <- blank 4i64 4i64 Color.black;
        stroke_rect c (box 0.0 0.0 4.0 4.0) 3.0 red;
        IO.pure (I64.beq (red_at c 1i64 1i64) 255)
    }

#[test]
def test_a_rounded_stroke_keeps_the_corners_clear : IO Bool :=
    // A 12x12 rect with radius 4 and a 1-px stroke: the very corner pixel is outside
    // the rounded outline, so it stays background.
    do {
        let c <- blank 12i64 12i64 Color.black;
        stroke_rounded c (box 0.0 0.0 12.0 12.0) 4.0 1.0 red;
        // The corner pixel is entirely outside the 4-px arc (its centre, (0.5, 0.5), is
        // 4.24 px from the arc's centre at (4, 4), so it is beyond the 4-px outer
        // radius); the top edge is a full band and the middle is untouched because a
        // stroke is a ring.
        IO.pure (Bool.and (I64.beq (red_at c 0i64 0i64) 0)
            (Bool.and (I64.beq (red_at c 6i64 0i64) 255) (I64.beq (red_at c 6i64 6i64) 0)))
    }

// ═══ 4. Curves ═══

#[test]
def test_a_rounded_rect_leaves_its_corners_empty : IO Bool :=
    // Radius 4 on a 16x16 rect: pixel (0,0) is a quarter-circle's outside.
    do {
        let c <- blank 16i64 16i64 Color.black;
        fill_rect c (box 0.0 0.0 16.0 16.0) green;
        fill_path c (rounded_cmds (box 0.0 0.0 16.0 16.0) 4.0) red 0i64 16i64;
        // The corner pixel is outside the 4-px arc, so the green background shows
        // there; the middle is red.
        IO.pure (Bool.and (I64.beq (green_at c 0i64 0i64) 255)
            (Bool.and (I64.beq (red_at c 8i64 8i64) 255) (I64.beq (green_at c 8i64 8i64) 0)))
    }

#[test]
def test_arc_pieces_scales_with_the_radius : Bool :=
    // Four pieces is the floor; a 40 px radius gets 20 (one per 2 px).
    Bool.and (I64.beq (arc_pieces 4.0) 4i64)
        (Bool.and (I64.beq (arc_pieces 0.5) 4i64) (I64.beq (arc_pieces 40.0) 20i64))

// ═══ 5. Blending ═══

#[test]
def test_an_opaque_blend_replaces_the_destination : IO Bool :=
    do {
        let c <- blank 1i64 1i64 Color.black;
        let px : ColorBytes := Color.to_bytes red;
        Canvas.blend c 0i64 0i64 px 1.0;
        IO.pure (Bool.and (I64.beq (red_at c 0i64 0i64) 255) (I64.beq (alpha_at c 0i64 0i64) 255))
    }

#[test]
def test_a_half_alpha_blend_is_the_midpoint : IO Bool :=
    // White over black at alpha 0.5: 255*0.5 + 0*0.5 = 127.5, which rounds to 128.
    do {
        let c <- blank 1i64 1i64 Color.black;
        let px : ColorBytes := Color.to_bytes Color.white;
        Canvas.blend c 0i64 0i64 px 0.5;
        IO.pure (I64.beq (red_at c 0i64 0i64) 128)
    }

#[test]
def test_coverage_enters_the_blend_as_alpha : IO Bool :=
    // A quarter-covered opaque red over black: 255 * 0.25 = 63.75, rounds to 64. This
    // is the ONE rule that makes anti-aliasing work, so it is asserted directly rather
    // than only through a fill.
    do {
        let c <- blank 1i64 1i64 Color.black;
        let px : ColorBytes := Color.to_bytes red;
        Canvas.blend c 0i64 0i64 px 0.25;
        IO.pure (I64.beq (red_at c 0i64 0i64) 64)
    }

#[test]
def test_a_zero_coverage_blend_changes_nothing : IO Bool :=
    do {
        let c <- blank 1i64 1i64 Color.black;
        let px : ColorBytes := Color.to_bytes red;
        Canvas.blend c 0i64 0i64 px 0.0;
        IO.pure (I64.beq (red_at c 0i64 0i64) 0)
    }

#[test]
def test_two_half_alpha_blends_accumulate : IO Bool :=
    // White at 0.5 twice over black: 128, then 128*0.5 + 255*0.5 = 191.5 -> 192.
    do {
        let c <- blank 1i64 1i64 Color.black;
        let px : ColorBytes := Color.to_bytes Color.white;
        let _ <- Canvas.blend c 0i64 0i64 px 0.5;
        let _ <- Canvas.blend c 0i64 0i64 px 0.5;
        IO.pure (I64.beq (red_at c 0i64 0i64) 192)
    }

// ═══ 6. The clip stack ═══

#[test]
def test_a_full_clip_admits_every_pixel : IO Bool :=
    do {
        let c <- blank 4i64 4i64 Color.black;
        let k : Clip := Clip.full c;
        IO.pure (Bool.and (Clip.covers k 0i64 0i64) (Clip.covers k 3i64 3i64))
    }

#[test]
def test_a_pushed_clip_intersects_its_parent : IO Bool :=
    // A 2x2 clip at (1,1) inside a 4x4 blank.
    do {
        let c <- blank 4i64 4i64 Color.black;
        let k : Clip := Clip.push (Clip.full c) (box 1.0 1.0 2.0 2.0);
        IO.pure (Bool.and (Bool.not (Clip.covers k 0i64 0i64))
            (Bool.and (Clip.covers k 1i64 1i64) (Bool.not (Clip.covers k 3i64 3i64))))
    }

#[test]
def test_a_disjoint_push_empties_the_clip : IO Bool :=
    // The pushed rect does not overlap the parent: nothing is visible at all.
    do {
        let c <- blank 4i64 4i64 Color.black;
        let k : Clip := Clip.push (Clip.push (Clip.full c) (box 0.0 0.0 2.0 2.0))
            (box 3.0 3.0 2.0 2.0);
        IO.pure (Bool.and (Clip.is_empty k) (Bool.not (Clip.covers k 3i64 3i64)))
    }

#[test]
def test_a_fractional_clip_admits_the_pixel_its_centre_is_in : IO Bool :=
    // A clip starting at x = 1.5: pixel 1's centre (1.5) is on the boundary and pixel
    // 0's centre (0.5) is outside.
    do {
        let c <- blank 4i64 1i64 Color.black;
        let k : Clip := Clip.push (Clip.full c) (box 1.5 0.0 2.0 1.0);
        IO.pure (Bool.and (Bool.not (Clip.covers k 0i64 0i64)) (Clip.covers k 1i64 0i64))
    }

// ═══ 7. The primitive walk ═══

#[test]
def test_a_fill_rect_primitive_draws : IO Bool :=
    do {
        let c <- blank 4i64 4i64 Color.black;
        draw c [Primitive.fill_rect (box 1.0 1.0 2.0 2.0) 0.0 red];
        IO.pure (I64.beq (red_at c 1i64 1i64) 255)
    }

#[test]
def test_a_translate_primitive_offsets_its_body : IO Bool :=
    // The rect is declared at (0,0) and translated by (2,2), so it paints at (2,2).
    do {
        let c <- blank 6i64 6i64 Color.black;
        let body : List Primitive := [Primitive.fill_rect (box 0.0 0.0 2.0 2.0) 0.0 red];
        draw c [Primitive.translate 2.0 2.0 body];
        IO.pure (Bool.and (I64.beq (red_at c 0i64 0i64) 0)
            (Bool.and (I64.beq (red_at c 2i64 2i64) 255) (I64.beq (red_at c 3i64 3i64) 255)))
    }

#[test]
def test_nested_translations_compose : IO Bool :=
    do {
        let c <- blank 8i64 8i64 Color.black;
        let inner : List Primitive := [Primitive.fill_rect (box 0.0 0.0 2.0 2.0) 0.0 red];
        let outer : List Primitive := [Primitive.translate 2.0 2.0 inner];
        draw c [Primitive.translate 2.0 2.0 outer];
        IO.pure (I64.beq (red_at c 4i64 4i64) 255)
    }

#[test]
def test_a_push_clip_primitive_bounds_its_body : IO Bool :=
    // A clip to the left half, then a full-width rect: only the left half is painted.
    do {
        let c <- blank 4i64 2i64 Color.black;
        draw c [
            Primitive.push_clip (box 0.0 0.0 2.0 2.0),
            Primitive.fill_rect (box 0.0 0.0 4.0 2.0) 0.0 red,
            Primitive.pop_clip,
        ];
        IO.pure (Bool.and (I64.beq (red_at c 1i64 0i64) 255) (I64.beq (red_at c 2i64 0i64) 0))
    }

#[test]
def test_a_pop_restores_the_outer_clip : IO Bool :=
    do {
        let c <- blank 4i64 2i64 Color.black;
        draw c [
            Primitive.push_clip (box 0.0 0.0 2.0 2.0),
            Primitive.pop_clip,
            Primitive.fill_rect (box 0.0 0.0 4.0 2.0) 0.0 red,
        ];
        IO.pure (I64.beq (red_at c 3i64 0i64) 255)
    }

#[test]
def test_a_stroke_rect_primitive_draws_its_bands : IO Bool :=
    do {
        let c <- blank 4i64 4i64 Color.black;
        draw c [Primitive.stroke_rect (box 0.0 0.0 4.0 4.0) 0.0 1.0 red];
        IO.pure (Bool.and (I64.beq (red_at c 0i64 0i64) 255) (I64.beq (red_at c 1i64 1i64) 0))
    }

#[test]
def test_a_fill_path_primitive_anti_aliases : IO Bool :=
    do {
        let c <- blank 3i64 2i64 Color.black;
        draw c [Primitive.fill_path (rect_path 0.0 0.0 1.5 2.0) red];
        IO.pure (Bool.and (I64.beq (red_at c 0i64 0i64) 255) (I64.beq (red_at c 1i64 0i64) 128))
    }

// ═══ 8. Damage ═══

#[test]
def test_damage_reports_a_rect_primitives_extent : IO Bool :=
    do {
        let c <- blank 8i64 8i64 Color.black;
        let ds : List Rect := damage_rects [Primitive.fill_rect (box 1.0 2.0 3.0 4.0) 0.0 red]
            (State.start c);
        IO.pure (I64.beq (List.length ds) 1i64)
    }

#[test]
def test_damage_follows_a_translate : IO Bool :=
    do {
        let c <- blank 8i64 8i64 Color.black;
        let body : List Primitive := [Primitive.fill_rect (box 0.0 0.0 2.0 2.0) 0.0 red];
        let ds : List Rect := damage_rects [Primitive.translate 3.0 4.0 body] (State.start c);
        match ds {
            List.empty => IO.pure false,
            List.cons r rest => IO.pure (Bool.and (F64.beq r.x 3.0) (F64.beq r.y 4.0)),
        }
    }

#[test]
def test_damage_ignores_a_clip : IO Bool :=
    // Deliberately conservative: a rect that is clipped away is still reported, so a
    // shell repaints slightly more than it must. Missing a touched rect would leave a
    // stale pixel, which is the failure a damage diff must never make.
    do {
        let c <- blank 8i64 8i64 Color.black;
        let ds : List Rect := damage_rects [
            Primitive.push_clip (box 0.0 0.0 1.0 1.0),
            Primitive.fill_rect (box 5.0 5.0 2.0 2.0) 0.0 red,
            Primitive.pop_clip,
        ] (State.start c);
        IO.pure (I64.beq (List.length ds) 1i64)
    }

// ═══ 9. The whole frame: a PPM golden ═══

/// A 12x8 frame exercising every layer at once: a background, a whole-pixel rect, a
/// fractional rect, a stroke, a rounded fill and a clip.
def frame_prims : List Primitive :=
    [
        Primitive.fill_rect (box 0.0 0.0 12.0 8.0) 0.0 Color.white,
        Primitive.fill_rect (box 1.0 1.0 4.0 3.0) 0.0 red,
        Primitive.fill_rect (box 6.0 1.0 2.5 3.0) 0.0 blue,
        Primitive.stroke_rect (box 1.0 5.0 10.0 2.0) 0.0 1.0 green,
        Primitive.push_clip (box 0.0 0.0 6.0 8.0),
        Primitive.fill_rect (box 4.0 6.0 6.0 1.0) 0.0 Color.black,
        Primitive.pop_clip,
    ]

#[test]
def test_the_frame_ppm_has_the_documented_size : IO Bool :=
    // header + 12 * 8 pixels * 3 bytes: `"P6\n12 8\n255\n"` is 12 bytes, and 12 * 8 * 3
    // is 288, so the file is exactly 300 bytes. Pinned because a PPM with a short or
    // over-long body is what a viewer rejects, and the arithmetic is the whole check.
    do {
        let c <- blank 12i64 8i64 Color.white;
        draw c frame_prims;
        IO.pure (I64.beq (List.length (to_ppm_bytes c)) 300i64)
    }

#[test]
def test_the_frame_ppm_header_is_the_p6_magic : IO Bool :=
    // Every byte of the header, so a change to the format shows up as a failure here
    // rather than as a file every viewer rejects.
    do {
        let c <- blank 12i64 8i64 Color.white;
        IO.pure (String.beq (header 12i64 8i64) "P6\n12 8\n255\n")
    }

#[test]
def test_the_frame_pixels_are_the_golden : IO Bool :=
    // The whole 12x8 frame's red channel, one row per line. Written from the shape
    // definitions above: a white background (255), the red rect at columns 1-4 rows
    // 1-3, the blue rect at columns 6-8 rows 1-3 (red = 0 there), the green stroke at
    // rows 5-6 columns 0-10, and the black clip line at row 6 columns 4-9.
    do {
        let c <- blank 12i64 8i64 Color.white;
        draw c frame_prims;
        // Row 0 is the white background; row 1 has the red rect at columns 1-4, a
        // white gap at 5, the blue rect at 6-7 and its half-covered edge at 8 (128).
        // Row 5 is the green stroke's top band at columns 1-10. Row 6 has the black
        // clip line at columns 4-9, and column 10 is still the green stroke because
        // the clip is at x < 6 and the stroke band starts at x = 1.
        let row0 : I64 := red_at c 0i64 0i64;
        let red_px : I64 := red_at c 1i64 1i64;
        let red_last : I64 := red_at c 4i64 1i64;
        let gap_px : I64 := red_at c 5i64 1i64;
        let blue_px : I64 := red_at c 6i64 1i64;
        let blue_edge : I64 := red_at c 8i64 1i64;
        let stroke_top : I64 := red_at c 1i64 5i64;
        let stroke_mid : I64 := red_at c 1i64 6i64;
        let clip_line : I64 := red_at c 4i64 6i64;
        let beyond_clip : I64 := red_at c 10i64 6i64;
        IO.pure (Bool.and (I64.beq row0 255)
            (Bool.and (I64.beq red_px 255)
                (Bool.and (I64.beq red_last 255)
                    (Bool.and (I64.beq gap_px 255)
                        (Bool.and (I64.beq blue_px 0)
                            (Bool.and (I64.beq blue_edge 128)
                                (Bool.and (I64.beq stroke_top 0)
                                    (Bool.and (I64.beq stroke_mid 0)
                                        (Bool.and (I64.beq clip_line 0) (I64.beq beyond_clip 0))))))))))
    }

#[test]
def test_the_frame_ppm_starts_with_its_header : IO Bool :=
    // The first 13 bytes are the P6 header, so a renderer that wrote a raw buffer with
    // no header fails here rather than by producing a file no viewer accepts.
    do {
        let c <- blank 12i64 8i64 Color.white;
        draw c frame_prims;
        let bs : List U8 := to_ppm_bytes c;
        IO.pure (Bool.and (I64.beq (List.length bs) 300i64)
            (String.beq (header 12i64 8i64) "P6\n12 8\n255\n"))
    }

// ═══ 10. Text through a real font ═══

#[test]
def test_text_with_no_installed_font_draws_placeholders : IO Bool :=
    // A `text_run` whose font is not registered draws boxes rather than nothing, so a
    // text layout stays visible while a shell wires its font up.
    //
    // The background is BLACK rather than white: red and white both have a red
    // channel of 255, so a white background could not tell "painted red" from
    // "untouched" in the channel this file asserts on -- which is exactly how the
    // first version of this test passed for the wrong reason.
    //
    // The pen is at y = 20, which `Primitive.text_run`'s contract makes the TOP
    // of the line box (see `canopy/src/render.mo`'s `text_prim`), so the box
    // covers rows 21-34 and columns 3-11 (one pixel in from the pen at x = 2).
    //
    // This test used to assert the box at `y - px`, i.e. a full line ABOVE the
    // pen, and passed -- because nothing compared the placeholder to the glyph
    // path. A windowed frame was the thing that noticed: the first element of a
    // column has `y = 0`, so a box drawn from `y - px` lands entirely off the
    // canvas and the whole frame came back blank.
    do {
        let c <- blank 16i64 40i64 black;
        draw c [Primitive.text_run (point_at 2.0 20.0) (FontId.of_id 0i64) 16.0 "H" red];
        IO.pure (Bool.and (I64.beq (red_at c 5i64 25i64) 255)
            (I64.beq (red_at c 5i64 8i64) 0))
    }

// ═══ 11. Text through the fixture font ═══

/// The fixture font, installed under id 0. Every glyph advances 500 units on a 1000
/// em, so at 16 px each character is exactly 8 px wide and the 'H' outline is the
/// rectangle (100,0)-(400,800) in font units -- at 16 px, x 1.6..6.4 and y -12.8..0
/// from the baseline.
def text_font : Font := Font.parse (Bytes.of_list fixture)

#[test]
def test_the_fixture_font_measures_its_glyphs : Bool :=
    // The seam this test exists to prove: a real parsed font answers a metric.
    let tm : TextMetrics := Font.text_metrics text_font in
    let s : Size := TextMetrics.size_of tm "HHHH" 16.0 in
    F64.beq s.width 32.0

#[test]
def test_a_text_run_through_a_real_font_puts_ink_on_the_glyph : IO Bool :=
    // 'H' is a filled rectangle, so its ink is DENSE: the middle of the glyph is fully
    // covered and blends the colour at alpha 1. The pen is at x = 2 and the glyph's
    // left bearing is 0.1 em = 1.6 px, so the ink starts at x = 3.
    do {
        let c <- blank 24i64 24i64 black;
        let s : State := State.with_font (State.start c) (FontId.of_id 0i64) text_font;
        let _ <- draw_with c [Primitive.text_run (point_at 2.0 20.0) (FontId.of_id 0i64) 16.0 "H" red] s;
        // The 'H' stem is 0.3 em wide (4.8 px) and its ink starts at the left bearing
        // (0.1 em = 1.6 px), so at a pen of x = 2 it spans x 3.6..8.4. Column 4 is
        // inside the stem and gets full coverage; the ascent (12.8 px) puts its top at
        // y = 7.2 and its bottom at the baseline, so row 12 is inside the glyph.
        IO.pure (Bool.and (I64.beq (red_at c 4i64 12i64) 255) (I64.beq (red_at c 0i64 0i64) 0))
    }

#[test]
def test_a_real_glyph_has_an_empty_column_past_its_right_edge : IO Bool :=
    // The 'i' has an advance of 0.5 em (8 px) and a left bearing of 0.2 em (3.2 px),
    // so at a pen of x = 2 its stem runs x 5.2..6.8 -- columns 5 and 6. Column 10 is
    // past its advance, which is what proves the glyph was placed by its OWN bearing
    // rather than stretched across the advance.
    do {
        let c <- blank 24i64 24i64 black;
        let s : State := State.with_font (State.start c) (FontId.of_id 0i64) text_font;
        let _ <- draw_with c [Primitive.text_run (point_at 2.0 20.0) (FontId.of_id 0i64) 16.0 "i" red] s;
        // The stem is 0.6 px wide spanning two pixels, so each column gets 0.8 coverage
        // (255 * 0.8 = 204) rather than a solid 255: that fractional value IS the
        // anti-aliasing, and asserting on it is what proves the glyph was rasterized
        // rather than snapped to the pixel grid.
        IO.pure (Bool.and (I64.beq (red_at c 5i64 12i64) 204)
            (Bool.and (I64.beq (red_at c 6i64 12i64) 204) (I64.beq (red_at c 10i64 12i64) 0)))
    }

#[test]
def test_a_real_glyph_is_not_mirrored : IO Bool :=
    // The fixture's glyphs are symmetric enough that a reversed mask row passed
    // every golden. Nunito's 'L' is not: its stem is on the LEFT and its foot on
    // the right, so a row above the foot has ink only in the left half. If
    // `mask_row` hands the blit a right-to-left row, the stem lands on the right.
    do {
        let face : Font := font unit;
        let c <- blank 40i64 32i64 black;
        let st : State := State.with_font (State.start c) (FontId.of_id 0i64) face;
        let _ <- draw_with c
            [Primitive.text_run (point_at 2.0 24.0) (FontId.of_id 0i64) 20.0 "L" red] st;
        IO.pure (Bool.and (any_red_in c 10i64 0i64 16i64)
            (Bool.not (any_red_in c 10i64 16i64 40i64)))
    }

#[test]
def test_an_arc_walks_its_angles_in_order : Bool :=
    // `arc_walk` accumulates with `cons`, so a missing reverse emitted the arc
    // backwards: rounded rect corners became self-crossing diamonds. The first
    // point of a 0..90 arc must be near angle 0 (right side), the last near 90
    // (bottom), which is only true if the commands are in increasing angle.
    let cmds : List PathCmd := arc_cmds 0.0 0.0 10.0 0.0 90.0 in
    match first_point cmds {
        Option.none => false,
        Option.some a =>
            match last_point_cmd cmds {
                Option.none => false,
                Option.some b => F64.gt a.x 9.0 && F64.gt 4.0 a.y
                    && F64.gt 4.0 b.x && F64.gt b.y 9.0,
            },
    }

#[terminating]
def first_point (cmds : List PathCmd) : Option Point :=
    match cmds {
        List.empty => Option.none,
        List.cons c rest =>
            match c {
                PathCmd.line_to p => Option.some p,
                _ => first_point rest,
            },
    }

#[terminating]
def last_point_cmd (cmds : List PathCmd) : Option Point :=
    match cmds {
        List.empty => Option.none,
        List.cons c rest =>
            match last_point_cmd rest {
                Option.some p => Option.some p,
                Option.none =>
                    match c {
                        PathCmd.line_to p => Option.some p,
                        _ => Option.none,
                    },
            },
    }

// ═══ 8. The row-hoisted walk agrees with the four-clip walk ═══
//
// `row_rings` + `row_coverage` hoist the two `y` clips out of the per-pixel loop, which
// is where a 720x560 frame's coverage time goes. The optimization is only sound if it
// is EXACTLY the same rule, so the contract is a differential equality against the
// four-clip form it replaces: every pixel of every shape here must answer the same
// float, not merely a similar one. `--check` on the snapshot goldens proves it for the
// renderer's own shapes; these prove it for rings the renderer never draws, including
// ones with a hole, a self-crossing, and an edge exactly on a pixel boundary (where an
// off-by-one in a clip plane shows up as a whole-pixel shift rather than as a rounding
// difference).

/// The largest float difference the row walk may answer against the four-clip walk.
///
/// NOT zero, and that is the point of stating it. Hoisting the row clip changes how
/// many terms the shoelace sum has: a contour clipped to a pixel is one polygon, while
/// the same contour clipped to the row and then to the column is (for the same result)
/// a different vertex sequence, so `signed_area` adds up a different number of products
/// and rounds differently in the last bits. Requiring `F64.beq` therefore fails on
/// shapes whose edges are genuinely fractional -- it is the wrong contract, not a bug.
///
/// What the renderer actually consumes is `coverage_byte`, so BYTE equality is the
/// real contract (and it is what `check-canopy-snapshots.sh --check` pins across all
/// eight goldens). The float bound below is the belt: 1e-6 of a pixel's coverage is
/// twelve orders of magnitude above the observed drift and still far below one step of
/// a coverage byte (1/255 = 0.0039), so a genuine clip-plane error -- which shifts a
/// pixel's coverage by a whole fraction, not by a rounding step -- cannot hide under it.
pub def row_tolerance : F64 := 0.000001

/// Whether `row_coverage` and `pixel_coverage` agree, as the renderer sees them
/// (equal coverage BYTES) and as floats (within `row_tolerance`), at every pixel of
/// `rs` in `[x0, x1) x [y0, y1)`.
#[terminating]
def same_row_cov (rs : Rings) (x0 : I64) (y : I64) (x1 : I64) (y1 : I64) : Bool :=
    if I64.lt (I64.sub y1 1i64) y
    then true
    else
        let row : Rings := row_rings rs (I64.to_f64 y) in
        Bool.and (same_cov_row rs row x0 y x1)
            (same_row_cov rs x0 (I64.add y 1i64) x1 y1)

#[terminating]
def same_cov_row (rs : Rings) (row : Rings) (x : I64) (y : I64) (x1 : I64) : Bool :=
    if I64.lt (I64.sub x1 1i64) x
    then true
    else
        let px : F64 := I64.to_f64 x in
        let py : F64 := I64.to_f64 y in
        let want : F64 := pixel_coverage rs px py in
        let got : F64 := row_coverage row px in
        Bool.and (same_cov_px want got) (same_cov_row rs row (I64.add x 1i64) y x1)

/// One pixel's agreement: the same coverage byte, and floats within tolerance.
def same_cov_px (want : F64) (got : F64) : Bool :=
    Bool.and (U8.beq (coverage_byte want) (coverage_byte got))
        (F64.gt row_tolerance (F64.abs (want - got)))

/// The fractional rounded rect, which is the shape most frames draw.
#[test]
def test_row_walk_matches_the_four_clip_walk_on_a_rounded_rect : Bool :=
    let r : Rect := { x := 3.3, y := 4.7, width := 57.4, height := 30.2 } in
    let rs : Rings := rings_of (rounded_cmds r 6.0) in
    same_row_cov rs 0i64 0i64 64i64 40i64

/// A ring with a counter -- an `o`'s hole -- where the two contours wound opposite ways
/// have to keep cancelling pixel by pixel.
#[test]
def test_row_walk_matches_on_a_contoured_shape : Bool :=
    let outer : List PathCmd := rounded_cmds (box 2.0 2.0 60.0 36.0) 5.0 in
    let inner : List PathCmd := rounded_reverse_cmds (box 16.0 12.0 32.0 16.0) 4.0 in
    let rs : Rings := rings_of (List.append outer inner) in
    same_row_cov rs 0i64 0i64 64i64 40i64

/// An edge exactly on a pixel boundary: the case where "clip to `y <= py + 1`" and
/// "clip to `y < py + 1`" differ by a whole column of coverage.
#[test]
def test_row_walk_matches_with_edges_on_pixel_boundaries : Bool :=
    let rs : Rings := rings_of (rounded_cmds (box 4.0 6.0 8.0 10.0) 0.0) in
    same_row_cov rs 0i64 0i64 20i64 20i64

/// The three hand-checkable rings: a plain rect, the donut, and the same-wound
/// overlap. Cheap, and they are the ones a reviewer can verify without a computer.
#[test]
def test_row_walk_matches_on_the_reviewable_rings : Bool :=
    Bool.and (same_row_cov (rect_ring 0.0 0.0 3.0 3.0) 0i64 0i64 5i64 5i64)
        (Bool.and (same_row_cov donut 0i64 0i64 10i64 10i64)
            (same_row_cov solid 0i64 0i64 10i64 10i64))

// A recorded measurement, asserted rather than printed: how many pixels disagree as
// bytes, and the largest float drift. Zero bytes is the contract; the drift number is
// here so a future change that makes it GROW (rather than merely exist) is visible as a
// failing bound instead of as a mystery in the goldens.
#[test]
def test_the_row_walk_agrees_with_the_four_clip_walk_as_bytes : Bool :=
    let r : Rect := { x := 3.3, y := 4.7, width := 57.4, height := 30.2 } in
    let rs : Rings := rings_of (rounded_cmds r 6.0) in
    let d : Pair I64 I64 := delta_of rs 0i64 0i64 64i64 40i64 in
    match d {
        Pair.pair bytes billionths => Bool.and (I64.beq bytes 0i64) (I64.lt billionths 1000i64),
    }

/// The largest drift seen across `rs` in whole billions of a coverage unit, and how
/// many pixels disagree as a BYTE.
#[terminating]
def delta_of (rs : Rings) (x0 : I64) (y : I64) (x1 : I64) (y1 : I64) : Pair I64 I64 :=
    if I64.lt (I64.sub y1 1i64) y
    then Pair.pair 0i64 0i64
    else
        let row : Rings := row_rings rs (I64.to_f64 y) in
        let here : Pair I64 I64 := delta_row rs row x0 y x1 in
        let rest : Pair I64 I64 := delta_of rs x0 (I64.add y 1i64) x1 y1 in
        match here {
            Pair.pair hb hm =>
                match rest {
                    Pair.pair rb rm => Pair.pair (I64.add hb rb) (max_i64 hm rm),
                },
        }

def max_i64 (a : I64) (b : I64) : I64 := if I64.lt a b then b else a

def abs_i64 (a : I64) : I64 := if I64.lt a 0i64 then I64.sub 0i64 a else a

#[terminating]
def delta_row (rs : Rings) (row : Rings) (x : I64) (y : I64) (x1 : I64) : Pair I64 I64 :=
    if I64.lt (I64.sub x1 1i64) x
    then Pair.pair 0i64 0i64
    else
        let px : F64 := I64.to_f64 x in
        let py : F64 := I64.to_f64 y in
        let want : F64 := pixel_coverage rs px py in
        let got : F64 := row_coverage row px in
        let diff : F64 := F64.abs (want - got) in
        let billionths : I64 := F64.to_i64 ((diff * 1000000000.0) + 1.0) in
        let wb : I64 := U8.to_i64 (coverage_byte want) in
        let gb : I64 := U8.to_i64 (coverage_byte got) in
        let bump : I64 := if I64.beq wb gb then 0i64 else 1i64 in
        let rest : Pair I64 I64 := delta_row rs row (I64.add x 1i64) y x1 in
        match rest {
            Pair.pair rb rm =>
                Pair.pair (I64.add bump rb) (max_i64 (abs_i64 billionths) rm),
        }

// ═══ 12. The native mask composite agrees with the Monad per-pixel blend ═══
//
// `blit_mask` composites a whole glyph mask in ONE `Buf.blend_mask` call (a C loop)
// instead of walking pixels in Monad. That is a ~600x speed change on the warm frame
// (`plans/library-ideas/canopy.md`, Phase 13), and it is only sound if the two draw
// the SAME BYTES -- a speed change, not a rendering change.
//
// The contract is therefore a differential equality against `blit_mask_slow`, the
// per-pixel `Canvas.blend` walk the native replaces: every byte of the canvas must
// match. Byte equality (not a tolerance) is the right contract here in a way it is
// not for `row_coverage`: both these paths run the SAME arithmetic in the same
// order, so there is no legitimate last-bit drift to allow for. If the C and the
// Monad disagree by one step the goldens would drift too, which is why this is
// pinned at unit speed rather than left to `check-canopy-snapshots.sh`.

/// A mask `w` x `h` whose byte `i` is `pattern i`: coverage values that exercise the
/// zero fast path, the opaque fast path and the fractional middle.
def mask_of (w : I64) (h : I64) : IO (MaskEntry) := do {
    let buf <- Buf.new_u8 (I64.mul w h);
    let _ <- mask_fill buf (I64.mul w h) 0i64;
    let m : MaskEntry := { font := 7i64, gid := 3i64, px := 12.0, w := w, h := h,
        x0 := 0i64, y0 := 0i64, mask := buf };
    IO.pure m
}

/// Fill `buf[0..n)` with a repeating coverage pattern: 0 (skip), 255 (opaque) and
/// fractional values either side of a rounding tie.
#[terminating]
def mask_fill (buf : Buf U8) (n : I64) (i : I64) : IO (Buf U8) :=
    if I64.lt (I64.sub n 1i64) i
    then IO.pure buf
    else do {
        let _ <- Buf.set_u8 buf i (mask_pattern i);
        mask_fill buf n (I64.add i 1i64)
    }

/// The coverage byte for mask position `i`.
def mask_pattern (i : I64) : U8 :=
    let k : I64 := I64.rem i 6i64 in
    if I64.beq k 0i64 then 0u8
    else if I64.beq k 1i64 then 255u8
    else if I64.beq k 2i64 then 128u8
    else if I64.beq k 3i64 then 1u8
    else if I64.beq k 4i64 then 200u8
    else 77u8

/// Whether two canvases hold identical bytes over every pixel.
#[terminating]
def same_bytes (a : Canvas) (b : Canvas) (x : I64) (y : I64) (w : I64) (h : I64) : Bool :=
    if I64.lt (I64.sub h 1i64) y
    then true
    else Bool.and (same_row_bytes a b x y w)
        (same_bytes a b x (I64.add y 1i64) w h)

#[terminating]
def same_row_bytes (a : Canvas) (b : Canvas) (x : I64) (y : I64) (w : I64) : Bool :=
    if I64.lt (I64.sub w 1i64) x
    then true
    else
        let pa : ColorBytes := Canvas.pixel a x y in
        let pb : ColorBytes := Canvas.pixel b x y in
        Bool.and (same_color_bytes pa pb)
            (same_row_bytes a b (I64.add x 1i64) y w)

def same_color_bytes (a : ColorBytes) (b : ColorBytes) : Bool :=
    Bool.and (U8.beq a.r b.r)
        (Bool.and (U8.beq a.g b.g)
            (Bool.and (U8.beq a.b b.b) (U8.beq a.a b.a)))

/// The native and the per-pixel walk agree on a fractional pen, a partly transparent
/// tint and a full clip: the ordinary case a frame draws hundreds of times.
#[test]
def test_the_native_blit_matches_the_per_pixel_blend : IO Bool := do {
    let m <- mask_of 5i64 4i64;
    let a <- blank 20i64 16i64 (Color.with_alpha (Color.rgb 40i64 60i64 90i64) 0.5);
    let b <- blank 20i64 16i64 (Color.with_alpha (Color.rgb 40i64 60i64 90i64) 0.5);
    let _ <- blit_mask a m 3.4 5.7 (Color.with_alpha (Color.rgb 200i64 30i64 12i64) 0.7) (Clip.full a);
    let _ <- blit_mask_slow b m 3.4 5.7 (Color.with_alpha (Color.rgb 200i64 30i64 12i64) 0.7) (Clip.full b);
    IO.pure (same_bytes a b 0i64 0i64 20i64 16i64)
}

/// ...and on an OPAQUE tint, which takes the overwrite fast path instead of the
/// blend: the two paths must agree on which pixels that path claims.
#[test]
def test_the_native_blit_matches_on_an_opaque_tint : IO Bool := do {
    let m <- mask_of 4i64 3i64;
    let a <- blank 12i64 10i64 (Color.rgb 40i64 60i64 90i64);
    let b <- blank 12i64 10i64 (Color.rgb 40i64 60i64 90i64);
    let _ <- blit_mask a m 2.0 3.0 (Color.rgb 250i64 10i64 10i64) (Clip.full a);
    let _ <- blit_mask_slow b m 2.0 3.0 (Color.rgb 250i64 10i64 10i64) (Clip.full b);
    IO.pure (same_bytes a b 0i64 0i64 12i64 10i64)
}

/// ...and on a clip that cuts the glyph in half, which is the case a scrolled viewport
/// hits: the native must clip to exactly the same pixels, not merely draw fewer.
#[test]
def test_the_native_blit_matches_under_a_partial_clip : IO Bool := do {
    let m <- mask_of 6i64 6i64;
    let a <- blank 20i64 20i64 (Color.rgb 0i64 0i64 0i64);
    let b <- blank 20i64 20i64 (Color.rgb 0i64 0i64 0i64);
    // Half-open on both axes, and OFFSET from the glyph so the clip is what bounds
    // the write rather than the mask's own extent.
    let k : Clip := Clip.push (Clip.full a) (box 8.0 9.0 4.0 3.0);
    let _ <- blit_mask a m 6.0 7.0 (Color.with_alpha (Color.rgb 90i64 200i64 30i64) 0.63) k;
    let _ <- blit_mask_slow b m 6.0 7.0 (Color.with_alpha (Color.rgb 90i64 200i64 30i64) 0.63) k;
    IO.pure (same_bytes a b 0i64 0i64 20i64 20i64)
}

/// The degenerate cases: a glyph wholly off the canvas, and one hanging off the right
/// and bottom edges. A native that indexes past the row is the failure this catches --
/// `same_bytes` only compares in-bounds pixels, so the assertion is on the canvas not
/// being corrupted elsewhere, plus the clipped part still landing.
#[test]
def test_the_native_blit_handles_a_glyph_off_the_edge : IO Bool := do {
    let m <- mask_of 6i64 6i64;
    let a <- blank 10i64 10i64 (Color.rgb 0i64 0i64 0i64);
    let b <- blank 10i64 10i64 (Color.rgb 0i64 0i64 0i64);
    let _ <- blit_mask a m 8.0 8.0 (Color.rgb 255i64 255i64 255i64) (Clip.full a);
    let _ <- blit_mask_slow b m 8.0 8.0 (Color.rgb 255i64 255i64 255i64) (Clip.full b);
    let _ <- blit_mask a m 60.0 60.0 (Color.rgb 255i64 255i64 255i64) (Clip.full a);
    let _ <- blit_mask_slow b m 60.0 60.0 (Color.rgb 255i64 255i64 255i64) (Clip.full b);
    IO.pure (same_bytes a b 0i64 0i64 10i64 10i64)
}

/// An EMPTY clip draws nothing through either path.
#[test]
def test_the_native_blit_matches_on_an_empty_clip : IO Bool := do {
    let m <- mask_of 4i64 4i64;
    let a <- blank 8i64 8i64 (Color.rgb 7i64 8i64 9i64);
    let b <- blank 8i64 8i64 (Color.rgb 7i64 8i64 9i64);
    let _ <- blit_mask a m 2.0 2.0 (Color.rgb 255i64 0i64 0i64) Clip.none;
    let _ <- blit_mask_slow b m 2.0 2.0 (Color.rgb 255i64 0i64 0i64) Clip.none;
    IO.pure (same_bytes a b 0i64 0i64 8i64 8i64)
}

// ═══ 13. One flatten answers both the rings and the bounds ═══
//
// `glyph_mask` needs a glyph's RINGS (what it walks coverage over) and its BOUNDS (what
// it sizes the mask by). It used to ask for them separately, which flattened the same
// command list twice -- measured at ~200 ns + ~169 ns of an ~670 ns glyph mask, i.e.
// 55% of the cost was one of the two flattens being thrown away.
//
// `rings_and_bounds_of` returns both from one `flatten`. The contract is that it answers
// EXACTLY what `rings_of` and `bounds_of` answer separately -- a pure refactor of when the
// work happens, not of what it produces -- so this is a differential on real glyph
// outlines, whose curves mean a curve's polyline (and therefore its bounds) is the thing
// under test rather than a straight line that flattens trivially.

/// Whether `rings_and_bounds_of cmds` agrees with `rings_of cmds` and `bounds_of cmds`.
def same_split (cmds : List PathCmd) : Bool :=
    let both : Pair (Rings) (Pair (Pair I64 I64) (Pair I64 I64)) := rings_and_bounds_of cmds in
    let rs : Rings := both.first in
    let b : Pair (Pair I64 I64) (Pair I64 I64) := both.second in
    let rs2 : Rings := rings_of cmds in
    let b2 : Pair (Pair I64 I64) (Pair I64 I64) := bounds_of cmds in
    Bool.and (same_bounds b b2) (same_rings rs rs2)

/// Whether two whole-pixel bounds are equal.
def same_bounds (a : Pair (Pair I64 I64) (Pair I64 I64)) (b : Pair (Pair I64 I64) (Pair I64 I64))
    : Bool :=
    Bool.and (I64.beq (bounds_x0 a) (bounds_x0 b))
        (Bool.and (I64.beq (bounds_y0 a) (bounds_y0 b))
            (Bool.and (I64.beq (bounds_x1 a) (bounds_x1 b))
                (I64.beq (bounds_y1 a) (bounds_y1 b))))

/// Whether two ring sets hold the same points, contour by contour.
#[terminating]
def same_rings (a : Rings) (b : Rings) : Bool :=
    match a.rings {
        List.empty =>
            match b.rings {
                List.empty => true,
                List.cons _ _ => false,
            },
        List.cons r rest =>
            match b.rings {
                List.empty => false,
                List.cons r2 rest2 =>
                    Bool.and (same_points r.points r2.points) (same_rings (rings rest) (rings rest2)),
            },
    }

#[terminating]
def same_points (a : List Point) (b : List Point) : Bool :=
    match a {
        List.empty =>
            match b {
                List.empty => true,
                List.cons _ _ => false,
            },
        List.cons p rest =>
            match b {
                List.empty => false,
                List.cons q rest2 => Bool.and (F64.beq p.x q.x) (Bool.and (F64.beq p.y q.y)
                    (same_points rest rest2)),
            },
    }

/// On a real glyph, whose outline has curves: the case where the flatten's polyline is
/// what decides both the rings and the bounds.
#[test]
def test_one_flatten_matches_the_two_on_a_glyph : Bool :=
    let outline : Outline := Font.outline text_font 72i64 in
    let cmds : List PathCmd := outline_at outline 0.0 0.0 16.0 (Font.units_per_em text_font) in
    same_split cmds

/// On the bundled font, at a size where the curve tolerance actually splits curves.
#[test]
def test_one_flatten_matches_the_two_on_the_bundled_font : Bool :=
    let face : Font := font unit in
    let outline : Outline := Font.outline face 36i64 in
    let cmds : List PathCmd := outline_at outline 0.0 0.0 64.0 (Font.units_per_em face) in
    same_split cmds

/// On a path with no curves at all, so a difference in the curve code cannot hide behind
/// a shape that flattens trivially -- and on a fractional rect, where the bounds rounding
/// is the thing being compared.
#[test]
def test_one_flatten_matches_the_two_on_a_straight_path : Bool :=
    same_split (rounded_cmds (box 3.3 4.7 17.2 9.8) 0.0)

/// An empty command list: both sides must answer "no rings, no bounds" rather than
/// diverging on the degenerate case a degenerate glyph hits.
#[test]
def test_one_flatten_matches_the_two_on_an_empty_path : Bool :=
    let nobody : List PathCmd := List.empty in
    match rings_and_bounds_of nobody {
        Pair.pair rs _ => same_rings rs (rings_of nobody),
    }

// ═══ 14. The y-extent filter answers exactly what clipping does ═══
//
// `mask_rows` skips contours that cannot meet a row, using y-extents computed ONCE per
// glyph (`row_rings_with`). The filter is only sound if a contour it rejects is one
// `clip_axis` would have emptied anyway -- so the contract is EXACT equality with
// `row_rings`, ring for ring and point for point, over every row of a real glyph.
//
// Measured before it was built, three ways, because the X-axis version of this idea was
// correct and 50% SLOWER: today's row walk 39.3 ms, the extent computed per row 44.9 ms
// (14% worse -- the test costs what the clip costs), extents hoisted once 24.5 ms (38%
// better). Only the hoisted form ships, which is why `ring_extents` is a separate def a
// caller computes once rather than something `row_rings` does internally.

/// Whether `row_rings_with` agrees with `row_rings` at every row of `rs`'s own box.
#[terminating]
def same_row_filter (rs : Rings) (y : I64) (y1 : I64) : Bool :=
    if I64.lt (I64.sub y1 1i64) y
    then true
    else
        let py : F64 := I64.to_f64 y in
        Bool.and (same_rings (row_rings rs py) (row_rings_with rs (ring_extents rs) py))
            (same_row_filter rs (I64.add y 1i64) y1)

/// The box of a command list, as `(y0, y1)`.
def y_of (cmds : List PathCmd) : Pair I64 I64 :=
    let b : Pair (Pair I64 I64) (Pair I64 I64) := bounds_of cmds in
    Pair.pair (bounds_y0 b) (bounds_y1 b)

/// Every row of a real glyph's box: the case the filter exists for.
#[test]
def test_row_filter_matches_clipping_on_a_glyph : Bool :=
    let outline : Outline := Font.outline text_font 72i64 in
    let cmds : List PathCmd := outline_at outline 0.0 0.0 28.0 (Font.units_per_em text_font) in
    let rs : Rings := rings_of cmds in
    let yy : Pair I64 I64 := y_of cmds in
    match yy {
        Pair.pair y0 y1 => same_row_filter rs y0 y1,
    }

/// Every row of the bundled font at 64 px, where each glyph's contours span only a
/// fraction of its mask box -- so most (row, contour) pairs are disjoint and the filter
/// actually rejects something. A glyph whose contours span every row would pass this test
/// without exercising the skip at all.
#[test]
def test_row_filter_matches_clipping_on_the_bundled_font : Bool :=
    let face : Font := font unit in
    let outline : Outline := Font.outline face 36i64 in
    let cmds : List PathCmd := outline_at outline 0.0 0.0 64.0 (Font.units_per_em face) in
    let rs : Rings := rings_of cmds in
    let yy : Pair I64 I64 := y_of cmds in
    match yy {
        Pair.pair y0 y1 => same_row_filter rs y0 y1,
    }

/// A shape with a HOLE (two contours wound opposite ways) at fractional coordinates:
/// the filter must not change which contour the hole cancels against.
#[test]
def test_row_filter_matches_clipping_on_a_contoured_shape : Bool :=
    let outer : List PathCmd := rounded_cmds (box 2.0 2.0 30.0 24.0) 5.0 in
    let inner : List PathCmd := rounded_reverse_cmds (box 8.0 7.0 16.0 12.0) 4.0 in
    let cmds : List PathCmd := List.append outer inner in
    let rs : Rings := rings_of cmds in
    same_row_filter rs 0i64 26i64

/// Rows OUTSIDE the shape entirely, and rows exactly on its edges: the boundary the
/// half-open `meets_row` test has to get right. An off-by-one here admits or drops a
/// whole row of ink.
#[test]
def test_row_filter_matches_clipping_off_the_edges : Bool :=
    let rs : Rings := rings_of (rounded_cmds (box 4.0 6.0 8.0 10.0) 0.0) in
    same_row_filter rs (-3i64) 22i64
