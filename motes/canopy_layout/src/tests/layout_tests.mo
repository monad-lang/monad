// Golden layout tests: the plan's Phase 1 gate.
//
// Every case builds a `LayoutSpec` by hand, lays it out in a known `Rect`, and
// asserts the exact `Rect` of each child. The expected values are written out
// as literals rather than recomputed, so a change in the solver has to change
// this file too -- which is the point of a golden test.
//
// Float comparisons go through `F64.beq` (exact) rather than a tolerance: the
// arithmetic here is add/subtract/divide of exactly representable values
// (integers and halves), so an exact answer is available and a tolerance would
// only hide a bug. A case that cannot be exact says so where it is written.

use lib::types {
    Align, Axis, Edges, Justify, LayoutNode, LayoutSpec, LayoutStyle, Length, Limits, Point, Rect, Size,
}
use lib::solver {
    allocate_with, flex_share, layout, measure, measured_extent, weight_of,
}

// ═══ Helpers ═══

/// A style with only the fields a case cares about changed from the neutral
/// row: no gap, no padding, no wrapping, `justify: start`, `align: align_start`.
def row : LayoutStyle :=
    { axis := Axis.horizontal, justify := Justify.start, align := Align.align_start,
        gap := 0.0, padding := Edges.zero, wrap := false }

def column : LayoutStyle := { row with axis := Axis.vertical }

def leaf (w : F64) (h : F64) : LayoutSpec :=
    let s : Size := { width := w, height := h } in
    LayoutSpec.leaf s

/// The rect of child `i`, from a laid-out tree.
def child_rect (i : I64) (n : LayoutNode) : Rect :=
    match list_get i n.children {
        Option.some c => c.bounds,
        Option.none => Rect.zero,
    }

#[terminating xs]
def list_get (i : I64) (xs : List LayoutNode) : Option LayoutNode :=
    match xs {
        List.empty => Option.none,
        List.cons x rest => if I64.beq i 0i64 then Option.some x else list_get (i - 1i64) rest,
    }

/// `r == expected`, field by field, because `Rect` has no `Eq` instance.
def rect_is (r : Rect) (x : F64) (y : F64) (w : F64) (h : F64) : Bool :=
    F64.beq r.x x && F64.beq r.y y && F64.beq r.width w && F64.beq r.height h

def size_is (s : Size) (w : F64) (h : F64) : Bool :=
    F64.beq s.width w && F64.beq s.height h

def size_of (w : F64) (h : F64) : Size :=
    let s : Size := { width := w, height := h } in s

// ═══ 1. A row of fixed leaves ═══

#[test]
def test_row_tiles_fixed_children_left_to_right : Bool :=
    // `leaf 30` is `shrink`, so it keeps 30; the flex `fill` child takes the
    // rest. Widths: 30 + 70 = 100.
    let spec : LayoutSpec :=
        LayoutSpec.flex row [leaf 30.0 10.0, LayoutSpec.flex row [leaf 10.0 10.0]] in
    let tree : LayoutNode := layout spec (size_rect 100.0 20.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 30.0 10.0

#[test]
def test_row_with_three_equal_fills : Bool :=
    // Three `flex` children, each `fill`: 300 / 3 = 100 apiece.
    let spec : LayoutSpec :=
        LayoutSpec.flex row [
            LayoutSpec.flex row [leaf 0.0 10.0],
            LayoutSpec.flex row [leaf 0.0 10.0],
            LayoutSpec.flex row [leaf 0.0 10.0],
        ] in
    let tree : LayoutNode := layout spec (size_rect 300.0 10.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 100.0 10.0
    && rect_is (child_rect 1i64 tree) 100.0 0.0 100.0 10.0
    && rect_is (child_rect 2i64 tree) 200.0 0.0 100.0 10.0

def size_rect (w : F64) (h : F64) : Rect := { x := 0.0, y := 0.0, width := w, height := h }

// ═══ 2. A column ═══

#[test]
def test_column_stacks_vertically : Bool :=
    let spec : LayoutSpec :=
        LayoutSpec.flex column [
            LayoutSpec.flex column [leaf 10.0 0.0],
            LayoutSpec.flex column [leaf 10.0 0.0],
        ] in
    let tree : LayoutNode := layout spec (size_rect 10.0 200.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 10.0 100.0
    && rect_is (child_rect 1i64 tree) 0.0 100.0 10.0 100.0

#[test]
def test_column_with_padding_insets_the_content_box : Bool :=
    // Padding 10 on every side of a 100x100 box leaves an 80x80 content box.
    // The child is a `flex`, so it `fill`s the main axis (height 80); the cross
    // axis is its OWN measured width unless `align: stretch` says otherwise,
    // and a flex whose only leaf is 0x0 measures 0 wide -- hence `stretch`
    // here, which is what makes the 80x80 content box visible on both axes.
    let padded : LayoutStyle :=
        { column with padding := Edges.all 10.0, align := Align.stretch } in
    let spec : LayoutSpec := LayoutSpec.flex padded [LayoutSpec.flex column [leaf 0.0 0.0]] in
    let tree : LayoutNode := layout spec (size_rect 100.0 100.0) in
    rect_is tree.bounds 0.0 0.0 100.0 100.0
    && rect_is (child_rect 0i64 tree) 10.0 10.0 80.0 80.0

#[test]
def test_a_non_stretched_child_keeps_its_own_cross_extent : Bool :=
    // The same box under the default `align_start`: the child fills the main
    // axis (80 tall) but keeps its own measured width, and sits at the
    // content box's origin because of the padding.
    let padded : LayoutStyle := { column with padding := Edges.all 10.0 } in
    let spec : LayoutSpec :=
        LayoutSpec.flex padded [LayoutSpec.flex column [leaf 12.0 0.0]] in
    let tree : LayoutNode := layout spec (size_rect 100.0 100.0) in
    rect_is (child_rect 0i64 tree) 10.0 10.0 12.0 80.0

// ═══ 3. Nested fill_portion ═══

#[test]
def test_fill_portion_splits_by_weight : Bool :=
    // `fill_portion 3` takes three parts of a four-part line, so a 400 px
    // leftover splits 100 / 300. `LayoutSpec` expresses flexibility
    // STRUCTURALLY (a `flex` child is a `fill`, see `spec_length`), so the
    // weighted forms are exercised through the distribution primitives
    // themselves rather than through a `LayoutSpec` tree -- a `Length` reaches
    // the solver from a caller that builds one, which is what Canopy's own
    // lowering does once it knows each widget's flex weight.
    F64.beq (flex_share 400.0 1i64 4i64) 100.0
    && F64.beq (flex_share 400.0 3i64 4i64) 300.0
    && F64.beq (allocate_with (Length.fill_portion 3i64) 0.0 400.0 400.0 4i64) 300.0
    && F64.beq (allocate_with (Length.fixed 50.0) 0.0 400.0 400.0 4i64) 50.0
    && I64.beq (weight_of (Length.fill_portion 3i64)) 3i64
    && I64.beq (weight_of Length.fill) 1i64
    && I64.beq (weight_of Length.shrink) 0i64

#[test]
def test_fill_portion_shares_sum_to_the_leftover : Bool :=
    // 100 / 300 and 1 / 3 of the same 400: exact in binary floating point, so
    // the shares sum to the leftover with no remainder to place (the property
    // tui's integer walk gets by giving the remainder to the last child).
    F64.beq (flex_share 400.0 1i64 4i64 + flex_share 400.0 3i64 4i64) 400.0
    && F64.beq (flex_share 300.0 1i64 3i64 + flex_share 300.0 2i64 3i64) 300.0

#[test]
def test_flex_share_of_nothing_is_zero : Bool :=
    // Nobody flexible: the leftover stays with `Justify`.
    F64.beq (flex_share 400.0 3i64 0i64) 0.0

// ═══ 4. Wrapping ═══

#[test]
def test_wrap_starts_a_new_line_when_the_next_child_overflows : Bool :=
    // Four 60-wide shrink leaves in a 150-wide wrapping row: 60 + 60 = 120
    // fits, 120 + 60 = 180 does not, so the first line holds two and the
    // second holds the other two.
    let wrapping : LayoutStyle := { row with wrap := true } in
    let spec : LayoutSpec :=
        LayoutSpec.flex wrapping [leaf 60.0 10.0, leaf 60.0 10.0, leaf 60.0 10.0, leaf 60.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 150.0 100.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 60.0 10.0
    && rect_is (child_rect 1i64 tree) 60.0 0.0 60.0 10.0
    // Second line starts below the first line's 10 px height.
    && rect_is (child_rect 2i64 tree) 0.0 10.0 60.0 10.0
    && rect_is (child_rect 3i64 tree) 60.0 10.0 60.0 10.0

#[test]
def test_wrap_with_gap_advances_the_cross_cursor_by_the_gap : Bool :=
    let wrapping : LayoutStyle := { row with wrap := true, gap := 5.0 } in
    let spec : LayoutSpec :=
        LayoutSpec.flex wrapping [leaf 100.0 10.0, leaf 100.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 100.0) in
    // Each 100-wide child fills the line on its own.
    rect_is (child_rect 0i64 tree) 0.0 0.0 100.0 10.0
    && rect_is (child_rect 1i64 tree) 0.0 15.0 100.0 10.0

// ═══ 5. Shrink ═══

#[test]
def test_shrink_leaf_keeps_its_intrinsic_size : Bool :=
    // One 40x10 leaf in a `start`-justified 100-wide row: 40, not 100.
    let spec : LayoutSpec := LayoutSpec.flex row [leaf 40.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 10.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 40.0 10.0

#[test]
def test_shrink_leaf_is_capped_by_the_container : Bool :=
    // A 300-wide leaf in a 100-wide row cannot push its siblings out: it is
    // capped at the content box, so the row stays inside its bounds.
    let spec : LayoutSpec := LayoutSpec.flex row [leaf 300.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 10.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 100.0 10.0

// ═══ 6. Justify ═══

#[test]
def test_justify_center_centres_the_children : Bool :=
    // Two 20-wide leaves in 100: 40 used, 60 free, 30 of lead.
    let centred : LayoutStyle := { row with justify := Justify.center } in
    let spec : LayoutSpec := LayoutSpec.flex centred [leaf 20.0 10.0, leaf 20.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 10.0) in
    rect_is (child_rect 0i64 tree) 30.0 0.0 20.0 10.0
    && rect_is (child_rect 1i64 tree) 50.0 0.0 20.0 10.0

#[test]
def test_justify_end_pushes_the_children_right : Bool :=
    let end_ : LayoutStyle := { row with justify := Justify.end_ } in
    let spec : LayoutSpec := LayoutSpec.flex end_ [leaf 20.0 10.0, leaf 20.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 10.0) in
    rect_is (child_rect 0i64 tree) 60.0 0.0 20.0 10.0
    && rect_is (child_rect 1i64 tree) 80.0 0.0 20.0 10.0

#[test]
def test_justify_space_between_leaves_no_outer_margins : Bool :=
    // Three 20-wide leaves in 100: 40 free across 2 interior gaps = 20 each.
    let spaced : LayoutStyle := { row with justify := Justify.space_between } in
    let spec : LayoutSpec :=
        LayoutSpec.flex spaced [leaf 20.0 10.0, leaf 20.0 10.0, leaf 20.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 10.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 20.0 10.0
    && rect_is (child_rect 1i64 tree) 40.0 0.0 20.0 10.0
    && rect_is (child_rect 2i64 tree) 80.0 0.0 20.0 10.0

// ═══ 7. Align ═══

#[test]
def test_align_center_centres_on_the_cross_axis : Bool :=
    // A 10-tall leaf in a 40-tall line: 15 px above it.
    let centred : LayoutStyle := { row with align := Align.align_center } in
    let spec : LayoutSpec := LayoutSpec.flex centred [leaf 20.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 40.0) in
    rect_is (child_rect 0i64 tree) 0.0 15.0 20.0 10.0

#[test]
def test_align_end_pins_the_child_to_the_far_edge : Bool :=
    let end_ : LayoutStyle := { row with align := Align.align_end } in
    let spec : LayoutSpec := LayoutSpec.flex end_ [leaf 20.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 40.0) in
    rect_is (child_rect 0i64 tree) 0.0 30.0 20.0 10.0

#[test]
def test_align_stretch_fills_the_cross_axis : Bool :=
    let stretched : LayoutStyle := { row with align := Align.stretch } in
    let spec : LayoutSpec := LayoutSpec.flex stretched [leaf 20.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 40.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 20.0 40.0

// ═══ 8. Gap ═══

#[test]
def test_gap_separates_two_fixed_leaves : Bool :=
    let spaced : LayoutStyle := { row with gap := 10.0 } in
    let spec : LayoutSpec := LayoutSpec.flex spaced [leaf 20.0 10.0, leaf 20.0 10.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 10.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 20.0 10.0
    && rect_is (child_rect 1i64 tree) 30.0 0.0 20.0 10.0

// ═══ 9. Overlay ═══

#[test]
def test_overlay_stacks_children_on_the_same_rect : Bool :=
    let spec : LayoutSpec :=
        LayoutSpec.overlay [leaf 20.0 10.0, leaf 30.0 5.0] in
    let tree : LayoutNode := layout spec (size_rect 100.0 40.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 100.0 40.0
    && rect_is (child_rect 1i64 tree) 0.0 0.0 100.0 40.0

// ═══ 10. Measure ═══

#[test]
def test_measure_a_row_sums_its_children : Bool :=
    // 30 + 20 + one gap of 5 = 55 wide, 10 tall.
    let spaced : LayoutStyle := { row with gap := 5.0 } in
    let spec : LayoutSpec := LayoutSpec.flex spaced [leaf 30.0 10.0, leaf 20.0 10.0] in
    size_is (measure spec Limits.unbounded) 55.0 10.0

#[test]
def test_measure_a_column_takes_the_largest_cross : Bool :=
    let spec : LayoutSpec := LayoutSpec.flex column [leaf 10.0 30.0, leaf 40.0 20.0] in
    size_is (measure spec Limits.unbounded) 40.0 50.0

#[test]
def test_measure_clamps_a_leaf_into_its_limits : Bool :=
    // A 300-wide leaf offered at most 100 reports 100.
    size_is (measure (leaf 300.0 10.0) (Limits.loose { width := 100.0, height := 100.0 }))
        100.0 10.0

#[test]
def test_measure_honours_a_minimum : Bool :=
    // `Limits.exactly` forces both axes.
    size_is (measure (leaf 10.0 10.0) (Limits.exactly { width := 50.0, height := 50.0 }))
        50.0 50.0

#[test]
def test_measure_overlay_takes_the_union : Bool :=
    let spec : LayoutSpec := LayoutSpec.overlay [leaf 20.0 40.0, leaf 50.0 10.0] in
    size_is (measure spec Limits.unbounded) 50.0 40.0

// ═══ 11. Geometry ═══

#[test]
def test_rect_pad_shrinks_and_repositions : Bool :=
    let r : Rect := { x := 10.0, y := 20.0, width := 100.0, height := 50.0 } in
    rect_is (Rect.pad r (Edges.all 5.0)) 15.0 25.0 90.0 40.0

#[test]
def test_rect_pad_cannot_invert_a_rect : Bool :=
    // Padding 100 on a 10x10 rect gives an empty rect at the far corner, not a
    // negative one and not an origin outside the input.
    let r : Rect := { x := 0.0, y := 0.0, width := 10.0, height := 10.0 } in
    let p : Rect := Rect.pad r (Edges.all 100.0) in
    F64.beq p.width 0.0 && F64.beq p.height 0.0
    && F64.beq p.x 10.0 && F64.beq p.y 10.0

#[test]
def test_rect_round_widens_to_whole_pixels : Bool :=
    // 10.5 .. 20.25 floors to 10 and ceils to 21, so the rounded rect covers
    // every pixel the fractional one touched.
    let r : Rect := { x := 10.5, y := 3.25, width := 9.75, height := 5.5 } in
    rect_is (Rect.round r) 10.0 3.0 11.0 6.0

#[test]
def test_rect_contains : Bool :=
    let outer : Rect := { x := 0.0, y := 0.0, width := 100.0, height := 100.0 } in
    Rect.contains outer { x := 10.0, y := 10.0, width := 10.0, height := 10.0 }
    && Bool.not (Rect.contains outer { x := 95.0, y := 0.0, width := 10.0, height := 10.0 })

#[test]
def test_rect_center : Bool :=
    let c : Point := Rect.center { x := 0.0, y := 0.0, width := 100.0, height := 50.0 } in
    F64.beq c.x 50.0 && F64.beq c.y 25.0

// ═══ A `sized` box's own extent ═══

#[test]
def test_a_fixed_sized_box_gives_its_child_its_own_extent : Bool :=
    // THE regression. `container (fixed 200) (fixed 20) child` measured 200 wide
    // and then arranged the child at the PARENT's width, so a slider inside one
    // reported a track as wide as the window and mapped every pointer position to
    // the wrong value. The measure pass was right; the arrange pass was the bug.
    let spec : LayoutSpec := LayoutSpec.sized Edges.zero (Length.fixed 200.0)
        (Length.fixed 20.0) (LayoutSpec.box Length.fill (Length.fixed 20.0) Size.zero) in
    let root : LayoutNode := layout spec { x := 0.0, y := 0.0, width := 400.0, height := 400.0 } in
    match root.children {
        List.empty => false,
        List.cons child rest =>
            F64.beq child.bounds.width 200.0 && F64.beq child.bounds.height 20.0,
    }

#[test]
def test_a_fill_box_takes_the_cross_axis_it_is_offered : Bool :=
    // A `canvas`/slider/divider states its extent with `box`. On the axis it
    // calls `fill`, it must claim the space the parent offers -- including the
    // CROSS axis of a column, where `align_start` otherwise keeps the intrinsic
    // (zero) width and a slider collapses to a point.
    let spec : LayoutSpec := LayoutSpec.box Length.fill (Length.fixed 24.0) Size.zero in
    size_is (measure spec (Limits.loose (size_of 100.0 40.0))) 100.0 24.0

#[test]
def test_a_slider_box_fills_its_column_under_align_start : Bool :=
    let spec : LayoutSpec :=
        LayoutSpec.flex column [LayoutSpec.box Length.fill (Length.fixed 24.0) Size.zero] in
    let tree : LayoutNode := layout spec (size_rect 120.0 80.0) in
    rect_is (child_rect 0i64 tree) 0.0 0.0 120.0 24.0

#[test]
def test_a_sized_box_with_fill_width_claims_the_offered_width : Bool :=
    let spec : LayoutSpec := LayoutSpec.sized Edges.zero Length.fill (Length.fixed 20.0)
        (leaf 10.0 10.0) in
    size_is (measure spec (Limits.loose (size_of 100.0 40.0))) 100.0 20.0

#[test]
def test_measured_extent_ignores_an_unbounded_fill_axis : Bool :=
    F64.beq (measured_extent Length.fill F64.infinity 12.0) 12.0
        && F64.beq (measured_extent Length.fill 100.0 12.0) 100.0

#[test]
def test_a_sized_box_with_shrink_axes_leaves_the_padded_extent : Bool :=
    // `shrink`/`fill` are the parent's decision, so arrange leaves them alone.
    let spec : LayoutSpec := LayoutSpec.sized (Edges.all 8.0) Length.fill Length.fill
        (LayoutSpec.box Length.fill Length.fill Size.zero) in
    let root : LayoutNode := layout spec { x := 0.0, y := 0.0, width := 100.0, height := 100.0 } in
    match root.children {
        List.empty => false,
        List.cons child rest =>
            F64.beq child.bounds.x 8.0 && F64.beq child.bounds.width 84.0,
    }
