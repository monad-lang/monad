/// The theme and its chrome, pinned by golden primitive lists.
///
/// A theme is numbers and a chrome def is a pure `Rect -> List Primitive`, so
/// everything here is a pure assertion -- no window, no rasterizer, no font. That
/// is the point of keeping chrome out of `canopy::Element`: the painting policy is
/// testable on its own, and the `canopy` goldens that assert display lists did not
/// have to change.
///
/// Every expected value is computed from the token the def names, so a test fails
/// when the GEOMETRY is wrong (a box in the wrong place, a rim missing) rather
/// than when a shade is nudged.
use canopy {Primitive}
use canopy::render {Drawn}
use canopy_layout {Rect}
use canopy_paint {Color}
use lib::chrome {button, checkbox, focus_ring, text_input}
use lib::paint {
    Box, Box.at, Box.prims, DisplayList, Kind, Spec, Specs, Specs.empty, Specs.push,
    bounds_of, boxes_of, display_of, paint, prims_of, themed,
}
use lib::theme {
    Theme, Theme.accent, Theme.border, Theme.control, Theme.radius, Theme.stroke,
    Theme.surface, dark_of, light_of,
}

/// Whether two colours are the same, channel for channel.
///
/// `Color` has no `BEq` instance (`canopy_paint` is deliberately instance-free so
/// it can be a leaf), and `==` on a struct would need one.
def same_color (a : Color) (b : Color) : Bool :=
    F64.beq a.r b.r && F64.beq a.g b.g && F64.beq a.b b.b && F64.beq a.a b.a

/// Whether two rects are the same, edge for edge.
def same_rect (a : Rect) (b : Rect) : Bool :=
    F64.beq a.x b.x && F64.beq a.y b.y && F64.beq a.width b.width && F64.beq a.height b.height

/// The light preset.
def t : Theme := light_of unit

/// A 100x40 rect at the origin.
def r100 : Rect :=
    let r : Rect := { x := 0.0, y := 0.0, width := 100.0, height := 40.0 } in r

// ═══ The tokens ═══

#[test]
def test_light_and_dark_differ_where_it_matters : Bool :=
    // A dark theme that reused the light accent would be the one mistake nobody
    // notices until a screenshot. `bg` and `text` must both differ.
    let l : Theme := light_of unit in
    let d : Theme := dark_of unit in
    Bool.not (same_color (Theme.bg l) (Theme.bg d)) && Bool.not (same_color (Theme.text l) (Theme.text d))

#[test]
def test_light_is_readable : Bool :=
    // Relative luminance is overkill for a smoke test; this asserts the light
    // theme's text is much darker than its background, which is what "readable"
    // reduces to at this level.
    let l : Theme := light_of unit in
    let text : Color := Theme.text l in
    let bg : Color := Theme.bg l in
    text.r < bg.r && text.g < bg.g && text.b < bg.b

#[test]
def test_dark_is_readable : Bool :=
    // The mirror: dark text on a light page would be a bug in the dark preset.
    let d : Theme := dark_of unit in
    let text : Color := Theme.text d in
    let bg : Color := Theme.bg d in
    text.r > bg.r && text.g > bg.g && text.b > bg.b

#[test]
def test_the_page_and_a_panel_are_distinguishable : Bool :=
    // A `surface` identical to `bg` would make every card invisible -- the one
    // failure mode a 250,250,252 page and a 255,255,255 panel is designed around.
    Bool.not (same_color (Theme.bg t) (Theme.surface t))

#[test]
def test_the_accent_is_not_the_text_colour : Bool :=
    // An accent that matched the body text would make a primary button look like
    // a disabled one.
    Bool.not (same_color (Theme.accent t) (Theme.text t))

// ═══ Button chrome ═══

#[test]
def test_a_button_is_a_fill_and_a_rim : Bool :=
    // Two primitives, in that order: the fill must be painted before the rim, or
    // the rim is covered.
    I64.beq (List.length (button t r100)) 2i64

/// The rect of `p` when it is a `fill_rect`, or a sentinel far away.
#[partial]
def fill_rect_of (p : Primitive) : Rect :=
    match p {
        Primitive.fill_rect r _ _ => r,
        _ => far_away,
    }

/// The rect of `p` when it is a `stroke_rect`, or a sentinel far away.
#[partial]
def stroke_rect_of (p : Primitive) : Rect :=
    match p {
        Primitive.stroke_rect r _ _ _ => r,
        _ => far_away,
    }

/// The colour of `p` when it is a `fill_rect`.
#[partial]
def fill_color_of (p : Primitive) : Color :=
    match p {
        Primitive.fill_rect _ _ c => c,
        _ => far_away_color,
    }

/// The stroke width of `p` when it is a `stroke_rect`.
#[partial]
def stroke_width_of (p : Primitive) : F64 :=
    match p {
        Primitive.stroke_rect _ _ w _ => w,
        _ => (-1.0),
    }

/// The colour of `p` when it is a `stroke_rect`.
#[partial]
def stroke_color_of (p : Primitive) : Color :=
    match p {
        Primitive.stroke_rect _ _ _ c => c,
        _ => far_away_color,
    }

/// A rect no chrome def would produce, so a `none` case cannot compare equal.
def far_away : Rect :=
    let r : Rect := { x := (-9999.0), y := (-9999.0), width := (-1.0), height := (-1.0) } in r

/// A colour no theme uses.
def far_away_color : Color := Color.rgb 1i64 2i64 3i64

/// The first primitive of `ls`.
#[partial]
def first_of (ls : List Primitive) : Primitive :=
    match ls {
        List.cons p _ => p,
        List.empty => Primitive.fill_rect far_away 0.0 far_away_color,
    }

/// The second primitive of `ls`.
#[partial]
def second_of (ls : List Primitive) : Primitive :=
    match ls {
        List.cons _ rest => second_rest rest,
        List.empty => Primitive.fill_rect far_away 0.0 far_away_color,
    }

/// The head of `rest`, or the sentinel.
#[partial]
def second_rest (rest : List Primitive) : Primitive :=
    match rest {
        List.cons p _ => p,
        List.empty => Primitive.fill_rect far_away 0.0 far_away_color,
    }

#[test]
def test_a_button_covers_the_element_rect : Bool :=
    // Both the fill and the rim take the element's own rect, which is the
    // invariant the click test relies on: the box IS the hit target.
    same_rect (fill_rect_of (first_of (button t r100))) r100
        && same_rect (stroke_rect_of (second_of (button t r100))) r100

#[test]
def test_a_button_fill_is_the_surface_token : Bool :=
    same_color (fill_color_of (first_of (button t r100))) (Theme.surface t)

#[test]
def test_a_button_rim_is_the_border_token : Bool :=
    same_color (stroke_color_of (second_of (button t r100))) (Theme.border t)
        && F64.beq (stroke_width_of (second_of (button t r100))) (Theme.stroke t)

// ═══ Checkbox chrome ═══

#[test]
def test_a_checkbox_box_is_the_control_size : Bool :=
    // The box is `Theme.control` square and vertically centred on the element's
    // rect, whatever the rect's height is -- that is what keeps the box's place
    // fixed when its label wraps.
    let tall : Rect := { x := 10.0, y := 0.0, width := 200.0, height := 60.0 } in
    let r : Rect := fill_rect_of (first_of (checkbox t tall false)) in
    F64.beq r.width (Theme.control t) && F64.beq r.height (Theme.control t)
        && F64.beq r.x 10.0
        && F64.beq r.y ((60.0 - Theme.control t) / 2.0)

#[test]
def test_a_checked_box_is_filled_with_the_accent : Bool :=
    same_color (fill_color_of (first_of (checkbox t r100 true))) (Theme.accent t)

#[test]
def test_an_unchecked_box_is_the_surface : Bool :=
    same_color (fill_color_of (first_of (checkbox t r100 false))) (Theme.surface t)

#[test]
def test_a_checked_box_draws_two_primitives : Bool :=
    // Fill and tick. The tick is what makes it read as checked rather than just
    // filled, so both states have two and the difference is the CONTENT.
    I64.beq (List.length (checkbox t r100 true)) 2i64
        && I64.beq (List.length (checkbox t r100 false)) 2i64

// ═══ Text input chrome ═══

#[test]
def test_a_focused_input_has_a_thicker_rim : Bool :=
    // Two strokes against one, which is how focus reads without a colour change
    // that would fight the accent's other uses.
    F64.beq (stroke_width_of (second_of (text_input t r100 true))) (Theme.stroke t * 2.0)

#[test]
def test_an_unfocused_input_has_a_hairline : Bool :=
    F64.beq (stroke_width_of (second_of (text_input t r100 false))) (Theme.stroke t)

#[test]
def test_a_focused_input_rim_is_the_accent : Bool :=
    same_color (stroke_color_of (second_of (text_input t r100 true))) (Theme.accent t)

// ═══ The focus ring ═══

#[test]
def test_a_focus_ring_sits_outside_the_rect : Bool :=
    // Grown by two strokes on each side, so it does not paint over the element's
    // own rim.
    let grow : F64 := Theme.stroke t * 2.0 in
    let r : Rect := stroke_rect_of (first_of (focus_ring t r100)) in
    F64.beq r.x (0.0 - grow) && F64.beq r.y (0.0 - grow)
        && F64.beq r.width (100.0 + grow * 2.0)
        && F64.beq r.height (40.0 + grow * 2.0)

#[test]
def test_a_focus_ring_is_the_accent : Bool :=
    same_color (stroke_color_of (first_of (focus_ring t r100))) (Theme.accent t)

// ═══ Boxes and the themed display list ═══

#[test]
def test_a_box_knows_its_kind : Bool :=
    // A button box is a fill and a rim, so the list has two entries.
    I64.beq (List.length (Box.prims (Box.at r100 Kind.button_box) t)) 2i64

#[test]
def test_boxes_of_picks_the_named_index : Bool :=
    // Three rects, and the specs name the middle and last: the boxes must be THOSE
    // rects, not the first. An off-by-one here paints every button at the header's
    // position, which is exactly the class of bug `canopy`'s `container` had.
    let rects : List Rect := [r100, rect_at_b 5.0, rect_at_b 10.0] in
    let specs : Specs := Specs.push (Specs.push Specs.empty (Spec.at 1i64 Kind.button_box)) (Spec.at 2i64 Kind.focus) in
    check_all rects specs

/// The middle-and-last assertion, taking the box list as a handle so it can be
/// walked twice.
def check_middle (boxes : List Box) : Bool :=
    check_sh (Shared.of boxes)

/// The middle-and-last assertion, taking the list as a handle so it can be walked
/// twice.
def check_sh (h : Shared (List Box)) : Bool :=
    same_rect (Box.rect (box_head (Shared.get h))) (rect_at_b 5.0)
        && same_rect (Box.rect (box_second (Shared.get h))) (rect_at_b 10.0)

/// Both assertions, taking the inputs as handles so neither is walked twice.
def check_all (rects : List Rect) (specs : Specs) : Bool :=
    let h := Shared.of rects in
    let g := Shared.of specs in
    two_boxes (boxes_of (Shared.get h) (Shared.get g))
        && check_middle (boxes_of (Shared.get h) (Shared.get g))

/// Whether `boxes` has exactly two entries.
def two_boxes (boxes : List Box) : Bool :=
    I64.beq (List.length boxes) 2i64

/// The first box's rect.
#[partial]
def box_head (bs : List Box) : Box :=
    match bs {
        List.cons b _ => b,
        List.empty => Box.at far_away Kind.focus,
    }

/// The second box.
#[partial]
def box_second (bs : List Box) : Box :=
    match bs {
        List.cons _ rest => box_head rest,
        List.empty => Box.at far_away Kind.focus,
    }

/// A 10x10 rect at `x = y = n`.
def rect_at_b (n : F64) : Rect :=
    let r : Rect := { x := n, y := n, width := 10.0, height := 10.0 } in r

#[test]
def test_an_index_past_the_end_yields_no_box : Bool :=
    // A spec naming an element the tree does not have must contribute nothing,
    // rather than crashing or wrapping to the first rect.
    let rects : List Rect := [r100] in
    let specs : Specs := Specs.push Specs.empty (Spec.at 7i64 Kind.button_box) in
    I64.beq (List.length (boxes_of rects specs)) 0i64

#[test]
def test_bounds_of_reads_every_entry : Bool :=
    I64.beq (List.length (bounds_of one_drawn)) 1i64
        && same_rect (bounds_head (bounds_of one_drawn)) r100

/// The first rect.
#[partial]
def bounds_head (rs : List Rect) : Rect :=
    match rs {
        List.cons r _ => r,
        List.empty => far_away,
    }

/// A shared box list, as a named type so a signature can spell it.
type BoxList {
    box_list (items : List Box),
}

/// A one-entry display list holding `d`.
def cons_of (d : Drawn) : DisplayList :=
    let items : List Drawn := List.cons d List.empty in
    let ds : DisplayList := { items := items } in ds

/// The empty spec list.
def no_specs : Specs := Specs.empty

/// The empty box list.
def no_boxes : List Box := no_boxes_of unit

def no_boxes_of (u : Unit) : List Box := List.empty

/// The empty display list.
///
/// A bare `List.empty` in an argument position infers `Element Drawn`, so this
/// names it AND gives it an element type -- `List Drawn` where `Drawn` is the
/// type `canopy::render` exports. Built by a def taking `Unit` because a
/// top-level `def` whose body calls another def emits an undefined symbol
/// self-hosted.
def no_drawn : DisplayList := display_of unit

def no_drawn_of (u : Unit) : DisplayList := List.empty

/// A one-entry display list: `r100` holding a red fill.
def one_drawn : DisplayList := one_drawn_of unit

def one_drawn_of (u : Unit) : DisplayList :=
    let d : Drawn := { bounds := r100, prim := Primitive.fill_rect r100 0.0 far_away_color } in
    cons_of d

#[test]
def test_a_themed_list_with_no_boxes_is_unchanged : Bool :=
    // The compatibility guarantee: a caller with no theme gets exactly the list
    // `canopy::render` produced, which is why every headless golden still passes.
    I64.beq (List.length (themed one_drawn no_boxes t)) (List.length (prims_of one_drawn))

#[test]
def test_paint_with_no_specs_is_the_bare_display_list : Bool :=
    I64.beq (List.length (paint one_drawn Specs.empty t)) 1i64
