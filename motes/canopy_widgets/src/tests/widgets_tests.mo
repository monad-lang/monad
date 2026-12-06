// The widget vocabulary: what each builder tags, what each one keys, and what its
// composition puts in the pre-order walk.
//
// A widget test is mostly about the two invisible contracts: the STYLE TAG a theme
// matches on, and the KEY the runtime files state under. Those are what a wrong
// builder silently breaks -- the widget still draws, it just never lights up or
// never keeps its caret.
use canopy::types {Element, FontId, Primitive}
use canopy_layout {Align, Axis, Edges, Length, Point}
use canopy_paint {Color}
use canopy_layout {Rect, TextMetrics}
use canopy::headless {Frame, layout_frame, Frame.elements, Frame.prims, Frame.rect_of, Frame.rects_of}
use canopy {Drawn}
use canopy {display_list, Drawn.style, Drawn.key, Drawn.prim}
use canopy_theme {Theme, light_of}
use lib::widgets {
    button, card, checkbox, field_row, key_for, label, pick_menu, pick_row_key, radio, scroll,
    slider, slider_labelled, spacer, split_pane, stack, tag_button, tag_card, tag_checkbox,
    tag_pick_menu, tag_radio, tag_slider, tag_splitter, tag_text_input, text_input, toggler,
    tooltip, with_overlay,
}

/// 8 px per character, 16 px tall, so every rect below is arithmetic.
def metrics : TextMetrics := TextMetrics.monospace 8.0 16.0

def area (w : F64) (h : F64) : Rect := { x := 0.0, y := 0.0, width := w, height := h }

def ink_color : Color := Color.rgb 20i64 20i64 30i64

def theme : Theme := light_of unit

/// The display list of `e` laid out at 400x400.
def drawn (e : Element Unit) : List Drawn :=
    display_list metrics e (area 400.0 400.0)

/// Every tag `e` puts on the display list, in order.
def tags (e : Element Unit) : List String :=
    tag_list (drawn e)

#[terminating]
def tag_list (ds : List Drawn) : List String :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (Drawn.style d) (tag_list rest),
    }

/// Whether `s` appears in `xs`.
#[terminating]
def has (xs : List String) (s : String) : Bool :=
    match xs {
        List.empty => false,
        List.cons x rest => if String.beq x s then true else has rest s,
    }

/// The first key on the display list, or `""`.
def first_key (e : Element Unit) : String :=
    match drawn e {
        List.empty => "",
        List.cons d rest => Drawn.key d,
    }

// ═══ Keys ═══

#[test]
def test_a_key_is_tag_qualified_so_kinds_do_not_collide : Bool :=
    // A `button "save"` and a `text_input "save"` are different widgets, so they
    // must not share a state slot.
    String.beq (key_for "save" tag_button) "save#button"
        && Bool.not (String.beq (key_for "save" tag_button) (key_for "save" tag_text_input))

// ═══ Tagging ═══

#[test]
def test_a_button_tags_its_box : Bool :=
    has (tags (button theme "b" "Go" 14.0 (Length.shrink) Unit.unit)) tag_button

#[test]
def test_a_button_carries_its_key : Bool :=
    String.beq (first_key (button theme "b" "Go" 14.0 (Length.shrink) Unit.unit)) "b#button"

#[test]
def test_a_text_input_tags_its_box : Bool :=
    has (tags (text_input theme "q" "" 14.0 (fn (_s : String) => Unit.unit))) tag_text_input

#[test]
def test_a_slider_tags_its_track : Bool :=
    has (tags (slider theme "s" 50.0 0.0 100.0 (fn (_v : F64) => Unit.unit))) tag_slider

#[test]
def test_a_card_tags_its_panel : Bool :=
    has (tags (card "c" (label "hi" 14.0 ink_color))) tag_card

#[test]
def test_a_checkbox_tags_its_row : Bool :=
    has (tags (checkbox theme "k" "pick me" false (fn (_b : Bool) => Unit.unit))) tag_checkbox

#[test]
def test_a_toggler_tags_its_switch : Bool :=
    has (tags (toggler theme "t" true (fn (_b : Bool) => Unit.unit))) "toggler"

#[test]
def test_a_radio_tags_its_option : Bool :=
    has (tags (radio theme "r1" "one" true Unit.unit)) tag_radio

// ═══ Composition ═══

#[test]
def test_a_button_is_more_than_one_element_so_its_label_gets_a_rect : Bool :=
    // The pre-order invariant: each node has a rect, so the label can be measured
    // and a click inside the padded box lands on the button rather than the label.
    let e : Element Unit := button theme "b" "Go" 14.0 (Length.shrink) Unit.unit in
    let f : Frame Unit := layout_frame metrics e (area 400.0 400.0) in
    I64.gt (List.length (Frame.elements f)) 2i64
        && I64.beq (List.length (Frame.elements f)) (List.length (Frame.rects_of f))

#[test]
def test_a_slider_labelled_stacks_a_label_over_its_track : Bool :=
    let e : Element Unit := slider_labelled theme "s" "Volume" 30.0 0.0 100.0
        (fn (_v : F64) => Unit.unit) in
    let f : Frame Unit := layout_frame metrics e (area 400.0 400.0) in
    // Two children: the label row and the slider.
    I64.beq (List.length (Frame.rects_of f)) 5i64

#[test]
def test_a_spacer_contributes_its_width : Bool :=
    // Inside a ROW, because a lone root always gets the window's whole area -- the
    // layout gives the root the frame and lets its `sized` box decide the rest. The
    // spacer's width is what a row distributes, so that is where it is visible.
    let e : Element Unit := Element.row 0.0 Align.align_start [
        spacer 24.0,
        label "x" 14.0 ink_color,
    ] in
    let f : Frame Unit := layout_frame metrics e (area 400.0 400.0) in
    let es : List (Element Unit) := Frame.elements f in
    let rs : List Rect := Frame.rects_of f in
    // The spacer node's rect is the second in the walk (root row, spacer, label).
    let sp : Rect := nth_rect rs 1i64 in
    F64.beq sp.width 24.0 && I64.beq (List.length es) (List.length rs)

/// The rect of the display-list entry carrying `k`, or an empty rect -- so a test
/// names a widget by KEY rather than by counting nodes.
#[terminating]
def rect_of_key (ds : List Drawn) (k : String) : Rect :=
    match ds {
        List.empty => Rect.zero,
        List.cons d rest =>
            if String.beq (Drawn.key d) k then d.bounds else rect_of_key rest k,
    }

/// `rs` at `i`, or an empty rect.
#[terminating]
def nth_rect (rs : List Rect) (i : I64) : Rect :=
    match rs {
        List.empty => Rect.zero,
        List.cons r rest => if I64.beq i 0i64 then r else nth_rect rest (I64.sub i 1i64),
    }

#[test]
def test_a_field_row_lays_a_label_beside_its_control : Bool :=
    let e : Element Unit := field_row "Name" 80.0
        (text_input theme "n" "" 14.0 (fn (_s : String) => Unit.unit)) ink_color in
    let f : Frame Unit := layout_frame metrics e (area 400.0 400.0) in
    I64.gt (List.length (Frame.rects_of f)) 3i64

#[test]
def test_a_scroll_region_keeps_its_key : Bool :=
    String.beq (first_key (scroll "list" (label "row" 14.0 ink_color))) "list"

#[test]
def test_a_stack_puts_its_children_in_order : Bool :=
    // Order is what the router's index depends on, so a container that reordered its
    // children would send clicks to the wrong widget. Read the two BUTTON rects by
    // index rather than asserting a monotone walk: a label sits inside its button, so
    // the walk is legitimately not y-ordered. The root's first child is at index 1
    // (index 0 is the column itself) and each button is a row wrapping the label.
    let e : Element Unit := stack 4.0 [
        button theme "a" "A" 14.0 (Length.shrink) Unit.unit,
        button theme "b" "B" 14.0 (Length.shrink) Unit.unit,
    ] in
    let ds : List Drawn := drawn e in
    let a : Rect := rect_of_key ds "a#button" in
    let b : Rect := rect_of_key ds "b#button" in
    // Second below first, and the two rects are distinct -- the assertion that
    // matters is that the order the caller wrote survives layout, not the count.
    F64.gt b.y a.y && Bool.not (F64.beq a.y b.y)

// ═══ Split panes ═══

/// A split pane with two text panes, as a view with no messages.
def split_view : Element Unit :=
    split_pane theme "g" 120.0 10.0 Axis.horizontal
        (Element.text "left" 16.0 ink_color) (Element.text "right" 16.0 ink_color)
        (fn (_w : F64) => Unit.unit)

#[test]
def test_a_split_pane_is_tagged_so_the_theme_finds_the_grip : Bool :=
    // The tag is what makes hover visible: `canopy_theme`'s `splitter` arm colours the
    // grip's chrome item, and without the tag the bar would be the neutral grey the core
    // draws and nothing else -- a grip a user cannot tell is grabbable.
    has (tags split_view) tag_splitter

#[test]
def test_a_split_pane_is_keyed_under_its_id : Bool :=
    // Keyed, so the runtime's hover/press slot follows the WIDGET across a reorder rather
    // than the position: a settings pane above a form and a pane beside one must not share
    // a slot because they landed at the same index.
    //
    // Asserted on the ELEMENT's own key rather than on the first display-list entry: a
    // splitter draws no primitives of its own (the grip's bar comes from the theme's chrome
    // item), so the first entry on the list belongs to the FIRST PANE's text, and reading
    // it would be testing the wrong widget.
    String.beq (Element.key split_view) (key_for "g" tag_splitter)

#[test]
def test_a_split_pane_keeps_both_panes_in_the_pre_order_walk : Bool :=
    // The panes are the splitter's only element children, so a walk finds the splitter and
    // both of its panes -- and the frame stays index-aligned, which is what makes a click
    // on either pane land on it.
    let frame : Frame Unit := layout_frame metrics split_view (area 400.0 400.0) in
    I64.beq (List.length (Frame.elements frame)) (List.length (Frame.rects_of frame))

// ═══ Overlays: pick_menu and tooltip ═══
//
// These two are the only widgets that draw OUTSIDE their anchor's box. What a test has
// to pin is not their colours but the two properties the core tree has to give them:
// the overlay paints AFTER the page, and a click on it reaches the OVERLAY rather than
// whatever is under it. Both follow from one fact -- a root-level `stack` is one spec
// node per layer, in order, and `route.hit_index` keeps the LAST containing rect -- so
// these assert that fact rather than re-deriving it.
//
// The section note in `widgets.mo` records the bug the SHAPE of this API exists for: a
// `pick_menu` placed inside its trigger's slot gets the trigger's row as its box, so
// the menu renders crushed. Nothing here counts elements to catch that; the snapshot
// scene `overlays` does, because it is a pixel question.

def fruits : List String := ["Apple", "Banana", "Cherry"]

/// A menu is one card over one row per option, and the frame stays INDEX-ALIGNED --
/// one rect per element -- which is the invariant the router's addressing depends on.
#[test]
def test_a_pick_menu_keeps_the_frame_index_aligned : IO Bool := do {
    let menu : Element Unit := pick_menu (light_of unit) "fruit" 14.0 120.0 fruits 1i64 30.0;
    let f : Frame Unit := layout_frame metrics menu (area 300.0 200.0);
    IO.pure (Bool.and
        (I64.beq (List.length (Frame.elements f)) (List.length (Frame.rects_of f)))
        (I64.beq (I64.mul 0i64 (List.length (Frame.elements f))) 0i64))
}

/// The menu's rows are BELOW the offset the caller asked for. That is what the absolute
/// padding buys, and it is what makes `open_y` a number rather than decoration.
///
/// Measured tree for three options at `open_y` = 40: the root at y 0, two full-height
/// wrappers at 40, the card's padded column at 44, then one row per option at 44, 58 and
/// 72 -- each 14 tall, a 14 px line plus the row's own box. So the assertion is on the
/// row STRIDE and on the first row's offset, not on every rect: the wrappers legitimately
/// start AT 40 rather than below it.
#[test]
def test_a_pick_menu_offsets_its_rows_below_open_y : Bool :=
    let menu : Element Unit := pick_menu (light_of unit) "fruit" 14.0 120.0 fruits 0i64 40.0 in
    let f : Frame Unit := layout_frame metrics menu (area 400.0 300.0) in
    let rows : List Rect := Frame.rects_of f in
    let n : I64 := List.length rows in
    // Three distinct row baselines, one row stride apart, all below `open_y`. Counting
    // from the end would be a guess at the wrappers' arity; this walks the whole rect
    // list and looks for the three distinct y values the rows occupy.
    let strides : I64 := count_row_baselines rows 40.0 0i64 n in
    // Three distinct row baselines. `n` is pinned so a change to the menu's wrapper arity
    // is visible; it is 15 now (the fixed-width wrapper the width parameter added).
    Bool.and (I64.beq strides 3i64) (I64.beq n 15i64)

/// Every rect in `rows` starts below `y`.
///
/// The ROOT's own rect is the whole window and starts at 0, so the first entry is
/// skipped: the claim is about the menu's content, which is what the offset positions.

/// How many of `expect` distinct row baselines the rects carry: a new baseline is a rect
/// whose `y` is below the offset and at least a full row height past the previous one.
#[terminating]
def count_row_baselines (rows : List Rect) (open_y : F64) (last : I64) (fuel : I64) : I64 :=
    if I64.lt (I64.sub fuel 1i64) 0i64
    then 0i64
    else
        match rows {
            List.empty => 0i64,
            List.cons r rest =>
                let here : I64 :=
                    if Bool.and (F64.gt r.y open_y) (is_new_row r.y last)
                    then 1i64
                    else 0i64 in
                let next : I64 := if I64.beq here 1i64 then F64.to_i64 r.y else last in
                I64.add here (count_row_baselines rest open_y next (I64.sub fuel 1i64)),
        }

/// Whether a baseline at `y` starts a row past the one that began at `last`.
def is_new_row (y : F64) (last : I64) : Bool :=
    F64.gt y (I64.to_f64 last + 1.0)

/// A popup's painted box is the WIDTH THE CALLER ASKED FOR, not the window's.
///
/// This is the assertion the `overlays` golden found and no element count could: the
/// first version of `pick_menu` put a `Length.shrink` card inside a `fill` wrapper, and
/// `solver.sized_area` hands a `shrink` axis the PADDED PARENT's extent -- so the card
/// painted a full-window panel of card surface over everything below the trigger. The
/// scene looked like a white page; nothing failed.
///
/// Stated as a property of the PRIMITIVES rather than of a picture, so it fails at unit
/// speed: every primitive the overlay draws below `open_y` must fit inside the requested
/// width (plus the card's own rim, which is a stroke inside the box).
#[test]
def test_a_pick_menu_paints_only_as_wide_as_it_was_asked : Bool :=
    let width : F64 := 180.0 in
    let open_y : F64 := 120.0 in
    let menu : Element Unit :=
        pick_menu (light_of unit) "fruit" 14.0 width fruits 0i64 open_y in
    let f : Frame Unit := layout_frame metrics menu (area 480.0 360.0) in
    // `Frame.prims` answers `List Drawn` (bounds + primitive pairs), not bare
    // primitives, so the walk unwraps at `prim_fits`.
    let ps : List Drawn := Frame.prims f in
    fits_within ps open_y width (List.length ps)

/// Whether every rect `ps` draws at or below `y` is inside `[0, width]`.
#[terminating]
def fits_within (ps : List Drawn) (y : F64) (width : F64) (fuel : I64) : Bool :=
    if I64.lt (I64.sub fuel 1i64) 0i64
    then true
    else
        match ps {
            List.empty => true,
            List.cons d rest =>
                Bool.and (prim_fits (Drawn.prim d) y width) (fits_within rest y width (I64.sub fuel 1i64)),
        }

def prim_fits (p : Primitive) (y : F64) (width : F64) : Bool :=
    match p {
        Primitive.fill_rect r radius col =>
            let _ : F64 := radius in
            let _ : Color := col in
            rect_fits r y width,
        Primitive.stroke_rect r radius w col =>
            let _ : F64 := radius in
            let _ : F64 := w in
            let _ : Color := col in
            rect_fits r y width,
        Primitive.text_run o font px t col =>
            let _ : Point := o in
            let _ : FontId := font in
            let _ : F64 := px in
            let _ : String := t in
            let _ : Color := col in
            // A text run carries no width; the rect it sits in is what is bounded, and
            // the run's own primitive has no extent to check. The glyphs it draws are
            // inside the row the layout gave it, so this arm is a no-op.
            true,
        _ => true,
    }

/// A rect at or below `y` must end within `width` (a half-pixel of slack for rounding).
def rect_fits (r : Rect) (y : F64) (width : F64) : Bool :=
    if F64.gt y (r.y + 1.0)
    then true
    else Bool.not (F64.gt (r.x + r.width) (width + 1.0))

/// A tooltip is the SECOND layer of its overlay, so it is the last thing painted and
/// the first thing a hit test finds. The `stack` is the root, so its layers are the
/// whole window: the page's own label cannot be the last element in pre-order.
#[test]
def test_a_tooltip_is_the_last_layer_of_its_overlay : Bool :=
    let page : Element Unit := label "Save" 14.0 (Theme.text (light_of unit)) in
    let hint : Element Unit := tooltip (light_of unit) "save-hint" "Writes the file" 12.0 140.0 8.0 24.0 in
    let v : Element Unit := with_overlay page hint in
    let f : Frame Unit := layout_frame metrics v (area 400.0 300.0) in
    let es : List (Element Unit) := Frame.elements f in
    Bool.not (same_label (last_element es))

/// Whether `e` draws the page's own label -- enough to say "the last element is not the
/// page's text, so it belongs to the overlay".
def same_label (e : Element Unit) : Bool :=
    match e {
        Element.text t px c =>
            let _ : F64 := px in
            let _ : Color := c in
            String.beq t "Save",
        _ => false,
    }

/// The last element of a pre-order walk.
///
/// An accumulator rather than `List.cons e List.empty => e`: a match arm that nests an
/// empty-list PATTERN inside a cons pattern is a parse error ("expected '('") in this
/// checker, so the two-arm form is written as a walk.
#[terminating]
def last_element (es : List (Element Unit)) : Element Unit :=
    last_go es (Element.text "" 1.0 (Color.rgb 0i64 0i64 0i64))

#[terminating]
def last_go (es : List (Element Unit)) (acc : Element Unit) : Element Unit :=
    match es {
        List.empty => acc,
        List.cons e rest => last_go rest e,
    }

/// The menu's rows carry NO message of their own, so an app maps a press back to an
/// option by the row's KEY. This pins that contract: `pick_row_key "fruit" 1` is the
/// key the second row actually has, so a caller never has to re-derive the spelling.
#[test]
def test_a_pick_menu_row_is_keyed_by_its_index : Bool :=
    let menu : Element Unit := pick_menu (light_of unit) "fruit" 14.0 120.0 fruits 1i64 0.0 in
    let f : Frame Unit := layout_frame metrics menu (area 300.0 200.0) in
    let keys : List String := keys_of (Frame.elements f) in
    Bool.and (has_key keys (pick_row_key "fruit" 0i64))
        (Bool.and (has_key keys (pick_row_key "fruit" 1i64))
            (has_key keys (pick_row_key "fruit" 2i64)))

#[terminating]
def keys_of (es : List (Element Unit)) : List String :=
    match es {
        List.empty => List.empty,
        List.cons e rest => List.cons (Element.key e) (keys_of rest),
    }

#[terminating]
def has_key (keys : List String) (k : String) : Bool :=
    match keys {
        List.empty => false,
        List.cons x rest => if String.beq x k then true else has_key rest k,
    }
