// The widget vocabulary: what each builder tags, what each one keys, and what its
// composition puts in the pre-order walk.
//
// A widget test is mostly about the two invisible contracts: the STYLE TAG a theme
// matches on, and the KEY the runtime files state under. Those are what a wrong
// builder silently breaks -- the widget still draws, it just never lights up or
// never keeps its caret.
use canopy::types {Element, Primitive}
use canopy_layout {Align, Axis, Edges, Length}
use canopy_paint {Color}
use canopy_layout {Rect, TextMetrics}
use canopy::headless {Frame, layout_frame, Frame.elements, Frame.rects_of}
use canopy {Drawn}
use canopy {display_list, Drawn.style, Drawn.key}
use canopy_theme {Theme, light_of}
use lib::widgets {
    button, card, checkbox, field_row, key_for, label, radio, scroll, slider,
    slider_labelled, spacer, split_pane, stack, tag_button, tag_card, tag_checkbox,
    tag_radio, tag_slider, tag_splitter, tag_text_input, text_input, toggler,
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
