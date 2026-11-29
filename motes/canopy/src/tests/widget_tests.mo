// Runtime-owned widget state: identity, the table, and the clamping rules.
//
// Everything here is pure, so the cases are about the invariants a windowed app
// relies on and cannot see: a caret that survives a reorder, a hover that does
// not spread to every anonymous widget, a scroll offset that cannot run off the
// end.
use lib::widget {
    Status, WidgetId, WidgetId.at, WidgetId.is_keyed, WidgetId.of_element, WidgetId.same,
    WidgetState, WidgetState.has_selection, WidgetState.initial, WidgetState.scrolled_by,
    WidgetState.sel_end, WidgetState.sel_start, WidgetState.text_initial,
    WidgetState.with_caret, WidgetState.with_extent, WidgetState.with_focus,
    WidgetState.with_hover, WidgetState.with_press, WidgetState.with_scroll,
    WidgetStates, WidgetStates.count, WidgetStates.empty, WidgetStates.get,
    WidgetStates.set, WidgetStates.statuses, clamp_offset, ids_of, rect_or_zero,
}
use canopy_layout {Align, Point, Rect}
use canopy_paint {Color}
use lib::types {Element, key_hash}
use lib::render {elements}

/// A text field element with `id` and `value`.
def field (id : String) (value : String) : Element Unit :=
    Element.text_input id value 14.0 (Color.black) (fn (_s : String) => Unit.unit)

/// An anonymous element.
def plain : Element Unit := Element.text "hi" 16.0 (Color.black)

// ═══ Identity ═══

#[test]
def test_a_keyed_widget_is_identified_by_its_key_not_its_path : Bool :=
    // The point of keying: the same widget at a different index is the same
    // widget, so its caret follows it rather than staying behind at the old slot.
    let a : WidgetId := WidgetId.of_element 3i64 (field "q" "") in
    let b : WidgetId := WidgetId.of_element 9i64 (field "q" "") in
    WidgetId.same a b && WidgetId.is_keyed a

#[test]
def test_two_keys_at_the_same_path_are_different_widgets : Bool :=
    let a : WidgetId := WidgetId.of_element 0i64 (field "q" "") in
    let b : WidgetId := WidgetId.of_element 0i64 (field "r" "") in
    Bool.not (WidgetId.same a b)

#[test]
def test_anonymous_widgets_are_identified_by_path : Bool :=
    // An anonymous widget has no identity to offer, so its path is all it has --
    // and two anonymous widgets at different paths must NOT share a slot.
    let a : WidgetId := WidgetId.of_element 2i64 plain in
    let b : WidgetId := WidgetId.of_element 5i64 plain in
    WidgetId.same a (WidgetId.at 2i64)
        && Bool.not (WidgetId.same a b)
        && Bool.not (WidgetId.is_keyed a)

#[test]
def test_a_keyed_id_never_matches_an_anonymous_one : Bool :=
    // A coincidence of geometry (or of path) must not move state from a named
    // widget to an unnamed one: they are not the same widget.
    let named : WidgetId := WidgetId.of_element 4i64 (field "q" "") in
    let anon : WidgetId := WidgetId.at 4i64 in
    Bool.not (WidgetId.same named anon) && Bool.not (WidgetId.same anon named)

#[test]
def test_ids_are_index_aligned_with_the_element_walk : Bool :=
    let e : Element Unit := Element.row 4.0 Align.align_start [
        field "a" "",
        Element.keyed "k" (Element.text "x" 16.0 (Color.black)),
    ] in
    let ids : List WidgetId := ids_of (elements e) in
    I64.beq (List.length ids) 4i64

// ═══ The table ═══

#[test]
def test_a_state_survives_a_set_and_a_get : Bool :=
    let id : WidgetId := WidgetId.of_element 1i64 (field "q" "") in
    let s : WidgetState := WidgetState.with_caret WidgetState.initial 4i64 4i64 in
    let ws : WidgetStates := WidgetStates.set WidgetStates.empty id s in
    let got : WidgetState := WidgetStates.get ws id in
    I64.beq got.caret 4i64

#[test]
def test_two_widgets_keep_separate_state : Bool :=
    let a : WidgetId := WidgetId.of_element 0i64 (field "a" "") in
    let b : WidgetId := WidgetId.of_element 1i64 (field "b" "") in
    let ws : WidgetStates := WidgetStates.set WidgetStates.empty a
        (WidgetState.with_hover WidgetState.initial true) in
    let ws2 : WidgetStates := WidgetStates.set ws b (WidgetState.with_caret WidgetState.initial 2i64 2i64) in
    let got_a : WidgetState := WidgetStates.get ws2 a in
    let got_b : WidgetState := WidgetStates.get ws2 b in
    got_a.hovered && I64.beq got_b.caret 2i64 && Bool.not got_b.hovered

#[test]
def test_setting_the_same_slot_twice_does_not_grow_the_table : Bool :=
    // `set` replaces rather than appends; a table that grew per frame would leak
    // one slot per keystroke.
    let id : WidgetId := WidgetId.of_element 0i64 (field "q" "") in
    let ws : WidgetStates := WidgetStates.set WidgetStates.empty id WidgetState.initial in
    let ws2 : WidgetStates := WidgetStates.set ws id (WidgetState.with_hover WidgetState.initial true) in
    let got : WidgetState := WidgetStates.get ws2 id in
    I64.beq (WidgetStates.count ws2) 1i64 && got.hovered

#[test]
def test_statuses_carry_hover_press_and_focus : Bool :=
    let id : WidgetId := WidgetId.of_element 0i64 (field "q" "") in
    let s : WidgetState := WidgetState.with_press (WidgetState.with_hover WidgetState.initial true) true in
    let st : WidgetState := WidgetState.with_focus s true in
    let ws : WidgetStates := WidgetStates.set WidgetStates.empty id st in
    all_statuses_fit (WidgetStates.statuses ws)

/// One status, hovered, pressed and focused.
def all_statuses_fit (xs : List Status) : Bool :=
    match xs {
        List.empty => false,
        List.cons s rest =>
            Status.hovered s && Status.pressed s && Status.focused s && List.is_empty rest,
    }

// ═══ Clamping ═══

#[test]
def test_a_scroll_offset_cannot_run_past_the_end : Bool :=
    let s : WidgetState := WidgetState.with_extent WidgetState.initial 200.0 100.0 in
    let s2 : WidgetState := WidgetState.scrolled_by s 500.0 in
    F64.beq s2.scroll 100.0

#[test]
def test_a_scroll_offset_cannot_go_above_zero : Bool :=
    let s : WidgetState := WidgetState.with_extent WidgetState.initial 200.0 100.0 in
    let s2 : WidgetState := WidgetState.scrolled_by s (-40.0) in
    F64.beq s2.scroll 0.0

#[test]
def test_a_scroll_region_that_shrank_reclamps_its_offset : Bool :=
    // Content shorter than the viewport means there is nothing to scroll, so an
    // offset from a taller layout is pulled back to zero rather than left to
    // translate the content off the top.
    let tall : WidgetState := WidgetState.with_extent WidgetState.initial 400.0 100.0 in
    let at_end : WidgetState := WidgetState.with_scroll tall 300.0 in
    let short : WidgetState := WidgetState.with_extent at_end 50.0 100.0 in
    F64.beq short.max_scroll 0.0 && F64.beq short.scroll 0.0

#[test]
def test_clamp_offset_leaves_an_in_range_value_alone : Bool :=
    F64.beq (clamp_offset 37.5 100.0) 37.5

// ═══ Text state ═══

#[test]
def test_a_text_field_starts_with_its_caret_at_the_end : Bool :=
    // Tab into a filled field and you expect to type at the end, not the start.
    let s : WidgetState := WidgetState.text_initial "hello" in
    I64.beq s.caret 5i64 && I64.beq s.anchor 5i64 && Bool.not (WidgetState.has_selection s)

#[test]
def test_sel_start_and_end_are_ordered_not_directional : Bool :=
    // The caret is where the user is going and the anchor is where they started;
    // a selection dragged backwards must still report start < end.
    let back : WidgetState := WidgetState.with_caret WidgetState.initial 2i64 7i64 in
    I64.beq (WidgetState.sel_start back) 2i64
        && I64.beq (WidgetState.sel_end back) 7i64
        && WidgetState.has_selection back

#[test]
def test_losing_focus_releases_a_held_press : Bool :=
    // Otherwise a button pressed while focus moved stays lit until the next click.
    let held : WidgetState := WidgetState.with_press WidgetState.initial true in
    let dropped : WidgetState := WidgetState.with_focus held false in
    Bool.not dropped.pressed

// ═══ Geometry ═══

#[test]
def test_rect_or_zero_indexes_like_the_rest_of_the_frame : Bool :=
    let a : Rect := { x := 1.0, y := 0.0, width := 2.0, height := 3.0 } in
    let b : Rect := { x := 5.0, y := 0.0, width := 6.0, height := 7.0 } in
    let rs : List Rect := List.cons a (List.cons b List.empty) in
    let second : Rect := rect_or_zero rs 1i64 in
    let missing : Rect := rect_or_zero rs 9i64 in
    F64.beq second.x 5.0 && F64.beq missing.width 0.0

#[test]
def test_key_hash_is_stable_for_the_same_string : Bool :=
    I64.beq (key_hash "row-7") (key_hash "row-7") && Bool.not (I64.beq (key_hash "row-7") (key_hash "row-8"))
