// Interaction routing: hover, press, drag, wheel and keys.
//
// `route.mo`'s tests already cover "which message does a press produce". What is
// new here is everything about STATE: which widget is hovered after a pointer
// move, whether a release anywhere clears a press, whether a wheel over a label
// scrolls the region it is inside, and whether a keystroke reaches the field it
// belongs to and nowhere else.
//
// Every test builds a real tree, lays it out with the exact monospaced measurer,
// and presses at a computed coordinate -- so a failure names a widget rather than
// a number.
use canopy_layout {Align, Edges, Length, Point, Rect, TextMetrics}
use canopy_paint {Color}
use lib::event {
    Routed, Routed.focus_to, Routed.handled, Routed.messages, Routed.redraw,
    Routed.widgets, hover_at, pointer_after, pressed_index, release_all, dispatch,
    slider_at, slider_value, topmost,
}
use lib::headless {Frame, layout_frame, Frame.elements, Frame.rects_of}
use lib::types {Element, Event, Modifiers, MouseButton}
use lib::widget {
    WidgetId, WidgetId.of_element, WidgetState, WidgetState.hovered, WidgetState.scroll,
    WidgetState.with_extent, WidgetStates, WidgetStates.count, WidgetStates.get,
    WidgetStates.empty, WidgetStates.set,
}

/// 8 px per character, 16 px tall -- so every rect below is arithmetic.
def metrics : TextMetrics := TextMetrics.monospace 8.0 16.0

def area (w : F64) (h : F64) : Rect := { x := 0.0, y := 0.0, width := w, height := h }

def at (x : F64) (y : F64) : Point := { x := x, y := y }

def no_mods : Modifiers := Modifiers.none

/// A message type with two cases, so "which widget was hit" is observable.
type ActMsg { first, second, typed (s : String) }

/// Two buttons side by side, 16 wide each with no gap.
def two_buttons : Element ActMsg :=
    Element.row 0.0 Align.align_start [
        Element.button (Element.text "aa" 16.0 (Color.black)) (Option.some ActMsg.first),
        Element.button (Element.text "bb" 16.0 (Color.black)) (Option.some ActMsg.second),
    ]

/// Two buttons in a COLUMN: y decides which one.
def stacked : Element ActMsg :=
    Element.column 0.0 Align.align_start [
        Element.button (Element.text "aa" 16.0 (Color.black)) (Option.some ActMsg.first),
        Element.button (Element.text "bb" 16.0 (Color.black)) (Option.some ActMsg.second),
    ]

/// A text field with `id`, holding `value`.
///
/// NOT called `field`: a def of that name shadows `Field`'s CONSTRUCTOR spelling
/// in every module reachable from here, and the checker reports it as
/// "handle_key: expected Field, found Event" -- an error in a def this file never
/// mentions.
def text_field (id : String) (value : String) : Element ActMsg :=
    Element.text_input id value ActMsg.typed

/// A slider from 0 to 100, 200 wide and one row tall.
def slider (value : F64) : Element ActMsg :=
    Element.container (Edges.zero) (Length.fixed 200.0) (Length.fixed 20.0)
        (Element.slider "s" value 0.0 100.0 (fn (_v : F64) => ActMsg.first))

/// A slider inside a scroll region: the wheel has to reach the region, not the
/// slider.
def scrolled : Element ActMsg :=
    Element.scrollable "inner" (Element.container (Edges.zero) (Length.fixed 120.0)
        (Length.fixed 400.0) (Element.text "row" 16.0 (Color.black)))

/// The elements and rects of `e` laid out at 400x400.
def laid (e : Element ActMsg) : Frame ActMsg := layout_frame metrics e (area 400.0 400.0)

def els (e : Element ActMsg) : List (Element ActMsg) := Frame.elements (laid e)
def frame_rects (e : Element ActMsg) : List Rect := Frame.rects_of (laid e)

/// The state of the element at `i` in a table.
def state_of (ws : WidgetStates) (es : List (Element ActMsg)) (i : I64) : WidgetState :=
    WidgetStates.get ws (widget_at es i)

/// The identity of element `i` -- the same identity the runtime files its state
/// under, which is `(path, key)`.
///
/// The path has to be the ORIGINAL index, so this carries a counter as it walks.
/// The first draft reused the decrementing loop variable, which named the wrong
/// element once the index passed zero -- and the symptom was "nothing is ever
/// hovered", because the lookup and the write disagreed about which widget was
/// which.
#[terminating]
def widget_at (es : List (Element ActMsg)) (wanted : I64) : WidgetId :=
    widget_go es wanted 0i64

#[terminating]
def widget_go (es : List (Element ActMsg)) (wanted : I64) (i : I64) : WidgetId :=
    match es {
        List.empty => WidgetId.at (-1i64),
        List.cons e rest =>
            if I64.beq i wanted
            then WidgetId.of_element i e
            else widget_go rest wanted (I64.add i 1i64),
    }

/// A press at `(x, y)`.
def press (x : F64) (y : F64) : Event := Event.mouse_down MouseButton.left (at x y)

/// A pointer move to `(x, y)`.
def move (x : F64) (y : F64) : Event := Event.cursor_moved (at x y)

/// A keystroke of `k` with no modifiers.
///
/// NOT called `key`: it would shadow the parameter name inside every
/// `handle_key`-shaped def reachable from here, and the checker reports the
/// resulting confusion as "expected Field, found Event" in a file that has no
/// `Field` in it.
def keystroke (k : String) : Event := Event.key_down k no_mods false

// ═══ Hover ═══

#[test]
def test_a_pointer_move_hovers_the_widget_under_it : Bool :=
    // Each button occupies its first `text` rect: `aa` at x 0..16, `bb` at 16..32.
    // A move over `bb` lights `bb` and nothing else.
    let es : List (Element ActMsg) := els stacked in
    let rs : List Rect := frame_rects stacked in
    let ws : WidgetStates := hover_at es rs WidgetStates.empty (at 5.0 5.0) in
    let first : WidgetState := state_of ws es 1i64 in
    let second : WidgetState := state_of ws es 3i64 in
    WidgetState.hovered first && Bool.not (WidgetState.hovered second)

#[test]
def test_moving_off_everything_clears_the_hover : Bool :=
    // THE hover bug: without clearing, a trail of widgets stays lit. Nothing is
    // hovered at (390, 390) because no button is there.
    let es : List (Element ActMsg) := els stacked in
    let rs : List Rect := frame_rects stacked in
    let before : WidgetStates := hover_at es rs WidgetStates.empty (at 5.0 5.0) in
    let after : WidgetStates := hover_at es rs before (at 390.0 390.0) in
    Bool.not (WidgetState.hovered (state_of after es 1i64))

#[test]
def test_moving_between_two_widgets_lights_exactly_one : Bool :=
    let es : List (Element ActMsg) := els stacked in
    let rs : List Rect := frame_rects stacked in
    let a : WidgetStates := hover_at es rs WidgetStates.empty (at 5.0 5.0) in
    let b : WidgetStates := hover_at es rs a (at 5.0 25.0) in
    Bool.not (WidgetState.hovered (state_of b es 1i64))
        && WidgetState.hovered (state_of b es 3i64)

#[test]
def test_hover_ignores_a_label_outside_an_interactive_widget : Bool :=
    // `topmost` only counts widgets that REACT, so a pointer over a bare label is
    // over nothing -- it does not clear a button's hover by being drawn later.
    let lone : Element ActMsg := Element.text "label" 16.0 (Color.black) in
    I64.beq (topmost (els lone) (frame_rects lone) (at 5.0 5.0)) (-1i64)

// ═══ Press, release, drag ═══

#[test]
def test_a_press_marks_the_widget_held_and_reports_its_message : Bool :=
    let es : List (Element ActMsg) := els stacked in
    let rs : List Rect := frame_rects stacked in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 5.0 5.0) (press 5.0 5.0) in
    I64.beq (pressed_index es (Routed.widgets r)) 1i64 && is_first (Routed.messages r)

#[test]
def test_a_release_clears_the_press_wherever_it_lands : Bool :=
    // Drag off the widget and let go: it must not stay lit.
    let es : List (Element ActMsg) := els stacked in
    let rs : List Rect := frame_rects stacked in
    let down : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 5.0 5.0) (press 5.0 5.0) in
    let up : Routed ActMsg := dispatch es rs (Routed.widgets down) 1i64 (at 300.0 300.0)
        (Event.mouse_up MouseButton.left (at 300.0 300.0)) in
    I64.beq (pressed_index es (Routed.widgets up)) (-1i64)

#[test]
def test_a_press_on_a_text_field_asks_for_focus : Bool :=
    // Clicking into a field is the only way to focus one besides Tab, so the
    // press has to report the index focus should move to.
    let lone : Element ActMsg := text_field "q" "abc" in
    let es : List (Element ActMsg) := els lone in
    let rs : List Rect := frame_rects lone in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 4.0 4.0) (press 4.0 4.0) in
    I64.beq (Routed.focus_to r) 0i64 && Routed.handled r

#[test]
def test_a_press_on_a_button_does_not_steal_focus : Bool :=
    // Otherwise clicking a button while typing would take the user out of the
    // field they were in.
    let es : List (Element ActMsg) := els stacked in
    let rs : List Rect := frame_rects stacked in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 5.0 5.0) (press 5.0 5.0) in
    I64.beq (Routed.focus_to r) (-1i64)

// ═══ The slider ═══

#[test]
def test_the_slider_maps_its_track_ends_to_its_range_ends : Bool :=
    // The 200-wide box is at x 0, the knob is 0.6 * 20 = 12 wide, so the usable
    // travel is 188 and the centre spans x 6 .. 194.
    let r : Rect := { x := 0.0, y := 0.0, width := 200.0, height := 20.0 } in
    F64.beq (slider_at r (at 6.0 10.0) 0.0 100.0) 0.0
        && F64.beq (slider_at r (at 194.0 10.0) 0.0 100.0) 100.0

#[test]
def test_the_slider_midpoint_is_the_middle_value : Bool :=
    let r : Rect := { x := 0.0, y := 0.0, width := 200.0, height := 20.0 } in
    F64.beq (slider_at r (at 100.0 10.0) 0.0 100.0) 50.0

#[test]
def test_a_slider_value_clamps_past_either_end : Bool :=
    let r : Rect := { x := 0.0, y := 0.0, width := 200.0, height := 20.0 } in
    F64.beq (slider_at r (at (-80.0) 10.0) 0.0 100.0) 0.0
        && F64.beq (slider_at r (at 900.0 10.0) 0.0 100.0) 100.0

#[test]
def test_slider_value_is_the_range_interpolated : Bool :=
    F64.beq (slider_value 0.25 10.0 20.0) 12.5 && F64.beq (slider_value 2.0 0.0 1.0) 1.0

#[test]
def test_a_press_on_a_slider_reports_a_value : Bool :=
    // The press jumps the knob, which is what a click on a track must do.
    let es : List (Element ActMsg) := els (slider 0.0) in
    let rs : List Rect := frame_rects (slider 0.0) in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 194.0 10.0) (press 100.0 10.0) in
    Routed.handled r && (match Routed.messages r { List.cons m rest => true, List.empty => false })

#[test]
def test_dragging_a_slider_follows_the_pointer_after_the_press : Bool :=
    // The drag half is a `cursor_moved`, which `route_pointer` maps to nothing at
    // all -- so this is the case the old router simply could not express.
    let view : Element ActMsg := slider 0.0 in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let down : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 6.0 10.0) (press 6.0 10.0) in
    let dragged : Routed ActMsg := dispatch es rs (Routed.widgets down) (-1i64) (at 194.0 10.0)
        (move 194.0 10.0) in
    Routed.handled dragged && (match Routed.messages dragged { List.cons m rest => true, List.empty => false })

// ═══ The wheel ═══

#[test]
def test_a_wheel_over_no_scroll_region_does_nothing : Bool :=
    let es : List (Element ActMsg) := els stacked in
    let rs : List Rect := frame_rects stacked in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 5.0 5.0) (Event.wheel 0.0 40.0) in
    Bool.not (Routed.handled r) && Bool.not (Routed.redraw r)

#[test]
def test_a_wheel_scrolls_the_region_nothing_happens_without_an_extent : Bool :=
    // A region whose extent the runtime has not measured reports no room to move,
    // so a wheel over it is inert rather than jumping to an arbitrary offset.
    let es : List (Element ActMsg) := els scrolled in
    let rs : List Rect := frame_rects scrolled in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 4.0 4.0) (Event.wheel 0.0 40.0) in
    Bool.not (Routed.handled r)

#[test]
def test_a_wheel_scrolls_a_region_that_has_room : Bool :=
    // With a measured extent, the same wheel moves the offset and asks to repaint.
    let view : Element ActMsg := Element.scrollable "inner" (Element.text "x" 16.0 (Color.black)) in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let id : WidgetId := widget_at es 0i64 in
    let seeded : WidgetStates := WidgetStates.set WidgetStates.empty id
        (WidgetState.with_extent WidgetState.initial 400.0 100.0) in
    let r : Routed ActMsg := dispatch es rs seeded (-1i64) (at 4.0 4.0) (Event.wheel 0.0 40.0) in
    let s : WidgetState := WidgetStates.get (Routed.widgets r) id in
    Routed.handled r && F64.beq (WidgetState.scroll s) 40.0

// ═══ Keys ═══

#[test]
def test_a_keystroke_reaches_the_focused_field : Bool :=
    // Focus index 0 is the field; typing "x" reports the new value.
    let view : Element ActMsg := text_field "q" "ab" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (keystroke "x") in
    Routed.handled r && is_typed (Routed.messages r) "abx"

#[test]
def test_a_keystroke_with_no_focus_is_ignored : Bool :=
    let view : Element ActMsg := text_field "q" "ab" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 0.0 0.0) (keystroke "x") in
    Bool.not (Routed.handled r) && List.is_empty (Routed.messages r)

#[test]
def test_tab_falls_through_rather_than_being_typed : Bool :=
    // A field that claimed Tab could never be tabbed out of.
    let view : Element ActMsg := text_field "q" "ab" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (keystroke "Tab") in
    Bool.not (Routed.handled r)

#[test]
def test_backspace_edits_the_focused_field : Bool :=
    let view : Element ActMsg := text_field "q" "ab" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (keystroke "Backspace") in
    is_typed (Routed.messages r) "a"

#[test]
def test_committed_text_from_an_ime_is_inserted : Bool :=
    let view : Element ActMsg := text_field "q" "" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (Event.text_input "日本") in
    is_typed (Routed.messages r) "日本"

#[test]
def test_a_keystroke_leaves_the_caret_where_the_next_key_expects_it : Bool :=
    // Type "x" at the end of "ab" (caret 2), then Backspace: the caret must be at
    // 3 after the insert, or the backspace deletes the wrong character.
    let view : Element ActMsg := text_field "q" "ab" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let typed : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (keystroke "x") in
    let erased : Routed ActMsg := dispatch es rs (Routed.widgets typed) 0i64 (at 0.0 0.0) (keystroke "Backspace") in
    is_typed (Routed.messages erased) "ab"

/// Whether the messages are exactly one `first`.
def is_first (ms : List ActMsg) : Bool :=
    match ms {
        List.empty => false,
        List.cons m rest =>
            match m {
                ActMsg.first => List.is_empty rest,
                _ => false,
            },
    }

/// Whether the messages are exactly one `typed` carrying `s`.
def is_typed (ms : List ActMsg) (s : String) : Bool :=
    match ms {
        List.empty => false,
        List.cons m rest =>
            match m {
                ActMsg.typed got => String.beq got s && List.is_empty rest,
                _ => false,
            },
    }

// ═══ The pointer position the wheel needs ═══

#[test]
def test_the_pointer_position_follows_a_pointer_event : Bool :=
    // SDL's wheel carries no coordinates, so the shell threads the last position
    // through; a move has to update it and a key must not.
    let after_move : Point := pointer_after (at 0.0 0.0) (move 12.0 34.0) in
    let after_key : Point := pointer_after after_move (keystroke "a") in
    F64.beq after_key.x 12.0 && F64.beq after_key.y 34.0
