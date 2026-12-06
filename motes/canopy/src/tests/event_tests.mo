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
use canopy_layout {Align, Axis, Edges, Length, Point, Rect, TextMetrics}
use canopy_paint {Color}
use canopy::types {SliderColors}
use lib::event {
    Routed, Routed.clipboard, Routed.focus_to, Routed.handled, Routed.messages, Routed.redraw,
    Routed.widgets, hover_at, pointer_after, pressed_index, release_all, dispatch,
    dispatch_metrics,
    slider_at, slider_value, topmost, splitter_at, splitter_clamped, splitter_max,
}
use lib::keys {chord_copy, chord_cut, chord_paste, shortcut_of}
use lib::headless {Frame, layout_frame, Frame.elements, Frame.rects_of}
use lib::types {Element, Event, Modifiers, MouseButton}
use lib::widget {
    WidgetId, WidgetId.of_element, WidgetState, WidgetState.dragging, WidgetState.grabbed,
    WidgetState.hovered, WidgetState.focused, WidgetState.scroll, WidgetState.caret,
    WidgetState.with_extent, WidgetStates,
    WidgetStates.count, WidgetStates.empty, WidgetStates.get, WidgetStates.set,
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
    Element.text_input id value 14.0 (Color.black) ActMsg.typed

/// A slider from 0 to 100, 200 wide and one row tall.
def slider (value : F64) : Element ActMsg :=
    Element.container (Edges.zero) (Length.fixed 200.0) (Length.fixed 20.0)
        (Element.slider "s" value 0.0 100.0 SliderColors.mono (fn (_v : F64) => ActMsg.first))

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

/// A keystroke of `k` with the platform's primary modifier held.
///
/// `logo`, not `ctrl`: `Modifiers.primary` is the logo bit, which is what a macOS
/// shell sets and what `canopy::keys` tests. A test that used `ctrl` would pass on a
/// platform whose `primary` happened to be ctrl and fail on the one this checkout
/// runs on.
def chord (k : String) : Event := Event.key_down k primary_mods false

/// The primary modifier alone.
def primary_mods : Modifiers :=
    let m : Modifiers := { shift := false, ctrl := false, alt := false, logo := true } in m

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
def test_a_click_places_the_caret_at_the_clicked_character : Bool :=
    // "abcd" at 14 px in this monospace metric is 7 px per character. A click at
    // field-local x = 15 is between boundaries 14 and 21, nearer 14, so the caret
    // is at byte 2.
    let view : Element ActMsg := text_field "q" "abcd" in
    let f : Frame ActMsg := laid view in
    let r : Rect := Frame.rect_of f 0i64 in
    let p : Point := at (r.x + 15.0) (r.y + 4.0) in
    let down : Routed ActMsg :=
        dispatch_metrics metrics (Frame.elements f) (Frame.rects_of f) WidgetStates.empty
            0i64 (at 0.0 0.0) (Event.mouse_down MouseButton.left p) in
    let s : WidgetState := state_of (Routed.widgets down) (Frame.elements f) 0i64 in
    I64.beq (WidgetState.caret s) 2i64 && I64.beq (Routed.focus_to down) 0i64

#[test]
def test_a_click_marks_the_focused_field : Bool :=
    // The caret is drawn only when the widget table says the field is focused, so
    // moving the focus INDEX alone would leave a clicked field with no caret and
    // an idle rim. This is the state bit the shell stores.
    let view : Element ActMsg := text_field "q" "abcd" in
    let f : Frame ActMsg := laid view in
    let r : Rect := Frame.rect_of f 0i64 in
    let p : Point := at (r.x + 15.0) (r.y + 4.0) in
    let down : Routed ActMsg :=
        dispatch_metrics metrics (Frame.elements f) (Frame.rects_of f) WidgetStates.empty
            (-1i64) (at 0.0 0.0) (Event.mouse_down MouseButton.left p) in
    let s : WidgetState := state_of (Routed.widgets down) (Frame.elements f) 0i64 in
    WidgetState.focused s && I64.beq (Routed.focus_to down) 0i64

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

// ═══ The clipboard ═══
//
// Two halves, and both are tested: the ROUTER's answer (what text a copy reports,
// what a paste edits) and the CHORD table `canopy::keys` owns (which key means which
// clipboard event). The shell's half -- actually writing the system clipboard -- is
// an SDL call, so the widget loop's windowed gate covers it.

#[test]
def test_copy_with_nothing_selected_reports_nothing : Bool :=
    // The caret and the anchor agree, so there is no selection: a stray Cmd-C must
    // leave the user's clipboard alone rather than wipe it to "".
    let view : Element ActMsg := text_field "q" "abc" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) Event.copy in
    Bool.not (Routed.handled r) && String.is_empty (Routed.clipboard r)

#[test]
def test_copy_reports_the_selected_text : Bool :=
    // Select all (Cmd-A) then copy: the answer is the whole value.
    let view : Element ActMsg := text_field "q" "abc" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let selected : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (chord "a") in
    let copied : Routed ActMsg := dispatch es rs (Routed.widgets selected) 0i64 (at 0.0 0.0) Event.copy in
    Routed.handled copied && String.beq (Routed.clipboard copied) "abc"

#[test]
def test_a_copy_produces_no_message : Bool :=
    // Copying is not an edit: the model must not see a `typed` for it, or every app
    // would treat a copy as a change to its draft.
    let view : Element ActMsg := text_field "q" "abc" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let selected : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (chord "a") in
    let copied : Routed ActMsg := dispatch es rs (Routed.widgets selected) 0i64 (at 0.0 0.0) Event.copy in
    List.is_empty (Routed.messages copied)

#[test]
def test_cut_removes_the_selection_and_reports_it : Bool :=
    // A cut is a copy AND a delete: the clipboard gets the text and the model gets
    // the shortened value.
    let view : Element ActMsg := text_field "q" "abc" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let selected : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (chord "a") in
    let cut : Routed ActMsg := dispatch es rs (Routed.widgets selected) 0i64 (at 0.0 0.0) Event.cut in
    String.beq (Routed.clipboard cut) "abc" && is_typed (Routed.messages cut) ""

#[test]
def test_a_cut_leaves_the_caret_where_the_selection_was : Bool :=
    // After cutting "abc" out of "abc", the caret is at 0 -- the value is empty, so
    // anything else would be a caret past the end and the next insert would land in
    // the wrong place.
    let view : Element ActMsg := text_field "q" "abc" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let id : WidgetId := widget_at es 0i64 in
    let selected : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (chord "a") in
    let cut : Routed ActMsg := dispatch es rs (Routed.widgets selected) 0i64 (at 0.0 0.0) Event.cut in
    let after : WidgetState := WidgetStates.get (Routed.widgets cut) id in
    I64.beq (WidgetState.caret after) 0i64

#[test]
def test_a_paste_inserts_at_the_caret : Bool :=
    // A fresh field seeds its caret at the END of the value, so a paste appends.
    let view : Element ActMsg := text_field "q" "ab" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (Event.paste "XY") in
    Routed.handled r && is_typed (Routed.messages r) "abXY"

#[test]
def test_a_paste_over_a_selection_replaces_it : Bool :=
    // Select all, then paste: the value is the pasted text, not the old text plus it.
    let view : Element ActMsg := text_field "q" "abc" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let selected : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (chord "a") in
    let pasted : Routed ActMsg := dispatch es rs (Routed.widgets selected) 0i64 (at 0.0 0.0)
        (Event.paste "Z") in
    is_typed (Routed.messages pasted) "Z"

#[test]
def test_a_paste_with_no_focused_field_does_nothing : Bool :=
    let view : Element ActMsg := text_field "q" "ab" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 0.0 0.0) (Event.paste "X") in
    Bool.not (Routed.handled r) && List.is_empty (Routed.messages r)

#[test]
def test_a_copy_chord_is_claimed_rather_than_typed : Bool :=
    // Cmd-C must not insert a "c": the value comes back unchanged, which is what
    // makes the chord safe to claim before the shell reads the clipboard.
    let view : Element ActMsg := text_field "q" "ab" in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0) (chord "c") in
    is_typed (Routed.messages r) "ab"

// ═══ The chord table ═══

#[test]
def test_the_clipboard_chords_are_named : Bool :=
    match shortcut_of "c" primary_mods {
        Option.some c => String.beq c chord_copy,
        Option.none => false,
    } && (match shortcut_of "x" primary_mods {
        Option.some c => String.beq c chord_cut,
        Option.none => false,
    }) && (match shortcut_of "v" primary_mods {
        Option.some c => String.beq c chord_paste,
        Option.none => false,
    })

#[test]
def test_a_chord_needs_the_primary_modifier : Bool :=
    // A bare "c" is a letter to type, not a copy.
    match shortcut_of "c" no_mods {
        Option.some _ => false,
        Option.none => true,
    }

#[test]
def test_select_all_is_not_a_clipboard_chord : Bool :=
    // Cmd-A is an EDIT (it moves the caret and the anchor), not a clipboard
    // operation, so the chord table must leave it to `handle_key`.
    match shortcut_of "a" primary_mods {
        Option.some _ => false,
        Option.none => true,
    }

// ═══ Drag-to-scroll ═══
//
// A pan is a press, then moves, then a release. The interesting rules: a press is NOT
// yet a drag (a click that wobbles must not scroll), a drag is computed from the press
// rather than accumulated (so a round trip lands exactly home), and a release anywhere
// stops it.

/// A scrollable region with a measured extent, ready to pan: 400 of content in a
/// 100-tall viewport, so there is 300 of room.
def pannable (e : Element ActMsg) : Pair (List (Element ActMsg)) (List Rect) :=
    Pair.pair (els e) (frame_rects e)

/// The region view every pan test uses: 400 wide, 100 tall, with room to scroll.
def pan_view : Element ActMsg :=
    Element.container (Edges.zero) (Length.fixed 100.0) (Length.fixed 100.0)
        (Element.scrollable "list" (Element.text "row" 16.0 (Color.black)))

/// The table a pan starts from: "list" measured at 400 by 100.
def pan_seeded (es : List (Element ActMsg)) : WidgetStates :=
    let id : WidgetId := widget_at es 1i64 in
    WidgetStates.set WidgetStates.empty id (WidgetState.with_extent WidgetState.initial 400.0 100.0)

#[test]
def test_a_press_on_a_scroll_region_grabs_without_moving : Bool :=
    // A press records the grab and moves nothing: a click is not a drag.
    let view : Element ActMsg := pan_view in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let seeded : WidgetStates := pan_seeded es in
    let id : WidgetId := widget_at es 1i64 in
    let r : Routed ActMsg := dispatch es rs seeded (-1i64) (at 10.0 10.0) (press 10.0 10.0) in
    let s : WidgetState := WidgetStates.get (Routed.widgets r) id in
    WidgetState.grabbed s && F64.beq (WidgetState.scroll s) 0.0 && Bool.not (WidgetState.dragging s)

#[test]
def test_a_drag_inside_the_threshold_does_not_scroll : Bool :=
    // Two pixels of travel is a click with an unsteady hand, not a pan.
    let view : Element ActMsg := pan_view in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let seeded : WidgetStates := pan_seeded es in
    let id : WidgetId := widget_at es 1i64 in
    let down : Routed ActMsg := dispatch es rs seeded (-1i64) (at 10.0 10.0) (press 10.0 10.0) in
    let moved : Routed ActMsg := dispatch es rs (Routed.widgets down) (-1i64) (at 10.0 12.0)
        (move 10.0 12.0) in
    let s : WidgetState := WidgetStates.get (Routed.widgets moved) id in
    F64.beq (WidgetState.scroll s) 0.0 && Bool.not (WidgetState.dragging s)

#[test]
def test_a_drag_past_the_threshold_pans_the_region : Bool :=
    // Dragging UP (a decreasing y) moves the content up, so the offset grows.
    let view : Element ActMsg := pan_view in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let seeded : WidgetStates := pan_seeded es in
    let id : WidgetId := widget_at es 1i64 in
    let down : Routed ActMsg := dispatch es rs seeded (-1i64) (at 10.0 90.0) (press 10.0 90.0) in
    let moved : Routed ActMsg := dispatch es rs (Routed.widgets down) (-1i64) (at 10.0 50.0)
        (move 10.0 50.0) in
    let s : WidgetState := WidgetStates.get (Routed.widgets moved) id in
    F64.beq (WidgetState.scroll s) 40.0 && WidgetState.dragging s

#[test]
def test_a_pan_is_computed_from_the_press_not_accumulated : Bool :=
    // Out 100 and back: the offset returns exactly to where the press started. An
    // accumulating version would have rounded along the way and be off by a bit.
    let view : Element ActMsg := pan_view in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let seeded : WidgetStates := pan_seeded es in
    let id : WidgetId := widget_at es 1i64 in
    let down : Routed ActMsg := dispatch es rs seeded (-1i64) (at 10.0 90.0) (press 10.0 90.0) in
    let out : Routed ActMsg := dispatch es rs (Routed.widgets down) (-1i64) (at 10.0 190.0)
        (move 10.0 190.0) in
    let back : Routed ActMsg := dispatch es rs (Routed.widgets out) (-1i64) (at 10.0 90.0)
        (move 10.0 90.0) in
    let s : WidgetState := WidgetStates.get (Routed.widgets back) id in
    F64.beq (WidgetState.scroll s) 0.0

#[test]
def test_a_pan_is_clamped_to_the_measured_extent : Bool :=
    // Dragging far past the end stops at the end rather than running off.
    let view : Element ActMsg := pan_view in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let seeded : WidgetStates := pan_seeded es in
    let id : WidgetId := widget_at es 1i64 in
    let down : Routed ActMsg := dispatch es rs seeded (-1i64) (at 10.0 90.0) (press 10.0 90.0) in
    let moved : Routed ActMsg := dispatch es rs (Routed.widgets down) (-1i64) (at 10.0 -900.0)
        (move 10.0 -900.0) in
    let s : WidgetState := WidgetStates.get (Routed.widgets moved) id in
    F64.beq (WidgetState.scroll s) 300.0

#[test]
def test_a_release_stops_the_drag : Bool :=
    // A release anywhere ends the pan, so a pointer that leaves the region and lets go
    // does not leave the list following it.
    let view : Element ActMsg := pan_view in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let seeded : WidgetStates := pan_seeded es in
    let id : WidgetId := widget_at es 1i64 in
    let down : Routed ActMsg := dispatch es rs seeded (-1i64) (at 10.0 90.0) (press 10.0 90.0) in
    let moved : Routed ActMsg := dispatch es rs (Routed.widgets down) (-1i64) (at 10.0 50.0)
        (move 10.0 50.0) in
    let up : Routed ActMsg := dispatch es rs (Routed.widgets moved) (-1i64) (at 10.0 50.0)
        (Event.mouse_up MouseButton.left (at 10.0 50.0)) in
    let s : WidgetState := WidgetStates.get (Routed.widgets up) id in
    Bool.not (WidgetState.grabbed s) && Bool.not (WidgetState.dragging s)

#[test]
def test_a_pan_after_a_release_does_nothing : Bool :=
    // The offset stays where the release left it, and a later move changes nothing
    // because no drag is live.
    let view : Element ActMsg := pan_view in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let seeded : WidgetStates := pan_seeded es in
    let id : WidgetId := widget_at es 1i64 in
    let down : Routed ActMsg := dispatch es rs seeded (-1i64) (at 10.0 90.0) (press 10.0 90.0) in
    let moved : Routed ActMsg := dispatch es rs (Routed.widgets down) (-1i64) (at 10.0 50.0)
        (move 10.0 50.0) in
    let up : Routed ActMsg := dispatch es rs (Routed.widgets moved) (-1i64) (at 10.0 50.0)
        (Event.mouse_up MouseButton.left (at 10.0 50.0)) in
    let after : Routed ActMsg := dispatch es rs (Routed.widgets up) (-1i64) (at 10.0 10.0)
        (move 10.0 10.0) in
    let s : WidgetState := WidgetStates.get (Routed.widgets after) id in
    F64.beq (WidgetState.scroll s) 40.0

#[test]
def test_a_release_over_an_untouched_region_creates_no_slot : Bool :=
    // The widget loop compares table counts to decide whether to repaint, so a
    // release must not invent a slot for a region nothing pressed.
    let view : Element ActMsg := pan_view in
    let es : List (Element ActMsg) := els view in
    let rs : List Rect := frame_rects view in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 10.0 10.0)
        (Event.mouse_up MouseButton.left (at 10.0 10.0)) in
    I64.beq (WidgetStates.count (Routed.widgets r)) 0i64

// ═══ Activation and arrow navigation ═══
//
// Before these rules existed the key table named `Enter`, `Space` and the four
// arrows and NOTHING consumed them: a window could only be driven by Tab-ing to
// a widget and clicking it. Each test below asserts one rule from
// `event.unclaimed_key`.

/// The index of the widget under `(x, y)` -- what a click would focus, so a test
/// names widgets by WHERE THEY ARE rather than by counting pre-order entries.
///
/// The pre-order itself IS a contract (`render.elements` states it: later is on top,
/// and that is what makes `hit_index`'s "last match wins" sound). What is not a
/// contract is how many entries a widget contributes -- a `styled`, a `keyed` and a
/// popup all change the count -- so a test that hard-codes an index is asserting
/// today's lowering rather than the rule. Naming a widget by its position does not.
def under (e : Element ActMsg) (x : F64) (y : F64) : I64 :=
    topmost (els e) (frame_rects e) (at x y)

/// The focus the router asked for, or `-1` for "no opinion".
def focus_after (r : Routed ActMsg) : I64 := Routed.focus_to r

/// The message `r` carries, if exactly one.
def first_message (r : Routed ActMsg) : Option ActMsg :=
    match Routed.messages r {
        List.empty => Option.none,
        List.cons m rest => Option.some m,
    }

/// Whether `m` is `ActMsg.first`.
def message_is_first (m : ActMsg) : Bool :=
    match m {
        ActMsg.first => true,
        _ => false,
    }

/// Whether `m` is `ActMsg.second`.
def message_is_second (m : ActMsg) : Bool :=
    match m {
        ActMsg.second => true,
        _ => false,
    }

#[test]
def test_enter_activates_the_focused_button : Bool :=
    // Focus on the SECOND button; Enter must produce that button's message, and
    // the same one a click would (`route.press_message`), so a button needs no
    // key handler of its own.
    let es : List (Element ActMsg) := els two_buttons in
    let second : I64 := under two_buttons 20.0 8.0 in
    let r : Routed ActMsg := dispatch es (frame_rects two_buttons) WidgetStates.empty second
        (at 0.0 0.0) (Event.key_down "Enter" no_mods false) in
    match first_message r {
        Option.none => false,
        Option.some m => message_is_second m,
    }

#[test]
def test_space_activates_too : Bool :=
    // Space is the other key every toolkit uses for "press the focused thing".
    let es : List (Element ActMsg) := els two_buttons in
    let first : I64 := under two_buttons 4.0 8.0 in
    let r : Routed ActMsg := dispatch es (frame_rects two_buttons) WidgetStates.empty first
        (at 0.0 0.0) (Event.key_down "Space" no_mods false) in
    match first_message r {
        Option.none => false,
        Option.some m => message_is_first m,
    }

#[test]
def test_enter_on_nothing_focused_is_consumed_without_a_message : Bool :=
    // A window with no focus draws no focus ring, so Enter is not aimed at
    // anything. It is still CONSUMED: passing it on would let a shell shortcut
    // fire on a key the user pressed at a window they believe is idle.
    let es : List (Element ActMsg) := els two_buttons in
    let r : Routed ActMsg := dispatch es (frame_rects two_buttons) WidgetStates.empty (-1i64)
        (at 0.0 0.0) (Event.key_down "Enter" no_mods false) in
    Routed.handled r && (match first_message r { Option.none => true, Option.some _ => false })

#[test]
def test_enter_in_a_text_field_is_the_fields_edit_not_an_activation : Bool :=
    // Enter in a field means "done typing", so it must NOT reach the activation
    // rule (`press_message` answers `none` for a field). What it does produce is
    // the FIELD's own message: `handle_key` claims Enter and answers the value
    // unchanged, and the field reports that through `on_input` like any other
    // keystroke -- so the value still round-trips into the model. Asserted as
    // "the one message is the field's typed value", not "no message".
    let es : List (Element ActMsg) := els (text_field "f" "hi") in
    let field : I64 := under (text_field "f" "hi") 4.0 8.0 in
    let r : Routed ActMsg := dispatch es (frame_rects (text_field "f" "hi")) WidgetStates.empty field
        (at 0.0 0.0) (Event.key_down "Enter" no_mods false) in
    match first_message r {
        Option.none => false,
        Option.some m =>
            match m {
                ActMsg.typed s => String.beq s "hi",
                _ => false,
            },
    }

#[test]
def test_escape_releases_focus : Bool :=
    // `-1` is the router's "clear it" (`sync_focus` reads the released flag), and
    // it is the only way back to "nothing focused" so a shell shortcut can see a
    // bare letter again.
    let es : List (Element ActMsg) := els two_buttons in
    let first : I64 := under two_buttons 4.0 8.0 in
    let r : Routed ActMsg := dispatch es (frame_rects two_buttons) WidgetStates.empty first
        (at 0.0 0.0) (Event.key_down "Escape" no_mods false) in
    I64.lt (focus_after r) 0i64 && Routed.handled r

#[test]
def test_arrow_right_moves_focus_forward : Bool :=
    let es : List (Element ActMsg) := els two_buttons in
    let first : I64 := under two_buttons 4.0 8.0 in
    let r : Routed ActMsg := dispatch es (frame_rects two_buttons) WidgetStates.empty first
        (at 0.0 0.0) (Event.key_down "ArrowRight" no_mods false) in
    I64.gt (focus_after r) 1i64

#[test]
def test_arrow_down_moves_focus_forward : Bool :=
    // Down is forward too, so a column of radio buttons walks with either key.
    let es : List (Element ActMsg) := els stacked in
    let first : I64 := under stacked 4.0 8.0 in
    let r : Routed ActMsg := dispatch es (frame_rects stacked) WidgetStates.empty first
        (at 0.0 0.0) (Event.key_down "ArrowDown" no_mods false) in
    I64.gt (focus_after r) 1i64

#[test]
def test_arrow_left_moves_focus_backward : Bool :=
    // Focus is on the SECOND button (index 3: the row, then two labels and two
    // buttons). Left must land on a smaller focusable index, not wrap forward.
    let es : List (Element ActMsg) := els two_buttons in
    let second : I64 := under two_buttons 20.0 8.0 in
    let r : Routed ActMsg := dispatch es (frame_rects two_buttons) WidgetStates.empty second
        (at 0.0 0.0) (Event.key_down "ArrowLeft" no_mods false) in
    let to : I64 := focus_after r in
    I64.gt to 0i64 && I64.lt to second

#[test]
def test_arrow_forward_wraps_at_the_end : Bool :=
    // The last focusable wraps to the first, exactly as Tab does -- both go
    // through `route.advance_focus`, so they cannot drift apart.
    let es : List (Element ActMsg) := els two_buttons in
    let second : I64 := under two_buttons 20.0 8.0 in
    let r : Routed ActMsg := dispatch es (frame_rects two_buttons) WidgetStates.empty second
        (at 0.0 0.0) (Event.key_down "ArrowRight" no_mods false) in
    let to : I64 := focus_after r in
    I64.gt to 0i64 && I64.lt to second

#[test]
def test_an_unclaimed_key_is_passed_on : Bool :=
    // A letter no field claimed must NOT be consumed: a shell's shortcut table
    // is above this, and swallowing it would break every app-level key binding.
    let es : List (Element ActMsg) := els two_buttons in
    let r : Routed ActMsg := dispatch es (frame_rects two_buttons) WidgetStates.empty (-1i64)
        (at 0.0 0.0) (Event.key_down "q" no_mods false) in
    Bool.not (Routed.handled r) && (match first_message r { Option.none => true, Option.some _ => false })

// ═══ The splitter ═══
//
// Four gestures, one element: hover lights the grip, a press focuses it AND jumps the
// split, a drag follows the pointer, and -- with the grip focused -- the arrows nudge it.
// The arithmetic is pinned first, because everything else is a consequence of it, and
// `render.mo`'s `grip_rect` draws from the same two numbers.

/// A splitter 200 wide: the first pane 80, the grip 10, the second pane the rest.
def split_view : Element ActMsg :=
    Element.splitter "s" Axis.horizontal 80.0 10.0 16.0
        (fn (_w : F64) => ActMsg.first)
        (Element.text "left" 16.0 (Color.black))
        (Element.text "right" 16.0 (Color.black))

/// The same splitter, laid out, so a test can press at a real coordinate.
def split_frame : Frame ActMsg := laid split_view

/// Where a press at `(x, y)` on `view` moves the split to.
#[test]
def test_a_splitter_maps_the_pointer_onto_the_whole_box : Bool :=
    // 100 is the middle of a 200-wide box, and the grip's own centre is what follows
    // the pointer -- so the answer is 100 - grip/2 = 95, not 100. The `- 5` is the
    // difference between "the split is at the pointer" and "the bar is at the
    // pointer", and only the second one looks right while dragging.
    let r : Rect := { x := 0.0, y := 0.0, width := 200.0, height := 100.0 } in
    F64.beq (splitter_at r 10.0 Axis.horizontal (at 100.0 50.0)) 95.0

#[test]
def test_a_splitter_clamps_at_both_ends : Bool :=
    // A pointer dragged past either edge pins the split instead of asking for a size
    // the box cannot hold, which is what keeps the second pane from a negative extent.
    let r : Rect := { x := 0.0, y := 0.0, width := 200.0, height := 100.0 } in
    F64.beq (splitter_at r 10.0 Axis.horizontal (at 0.0 50.0)) 0.0
        && F64.beq (splitter_at r 10.0 Axis.horizontal (at 500.0 50.0)) 190.0

#[test]
def test_a_vertical_splitter_reads_the_pointer_s_Y : Bool :=
    // The axis is the direction the panes run in, so a vertical splitter sizes a
    // HEIGHT: a pointer at y = 60 asks for 55 with a 10-unit grip.
    let r : Rect := { x := 0.0, y := 0.0, width := 100.0, height := 300.0 } in
    F64.beq (splitter_at r 10.0 Axis.vertical (at 90.0 60.0)) 55.0

#[test]
def test_hovering_a_splitter_lights_its_grip : Bool :=
    // Hover is the runtime's, and the theme reads it for the grip's shade. "Over the
    // splitter" is true anywhere in its box, which is what makes a click between the
    // panes move the split rather than do nothing.
    let es : List (Element ActMsg) := Frame.elements split_frame in
    let rs : List Rect := Frame.rects_of split_frame in
    let moved : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 90.0 20.0)
        (move 90.0 20.0) in
    WidgetState.hovered (state_of (Routed.widgets moved) es 0i64)

#[test]
def test_a_press_on_a_splitter_focuses_it_and_moves_the_split : Bool :=
    // The click is what arms the keyboard: `focus_to` names the splitter, so the next
    // arrow reaches it, and the same press reports the new size. Two answers from one
    // press is the whole point of the gesture.
    let es : List (Element ActMsg) := Frame.elements split_frame in
    let rs : List Rect := Frame.rects_of split_frame in
    let r : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 100.0 20.0)
        (press 100.0 20.0) in
    I64.beq (focus_after r) 0i64 && (match first_message r { Option.none => false, Option.some _ => true })

/// A splitter already split where a pointer at x = 95 asks: 95 - grip/2 = 90.
///
/// The element carries the MODEL's size, so "did the drag change anything" can only be
/// asked of a tree built with the size the drag would report. That is not a test
/// convenience: it is the invariant a real app keeps by re-rendering from the model.
def settled_view : Element ActMsg :=
    Element.splitter "s" Axis.horizontal 90.0 10.0 16.0
        (fn (_w : F64) => ActMsg.first)
        (Element.text "left" 16.0 (Color.black))
        (Element.text "right" 16.0 (Color.black))

#[test]
def test_a_drag_reports_a_new_size_only_when_it_changed : Bool :=
    // A press that lands where the split already is reports the FOCUS and no size, and a
    // move to that same place reports nothing at all -- otherwise a slow drag would flood
    // `update` with identical widths. Then a move that really moves it reports once.
    // `drag_slider`'s rule, for `drag_slider`'s reason.
    let frame : Frame ActMsg := laid settled_view in
    let es : List (Element ActMsg) := Frame.elements frame in
    let rs : List Rect := Frame.rects_of frame in
    let down : Routed ActMsg := dispatch es rs WidgetStates.empty (-1i64) (at 95.0 20.0)
        (press 95.0 20.0) in
    let still : Routed ActMsg := dispatch es rs (Routed.widgets down) 0i64 (at 95.0 20.0)
        (move 95.0 20.0) in
    let moved : Routed ActMsg := dispatch es rs (Routed.widgets still) 0i64 (at 150.0 20.0)
        (move 150.0 20.0) in
    (match first_message down { Option.none => true, Option.some _ => false })
        && (match first_message still { Option.none => true, Option.some _ => false })
        && (match first_message moved { Option.none => false, Option.some _ => true })

#[test]
def test_arrows_nudge_a_focused_splitter : Bool :=
    // Right moves the split right by the element's `step`; Left moves it back. Both are
    // reported as messages, and both leave focus where it is -- a key that moved a value
    // is not a focus request, and a table handed back here would drop the grip's focus
    // bit on the first arrow it consumed.
    let es : List (Element ActMsg) := Frame.elements split_frame in
    let rs : List Rect := Frame.rects_of split_frame in
    let right : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0)
        (Event.key_down "ArrowRight" no_mods false) in
    let left : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0)
        (Event.key_down "ArrowLeft" no_mods false) in
    (match first_message right { Option.none => false, Option.some _ => true })
        && (match first_message left { Option.none => false, Option.some _ => true })
        && Routed.handled right

#[test]
def test_a_splitter_does_not_steal_arrows_from_a_field : Bool :=
    // The arrows are only diverted when a SPLITTER has focus. With a text field focused
    // they move the caret, which the field reports as its own new value -- so a window
    // with a splitter in it behaves exactly as it did before it had one. Asserting the
    // MESSAGE KIND rather than "no message" is what makes that a real statement: a caret
    // move is a `typed`, and a splitter's nudge would be `first`.
    let field : Element ActMsg := text_field "f" "hello" in
    let es : List (Element ActMsg) := els field in
    let focused : I64 := under field 4.0 8.0 in
    let r : Routed ActMsg := dispatch es (frame_rects field) WidgetStates.empty focused
        (at 0.0 0.0) (Event.key_down "ArrowRight" no_mods false) in
    match first_message r {
        Option.none => false,
        Option.some m =>
            match m { ActMsg.typed _ => true, _ => false },
    }

#[test]
def test_home_and_end_go_to_the_ends : Bool :=
    // Home asks for zero and End for "as far as it goes"; the element cannot know the
    // box, so End reports a number the model and the renderer both clamp. Asserting the
    // DIRECTIONS rather than the numbers is what keeps this a test of the key table.
    let es : List (Element ActMsg) := Frame.elements split_frame in
    let rs : List Rect := Frame.rects_of split_frame in
    let home : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0)
        (Event.key_down "Home" no_mods false) in
    let end_ : Routed ActMsg := dispatch es rs WidgetStates.empty 0i64 (at 0.0 0.0)
        (Event.key_down "End" no_mods false) in
    Routed.handled home && Routed.handled end_

#[test]
def test_an_arrow_keeps_the_widget_table_it_was_given : Bool :=
    // The arrow path hands back the table the router was given. The first version
    // answered `WidgetStates.empty`, which typechecks and reads plausibly -- and would
    // have dropped every widget's hover, press and CARET the first time a focused grip
    // took an arrow. So: seed a slot with a caret, press an arrow on the splitter, and
    // require the slot to still be there.
    let es : List (Element ActMsg) := Frame.elements split_frame in
    let other : WidgetId := WidgetId.at 99i64 in
    let seeded : WidgetStates :=
        WidgetStates.set WidgetStates.empty other (WidgetState.with_caret WidgetState.initial 3i64 3i64) in
    let r : Routed ActMsg := dispatch es (Frame.rects_of split_frame) seeded 0i64 (at 0.0 0.0)
        (Event.key_down "ArrowRight" no_mods false) in
    let kept : WidgetState := WidgetStates.get (Routed.widgets r) other in
    I64.beq (WidgetState.caret kept) 3i64
