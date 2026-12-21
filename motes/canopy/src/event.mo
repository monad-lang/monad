/// Interaction: turning pointer and keyboard events into widget-state updates and
/// messages.
///
/// `route.mo` answers "which message does a press produce?". That was enough for a
/// counter, which is buttons all the way down. A widget layer needs three more
/// answers, and all of them are about STATE rather than messages:
///
///   * **Hover.** The pointer moved, so which widget is under it? A widget's hover
///     flag is runtime state, and a theme paints from it.
///   * **Drag.** A slider's value follows the pointer while the button is held:
///     a press, then a stream of `cursor_moved` events, then a release. The
///     interesting part is that the SECOND half of a drag is a pointer MOVE, which
///     `route.mo` maps to no message at all.
///   * **Keys.** A keystroke belongs to the focused text field, which edits its
///     value and its caret and reports the new value as a message.
///
/// So routing one event yields a `Routed`: the state table afterwards, the
/// messages it produced, whether to repaint, whether a widget consumed the event,
/// and whether the event asks to move focus.
///
/// ## Why a hover change produces no message
///
/// The app's model has no business knowing the pointer is over a button, and a
/// widget that reported it would make every app carry `hovered : Bool` fields.
/// That is the whole reason this state is runtime-owned (the plan's "apps never
/// see it"). A theme reads it through `WidgetStates.statuses`.
///
/// ## Identity, not index
///
/// Every lookup below goes through `WidgetId.of_element`, so a widget's flags land
/// on the same slot whether or not a sibling moved. The INDEX is still how a rect
/// is found -- the layout's pre-order is the only addressing the solver offers --
/// but only for the frame being routed.
use canopy_layout {Axis, Point, Rect, Size}
use canopy_layout {TextMetrics}
use lib::input {
    Field, Field.of_state, Field.selection, Field.value, delete_selection, insert,
    caret_at_x, text_offset,
}
use lib::keys {
    consumes, handle_key, key_down, key_end, key_home, key_left, key_right, key_up,
}
use lib::route {advance_focus, focusables, hits, press_message}
use canopy_paint {Color}
use lib::types {Element, Event, Modifiers}
use lib::widget {
    WidgetId, WidgetId.of_element, WidgetState, WidgetStates,
    WidgetState.dragged_to, WidgetState.grab_at, WidgetState.grab_scroll, WidgetState.grabbed,
    WidgetState.release_drag, WidgetState.with_focus, WidgetStates.get, WidgetStates.set,
    WidgetStates.has,
}

/// What routing one event produced.
///
/// A single-constructor `type` rather than a `struct`, because it carries `Msg`
/// and a parameterized `struct` does not parse (the same constraint `Frame`,
/// `Runtime` and `Step` are under). Its answers are nested into `Pair`s rather
/// than written as constructor fields, for the same reason `Step`'s are: a
/// six-binder positional match needs five wildcards per projection, and nested
/// pairs let each projection bind exactly one thing.
///
/// The sixth answer is the CLIPBOARD: a copy or a cut produces text that has to
/// reach the system clipboard, and that is an effect the pure layer cannot
/// perform. So routing REPORTS it instead (`Routed.clipboard`) and the shell puts
/// it where it belongs. `""` means "nothing to copy", which is why the field is a
/// `String` rather than an `Option`: an empty selection and no request at all
/// have the same consequence (leave the clipboard alone), so distinguishing them
/// would make every shell write a match that does nothing in one arm.
pub type Routed (Msg : Type) {
    routed (parts : Pair (List Msg) (Pair WidgetStates (Pair Bool (Pair I64 (Pair Bool String))))),
}

/// The six fields, unpacked once.
def routed_parts {Msg : Type} (r : Routed Msg)
    : Pair (List Msg) (Pair WidgetStates (Pair Bool (Pair I64 (Pair Bool String)))) :=
    match r { Routed.routed p => p }

/// The messages this event produced.
pub def Routed.messages (r : Routed Msg) : List Msg :=
    match routed_parts r {
        Pair.pair ms rest => ms,
    }

/// The widget table after this event.
pub def Routed.widgets (r : Routed Msg) : WidgetStates :=
    match routed_parts r {
        Pair.pair ms rest =>
            match rest {
                Pair.pair ws inner => ws,
            },
    }

/// Whether the runtime should repaint.
pub def Routed.redraw (r : Routed Msg) : Bool :=
    match routed_parts r {
        Pair.pair ms rest =>
            match rest {
                Pair.pair ws inner =>
                    match inner {
                        Pair.pair b tail => b,
                    },
            },
    }

/// The index focus should move to, or `-1` for "leave it alone". A press on a text
/// field asks for focus; a press on empty space asks for nothing.
pub def Routed.focus_to (r : Routed Msg) : I64 :=
    match routed_parts r {
        Pair.pair ms rest =>
            match rest {
                Pair.pair ws inner =>
                    match inner {
                        Pair.pair b tail =>
                            match tail {
                                Pair.pair f rest2 => f,
                            },
                    },
            },
    }

/// Whether a widget consumed this event -- a drag in progress, a keystroke a
/// focused field took. A shell uses it to decide whether an unhandled key should
/// fall through to its own shortcuts.
pub def Routed.handled (r : Routed Msg) : Bool :=
    match routed_parts r {
        Pair.pair ms rest =>
            match rest {
                Pair.pair ws inner =>
                    match inner {
                        Pair.pair b tail =>
                            match tail {
                                Pair.pair f rest2 =>
                                    match rest2 {
                                        Pair.pair consumed clip => consumed,
                                    },
                            },
                    },
            },
    }

/// The text a copy or a cut produced, or `""` for "nothing to put on the
/// clipboard".
///
/// The one answer a shell must ACT on rather than merely observe: a copy whose
/// text never reaches the system clipboard is a copy that silently did nothing.
/// `canopy_desktop`'s widget loop reads it after every routed event and calls
/// `sdl3`'s `set_clipboard`; `canopy_web`'s shell hands it to
/// `navigator.clipboard`.
pub def Routed.clipboard (r : Routed Msg) : String :=
    match routed_parts r {
        Pair.pair ms rest =>
            match rest {
                Pair.pair ws inner =>
                    match inner {
                        Pair.pair b tail =>
                            match tail {
                                Pair.pair f rest2 =>
                                    match rest2 {
                                        Pair.pair consumed clip => clip,
                                    },
                            },
                    },
            },
    }

/// Build a `Routed` from its answers.
///
/// Every construction site in this module goes through this (or a named helper
/// below), so nesting the fields is invisible above it.
pub def routed_of {Msg : Type} (ms : List Msg) (ws : WidgetStates) (redraw : Bool)
    (focus_to : I64) (consumed : Bool) (clipboard : String) : Routed Msg :=
    let tail2 : Pair Bool String := Pair.pair consumed clipboard in
    let tail : Pair I64 (Pair Bool String) := Pair.pair focus_to tail2 in
    let inner : Pair Bool (Pair I64 (Pair Bool String)) := Pair.pair redraw tail in
    let mid : Pair WidgetStates (Pair Bool (Pair I64 (Pair Bool String))) := Pair.pair ws inner in
    let parts : Pair (List Msg) (Pair WidgetStates (Pair Bool (Pair I64 (Pair Bool String)))) :=
        Pair.pair ms mid in
    Routed.routed parts

/// Nothing happened.
pub def quiet {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws false (-1i64) false ""

/// The state changed and the runtime should repaint.
pub def changed {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws true (-1i64) false ""

/// One message, a repaint, and the event consumed.
pub def say {Msg : Type} (m : Msg) (ws : WidgetStates) : Routed Msg :=
    routed_of (List.cons m List.empty) ws true (-1i64) true ""

/// One message, a repaint, and the event consumed -- with focus going to `to`.
///
/// Activation needs this rather than `say`: `focus_to` of `-1` means "RELEASE
/// focus", so a keystroke that fired the focused button through `say` would blur
/// it as it fired (`sync_focus` reads the released flag). Keeping focus where it
/// already was is what lets Enter be pressed twice.
pub def say_at {Msg : Type} (m : Msg) (ws : WidgetStates) (to : I64) : Routed Msg :=
    routed_of (List.cons m List.empty) ws true to true ""

/// Nothing visible changed, but a widget consumed the event (a keystroke that
/// moved a caret, a drag that stalled at the track's end).
pub def consumed_quietly {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws false (-1i64) true ""

/// A repaint with no message -- a hover change, a released press.
pub def repaint {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws true (-1i64) false ""

/// A repaint with no message, CONSUMED -- a wheel that scrolled a region. A
/// scroll is not a message (the offset is runtime state) but it IS this widget's
/// event, so a shell must not also treat the wheel as its own shortcut.
pub def repaint_consumed {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws true (-1i64) true ""

/// A message and a repaint, not consumed: the event reached a widget and produced
/// work, but the widget does not claim it for a shortcut.
pub def changed_by {Msg : Type} (m : Msg) (ws : WidgetStates) : Routed Msg :=
    routed_of (List.cons m List.empty) ws true (-1i64) false ""

/// Focus moves to `i`, nothing repaints yet (the next frame will).
pub def focus_on {Msg : Type} (ws : WidgetStates) (i : I64) : Routed Msg :=
    routed_of List.empty ws true i true ""

/// A COPY's text: consumed, with no widget state change and no message, because a
/// copy does not edit anything. The shell puts `text` on the system clipboard.
/// `clip_say` is the CUT form, which additionally reports the shortened value.
pub def clip {Msg : Type} (ws : WidgetStates) (text : String) : Routed Msg :=
    routed_of List.empty ws true (-1i64) true text

/// One message, a repaint, consumed, and clipboard text -- what a CUT reports: the
/// field's value changed (a message) and the removed text has to reach the
/// clipboard.
pub def clip_say {Msg : Type} (m : Msg) (ws : WidgetStates) (text : String) : Routed Msg :=
    routed_of (List.cons m List.empty) ws true (-1i64) true text

// ═══ The interactive elements ═══

/// Whether a widget reacts to the pointer at all.
///
/// Hover tracking only looks at these, so moving over a button's LABEL does not
/// clear the button's hover: the label is inside the button's rect and "topmost
/// wins" would otherwise pick the label and leave the button unlit. That is the
/// same reasoning `route.mo`'s `interactive` is built on, extended to the slider.
pub def reacts (e : Element Msg) : Bool :=
    match e {
        Element.button label on_press => true,
        Element.checkbox label checked on_toggle => true,
        Element.text_input id value px ink on_input => true,
        Element.slider id value lo hi colors on_change => true,
        // A splitter reacts because its GRIP is what the pointer is for: hover is what
        // tells a user the bar can be dragged, and focus is what makes the arrow keys
        // reach it. Its rect is the whole box, so a press anywhere between the panes
        // moves the split -- which is what a splitter does everywhere else.
        Element.splitter id axis size grip step on_move first second => true,
        _ => false,
    }

/// Whether a widget takes keyboard focus. Every interactive widget does for now;
/// a slider that wanted arrow-key adjustment would use the same flag.
pub def focusable (e : Element Msg) : Bool := reacts e

/// The topmost interactive element's index under `p`, or -1.
///
/// Walks the whole pre-order and keeps the LAST containing rect: later means
/// deeper or later-sibling, and a `stack`'s later layer paints on top, so "last
/// match wins" is "topmost wins".
#[terminating]
pub def topmost (es : List (Element Msg)) (rs : List Rect) (p : Point) : I64 :=
    topmost_go es rs p 0i64 (-1i64)

#[terminating]
def topmost_go (es : List (Element Msg)) (rs : List Rect) (p : Point) (i : I64) (best : I64)
    : I64 :=
    match es {
        List.empty => best,
        List.cons e rest =>
            match rs {
                List.empty => best,
                List.cons r rest_r =>
                    if reacts e && hits r p
                    then topmost_go rest rest_r p (I64.add i 1i64) i
                    else topmost_go rest rest_r p (I64.add i 1i64) best,
            },
    }

/// `rs` at `i`, or an empty rect. The layout's pre-order is the only addressing a
/// frame offers, so a rect lookup is always one of these.
#[terminating]
pub def rect_at (rs : List Rect) (i : I64) : Rect :=
    match rs {
        List.empty => Rect.zero,
        List.cons r rest => if I64.beq i 0i64 then r else rect_at rest (I64.sub i 1i64),
    }

/// `es` at `i`, if the tree is that deep.
#[terminating]
pub def element_at (es : List (Element Msg)) (i : I64) : Option (Element Msg) :=
    match es {
        List.empty => Option.none,
        List.cons e rest =>
            if I64.beq i 0i64 then Option.some e else element_at rest (I64.sub i 1i64),
    }

// ═══ Hover ═══

/// `ws` with the hover flag set exactly on the interactive widget under `p`, and
/// cleared on every other one.
///
/// "Exactly one" is the correctness condition. The naive version -- set the new
/// widget in, never clear the old -- leaves a trail of lit widgets behind the
/// pointer, which is the commonest hover bug there is. Clearing is why this walks
/// the tree rather than setting one slot.
pub def hover_at {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (p : Point) : WidgetStates :=
    let hit : I64 := topmost es rs p in
    hover_apply es rs ws hit 0i64

#[terminating]
def hover_apply {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (hit : I64) (i : I64) : WidgetStates :=
    match es {
        List.empty => ws,
        List.cons e rest =>
            match rs {
                List.empty => ws,
                List.cons r rest_r =>
                    let ws2 : WidgetStates :=
                        if reacts e
                        then set_slot ws i e (I64.beq i hit) FlagSlot.slot_hover
                        else ws in
                    hover_apply rest rest_r ws2 hit (I64.add i 1i64),
            },
    }

/// `ws` with `id`'s flag set to `on`, where "the flag" is whichever of the three
/// interaction flags the caller names.
///
/// One function for all three because the shape is identical and duplicating it
/// is how the arms drift apart. The selector is `FlagSlot` rather than a Bool pair
/// because a call site reading `set_flag ws i e on slot_hover` is checkable and
/// `set_flag ws i e on true` is not. (Named `FlagSlot`, not `Slot`: `init::view`'s
/// opaque linear `Slot` is implicitly in scope and the Rust host resolves the
/// short name to it.)
#[terminating]
def set_slot {Msg : Type} (ws : WidgetStates) (i : I64) (e : Element Msg) (on : Bool)
    (slot : FlagSlot) : WidgetStates :=
    let id : WidgetId := WidgetId.of_element i e in
    let s : WidgetState := WidgetStates.get ws id in
    WidgetStates.set ws id (apply_slot s on slot)

/// Which interaction flag a `WidgetState` update touches.
pub type FlagSlot {
    slot_hover,
    slot_press,
    slot_focus,
}

/// `s` with one flag set.
def apply_slot (s : WidgetState) (on : Bool) (slot : FlagSlot) : WidgetState :=
    match slot {
        FlagSlot.slot_hover => WidgetState.with_hover s on,
        FlagSlot.slot_press => WidgetState.with_press s on,
        FlagSlot.slot_focus => WidgetState.with_focus s on,
    }

// ═══ Press, release, drag ═══

/// `ws` with the pressed flag set on the widget at `i` and cleared on every other
/// interactive one.
pub def press_at {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (hit : I64)
    : WidgetStates :=
    press_apply es ws hit 0i64

#[terminating]
def press_apply {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (hit : I64) (i : I64)
    : WidgetStates :=
    match es {
        List.empty => ws,
        List.cons e rest =>
            let ws2 : WidgetStates :=
                if reacts e then set_slot ws i e (I64.beq i hit) FlagSlot.slot_press else ws in
            press_apply rest ws2 hit (I64.add i 1i64),
    }

/// `ws` with every pressed flag cleared. What a release does, wherever it lands --
/// dragging off a button and letting go must not leave it lit.
///
/// A scroll region's drag is released here too, for the same reason: a pan that
/// started in the region and ended outside it must stop, and a release is the only
/// event that says so.
pub def release_all {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) : WidgetStates :=
    release_go es ws 0i64

#[terminating]
def release_go {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (i : I64)
    : WidgetStates :=
    match es {
        List.empty => ws,
        List.cons e rest =>
            let ws2 : WidgetStates := release_one e i ws in
            release_go rest ws2 (I64.add i 1i64),
    }

/// One element's release: a pressed flag off, or a drag stopped.
#[terminating]
def release_one {Msg : Type} (e : Element Msg) (i : I64) (ws : WidgetStates)
    : WidgetStates :=
    match e {
        Element.scrollable sid child => stop_drag e i ws,
        _ => if reacts e then set_slot ws i e false FlagSlot.slot_press else ws,
    }

/// `ws` with the region at `i`'s drag stopped.
///
/// No slot is CREATED here: a release over a region nothing ever pressed must not add
/// an entry to the table, or every release would grow it by one and the widget loop's
/// "did the table change" test (`same_widgets`, a count comparison) would repaint on
/// every mouse-up.
def stop_drag {Msg : Type} (e : Element Msg) (i : I64) (ws : WidgetStates) : WidgetStates :=
    let id : WidgetId := WidgetId.of_element i e in
    if Bool.not (WidgetStates.has ws id)
    then ws
    else WidgetStates.set ws id (WidgetState.release_drag (WidgetStates.get ws id))

/// The index of the widget currently held down, or -1.
#[terminating]
pub def pressed_index {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) : I64 :=
    pressed_go es ws 0i64

#[terminating]
def pressed_go {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (i : I64) : I64 :=
    match es {
        List.empty => -1i64,
        List.cons e rest =>
            if reacts e
            then
                let id : WidgetId := WidgetId.of_element i e in
                let s : WidgetState := WidgetStates.get ws id in
                if WidgetState.pressed s then i else pressed_go rest ws (I64.add i 1i64)
            else pressed_go rest ws (I64.add i 1i64),
    }

// ═══ The slider ═══

/// The knob's diameter for a slider occupying a box of height `h`.
///
/// `render.mo` draws the knob at the same fraction, so the hit geometry and the
/// drawn knob are one number rather than two that agree by luck.
pub def knob_size (h : F64) : F64 := h * 0.6

/// The value a pointer at `p` reports on a slider occupying `r`.
///
/// The knob travels along `r.width - knob` and its CENTRE follows the pointer, so
/// `t = (p.x - r.x - knob/2) / (r.width - knob)`. Mapping the pointer onto the
/// full width instead would leave the knob lagging by half its own width at each
/// end, which is the classic slider off-by-a-knob.
pub def slider_at (r : Rect) (p : Point) (lo : F64) (hi : F64) : F64 :=
    let knob : F64 := knob_size r.height in
    let usable : F64 := r.width - knob in
    let t : F64 := if F64.gt usable 0.0 then (p.x - r.x - knob / 2.0) / usable else 0.0 in
    slider_value t lo hi

/// `lo + (hi - lo) * t` with `t` clamped into `[0, 1]`.
pub def slider_value (t : F64) (lo : F64) (hi : F64) : F64 :=
    let clamped : F64 := if F64.gt t 1.0 then 1.0 else if F64.gt 0.0 t then 0.0 else t in
    lo + (hi - lo) * clamped

// ═══ Route ═══

/// Dispatch one event against a frame's elements and rects, folding the
/// widget-state changes it implies.
///
/// Named `dispatch`, not `route`: a def called `route` shadows the `lib::route`
/// module for every module that imports it, which shows up as unrelated
/// elaboration failures rather than as a name clash.
///
/// `focused` is the index the runtime currently focuses, needed because a
/// keystroke has to reach the field it belongs to. `at` is the last known pointer
/// position: SDL's wheel event carries no coordinates, so the only way to know
/// which scroll region a wheel was over is to remember where the pointer last was.
/// A shell threads it through; `Point.origin` is the right starting value.
/// `dispatch` with a test measurer.
///
/// Package-private on purpose: the 8x16 monospace metric is exact only for the
/// tests that lay out with `TextMetrics.monospace`, and a real app that used it
/// would place carets with the wrong advances. Shells call `dispatch_metrics`
/// with the same `TextMetrics` their layout used.
def dispatch {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (focused : I64) (at : Point) (ev : Event) : Routed Msg :=
    dispatch_metrics (TextMetrics.monospace 8.0 16.0) es rs ws focused at ev

/// The identity a focus index files its state under, or `none` for no element.
///
/// `Element.key` answers a field's id and a slider's id; a button is anonymous
/// and is addressed by its pre-order path. Those are exactly the identities
/// `WidgetId.of_element` uses for hover and press, so the focus bit lands in the
/// slot the chrome already reads.
def focus_id {Msg : Type} (es : List (Element Msg)) (i : I64) : Option WidgetId :=
    if I64.lt i 0i64
    then Option.none
    else
        match element_at es i {
            Option.none => Option.none,
            Option.some e => Option.some (WidgetId.of_element i e),
        }

/// `ws` with one widget's focus bit set or cleared.
def set_focus_flag (ws : WidgetStates) (id : WidgetId) (on : Bool) : WidgetStates :=
    let s : WidgetState := WidgetStates.get ws id in
    WidgetStates.set ws id (WidgetState.with_focus s on)

/// Keep the widget table's focus bits in step with the focus INDEX a shell
/// stores.
///
/// The index is how the router addresses the focused field on the next event,
/// but the chrome and the caret read `WidgetState.focused` -- so a runtime that
/// moved only the index would draw an unfocused field with no caret, forever.
/// A press that asks for focus and every later event that leaves focus alone
/// therefore converge here: the old field is cleared when focus moves, and the
/// current one is marked. `Routed.focus_to` keeps `-1` ("leave it alone") when
/// nothing asked to move, so the shell's `moved_focus` is unchanged.
def sync_focus {Msg : Type} (es : List (Element Msg)) (before : I64) (r : Routed Msg)
    : Routed Msg :=
    let asked : I64 := Routed.focus_to r in
    let after : I64 := if I64.lt asked 0i64 then before else asked in
    let ws0 : WidgetStates := Routed.widgets r in
    let ws1 : WidgetStates :=
        if Bool.and (I64.gt before (-1i64)) (Bool.not (I64.beq before after))
        then
            match focus_id es before {
                Option.none => ws0,
                Option.some id => set_focus_flag ws0 id false,
            }
        else ws0 in
    let ws2 : WidgetStates :=
        match focus_id es after {
            Option.none => ws1,
            Option.some id => set_focus_flag ws1 id true,
        } in
    routed_of (Routed.messages r) ws2 (Routed.redraw r) asked (Routed.handled r)
        (Routed.clipboard r)

/// `dispatch` with the measurer that maps a click inside a text field to a caret.
/// Shells pass the same `TextMetrics` the layout used.
pub def dispatch_metrics {Msg : Type} (m : TextMetrics) (es : List (Element Msg))
    (rs : List Rect) (ws : WidgetStates) (focused : I64) (at : Point) (ev : Event)
    : Routed Msg :=
    let r : Routed Msg :=
        match ev {
            Event.cursor_moved p => route_move es rs ws p,
            Event.mouse_down button p => route_down m es rs ws p,
            Event.mouse_up button p => route_up es ws,
            Event.wheel dx dy => route_wheel es rs ws at dy,
            Event.key_down key mods repeat => route_key_any es ws focused key mods,
            Event.text_input text => route_text es ws focused text,
            Event.paste text => route_paste es ws focused text,
            Event.copy => route_copy es ws focused false,
            Event.cut => route_copy es ws focused true,
            _ => quiet ws,
        } in
    sync_focus es focused r

/// Where the pointer now is, after `ev` -- the `at` the next `route` call needs.
pub def pointer_after (at : Point) (ev : Event) : Point :=
    match Event.pointer ev {
        Option.some p => p,
        Option.none => at,
    }

/// A pointer move: hover follows the pointer, and if a slider is held the value
/// follows the pointer too. A live PAN takes precedence over both, because a pan is a
/// scroll region's gesture and a region may contain sliders and buttons that the
/// pointer is passing over.
def route_move {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (p : Point) : Routed Msg :=
    let hovered : WidgetStates := hover_at es rs ws p in
    let panning : I64 := dragging_index es ws in
    if I64.gt panning (-1i64)
    then
        match element_at es panning {
            Option.none => repaint hovered,
            Option.some e => pan e panning hovered p,
        }
    else
        let held : I64 := pressed_index es ws in
        match element_at es held {
            Option.none => repaint hovered,
            Option.some e => drag e held hovered rs p,
        }

/// The index of the scroll region whose drag is live, or -1.
///
/// A scan of the table's own slots rather than of `pressed_index`, because a scroll
/// region is not `reacts`-interactive and so never gets a `pressed` flag -- the grab is
/// its own bit. `es` is walked for the INDEX, since a `WidgetId` does not carry one for
/// a keyed region.
#[terminating]
def dragging_index {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) : I64 :=
    dragging_go es ws 0i64

#[terminating]
def dragging_go {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (i : I64) : I64 :=
    match es {
        List.empty => -1i64,
        List.cons e rest =>
            if is_dragging e i ws
            then i
            else dragging_go rest ws (I64.add i 1i64),
    }

/// Whether the element at `i` is a scroll region whose drag is live.
#[terminating]
def is_dragging {Msg : Type} (e : Element Msg) (i : I64) (ws : WidgetStates) : Bool :=
    match e {
        Element.scrollable sid child =>
            let id : WidgetId := WidgetId.of_element i e in
            WidgetStates.has ws id && WidgetState.grabbed (WidgetStates.get ws id),
        _ => false,
    }

/// The drag half of `route_move`: a held slider reports the value under the pointer,
/// and a held scroll region pans.
///
/// The scroll arm is separate because the two gestures differ in what they produce: a
/// slider's drag reports a MESSAGE (the value is the model's) and a pan reports none
/// (an offset is runtime state). A scroll region never wraps a held slider, so at most
/// one arm matches.
def drag {Msg : Type} (e : Element Msg) (held : I64) (ws : WidgetStates) (rs : List Rect)
    (p : Point) : Routed Msg :=
    match e {
        Element.slider id value lo hi colors on_change => drag_slider id value lo hi on_change held ws rs p,
        Element.scrollable sid child => pan e held ws p,
        Element.splitter id axis size grip step on_move first second =>
            drag_splitter axis size grip on_move held ws rs p,
        _ => repaint ws,
    }

/// A splitter's drag: the split follows the pointer's MAIN-axis position inside the
/// element's box, so the panes move with the grip.
///
/// Reported only when the value actually changed, for `drag_slider`'s reason: a move
/// inside one logical unit would otherwise flood the model's `update` with identical
/// sizes. Focus stays where it is -- a drag is not a focus request; the PRESS was
/// (see `down_on`). CONSUMED either way, because the grip owns the gesture.
def drag_splitter {Msg : Type} (axis : Axis) (size : F64) (grip : F64)
    (on_move : F64 -> Msg) (held : I64) (ws : WidgetStates) (rs : List Rect) (p : Point)
    : Routed Msg :=
    let r : Rect := rect_at rs held in
    let v : F64 := splitter_at r grip axis p in
    if F64.beq v size
    then repaint_consumed ws
    else consumed_by (on_move v) ws

/// One message and a repaint, CONSUMED: a drag's value change is this widget's event,
/// so a shell must not also read the pointer move as its own.
pub def consumed_by {Msg : Type} (m : Msg) (ws : WidgetStates) : Routed Msg :=
    routed_of (List.cons m List.empty) ws true (-1i64) true ""

// ═══ The splitter's arithmetic ═══
//
// One source of truth for "where is the split, given a box and a pointer". The
// renderer draws the grip with `grip_rect` from the same two numbers, and the router
// reports the size these answer -- so a grip cannot be drawn in one place and dragged
// in another.

/// The largest split a box of `r` allows: its main extent minus the grip, so the
/// second pane never collapses to nothing.
pub def splitter_max (r : Rect) (grip : F64) (axis : Axis) : F64 :=
    let room : F64 := Axis.main axis (rect_shape r) in
    let slack : F64 := room - grip in
    if F64.gt 0.0 slack then 0.0 else slack

/// `size` clamped into `[0, splitter_max]`.
///
/// A model value that outran the box is pinned to the end rather than giving the second
/// pane a negative extent -- the same "clamp where every writer goes through" rule
/// `WidgetState.with_scroll` follows.
pub def splitter_clamped (r : Rect) (grip : F64) (axis : Axis) (size : F64) : F64 :=
    let top : F64 := splitter_max r grip axis in
    if F64.gt size top then top else if F64.gt 0.0 size then 0.0 else size

/// The split a pointer at `p` asks for: the grip's CENTRE under the pointer.
///
/// Centring on the grip is the same choice `slider_at` makes about its knob. The user
/// grabs the middle of the bar, so mapping the pointer onto `size` directly would make
/// the grip jump half its thickness when the drag starts. Clamped, so a pointer dragged
/// past the end pins the split instead of reporting a size the box cannot hold.
pub def splitter_at (r : Rect) (grip : F64) (axis : Axis) (p : Point) : F64 :=
    let here : F64 := Axis.main axis (rect_span r p) in
    splitter_clamped r grip axis (here - grip / 2.0)

/// `r`'s size, as the `Size` that `Axis.main`/`Axis.cross` take. A named def because a
/// bare struct literal in an argument position is the shape both hosts mis-lower.
def rect_shape (r : Rect) : Size :=
    let s : Size := { width := r.width, height := r.height } in s

/// `p`'s position relative to `r`'s origin, as a `Size`: `Axis.main` on the answer is
/// the pointer's distance from the near edge along that axis.
///
/// Going through `Axis.main` rather than an `x`/`y` `match` keeps the horizontal-versus-
/// vertical rule in one place, which is the whole reason `Axis` exists.
def rect_span (r : Rect) (p : Point) : Size :=
    let s : Size := { width := p.x - r.x, height := p.y - r.y } in s

/// A pan: the region at `held` follows the pointer's Y.
///
/// CONSUMED and repainting, with no message: the offset moved, so the frame must be
/// redrawn, and the pan is this region's gesture -- a shell must not also read the
/// pointer move as its own.
///
/// A region whose drag has not passed the threshold answers the table unchanged, so a
/// click that wobbles by a pixel scrolls nothing and repaints nothing.
def pan {Msg : Type} (e : Element Msg) (held : I64) (ws : WidgetStates) (p : Point) : Routed Msg :=
    let id : WidgetId := WidgetId.of_element held e in
    if Bool.not (WidgetStates.has ws id)
    then repaint_consumed ws
    else pan_from id (WidgetStates.get ws id) ws p

def pan_from (id : WidgetId) (s : WidgetState) (ws : WidgetStates) (p : Point) : Routed Msg :=
    if Bool.not (WidgetState.grabbed s)
    then repaint_consumed ws
    else pan_moved id s (WidgetStates.set ws id (WidgetState.dragged_to s p.y)) ws

/// The answer after a pan: repaint when the offset moved, and consume either way (the
/// region owns the gesture even while its drag is still inside the threshold).
def pan_moved (id : WidgetId) (before : WidgetState) (moved : WidgetStates)
    (ws : WidgetStates) : Routed Msg :=
    let after : WidgetState := WidgetStates.get moved id in
    if F64.beq (WidgetState.scroll before) (WidgetState.scroll after)
    then repaint_consumed ws
    else repaint_consumed moved

/// A slider's drag, split out so the arm above binds six fields and this def owns
/// the arithmetic. Reports a message only when the value actually changed: a
/// pointer move inside one pixel would otherwise flood the model's `update`.
def drag_slider {Msg : Type} (id : String) (value : F64) (lo : F64) (hi : F64)
    (on_change : F64 -> Msg) (held : I64) (ws : WidgetStates) (rs : List Rect) (p : Point)
    : Routed Msg :=
    let r : Rect := rect_at rs held in
    let v : F64 := slider_at r p lo hi in
    if F64.beq v value
    then repaint ws
    else say (on_change v) ws

/// A press: hover follows the pointer, the pressed flag lands on the widget under
/// it, a slider jumps to the press position, and the message comes from
/// `route.mo`'s `press_message` so a button, a checkbox and a text field keep the
/// messages they already had.
///
/// Focus: a press on a text field ASKS to move focus there; a press anywhere else
/// asks for nothing, so clicking a button does not steal focus from the field the
/// user is typing in.
def route_down {Msg : Type} (m : TextMetrics) (es : List (Element Msg)) (rs : List Rect)
    (ws : WidgetStates) (p : Point) : Routed Msg :=
    let hovered : WidgetStates := hover_at es rs ws p in
    let hit : I64 := topmost es rs p in
    let pressed : WidgetStates := press_at es hovered hit in
    let grabbed : WidgetStates := grab_under es rs pressed p in
    match element_at es hit {
        Option.none => repaint grabbed,
        Option.some e => down_on m e hit hovered grabbed rs p,
    }

#[terminating]
def scroll_under {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (p : Point)
    (i : I64) (best : I64) : I64 :=
    match es {
        List.empty => best,
        List.cons e rest =>
            match rs {
                List.empty => best,
                List.cons r rest_r =>
                    let here : I64 := if is_scrollable e && hits r p then i else best in
                    scroll_under rest rest_r p (I64.add i 1i64) here,
            },
    }

/// The table with a drag started on the innermost scroll region under `p`.
///
/// A `scrollable` is deliberately NOT `reacts`-interactive: a press on a row inside a
/// list has to reach the row (a button), and marking the region interactive would make
/// "topmost wins" pick the region and swallow the click. So the pan is grabbable from
/// the geometry rather than from the interactive walk -- the same shape `scroll_under`
/// uses for the wheel, and for the same reason.
///
/// A press on a BUTTON that happens to sit inside a scroll region therefore starts both:
/// the button is pressed (and its message fires) and the region is grabbable. That is
/// right -- a drag that begins on a row should pan the list, which is what every list
/// does -- and the button's press is cancelled by the release, so a drag that pans does
/// not also click.
def grab_under {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (p : Point) : WidgetStates :=
    let i : I64 := scroll_under es rs p 0i64 (-1i64) in
    if I64.beq i (-1i64)
    then ws
    else
        match element_at es i {
            Option.none => ws,
            Option.some e => grab e i ws p,
        }

/// A press on the scroll region at `hit` records where the pointer was and what the
/// offset was, so the drag can be recomputed from the press rather than accumulated.
#[terminating]
def grab {Msg : Type} (e : Element Msg) (hit : I64) (ws : WidgetStates) (p : Point)
    : WidgetStates :=
    match e {
        Element.scrollable sid child =>
            let id : WidgetId := WidgetId.of_element hit e in
            let s : WidgetState := WidgetStates.get ws id in
            WidgetStates.set ws id (WidgetState.grab_at s p.y),
        _ => ws,
    }

/// Focus the field at `hit` and place the caret at the nearest character boundary
/// to the click, accounting for the field's current horizontal scroll.
///
/// The frame that was DRAWN is the one the pointer is over, and a field with no
/// stored state was drawn with the initial caret at 0 and no scroll. Seeding the
/// click from `text_initial` (caret at the end) would map the click through an
/// offset the visible frame never used, so a click near the start of an
/// overflowing value would land near its end.
def focus_and_caret {Msg : Type} (m : TextMetrics) (id : String) (value : String)
    (px : F64) (ws : WidgetStates) (hit : I64) (r : Rect) (p : Point) : Routed Msg :=
    let wid : WidgetId := { path := hit, key := id } in
    let s : WidgetState := WidgetStates.get ws wid in
    let off : F64 := text_offset value m px r.width (WidgetState.caret s) in
    let local_x : F64 := p.x - r.x + off in
    let caret : I64 := caret_at_x value m px local_x in
    let ws2 : WidgetStates := WidgetStates.set ws wid (WidgetState.with_caret s caret caret) in
    routed_of List.empty ws2 true hit true ""

/// What a press on `e` does, past the state bookkeeping.
def down_on {Msg : Type} (m : TextMetrics) (e : Element Msg) (hit : I64)
    (hovered : WidgetStates) (pressed : WidgetStates) (rs : List Rect) (p : Point) : Routed Msg :=
    match e {
        Element.text_input id value px ink on_input =>
            focus_and_caret m id value px pressed hit (rect_at rs hit) p,
        Element.slider id value lo hi colors on_change =>
            let r : Rect := rect_at rs hit in
            let v : F64 := slider_at r p lo hi in
            if F64.beq v value
            then repaint pressed
            else say (on_change v) pressed,
        // A press on a splitter does two things a press on a slider does not.
        //
        // It ASKS FOR FOCUS, because a grip's other input is the keyboard: without this,
        // clicking the grip and pressing an arrow would move focus to some other widget,
        // and a user who wanted to nudge the split would have to Tab to it. One click,
        // then arrows, is the whole contract.
        //
        // And it MOVES, so a click anywhere in the box is the same gesture as a drag --
        // which is what a splitter's press means everywhere else.
        Element.splitter id axis size grip step on_move first second =>
            let r : Rect := rect_at rs hit in
            let v : F64 := splitter_at r grip axis p in
            if F64.beq v size
            then focus_on pressed hit
            else focus_and_say (on_move v) pressed hit,
        _ => press_plain e pressed,
    }

/// One message, a repaint, consumed, and focus moved to `to`: a press that both sizes
/// something and makes the widget the one the arrow keys will reach.
pub def focus_and_say {Msg : Type} (m : Msg) (ws : WidgetStates) (to : I64) : Routed Msg :=
    routed_of (List.cons m List.empty) ws true to true ""

/// A press on a widget whose message comes straight from `press_message`.
def press_plain {Msg : Type} (e : Element Msg) (pressed : WidgetStates) : Routed Msg :=
    match press_message e {
        Option.none => repaint pressed,
        Option.some m => say m pressed,
    }

/// A release clears every pressed flag. No message: a button activates on PRESS,
/// which is what `route.mo`'s `press_message` already decided, so a release is
/// purely the end of a drag.
def route_up {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) : Routed Msg :=
    repaint (release_all es ws)

/// A wheel event scrolls the SCROLL REGION under the pointer.
///
/// The region is the innermost `scrollable` whose rect contains the pointer, so a
/// wheel over a label INSIDE a scrollable scrolls the scrollable rather than doing
/// nothing. When regions nest, the innermost one that still has room to move takes
/// the event -- an inner list at its end scrolls the outer one, which is what a
/// user expects and what every browser does.
///
/// The offset is clamped by `WidgetState.scrolled_by`, so a wheel past the end
/// stops rather than running away.
def route_wheel {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (at : Point) (dy : F64) : Routed Msg :=
    match scroll_target es rs ws at dy {
        Option.none => quiet ws,
        Option.some ws2 => repaint_consumed ws2,
    }

/// The table with the innermost scroll region under the pointer scrolled by `dy`,
/// if a region moved.
///
/// `Option WidgetStates` rather than mutating in place, so "no region here" is
/// distinguishable from "a region that did not move" -- the first must not repaint.
///
/// Innermost, not outermost: the walk keeps the LAST scroll region whose rect
/// contains the pointer, which is the deepest one, so a wheel over a row inside a
/// list scrolls the list. A region with no room left does nothing at all, which is
/// the honest answer -- an outer region is not second-guessed here, because the
/// layout does not say which regions contain which.
def scroll_target {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (at : Point) (dy : F64) : Option WidgetStates :=
    let i : I64 := scroll_under es rs at 0i64 (-1i64) in
    if I64.beq i (-1i64)
    then Option.none
    else
        match element_at es i {
            Option.none => Option.none,
            Option.some e => scroll_region e ws i dy,
        }

/// The index of the innermost scroll region whose rect contains `p`, or -1.
/// `ws` with the `scrollable` at `i` scrolled by `dy`, or `none` when it has no
/// room to move (or is not a scroll region at all).
#[terminating]
def scroll_region {Msg : Type} (e : Element Msg) (ws : WidgetStates) (i : I64) (dy : F64)
    : Option WidgetStates :=
    match e {
        Element.scrollable id child =>
            let wid : WidgetId := WidgetId.of_element i e in
            let s : WidgetState := WidgetStates.get ws wid in
            let s2 : WidgetState := WidgetState.scrolled_by s dy in
            if F64.beq (WidgetState.scroll s2) (WidgetState.scroll s)
            then Option.none
            else Option.some (WidgetStates.set ws wid s2),
        _ => Option.none,
    }

/// Whether this element is a scroll region. Only those take a wheel.
def is_scrollable (e : Element Msg) : Bool :=
    match e {
        Element.scrollable id child => true,
        _ => false,
    }

// ═══ Keys and text ═══

/// A keystroke: if the focused element is a text field and the key is one the
/// field claims, edit the value and report it.
///
/// The runtime owns the caret and the app owns the value, so the message is the
/// NEW VALUE (`on_input`'s type) and the caret is stored beside it. The app folds
/// the value into its model, and the next frame's element carries the same value
/// back -- which is what keeps the two halves in step.
///
/// Tab is never claimed: a field that swallowed Tab could never be tabbed out of.
def route_key_any {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (focused : I64)
    (key : String) (mods : Modifiers) : Routed Msg :=
    match splitter_key es ws focused key mods {
        Option.some r => r,
        Option.none => route_key es ws focused key mods,
    }

/// The answer when the FOCUSED widget is a splitter and `key` is one it takes.
///
/// This runs BEFORE `route_key`, and it has to: `keys.consumes` claims every arrow (a
/// text field wants them for the caret), so a splitter consulted afterwards would never
/// see one. Only a focused SPLITTER diverts, so a window with a field focused and a
/// window with nothing focused keep the behaviour they had -- including
/// `unclaimed_key`'s arrows-move-focus rule, which is why this must not run for
/// anything else.
///
/// Left/Up move the split toward the near edge, Right/Down away from it, Home parks it at
/// zero and End asks for "as far as it goes" (`1e6`, which the model and the renderer
/// both clamp -- the box extent is not in scope here, and inventing one would put a
/// layout fact in the key table).
def splitter_key {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (focused : I64)
    (key : String) (mods : Modifiers) : Option (Routed Msg) :=
    match element_at es focused {
        Option.none => Option.none,
        Option.some e => splitter_key_on e ws focused key,
    }

/// One focused element's keys: `some` when `e` is a splitter that takes `key`.
def splitter_key_on {Msg : Type} (e : Element Msg) (ws : WidgetStates) (focused : I64)
    (key : String) : Option (Routed Msg) :=
    match e {
        Element.splitter id axis size grip step on_move first second =>
            splitter_key_step on_move ws size step key,
        _ => Option.none,
    }

/// The four keys, on a splitter's own numbers.
///
/// `ws` is the table the router was given, and it is handed straight back: a key that
/// moves a VALUE is not a focus request, so `say`'s `-1` ("leave focus alone") is right --
/// but the table itself must be the caller's, or the event would answer with an empty
/// runtime and the first arrow on a grip would drop every widget's hover, press and caret
/// along with it. `sync_focus` then marks the focused grip, exactly as it does for a
/// keystroke that reached a field.
def splitter_key_step {Msg : Type} (on_move : F64 -> Msg) (ws : WidgetStates) (size : F64)
    (step : F64) (key : String) : Option (Routed Msg) :=
    if String.beq key key_left || String.beq key key_up
    then Option.some (say (on_move (size - step)) ws)
    else if String.beq key key_right || String.beq key key_down
    then Option.some (say (on_move (size + step)) ws)
    else if String.beq key key_home
    then Option.some (say (on_move 0.0) ws)
    else if String.beq key key_end
    then Option.some (say (on_move 1000000.0) ws)
    else Option.none

def route_key {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (focused : I64)
    (key : String) (mods : Modifiers) : Routed Msg :=
    if Bool.not (consumes key mods)
    then quiet ws
    else
        match focused_field es ws focused key mods {
            Option.none => unclaimed_key es ws focused key,
            Option.some p => key_result p,
        }

/// A key no text field wanted: activation, focus movement, or nothing.
///
/// This is what makes the keyboard usable without a pointer. Before it existed a
/// window with focus on a button could only be driven by Tab-ing to it and then
/// clicking -- the key table named `Enter` and `Space` and nothing consumed
/// them. The rules, in order:
///
///   * `Escape` releases focus. It is the only way back to "nothing focused",
///     which is what a shortcut handler needs in order to see a bare letter.
///   * `Enter` and `Space` ACTIVATE the focused widget, through `press_message`
///     -- the same message a click produces, so a button needs no key handler
///     of its own. A text field is excluded (`press_message` answers `none` for
///     one), because Enter in a field means "done typing", not "press me".
///   * an arrow key moves focus by one focusable element. Canopy has no spatial
///     navigation model, so this is document order, which is what a list of
///     radio buttons or a row of buttons needs and all that can be honest about
///     the others. `ArrowRight`/`ArrowDown` go forward, wrapping at the end.
///
/// Anything else is `quiet`: the shell above may have a shortcut table, and a
/// key no widget claims is exactly what it should see.
def unclaimed_key {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates)
    (focused : I64) (key : String) : Routed Msg :=
    if String.beq key "Escape"
    then released ws
    else if String.beq key "Enter" || String.beq key "Space"
    then activated es ws focused
    else if String.beq key "ArrowLeft" || String.beq key "ArrowRight"
        || String.beq key "ArrowUp" || String.beq key "ArrowDown"
    then moved_focus_by_key es focused key
    else quiet ws

/// Focus released: the focused widget's `focused` flag goes off and no element
/// asks for focus, so the shell clears it (`sync_focus` reads the `-1`).
def released {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws true (-1i64) true ""

/// Activate whatever has focus, or consume the key doing nothing if nothing has.
///
/// Consumed either way: a window with focus drawn somewhere has already claimed
/// Enter, so passing it on would let a shell shortcut fire on a press the user
/// aimed at a button.
def activated {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (focused : I64)
    : Routed Msg :=
    match element_at es focused {
        Option.none => consumed_quietly ws,
        Option.some e => activated_one (press_message e) ws focused,
    }

/// A focused element's own press message, or "consumed, nothing to do".
def activated_one {Msg : Type} (m : Option Msg) (ws : WidgetStates) (focused : I64) : Routed Msg :=
    match m {
        Option.none => consumed_quietly ws,
        // Focus stays where it was: `-1` here would blur the widget that was
        // just activated, so a second Enter would have nowhere to go.
        Option.some x => say_at x ws focused,
    }

/// Focus moved one focusable element in `key`'s direction, wrapping.
///
/// `advance_focus` is the Tab walker, so an arrow lands exactly where a Tab
/// would -- which keeps the two in step instead of growing a second notion of
/// "the next widget". `ArrowLeft`/`ArrowUp` walk BACKWARD, which `advance_focus`
/// cannot do (it only steps forward with a wrap), so the backward direction
/// steps forward to the end and takes the last element before the current one.
def moved_focus_by_key {Msg : Type} (es : List (Element Msg)) (focused : I64)
    (key : String) : Routed Msg :=
    let forward : Bool := String.beq key "ArrowRight" || String.beq key "ArrowDown" in
    let to : I64 :=
        if forward
        then advance_focus es focused true
        else previous_focus es focused in
    routed_of List.empty WidgetStates.empty true to true ""

/// The focusable element BEFORE `focused`, in document order, wrapping to the
/// last. `-1` (nothing focused) answers the last focusable, so a first
/// ArrowLeft lights the end of the page rather than doing nothing.
def previous_focus {Msg : Type} (es : List (Element Msg)) (focused : I64) : I64 :=
    previous_in (focusables es) focused

/// The largest member of `xs` below `from`, or the last member when there is
/// none -- the mirror of `route.next_in`.
#[terminating]
def previous_in (xs : List I64) (from : I64) : I64 :=
    match xs {
        List.empty => -1i64,
        List.cons first rest =>
            // `first` is seeded as BOTH the best-so-far (when it is below `from`)
            // and the last: starting the scan at `rest` alone would never test the
            // head, so `[1, 3]` from 3 answered 3 instead of 1.
            let best : I64 := if I64.lt first from then first else -1i64 in
            previous_in_go from best first rest,
    }

/// The scan behind `previous_in`: `best` is the largest index seen below
/// `from`, `last` the largest seen at all.
#[terminating]
def previous_in_go (from : I64) (best : I64) (last : I64) (rest : List I64) : I64 :=
    match rest {
        List.empty => if I64.lt best 0i64 then last else best,
        List.cons x more =>
            let best2 : I64 := if I64.lt x from && I64.gt x best then x else best in
            let last2 : I64 := if I64.gt x last then x else last in
            previous_in_go from best2 last2 more,
    }

/// A field edit's `(message, state)` as a `Routed`.
def key_result {Msg : Type} (p : Pair Msg WidgetStates) : Routed Msg :=
    match p {
        Pair.pair m ws2 => say m ws2,
    }

/// The message and new state a keystroke produces on the focused field, if the
/// focused element is a field and the key is one it claims.
def focused_field {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (focused : I64)
    (key : String) (mods : Modifiers) : Option (Pair Msg WidgetStates) :=
    match element_at es focused {
        Option.none => Option.none,
        Option.some e => key_edit e ws focused key mods,
    }

/// The state to edit `value` with, from a table that may not know the field yet.
///
/// A field the runtime has never seen has NO slot, and `WidgetState.initial` has
/// its caret at 0 -- the START of the value. Editing with that caret inserts
/// before the first character, so a fresh field with `"ab"` types `"xab"` rather
/// than `"abx"`. The first edit therefore seeds the caret at the END of the
/// value, which is where a user typing into a prefilled field expects it. Once
/// the slot exists its own caret wins, so this only decides the FIRST keystroke.
def seed_field (ws : WidgetStates) (id : WidgetId) (value : String) : WidgetState :=
    if WidgetStates.has ws id
    then WidgetStates.get ws id
    else WidgetState.text_initial value

/// The keystroke applied to a text field's value and caret.
def key_edit {Msg : Type} (e : Element Msg) (ws : WidgetStates) (i : I64) (key : String)
    (mods : Modifiers) : Option (Pair Msg WidgetStates) :=
    match e {
        Element.text_input id value px ink on_input => key_edit_field id value px ink on_input ws i key mods,
        _ => Option.none,
    }

/// The edit itself: run the state machine, store the caret, report the value.
def key_edit_field {Msg : Type} (id : String) (value : String) (px : F64) (ink : Color)
    (on_input : String -> Msg) (ws : WidgetStates) (i : I64) (key : String)
    (mods : Modifiers) : Option (Pair Msg WidgetStates) :=
    let wid : WidgetId := WidgetId.of_element i (Element.text_input id value px ink on_input) in
    let s : WidgetState := seed_field ws wid value in
    let f : Field := Field.of_state value s in
    let g : Field := handle_key f key mods in
    let ws2 : WidgetStates := WidgetStates.set ws wid (Field.state g) in
    // The message carries the NEW value whether or not it changed: a caret move
    // reports the same string, and an app that stores it does no harm. Reporting
    // unconditionally keeps "did the value change" out of the runtime's contract.
    Option.some (Pair.pair (on_input (Field.value g)) ws2)

/// Committed text from an input method, inserted into the focused field.
///
/// Separate from `route_key` because an IME composes a whole grapheme and hands it
/// over committed: there is no key to map, and the text may be many characters.
def route_text {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (focused : I64)
    (text : String) : Routed Msg :=
    match element_at es focused {
        Option.none => quiet ws,
        Option.some e => text_edit e ws focused text,
    }

def text_edit {Msg : Type} (e : Element Msg) (ws : WidgetStates) (i : I64) (text : String)
    : Routed Msg :=
    match e {
        Element.text_input id value px ink on_input => text_edit_field id value px ink on_input ws i text,
        _ => quiet ws,
    }

def text_edit_field {Msg : Type} (id : String) (value : String) (px : F64) (ink : Color)
    (on_input : String -> Msg) (ws : WidgetStates) (i : I64) (text : String) : Routed Msg :=
    let wid : WidgetId := WidgetId.of_element i (Element.text_input id value px ink on_input) in
    let s : WidgetState := seed_field ws wid value in
    let g : Field := insert (Field.of_state value s) text in
    let ws2 : WidgetStates := WidgetStates.set ws wid (Field.state g) in
    say (on_input (Field.value g)) ws2

// ═══ The clipboard ═══
//
// A copy and a cut produce TEXT to put on the system clipboard; a paste consumes
// text the shell already read from it. Three functions, one shape: find the focused
// field, do the edit, report both the new value and the text that crossed the
// boundary.
//
// ## Why the clipboard is the shell's effect and not the router's
//
// `canopy` has no `IO`. A router that called `SDL_SetClipboardText` would make
// every headless test that routes a Cmd-C touch the X clipboard, and would put the
// pure layer behind a native. So routing ANSWERS with the text
// (`Routed.clipboard`) and the shell acts on it -- which is also what makes the
// whole flow testable: a test routes `Event.copy` and asserts the answer.

/// Text from the platform's clipboard, inserted at the focused field's caret.
///
/// `Event.paste`, not `text_input`, even though the edit is identical: a shell that
/// wants to record "pasted" in an undo stack listens for `Update` to see the value
/// change, and one that wants to know WHY reads this event instead.
def route_paste {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (focused : I64)
    (text : String) : Routed Msg :=
    match element_at es focused {
        Option.none => quiet ws,
        Option.some e => paste_edit e ws focused text,
    }

def paste_edit {Msg : Type} (e : Element Msg) (ws : WidgetStates) (i : I64) (text : String)
    : Routed Msg :=
    match e {
        Element.text_input id value px ink on_input => text_edit_field id value px ink on_input ws i text,
        _ => quiet ws,
    }

/// A copy (`cut := false`) or a cut (`cut := true`) of the focused field's
/// selection.
///
/// Copying with NOTHING selected copies nothing: the clipboard is left alone rather
/// than filled with the empty string, because overwriting a user's clipboard with
/// `""` on an accidental Cmd-C is a small but real data loss. Cutting with nothing
/// selected likewise does nothing -- there is nothing to cut.
def route_copy {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (focused : I64)
    (cut : Bool) : Routed Msg :=
    match element_at es focused {
        Option.none => quiet ws,
        Option.some e => copy_field e ws focused cut,
    }

/// The field's selection, copied or cut.
def copy_field {Msg : Type} (e : Element Msg) (ws : WidgetStates) (i : I64) (cut : Bool)
    : Routed Msg :=
    match e {
        Element.text_input id value px ink on_input => copy_focused id value px ink on_input ws i cut,
        _ => quiet ws,
    }

/// The copy/cut itself. `Field.selection` is `""` when nothing is selected, which
/// is the "not mine" answer here -- the same test `canopy::keys` uses for a key it
/// does not claim.
def copy_focused {Msg : Type} (id : String) (value : String) (px : F64) (ink : Color)
    (on_input : String -> Msg) (ws : WidgetStates) (i : I64) (cut : Bool) : Routed Msg :=
    let wid : WidgetId := WidgetId.of_element i (Element.text_input id value px ink on_input) in
    let s : WidgetState := seed_field ws wid value in
    let f : Field := Field.of_state value s in
    let picked : String := Field.selection f in
    if String.is_empty picked
    then quiet ws
    else if cut
    then cut_field on_input ws wid f picked
    else clip ws picked

/// A cut: the selection removed from the value, the caret where it was, and the
/// removed text reported alongside the new value.
def cut_field {Msg : Type} (on_input : String -> Msg) (ws : WidgetStates)
    (wid : WidgetId) (f : Field) (picked : String) : Routed Msg :=
    let g : Field := delete_selection f in
    let ws2 : WidgetStates := WidgetStates.set ws wid (Field.state g) in
    clip_say (on_input (Field.value g)) ws2 picked
