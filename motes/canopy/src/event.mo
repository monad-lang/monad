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
use canopy_layout {Point, Rect}
use lib::input {Field, Field.of_state, Field.value, insert}
use lib::keys {consumes, handle_key}
use lib::route {hits, press_message}
use lib::types {Element, Event, Modifiers}
use lib::widget {
    WidgetId, WidgetId.of_element, WidgetState, WidgetStates,
    WidgetStates.get, WidgetStates.set, WidgetStates.has,
}

/// What routing one event produced.
///
/// A single-constructor `type` rather than a `struct`, because it carries `Msg`
/// and a parameterized `struct` does not parse (the same constraint `Frame`,
/// `Runtime` and `Step` are under). Its five answers are nested into `Pair`s
/// rather than written as five constructor fields, for the same reason `Step`'s
/// are: a five-binder positional match needs four wildcards per projection, and
/// nested pairs let each projection bind exactly one thing.
pub type Routed (Msg : Type) {
    routed (parts : Pair (List Msg) (Pair WidgetStates (Pair Bool (Pair I64 Bool)))),
}

/// The five fields, unpacked once.
def routed_parts {Msg : Type} (r : Routed Msg)
    : Pair (List Msg) (Pair WidgetStates (Pair Bool (Pair I64 Bool))) :=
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
                                Pair.pair f consumed => f,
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
                                Pair.pair f consumed => consumed,
                            },
                    },
            },
    }

/// Build a `Routed` from its five answers.
///
/// Every construction site in this module goes through this (or a named helper
/// below), so nesting the fields is invisible above it.
pub def routed_of {Msg : Type} (ms : List Msg) (ws : WidgetStates) (redraw : Bool)
    (focus_to : I64) (consumed : Bool) : Routed Msg :=
    let tail : Pair I64 Bool := Pair.pair focus_to consumed in
    let inner : Pair Bool (Pair I64 Bool) := Pair.pair redraw tail in
    let mid : Pair WidgetStates (Pair Bool (Pair I64 Bool)) := Pair.pair ws inner in
    let parts : Pair (List Msg) (Pair WidgetStates (Pair Bool (Pair I64 Bool))) :=
        Pair.pair ms mid in
    Routed.routed parts

/// Nothing happened.
pub def quiet {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws false (-1i64) false

/// The state changed and the runtime should repaint.
pub def changed {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws true (-1i64) false

/// One message, a repaint, and the event consumed.
pub def say {Msg : Type} (m : Msg) (ws : WidgetStates) : Routed Msg :=
    routed_of (List.cons m List.empty) ws true (-1i64) true

/// Nothing visible changed, but a widget consumed the event (a keystroke that
/// moved a caret, a drag that stalled at the track's end).
pub def consumed_quietly {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws false (-1i64) true

/// A repaint with no message -- a hover change, a released press.
pub def repaint {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws true (-1i64) false

/// A repaint with no message, CONSUMED -- a wheel that scrolled a region. A
/// scroll is not a message (the offset is runtime state) but it IS this widget's
/// event, so a shell must not also treat the wheel as its own shortcut.
pub def repaint_consumed {Msg : Type} (ws : WidgetStates) : Routed Msg :=
    routed_of List.empty ws true (-1i64) true

/// A message and a repaint, not consumed: the event reached a widget and produced
/// work, but the widget does not claim it for a shortcut.
pub def changed_by {Msg : Type} (m : Msg) (ws : WidgetStates) : Routed Msg :=
    routed_of (List.cons m List.empty) ws true (-1i64) false

/// Focus moves to `i`, nothing repaints yet (the next frame will).
pub def focus_on {Msg : Type} (ws : WidgetStates) (i : I64) : Routed Msg :=
    routed_of List.empty ws true i true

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
        Element.text_input id value on_input => true,
        Element.slider id value lo hi on_change => true,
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
                        then set_slot ws i e (I64.beq i hit) Slot.slot_hover
                        else ws in
                    hover_apply rest rest_r ws2 hit (I64.add i 1i64),
            },
    }

/// `ws` with `id`'s flag set to `on`, where "the flag" is whichever of the three
/// interaction flags the caller names.
///
/// One function for all three because the shape is identical and duplicating it
/// is how the arms drift apart. The selector is `Slot` rather than a Bool pair
/// because a call site reading `set_flag ws i e on slot_hover` is checkable and
/// `set_flag ws i e on true` is not.
#[terminating]
def set_slot {Msg : Type} (ws : WidgetStates) (i : I64) (e : Element Msg) (on : Bool)
    (slot : Slot) : WidgetStates :=
    let id : WidgetId := WidgetId.of_element i e in
    let s : WidgetState := WidgetStates.get ws id in
    WidgetStates.set ws id (apply_slot s on slot)

/// Which interaction flag a `WidgetState` update touches.
pub type Slot {
    slot_hover,
    slot_press,
    slot_focus,
}

/// `s` with one flag set.
def apply_slot (s : WidgetState) (on : Bool) (slot : Slot) : WidgetState :=
    match slot {
        Slot.slot_hover => WidgetState.with_hover s on,
        Slot.slot_press => WidgetState.with_press s on,
        Slot.slot_focus => WidgetState.with_focus s on,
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
                if reacts e then set_slot ws i e (I64.beq i hit) Slot.slot_press else ws in
            press_apply rest ws2 hit (I64.add i 1i64),
    }

/// `ws` with every pressed flag cleared. What a release does, wherever it lands --
/// dragging off a button and letting go must not leave it lit.
pub def release_all {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) : WidgetStates :=
    release_go es ws 0i64

#[terminating]
def release_go {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (i : I64)
    : WidgetStates :=
    match es {
        List.empty => ws,
        List.cons e rest =>
            let ws2 : WidgetStates := if reacts e then set_slot ws i e false Slot.slot_press else ws in
            release_go rest ws2 (I64.add i 1i64),
    }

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
pub def dispatch {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (focused : I64) (at : Point) (ev : Event) : Routed Msg :=
    match ev {
        Event.cursor_moved p => route_move es rs ws p,
        Event.mouse_down button p => route_down es rs ws p,
        Event.mouse_up button p => route_up es ws,
        Event.wheel dx dy => route_wheel es rs ws at dy,
        Event.key_down key mods repeat => route_key es ws focused key mods,
        Event.text_input text => route_text es ws focused text,
        _ => quiet ws,
    }

/// Where the pointer now is, after `ev` -- the `at` the next `route` call needs.
pub def pointer_after (at : Point) (ev : Event) : Point :=
    match Event.pointer ev {
        Option.some p => p,
        Option.none => at,
    }

/// A pointer move: hover follows the pointer, and if a slider is held the value
/// follows the pointer too.
def route_move {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (p : Point) : Routed Msg :=
    let hovered : WidgetStates := hover_at es rs ws p in
    let held : I64 := pressed_index es ws in
    match element_at es held {
        Option.none => repaint hovered,
        Option.some e => drag e held hovered rs p,
    }

/// The drag half of `route_move`: if the held element is a slider, report the value
/// under the pointer.
def drag {Msg : Type} (e : Element Msg) (held : I64) (ws : WidgetStates) (rs : List Rect)
    (p : Point) : Routed Msg :=
    match e {
        Element.slider id value lo hi on_change => drag_slider id value lo hi on_change held ws rs p,
        _ => repaint ws,
    }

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
def route_down {Msg : Type} (es : List (Element Msg)) (rs : List Rect) (ws : WidgetStates)
    (p : Point) : Routed Msg :=
    let hovered : WidgetStates := hover_at es rs ws p in
    let hit : I64 := topmost es rs p in
    let pressed : WidgetStates := press_at es hovered hit in
    match element_at es hit {
        Option.none => repaint hovered,
        Option.some e => down_on e hit hovered pressed rs p,
    }

/// What a press on `e` does, past the state bookkeeping.
def down_on {Msg : Type} (e : Element Msg) (hit : I64) (hovered : WidgetStates)
    (pressed : WidgetStates) (rs : List Rect) (p : Point) : Routed Msg :=
    match e {
        Element.text_input id value on_input =>
            focus_on pressed hit,
        Element.slider id value lo hi on_change =>
            let r : Rect := rect_at rs hit in
            let v : F64 := slider_at r p lo hi in
            if F64.beq v value
            then repaint pressed
            else say (on_change v) pressed,
        _ => press_plain e pressed,
    }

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
def route_key {Msg : Type} (es : List (Element Msg)) (ws : WidgetStates) (focused : I64)
    (key : String) (mods : Modifiers) : Routed Msg :=
    if Bool.not (consumes key mods)
    then quiet ws
    else
        match focused_field es ws focused key mods {
            Option.none => quiet ws,
            Option.some p => key_result p,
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
        Element.text_input id value on_input => key_edit_field id value on_input ws i key mods,
        _ => Option.none,
    }

/// The edit itself: run the state machine, store the caret, report the value.
def key_edit_field {Msg : Type} (id : String) (value : String) (on_input : String -> Msg)
    (ws : WidgetStates) (i : I64) (key : String) (mods : Modifiers)
    : Option (Pair Msg WidgetStates) :=
    let wid : WidgetId := WidgetId.of_element i (Element.text_input id value on_input) in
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
        Element.text_input id value on_input => text_edit_field id value on_input ws i text,
        _ => quiet ws,
    }

def text_edit_field {Msg : Type} (id : String) (value : String) (on_input : String -> Msg)
    (ws : WidgetStates) (i : I64) (text : String) : Routed Msg :=
    let wid : WidgetId := WidgetId.of_element i (Element.text_input id value on_input) in
    let s : WidgetState := seed_field ws wid value in
    let g : Field := insert (Field.of_state value s) text in
    let ws2 : WidgetStates := WidgetStates.set ws wid (Field.state g) in
    say (on_input (Field.value g)) ws2
