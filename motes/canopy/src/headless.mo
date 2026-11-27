/// The headless runtime: an element tree, a rect list, an event, and the
/// messages that come out.
///
/// No window, no rasterizer, no clock. `Headless` is what the plan's Phase 2
/// gate tests use -- "click a button by coordinate and assert on both the model
/// and the primitives" -- and it is the same code a real shell runs, because
/// every shell does exactly this: lay out, route, call `update`, redraw.
///
/// A shell differs only in where events come from and where the display list
/// goes. Keeping that difference out of this module is what lets a whole app's
/// interaction be a pure function.
///
/// ## Why these are `type`s with positional constructors
///
/// `Frame`, `Runtime` and `Step` all carry `Msg`, and a `struct` cannot take
/// type parameters. A `type` with named FIELDS is not a record either -- the
/// one-constructor form is still positional, so `{ x := ... }` literals do not
/// apply and the checker asks for a constructor name. So they follow
/// `trunk::Program`'s shape: one named constructor, accessed by a `match`.
use canopy_layout {Point, Rect, Size}
use canopy_layout {TextMetrics}
use lib::lower {layout_of}
use lib::render {Drawn, damage, display_list, element_at, elements, rect_at, rects}
use lib::route {
    advance_focus, click_at_list, focusables, key_hash, key_of, route_pointer_list,
    WidgetState,
}
use lib::types {Element, Event}

// ═══ A frame ═══

/// One render of one element tree: the flattened elements, their rects, and the
/// display list. Everything a shell needs to paint, and everything a test needs
/// to assert on.
pub type Frame (Msg : Type) {
    frame (elements : List (Element Msg)) (rects : List Rect) (drawn : List Drawn),
}

/// Lay `e` out in `area` and produce a frame.
pub def layout_frame (m : TextMetrics) (e : Element Msg) (area : Rect) : Frame Msg :=
    Frame.frame (elements e) (rects (layout_of m e area)) (display_list m e area)

/// The primitives of a frame, in draw order.
pub def Frame.prims (f : Frame Msg) : List Drawn :=
    match f { Frame.frame _ _ drawn => drawn }

/// The flattened elements of a frame.
pub def Frame.elements (f : Frame Msg) : List (Element Msg) :=
    match f { Frame.frame es _ _ => es }

/// The rects of a frame, index-aligned with `Frame.elements`.
pub def Frame.rects_of (f : Frame Msg) : List Rect :=
    match f { Frame.frame _ rs _ => rs }

/// How many primitives a frame has.
pub def Frame.prim_count (f : Frame Msg) : I64 :=
    List.length (Frame.prims f)

/// The rect of the element at `i` in the frame's pre-order, or an empty rect.
pub def Frame.rect_of (f : Frame Msg) (i : I64) : Rect :=
    match f { Frame.frame _ rs _ => rect_at i rs }

/// The element at `i`, if the tree is that deep.
pub def Frame.element_at (f : Frame Msg) (i : I64) : Option (Element Msg) :=
    match f { Frame.frame es _ _ => element_at i es }

/// The message a press at `p` produces against this frame.
pub def Frame.click (f : Frame Msg) (p : Point) : Option Msg :=
    match f { Frame.frame es rs _ => click_at_list es rs p }

/// The message a pointer event produces against this frame.
pub def Frame.route (f : Frame Msg) (ev : Event) : Option Msg :=
    match f { Frame.frame es rs _ => route_pointer_list es rs ev }

/// The focused index after a Tab (or Shift-Tab).
pub def Frame.tab (f : Frame Msg) (focused : I64) (forward : Bool) : I64 :=
    match f { Frame.frame es _ _ => advance_focus es focused forward }

/// The indices that can take keyboard focus.
pub def Frame.focusables (f : Frame Msg) : List I64 :=
    match f { Frame.frame es _ _ => focusables es }

/// The invariant `render.mo` documents: as many rects as elements. A test that
/// clicks "the second element" is meaningless if this ever slips, so it is
/// worth asserting directly.
pub def Frame.aligned (f : Frame Msg) : Bool :=
    match f {
        Frame.frame es rs _ => I64.beq (List.length es) (List.length rs),
    }

// ═══ A runtime ═══

/// A runtime's mutable half: what it remembers between frames.
///
/// The MODEL is not in here. `update` belongs to the app, and a runtime that
/// owned the model would have to know its type -- so `Runtime` carries only
/// what the framework itself must not forget, and a caller threads the model.
pub type Runtime (Msg : Type) {
    runtime (focused : I64) (previous : List Drawn) (widgets : List (Pair I64 WidgetState)),
}

pub def Runtime.empty (u : Unit) : Runtime Msg :=
    Runtime.runtime (-1i64) List.empty List.empty

/// The focused index.
pub def Runtime.focused (rt : Runtime Msg) : I64 :=
    match rt { Runtime.runtime f _ _ => f }

/// The display list the runtime will diff against.
pub def Runtime.previous (rt : Runtime Msg) : List Drawn :=
    match rt { Runtime.runtime _ p _ => p }

/// The widget state slots.
pub def Runtime.widgets (rt : Runtime Msg) : List (Pair I64 WidgetState) :=
    match rt { Runtime.runtime _ _ w => w }

/// The damage between the runtime's last frame and `next`.
pub def Runtime.damage_since (rt : Runtime Msg) (next : List Drawn) : List Rect :=
    damage (Runtime.previous rt) next

/// Remember `next` as the frame to diff against.
pub def Runtime.advance (rt : Runtime Msg) (next : List Drawn) : Runtime Msg :=
    Runtime.runtime (Runtime.focused rt) next (Runtime.widgets rt)

/// Remember a new focused index.
pub def Runtime.with_focus (rt : Runtime Msg) (i : I64) : Runtime Msg :=
    Runtime.runtime i (Runtime.previous rt) (Runtime.widgets rt)

/// Whether this slot's key is `key`.
def slot_is (key : I64) (p : Pair I64 WidgetState) : Bool :=
    match p { Pair.pair k v => I64.beq k key }

/// The value in a slot.
def slot_value (p : Pair I64 WidgetState) : WidgetState :=
    match p { Pair.pair k v => v }

/// The widget slot for `key`, created on first use.
#[terminating]
pub def widget_state (ws : List (Pair I64 WidgetState)) (key : I64) : WidgetState :=
    match find_slot key ws {
        Option.some v => v,
        Option.none => WidgetState.initial,
    }

#[terminating]
def find_slot (key : I64) (ws : List (Pair I64 WidgetState)) : Option WidgetState :=
    match ws {
        List.empty => Option.none,
        List.cons p rest =>
            if slot_is key p
            then Option.some (slot_value p)
            else find_slot key rest,
    }

/// Insert or replace a widget slot. Rebuilds the list rather than mutating it,
/// so the result is a new value a caller can hold or discard.
#[terminating]
pub def set_widget (ws : List (Pair I64 WidgetState)) (key : I64) (v : WidgetState)
    : List (Pair I64 WidgetState) :=
    List.cons (Pair.pair key v) (drop_slot key ws)

/// `ws` without the slot for `key`.
#[terminating]
def drop_slot (key : I64) (ws : List (Pair I64 WidgetState))
    : List (Pair I64 WidgetState) :=
    match ws {
        List.empty => List.empty,
        List.cons p rest =>
            if slot_is key p
            then drop_slot key rest
            else List.cons p (drop_slot key rest),
    }

// ═══ One step ═══

/// What one interaction produced.
pub type Step (Msg : Type) {
    step (parts : Pair (Option Msg) (Pair (Frame Msg) (Pair (List Rect) I64))),
}

/// A one-step interaction: lay `e` out in `area`, route `ev`, and report the
/// message (if any), the frame, and the damage a shell would repaint.
///
/// The MODEL is deliberately not here: `update` belongs to the app, and a
/// runtime that owned it would have to know its type. A caller threads the
/// model itself, which is exactly what the gate tests do and what a shell does
/// with a real event.
pub def step (m : TextMetrics) (e : Element Msg) (area : Rect) (ev : Event)
    (rt : Runtime Msg) : Step Msg :=
    let f : Frame Msg := layout_frame m e area in
    let msg : Option Msg := Frame.route f ev in
    let focused : I64 :=
        match ev {
            Event.key_down key mods repeat =>
                if String.beq key "Tab" && Bool.not repeat
                then Frame.tab f (Runtime.focused rt) (Bool.not mods.shift)
                else Runtime.focused rt,
            _ => Runtime.focused rt,
        } in
    let parts : Pair (Option Msg) (Pair (Frame Msg) (Pair (List Rect) I64)) :=
        Pair.pair msg (Pair.pair f (Pair.pair (Runtime.damage_since rt (Frame.prims f)) focused)) in
    Step.step parts

// The four projections share ONE destructuring, through `Step.parts`. Four
// separate `Step.step a _ _ _`-style patterns would each be a 4-field positional
// pattern on a named-field type, which the style ratchet counts as a violation;
// narrowing once and projecting the tuple keeps the count honest.

/// The step's four fields, as one tuple.
def step_parts (s : Step Msg) : Pair (Option Msg) (Pair (Frame Msg) (Pair (List Rect) I64)) :=
    match s { Step.step parts => parts }

/// The message a step produced.
pub def Step.message (s : Step Msg) : Option Msg :=
    match step_parts s {
        Pair.pair m rest => m,
    }

/// The frame a step produced.
pub def Step.frame (s : Step Msg) : Frame Msg :=
    match step_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair f inner => f,
            },
    }

/// The damage a step reports.
pub def Step.damage (s : Step Msg) : List Rect :=
    match step_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair f inner =>
                    match inner {
                        Pair.pair d i => d,
                    },
            },
    }

/// The focused index after a step.
pub def Step.focused (s : Step Msg) : I64 :=
    match step_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair f inner =>
                    match inner {
                        Pair.pair d i => i,
                    },
            },
    }
