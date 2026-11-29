/// Runtime-owned widget state: what the framework remembers about a widget that
/// the MODEL does not own.
///
/// A text field's caret, a scroll region's offset, whether the pointer is over a
/// button and whether it is held down. None of that belongs in an app's model --
/// the Elm loop's whole point is that `update` sees only what the user MEANT --
/// and none of it can be recomputed from the model, so the runtime keeps it.
///
/// ## Identity
///
/// A slot is filed under a `WidgetId`: the element's PATH (its index in the
/// frame's pre-order) plus its explicit key, if it has one.
///
///   * A KEYED widget (`keyed`, `text_input`, `scrollable`) is filed under its
///     key alone, so reordering a list does not move its caret. This is what the
///     plan means by "keyed children keep it across reorders".
///   * An ANONYMOUS widget is filed under its path, which is unique within a
///     frame. Filing those under the empty key -- the first draft, which hashed
///     `Element.key` -- made every anonymous button share one hover slot, so
///     hovering any of them lit all of them.
///
/// Two identities are equal when their keys agree and both are keyed, or when
/// their paths agree and neither is. A keyed widget is never equal to an
/// anonymous one: they are not the same widget, and a coincidence of geometry
/// must not transfer state.
///
/// ## Why a struct rather than a hash
///
/// The plan sketched a path HASH (`String.hash`, as `oak::typed` keys handler
/// ids). A hash is the right shape for a map with many entries and the wrong one
/// here: a display list is tens of entries, the lookup is a linear scan either
/// way, and a hash makes collisions possible where an exact comparison makes them
/// impossible. A caret appearing in the wrong field is the failure mode, and it
/// is silent.
use canopy_layout {Point, Rect}
use lib::types {Element}

/// The identity a widget's runtime state is filed under.
pub struct WidgetId {
    /// The element's index in the frame's pre-order. Only consulted for an
    /// anonymous widget.
    path : I64,
    /// The element's explicit `id`/`key`, or `""`.
    key : String := "",
}

/// `WidgetId` is `Copy`: an `I64` and a `String` (an immutable pointer). A chrome
/// walk reads one many times, and without the instance the affine rule would
/// reject the second read.
pub instance Copy WidgetId {
    def copy (w : WidgetId) : Pair WidgetId WidgetId := Pair.pair w w
}

/// The identity of the element at `path` in a flattened tree.
pub def WidgetId.of_element (path : I64) (e : Element Msg) : WidgetId :=
    let w : WidgetId := { path := path, key := Element.key e } in w

/// The identity an anonymous widget at `path` has.
pub def WidgetId.at (path : I64) : WidgetId :=
    let w : WidgetId := { path := path, key := "" } in w

/// Whether `w` names the same widget as `u`.
///
/// The keys are bound to locals first: reading `a.key` twice is two uses of `a`,
/// which the affine rule counts.
pub def WidgetId.same (a : WidgetId) (b : WidgetId) : Bool :=
    let ka : String := a.key in
    let kb : String := b.key in
    if String.is_empty ka
    then String.is_empty kb && I64.beq a.path b.path
    else if String.is_empty kb then false else String.beq ka kb

/// Whether this identity is keyed (and so survives a reorder).
pub def WidgetId.is_keyed (w : WidgetId) : Bool := Bool.not (String.is_empty w.key)

/// What the runtime remembers about one widget.
pub struct WidgetState {
    /// The pointer is over this widget.
    hovered : Bool,
    /// The pointer went down on this widget and has not come up.
    pressed : Bool,
    /// This widget has keyboard focus in its own right (a text field).
    focused : Bool,
    /// A scroll region's offset along its axis, in logical units. Always in
    /// `[0, max_scroll]`, which `set_scroll` enforces.
    scroll : F64,
    /// A text field's caret, as a BYTE offset into the value. Always on a UTF-8
    /// boundary; `canopy::input` is what keeps that true.
    caret : I64,
    /// The other end of a selection: the caret MOVES and the anchor stays, so a
    /// selection is the interval between them, in either order. Equal to the
    /// caret when nothing is selected.
    anchor : I64,
    /// How far scrolling could go: `max 0 (content - viewport)`. Written during
    /// a layout pass so a wheel event can clamp without re-measuring.
    max_scroll : F64,
    /// The pointer's Y where a drag on this scroll region STARTED. A drag tracks
    /// an absolute displacement from the press, not an accumulation of moves, so
    /// a pointer that wanders and comes back lands exactly where it started.
    grab_y : F64,
    /// A press landed on this scroll region and the button has not come up.
    grabbed : Bool,
    /// The drag passed the threshold and the offset is following the pointer.
    ///
    /// Separate from `grabbed` because a press is not yet a drag: moving 2 px
    /// while clicking a row must not scroll the list by 2 px. Once the threshold
    /// is crossed this stays true until the release, so a pointer that jitters
    /// back inside the threshold keeps scrolling rather than stuttering.
    dragging : Bool,
    /// The offset this drag started from, so the whole drag is one subtraction.
    grab_scroll : F64,
}

/// `WidgetState` is `Copy`: three `Bool`s, three `I64`/`F64`s.
pub instance Copy WidgetState {
    def copy (s : WidgetState) : Pair WidgetState WidgetState := Pair.pair s s
}

/// The state a widget has before the user touches it.
pub def WidgetState.initial : WidgetState :=
    let s : WidgetState := {
        hovered := false, pressed := false, focused := false,
        scroll := 0.0, caret := 0i64, anchor := 0i64, max_scroll := 0.0,
        grab_y := 0.0, grabbed := false, dragging := false, grab_scroll := 0.0,
    } in s

/// A text field's initial state: the caret at the END of the value, which is
/// where a user expects it when they tab into a filled field.
pub def WidgetState.text_initial (value : String) : WidgetState :=
    let n : I64 := String.length value in
    let s : WidgetState := {
        hovered := false, pressed := false, focused := false,
        scroll := 0.0, caret := n, anchor := n, max_scroll := 0.0,
        grab_y := 0.0, grabbed := false, dragging := false, grab_scroll := 0.0,
    } in s

pub def WidgetState.hovered (s : WidgetState) : Bool := s.hovered
pub def WidgetState.pressed (s : WidgetState) : Bool := s.pressed
pub def WidgetState.focused (s : WidgetState) : Bool := s.focused
pub def WidgetState.scroll (s : WidgetState) : F64 := s.scroll
pub def WidgetState.caret (s : WidgetState) : I64 := s.caret
pub def WidgetState.anchor (s : WidgetState) : I64 := s.anchor
pub def WidgetState.max_scroll (s : WidgetState) : F64 := s.max_scroll
pub def WidgetState.grab_y (s : WidgetState) : F64 := s.grab_y
pub def WidgetState.grab_scroll (s : WidgetState) : F64 := s.grab_scroll
pub def WidgetState.grabbed (s : WidgetState) : Bool := s.grabbed
pub def WidgetState.dragging (s : WidgetState) : Bool := s.dragging

/// The start of a field's selection, whichever way the caret was dragged.
pub def WidgetState.sel_start (s : WidgetState) : I64 := if I64.lt s.caret s.anchor then s.caret else s.anchor

/// The end of a field's selection.
pub def WidgetState.sel_end (s : WidgetState) : I64 := if I64.gt s.caret s.anchor then s.caret else s.anchor

/// Whether the field has a non-empty selection.
pub def WidgetState.has_selection (s : WidgetState) : Bool :=
    Bool.not (I64.beq s.caret s.anchor)

/// `s` with the pointer-over flag set.
pub def WidgetState.with_hover (s : WidgetState) (h : Bool) : WidgetState := { s with hovered := h }

/// `s` with the held-down flag set.
pub def WidgetState.with_press (s : WidgetState) (p : Bool) : WidgetState := { s with pressed := p }

/// `s` with the keyboard-focus flag set.
///
/// Losing focus also releases the button: a press that started on a widget which
/// then lost focus would otherwise stay lit until the next click.
pub def WidgetState.with_focus (s : WidgetState) (f : Bool) : WidgetState :=
    match f {
        true => { s with focused := true },
        false => { s with focused := false, pressed := false },
    }

/// `s` with a new scroll offset, clamped to the range the last layout measured.
///
/// Clamping here rather than at every call site is what keeps an offset from
/// running off the end: a wheel event, a drag and a keyboard scroll all end in
/// this one place.
pub def WidgetState.with_scroll (s : WidgetState) (offset : F64) : WidgetState :=
    { s with scroll := clamp_offset offset s.max_scroll }

/// `s` with the offset scrolled by `dy` (positive is down, as a wheel reports it).
pub def WidgetState.scrolled_by (s : WidgetState) (dy : F64) : WidgetState :=
    WidgetState.with_scroll s (s.scroll + dy)

/// `s` with the scroll range recorded. A region that shrank can leave the offset
/// past its end, so recording the range re-clamps it.
pub def WidgetState.with_extent (s : WidgetState) (content : F64) (viewport : F64) : WidgetState :=
    let room : F64 := content - viewport in
    let maxed : F64 := if F64.gt room 0.0 then room else 0.0 in
    let s2 : WidgetState := { s with max_scroll := maxed } in
    WidgetState.with_scroll s2 s2.scroll

/// `s` with a new caret and anchor.
pub def WidgetState.with_caret (s : WidgetState) (caret : I64) (anchor : I64) : WidgetState :=
    { s with caret := caret, anchor := anchor }

/// An offset clamped into `[0, max]`.
pub def clamp_offset (offset : F64) (max : F64) : F64 :=
    if F64.gt offset max then max else if F64.gt 0.0 offset then 0.0 else offset

// ═══ Dragging a scroll region ═══
//
// A scroll region can be scrolled by dragging inside it, the way a touch device
// and a trackpad's "drag to pan" both work. The rules:
//
//   * a PRESS on a region is not yet a drag: it records where the pointer was and
//     what the offset was, and moves nothing;
//   * once the pointer has travelled `drag_threshold` the drag is live, and from
//     then on the offset is `grab_scroll - (y - grab_y)` -- dragging DOWN moves the
//     content down, which means the offset goes to zero;
//   * the release stops it, wherever it lands.
//
// Recomputing from the press rather than summing the deltas is what makes a drag
// exact: a pointer that wanders 30 px and comes back lands where it started,
// where an accumulation would report whatever rounding the path happened to have.
//
// A separate `dragging` flag from the slider's `pressed`: the two are different
// gestures on different widgets, and a single flag would have a scroll region
// looking like a held slider (`canopy::event`'s `drag` arm dispatches on the
// element, so they would not actually collide -- but the theme paints from status,
// and a scroll region that lit up like a pressed button would be a bug).

/// How far the pointer must travel before a press becomes a drag, in logical units.
///
/// The number a UI toolkit usually picks, and for the usual reason: below it a
/// click with a slightly unsteady hand would scroll the list by a pixel or two,
/// which reads as the list jumping when you click a row.
pub def drag_threshold : F64 := 4.0

/// `s` with a drag started at pointer `y`: nothing moves yet.
pub def WidgetState.grab_at (s : WidgetState) (y : F64) : WidgetState :=
    let s2 : WidgetState := {
        s with grab_y := y, grabbed := true, dragging := false, grab_scroll := s.scroll,
    } in s2

/// `s` after the pointer reached `y` mid-drag: the offset follows, once the drag
/// has passed the threshold.
pub def WidgetState.dragged_to (s : WidgetState) (y : F64) : WidgetState :=
    if Bool.not s.grabbed
    then s
    else if Bool.not s.dragging && Bool.not (past_threshold (y - s.grab_y))
    then s
    else
        let s2 : WidgetState := { s with dragging := true } in
        WidgetState.with_scroll s2 (s.grab_scroll - (y - s.grab_y))

/// Whether a displacement has passed the drag threshold, in either direction.
pub def past_threshold (dy : F64) : Bool :=
    F64.gt dy drag_threshold || F64.gt (0.0 - dy) drag_threshold

/// `s` with any drag released.
pub def WidgetState.release_drag (s : WidgetState) : WidgetState :=
    { s with grabbed := false, dragging := false }

// ═══ A table of them ═══

/// Every widget's state for one frame.
///
/// A one-field `struct` over the association list, because a parameterized
/// `struct` does not parse and `List (Pair WidgetId WidgetState)` is not a
/// spelling the self-hosted parser accepts in a parameter position.
pub struct WidgetStates {
    items : List (Pair WidgetId WidgetState),
}

/// The empty table.
pub def WidgetStates.empty : WidgetStates :=
    let items : List (Pair WidgetId WidgetState) := List.empty in
    let w : WidgetStates := { items := items } in w

/// Whether two slots are the same widget.
def slot_is (id : WidgetId) (p : Pair WidgetId WidgetState) : Bool :=
    match p {
        Pair.pair k _ => WidgetId.same id k,
    }

/// The state filed under `id`, or `fallback`.
#[terminating]
pub def WidgetStates.find (ws : WidgetStates) (id : WidgetId) (fallback : WidgetState)
    : WidgetState :=
    match ws.items {
        List.empty => fallback,
        List.cons p rest =>
            if slot_is id p
            then (match p { Pair.pair _ v => v })
            else WidgetStates.find (tail_of rest) id fallback,
    }

/// The state filed under `id`, or the initial state.
pub def WidgetStates.get (ws : WidgetStates) (id : WidgetId) : WidgetState :=
    WidgetStates.find ws id WidgetState.initial

/// Whether the table has a slot for `id` at all -- which is how an editor tells
/// "never seen this field" from "seen, caret at 0". Those are different: the
/// first wants the caret seeded at the end of the value, the second wants the
/// caret the user left behind.
#[terminating]
pub def WidgetStates.has (ws : WidgetStates) (id : WidgetId) : Bool :=
    match ws.items {
        List.empty => false,
        List.cons p rest => if slot_is id p then true else has_rest (tail_of rest) id,
    }

#[terminating]
def has_rest (ws : WidgetStates) (id : WidgetId) : Bool := WidgetStates.has ws id

/// `ws` with `id`'s slot replaced.
#[terminating]
pub def WidgetStates.set (ws : WidgetStates) (id : WidgetId) (v : WidgetState) : WidgetStates :=
    let items : List (Pair WidgetId WidgetState) :=
        List.cons (Pair.pair id v) (drop_slot ws.items id) in
    let w : WidgetStates := { items := items } in w

/// Every slot EXCEPT `id`'s.
#[terminating]
def drop_slot (items : List (Pair WidgetId WidgetState)) (id : WidgetId)
    : List (Pair WidgetId WidgetState) :=
    match items {
        List.empty => List.empty,
        List.cons p rest =>
            if slot_is id p then drop_slot rest id else List.cons p (drop_slot rest id),
    }

/// A `WidgetStates` from its items.
pub def tail_of (items : List (Pair WidgetId WidgetState)) : WidgetStates :=
    let w : WidgetStates := { items := items } in w

/// `ws`'s items.
pub def WidgetStates.items (ws : WidgetStates) : List (Pair WidgetId WidgetState) := ws.items

/// How many slots a table holds. A test uses it to pin "a layout pass wrote a
/// range for the scroll region and nothing else".
pub def WidgetStates.count (ws : WidgetStates) : I64 := List.length ws.items

/// Every slot's identity and whether it is hovered or pressed -- what a theme
/// needs to paint more than one shade.
///
/// Returned as a list of `(id, hovered, pressed)` triples in table order, so a
/// chrome pass can name the widget it is painting without re-walking the tree.
#[terminating]
pub def WidgetStates.statuses (ws : WidgetStates) : List Status :=
    statuses_of ws.items

/// One widget's interaction status, which is all a chrome function needs.
/// What one scroll region's layout says about its content.
pub struct ScrollExtent {
    path : I64,
    key : String,
    content : F64,
    viewport : F64,
}

pub def ScrollExtent.of (path : I64) (key : String) (content : F64) (viewport : F64)
    : ScrollExtent :=
    { path := path, key := key, content := content, viewport := viewport }

pub def ScrollExtent.path (e : ScrollExtent) : I64 := e.path
pub def ScrollExtent.key (e : ScrollExtent) : String := e.key
pub def ScrollExtent.content (e : ScrollExtent) : F64 := e.content
pub def ScrollExtent.viewport (e : ScrollExtent) : F64 := e.viewport

pub struct ScrollExtents {
    items : List ScrollExtent,
}

pub def ScrollExtents.empty : ScrollExtents :=
    let e : ScrollExtents := { items := List.empty } in e

pub def ScrollExtents.items (e : ScrollExtents) : List ScrollExtent := e.items

pub def ScrollExtents.count (e : ScrollExtents) : I64 := List.length e.items

/// Record every scroll region's content/viewport in `ws`, re-clamping an offset
/// that is now past the end. A shell calls this after layout and before routing,
/// so a wheel or drag can clamp without re-measuring.
pub def WidgetStates.record_extents (ws : WidgetStates) (exts : ScrollExtents)
    : WidgetStates :=
    record_extents_go ws exts.items

#[terminating]
def record_extents_go (ws : WidgetStates) (exts : List ScrollExtent) : WidgetStates :=
    match exts {
        List.empty => ws,
        List.cons e rest =>
            let id : WidgetId := { path := e.path, key := e.key } in
            let s : WidgetState := WidgetStates.get ws id in
            let ws2 : WidgetStates :=
                WidgetStates.set ws id (WidgetState.with_extent s e.content e.viewport) in
            record_extents_go ws2 rest,
    }

pub struct Status {
    id : WidgetId,
    hovered : Bool,
    pressed : Bool,
    focused : Bool,
}

/// `Status` is `Copy`: an `I64`, a `String` and three `Bool`s.
pub instance Copy Status {
    def copy (s : Status) : Pair Status Status := Pair.pair s s
}

pub def Status.id (s : Status) : WidgetId := s.id
pub def Status.hovered (s : Status) : Bool := s.hovered
pub def Status.pressed (s : Status) : Bool := s.pressed
pub def Status.focused (s : Status) : Bool := s.focused

#[terminating]
def statuses_of (items : List (Pair WidgetId WidgetState)) : List Status :=
    match items {
        List.empty => List.empty,
        List.cons p rest => List.cons (status_of p) (statuses_of rest),
    }

def status_of (p : Pair WidgetId WidgetState) : Status :=
    match p {
        Pair.pair id v => mk_status id v,
    }

/// A `Status`, built by a def so the struct literal has a declared type.
def mk_status (id : WidgetId) (v : WidgetState) : Status :=
    let s : Status := { id := id, hovered := v.hovered, pressed := v.pressed,
        focused := v.focused } in s

/// The `WidgetId` list of a flattened tree, pre-order -- the identity of every
/// element, index-aligned with `render.elements`.
pub def ids_of (es : List (Element Msg)) : List WidgetId :=
    ids_go es 0i64

#[terminating]
def ids_go (es : List (Element Msg)) (i : I64) : List WidgetId :=
    match es {
        List.empty => List.empty,
        List.cons e rest =>
            List.cons (WidgetId.of_element i e) (ids_go rest (I64.add i 1i64)),
    }

/// A point, for the geometry helpers below that take one.
pub def point_of (x : F64) (y : F64) : Point :=
    let p : Point := { x := x, y := y } in p

/// The rect a widget occupies, or an empty rect when the layout has no such node.
pub def rect_or_zero (rs : List Rect) (i : I64) : Rect :=
    match rs {
        List.empty => Rect.zero,
        List.cons r rest => if I64.beq i 0i64 then r else rect_or_zero rest (I64.sub i 1i64),
    }
