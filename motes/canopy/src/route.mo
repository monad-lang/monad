/// Hit-testing, focus and event routing.
///
/// ## Addressing
///
/// `render.mo` flattens an element tree to a pre-order list, so every element
/// has an integer path: its index in that list. Routing is then a matter of
/// finding WHICH index was hit and asking that element for a message:
///
///   * a hit test walks the flattened list and keeps the LAST element whose
///     rect contains the point on a given layer. Later in pre-order means
///     deeper or later-sibling, and a `stack`'s later layer is drawn on top, so
///     "last match wins" is exactly "topmost wins".
///   * focus is a list of the indices that can take keyboard focus, in document
///     order, which is what makes Tab a list rotation.
///
/// Nothing here mutates: a router returns `Option Msg`, and the runtime feeds
/// that to the app's `update`. That is what lets every interaction be tested
/// without a window.
use canopy_layout {Point, Rect}
use lib::types {Element, Event, MouseButton}
use lib::render {elements}

// ═══ Hit testing ═══

/// Whether `p` is inside `r`. Half-open on the far edges, so abutting siblings
/// cannot both claim the same pixel.
pub def hits (r : Rect) (p : Point) : Bool :=
    not_lt p.x r.x && lt p.x (r.x + r.width) && not_lt p.y r.y && lt p.y (r.y + r.height)

/// `a < b`. `F64`'s public surface is `beq`/`gt` (`F64.lt` is private in
/// `init::number`), so "less than" is "greater than", flipped.
pub def lt (a : F64) (b : F64) : Bool := F64.gt b a

/// `a >= b`, the negation of "less than".
pub def not_lt (a : F64) (b : F64) : Bool := Bool.not (lt a b)

/// The index of the TOPMOST element under `p`, or -1.
///
/// Walks the whole flattened list rather than descending the tree: the list is
/// already in paint order, so the last containing rect is the topmost one.
#[terminating]
pub def hit_index (es : List (Element Msg)) (rs : List Rect) (p : Point) : I64 :=
    hit_go es rs p 0i64 (-1i64)

#[terminating]
def hit_go (es : List (Element Msg)) (rs : List Rect) (p : Point) (i : I64) (best : I64)
    : I64 :=
    match es {
        List.empty => best,
        List.cons _ rest =>
            match rs {
                List.empty => best,
                List.cons r rest_r =>
                    if hits r p
                    then hit_go rest rest_r p (i + 1i64) i
                    else hit_go rest rest_r p (i + 1i64) best,
            },
    }

// ═══ Interactivity ═══

/// Whether this element reacts to a click. A `button` does; its label usually
/// does not, but the label is INSIDE the button's rect, and "topmost wins"
/// would pick the label -- so a hit walk that lands on a non-interactive
/// element has to keep descending to the nearest interactive ANCESTOR. That is
/// what `ancestors` is for.
pub def interactive (e : Element Msg) : Bool :=
    match e {
        Element.button label on_press => true,
        Element.checkbox label checked on_toggle => true,
        Element.text_input id value on_input => true,
        _ => false,
    }

/// The index of the nearest interactive element at `i` or above it.
///
/// Pre-order means an ancestor always precedes its descendant, so this walks
/// BACKWARDS from `i` looking for a containing, interactive element. Walking
/// backwards and testing containment together is what makes a button inside a
/// button resolve to the inner one.
#[terminating]
pub def clickable_from (es : List (Element Msg)) (rs : List Rect) (i : I64) (p : Point) : I64 :=
    clickable_go es rs i p

#[terminating]
def clickable_go (es : List (Element Msg)) (rs : List Rect) (i : I64) (p : Point) : I64 :=
    if I64.lt i 0i64
    then -1i64
    else
        let e : Option (Element Msg) := nth_element i es in
        let r : Rect := nth_rect i rs in
        match e {
            Option.none => -1i64,
            Option.some el =>
                if interactive el && hits r p then i else clickable_go es rs (i - 1i64) p,
        }

#[terminating]
def nth_element (i : I64) (es : List (Element Msg)) : Option (Element Msg) :=
    match es {
        List.empty => Option.none,
        List.cons e rest => if I64.beq i 0i64 then Option.some e else nth_element (i - 1i64) rest,
    }

#[terminating]
def nth_rect (i : I64) (rs : List Rect) : Rect :=
    match rs {
        List.empty => Rect.zero,
        List.cons r rest => if I64.beq i 0i64 then r else nth_rect (i - 1i64) rest,
    }

// ═══ Routing ═══

/// The message a pointer event produces, if any.
///
/// Only `mouse_down` produces one: a press is what activates a widget, and
/// `mouse_up`/`cursor_moved` are the shell's business (hover styling arrives
/// with the theme in Phase 3). `p` is a surface coordinate; the runtime does not
/// translate it, so a hit test is meaningful without knowing about a scale
/// factor.
/// The message a pointer event produces, from an element tree. Flattens first;
/// a caller that already has the pre-order list should use
/// `route_pointer_list` and skip the walk.
pub def route_pointer (e : Element Msg) (rs : List Rect) (ev : Event) : Option Msg :=
    route_pointer_list (elements e) rs ev

/// The message a pointer event produces, from a flattened tree.
pub def route_pointer_list (es : List (Element Msg)) (rs : List Rect) (ev : Event)
    : Option Msg :=
    match ev {
        Event.mouse_down button p => click_at_list es rs p,
        _ => Option.none,
    }

/// The message a press at `p` produces, from an element tree.
pub def click_at (e : Element Msg) (rs : List Rect) (p : Point) : Option Msg :=
    click_at_list (elements e) rs p

/// The message a press at `p` produces, from a flattened tree.
///
/// Two steps: the topmost containing rect decides WHERE the press landed, and
/// then `clickable_from` walks back up from there to the nearest interactive
/// element -- a label inside a button is topmost, but the button is what gets
/// pressed.
pub def click_at_list (es : List (Element Msg)) (rs : List Rect) (p : Point) : Option Msg :=
    let top : I64 := hit_index es rs p in
    let target : I64 := clickable_from es rs top p in
    match nth_element target es {
        Option.none => Option.none,
        Option.some el => press_message el,
    }

/// What a press on this element means. A `checkbox` answers `true`/`false`
/// rather than a toggle message because `Element.checkbox` carries its own
/// `checked` state: the runtime cannot know the current value without the
/// model, so the plan's simplest honest reading is that a press ASKS to be
/// checked. A real toggle carries the model's value in the `Element`, which the
/// shell rewrites on every render -- so `true` here means "activate", and an
/// app that wants a toggle builds `on_toggle` around its own model field.
pub def press_message (e : Element Msg) : Option Msg :=
    match e {
        Element.button _ on_press => on_press,
        Element.checkbox _ checked on_toggle => Option.some (on_toggle (Bool.not checked)),
        Element.text_input id value on_input => Option.none,
        _ => Option.none,
    }

// ═══ Focus ═══

/// The indices that can take keyboard focus, in document order.
#[terminating]
pub def focusables (es : List (Element Msg)) : List I64 :=
    focusables_go es 0i64

#[terminating]
def focusables_go (es : List (Element Msg)) (i : I64) : List I64 :=
    match es {
        List.empty => List.empty,
        List.cons e rest =>
            let here : List I64 := if interactive e then List.cons i List.empty else List.empty in
            List.append here (focusables_go rest (i + 1i64)),
    }

/// The element after `from` in `xs`, wrapping to the first. `-1` (nothing
/// focused) answers the first focusable, which is what Tab on a fresh window
/// should do.
#[terminating]
pub def next_in (xs : List I64) (from : I64) : I64 :=
    match xs {
        List.empty => -1i64,
        List.cons first rest => next_in_go (List.cons first rest) from first,
    }

/// Scan `rest` for the first index above `from`, falling back to `first` (the
/// list's head) so Tab wraps.
#[terminating]
def next_in_go (xs : List I64) (from : I64) (first : I64) : I64 :=
    match xs {
        List.empty => first,
        List.cons x rest => if I64.gt x from then x else next_in_go rest from first,
    }

#[terminating]
def next_after (xs : List I64) (from : I64) : I64 :=
    match xs {
        List.empty => -1i64,
        List.cons x rest => if I64.gt x from then x else next_after rest from,
    }

/// What Tab (`forward`) or Shift-Tab does to the focused index.
pub def advance_focus (es : List (Element Msg)) (focused : I64) (forward : Bool) : I64 :=
    let fs : List I64 := focusables es in
    advance_fs fs focused forward

def advance_fs (fs : List I64) (focused : I64) (forward : Bool) : I64 :=
    if forward
    then next_in fs focused
    else previous_in fs focused

/// The element before `from`, wrapping to the last.
#[terminating]
def previous_in (xs : List I64) (from : I64) : I64 :=
    let before : I64 := last_below xs from (-1i64) in
    if I64.beq before (-1i64) then last_of xs (-1i64) else before

#[terminating]
def last_below (xs : List I64) (from : I64) (best : I64) : I64 :=
    match xs {
        List.empty => best,
        List.cons x rest =>
            if I64.lt x from
            then last_below rest from x
            else last_below rest from best,
    }

#[terminating]
def last_of (xs : List I64) (best : I64) : I64 :=
    match xs {
        List.empty => best,
        List.cons x rest => last_of rest x,
    }

// ═══ Widget state ═══
//
// The runtime keeps a little state per widget that the MODEL does not own:
// a text input's caret, a scrollable's offset. Keying it by path index would
// lose it whenever a sibling is inserted, so the plan asks for a path HASH --
// and `Element` already carries an explicit `id`/`key` for exactly the cases
// that matter.
//
// The hash is FNV-1a over the id/key, the same scheme `oak::typed` uses for its
// handler ids (a 64-bit offset basis and a 1000003 prime). Two elements that
// both omit an id collide by design: they get the same slot, which is the
// documented consequence of an anonymous widget.

/// What the runtime remembers about one widget.
pub struct WidgetState {
    /// Set when this widget has keyboard focus in its own right (a text
    /// input).
    focused : Bool,
    /// A scrollable's offset along its axis, in pixels.
    scroll : F64,
    /// A text input's caret, as a byte offset into the value.
    caret : I64,
}

pub def WidgetState.initial : WidgetState := { focused := false, scroll := 0.0, caret := 0i64 }

/// The stable key of an element, as an integer the runtime can index widget
/// state by.
///
/// `String.hash` is the standard library's own hash, so this agrees with every
/// other user of it; the plan's FNV-1a sketch was a stand-in written before
/// that existed. Two anonymous widgets both hash to the same slot -- the
/// documented consequence of an unnamed widget, and why `Element` carries an
/// explicit `id`/`key` for the cases that matter.
pub def key_hash (s : String) : I64 := U64.to_i64 (String.hash s)

/// The stable key of an element: its explicit `id`/`key` when it has one,
/// otherwise `""` (which every anonymous widget shares).
pub def key_of (e : Element Msg) : String :=
    match e {
        Element.text_input id value on_input => id,
        Element.scrollable id child => id,
        Element.keyed key child => key,
        _ => "",
    }
