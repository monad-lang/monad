/// Painting a theme onto a display list.
///
/// `canopy::render` answers `List Drawn` -- `(bounds, primitive)` pairs -- and
/// those bounds are the element's own rect. That is exactly what chrome needs, so
/// the theme does not have to know `Element`'s constructors: it walks the display
/// list, recognises the elements that want a box (a button's label run, a
/// checkbox, a text input), and emits a fill plus a rim UNDER the primitive it
/// decorates.
///
/// ## Why a post-pass, not a hook in `canopy`
///
/// `canopy` cannot import this mote -- the dependency is `canopy_theme -> canopy`,
/// because a theme is a set of `Color`s and `Color` lives in `canopy_paint` but
/// `Primitive` lives in `canopy`. Putting the decision inside `render.mo` would
/// mean `canopy` knowing about a palette, which is the thing this mote exists to
/// keep out of it. A post-pass also means a caller with no theme gets exactly the
/// old output, which is why every existing headless golden still passes.
///
/// ## What is recognised, and how
///
/// A display list is flat, so the only thing distinguishing a button's label from
/// a plain label is what the caller says. `Chrome` is therefore an explicit list
/// of boxes to paint -- the app knows which of its elements are interactive, and
/// this module does not guess. `boxes_of` builds that list from the same layout
/// the display list came from, so the two cannot disagree.
///
/// That is a deliberate retreat from "the theme recognises a button": there is no
/// tag in a `Primitive` to key on, and inventing one would put behaviour into the
/// drawing vocabulary. An app that wants a button box asks for a button box.
use canopy {Primitive}
use canopy::render {Drawn, Drawn.bounds, Drawn.prim}
use canopy_layout {Rect}
use canopy_paint {Color}
use lib::chrome {button, checkbox, focus_ring, text_input}
use lib::theme {Theme}

/// An index and the chrome kind it wants -- `boxes_of`'s input.
pub struct Spec {
    index : I64,
    kind : Kind,
}

/// `Spec` is `Copy`: an `I64` and a `Kind`, and every `Kind` arm is a `Bool` or
/// nothing. Hand-written because `#[derive Copy]` needs `std`.
pub instance Copy Spec {
    def copy (s : Spec) : Pair Spec Spec := Pair.pair s s
}

/// `Kind` is `Copy` for the same reason: its payloads are `Bool`s.
pub instance Copy Kind {
    def copy (k : Kind) : Pair Kind Kind := Pair.pair k k
}

/// One `(index, kind)` pair.
pub def Spec.at (index : I64) (kind : Kind) : Spec :=
    let s : Spec := { index := index, kind := kind } in s

/// A list of `Spec`s: which layout index wants which chrome.
pub struct Specs {
    items : List Spec,
}

/// The empty spec list.
pub def Specs.empty : Specs :=
    let items : List Spec := List.empty in
    let s : Specs := { items := items } in s

/// `xs` with one more `Spec` on the end.
pub def Specs.push (xs : Specs) (spec : Spec) : Specs :=
    let items : List Spec := List.append xs.items (List.cons spec List.empty) in
    let s : Specs := { items := items } in s

/// What kind of box one rect wants.
pub type Kind {
    button_box,
    checkbox_box (checked : Bool),
    input_box (focused : Bool),
    focus,
}

/// A rect and the chrome it wants.
pub struct Box {
    rect : Rect,
    kind : Kind,
}

/// One chrome box.
pub def Box.at (rect : Rect) (kind : Kind) : Box :=
    let b : Box := { rect := rect, kind := kind } in b

/// `Box` is `Copy`: a `Rect` (five `F64`s) and a `Kind` whose payloads are
/// `Bool`s.
pub instance Copy Box {
    def copy (b : Box) : Pair Box Box := Pair.pair b b
}

pub def Box.rect (b : Box) : Rect := b.rect

/// The primitives `b` wants, from `t`.
pub def Box.prims (b : Box) (t : Theme) : List Primitive :=
    let r : Rect := b.rect in
    match b.kind {
        Kind.button_box => button t r,
        Kind.checkbox_box checked => checkbox t r checked,
        Kind.input_box focused => text_input t r focused,
        Kind.focus => focus_ring t r,
    }

/// A display list, as a named type.
///
/// `(List Drawn)` in a parameter position is parsed as `Element Drawn` by the
/// self-hosted parser -- `List` there reads as a type VARIABLE applied to `Drawn`,
/// not as the list type constructor. A named alias sidesteps it and reads better
/// at every call site.
pub struct DisplayList {
    items : List Drawn,
}

/// The display list with every box in `boxes` painted UNDER the entry whose
/// bounds it shares.
///
/// "Under" matters: a button's fill must not cover its label. `painted_under`
/// emits the chrome first and the decorated primitive second, which is the order
/// the rasterizer paints in.
///
/// A box whose rect matches NO drawn entry is still painted, at the front of the
/// list -- a checkbox's label may be a separate entry or none at all, and dropping
/// the box because nothing matched exactly would make the element invisible
/// rather than merely unlabelled.
pub def themed (ds : DisplayList) (boxes : List Box) (t : Theme) : List Primitive :=
    let undecorated : List Primitive := prims_of ds in
    let painted : List Primitive := paint_all undecorated boxes t in
    List.append painted List.empty

/// The drawn entries, with no theme at all -- what a caller gets by not asking
/// for chrome.
#[terminating]
pub def prims_of (ds : DisplayList) : List Primitive :=
    match ds.items {
        List.empty => List.empty,
        List.cons d rest => List.cons (Drawn.prim d) (prims_of (wrap rest)),
    }

/// The empty display list.
pub def display_of (u : Unit) : DisplayList :=
    let items : List Drawn := List.empty in
    let d : DisplayList := { items := items } in d

/// `xs` as a `DisplayList`.
#[partial]
def wrap (xs : List Drawn) : DisplayList :=
    let d : DisplayList := { items := xs } in d

/// Paint every box, then the undecorated primitives behind it.
///
/// The boxes go FIRST because a fill painted after a label would hide it. A box
/// that shares a rect with a primitive therefore sits beneath it.
#[terminating]
def paint_all (prims : List Primitive) (boxes : List Box) (t : Theme) : List Primitive :=
    match boxes {
        List.empty => prims,
        List.cons b rest =>
            List.append (Box.prims b t) (paint_all prims rest t),
    }

/// Where an interactive element's box is, given the layout.
///
/// `rects` is `canopy::headless`'s `Frame.rects_of` output, index-aligned with the
/// element tree's pre-order walk. An app names the indices it knows are
/// interactive; `boxes_of` turns each into a `Box` of the asked-for kind.
///
/// Index arithmetic at the call site is not lovely, but the alternative -- a tag
/// on `Element` -- is a change to the element vocabulary for a painting concern,
/// and the index is stable as long as the tree is (which `keyed` is for).
#[terminating]
pub def boxes_of (rects : List Rect) (specs : Specs) : List Box :=
    boxes_go rects specs

#[terminating]
def boxes_go (rects : List Rect) (specs : Specs) : List Box :=
    boxes_sh (Shared.of rects) specs

/// `boxes_go` taking the rects as a `Shared` handle, so they can be walked once
/// per spec without a second owner.
#[terminating]
def boxes_sh (h : Shared (List Rect)) (specs : Specs) : List Box :=
    match specs.items {
        List.empty => List.empty,
        List.cons spec rest =>
            List.append (box_at (Shared.get h) spec) (boxes_sh h (tail_of rest)),
    }

/// `xs` as a `Specs`.
def tail_of (xs : List Spec) : Specs :=
    let s : Specs := { items := xs } in s

/// The one box a `(index, kind)` names, or nothing when the index is past the end.
#[terminating]
def box_at (rects : List Rect) (spec : Spec) : List Box :=
    box_at_go rects spec.index spec.kind

#[terminating]
def box_at_go (rects : List Rect) (index : I64) (kind : Kind) : List Box :=
    match rects {
        List.empty => List.empty,
        List.cons r rest =>
            if I64.beq index 0i64
            then List.cons (Box.at r kind) List.empty
            else box_at_go rest (I64.sub index 1i64) kind,
    }

/// The whole path in one call: a display list and a box list, to a primitive list
/// with chrome.
pub def paint (ds : DisplayList) (specs : Specs) (t : Theme) : List Primitive :=
    paint_shared (Shared.of ds) specs t

/// `paint`'s body, taking the display list as a `Shared` handle so `ds` can be
/// walked twice (once for bounds, once for primitives) without a second owner.
def paint_shared (h : Shared DisplayList) (specs : Specs) (t : Theme) : List Primitive :=
    let rects : List Rect := bounds_of (Shared.get h) in
    themed (Shared.get h) (boxes_of rects specs) t

/// The bounds of every drawn entry, in order.
///
/// `canopy::headless`'s `Frame.rects_of` answers the same list for a `Frame`; this
/// works on a bare display list so a caller that has already dropped the frame
/// can still name an index.
#[terminating]
pub def bounds_of (ds : DisplayList) : List Rect :=
    match ds.items {
        List.empty => List.empty,
        List.cons d rest => List.cons (Drawn.bounds d) (bounds_of (wrap rest)),
    }
