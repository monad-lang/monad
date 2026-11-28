/// Widget chrome: the primitives a control's box is painted from.
///
/// `canopy::Element` says what is on screen; this module says what it looks
/// like. Each def answers `List Primitive` for one element kind, in the order a
/// rasterizer wants them (fill first, stroke over it), so a caller can splice
/// them around the child's own primitives.
///
/// ## Why this is not in `canopy`
///
/// `canopy`'s element vocabulary is about STRUCTURE and behaviour --
/// `button text on_press` says "a press here sends a message", not "a grey box".
/// Putting colour in the same module would mean every headless test dragged a
/// palette along, and a second theme would be a change to the element type. The
/// seam is `canopy::render`'s `_ => List.empty` arm, whose doc comment already
/// says "a structural element contributes nothing until a theme exists".
///
/// ## Geometry
///
/// Every chrome def is given the element's own `Rect`, which the layout already
/// computed, so the box IS the element -- no padding arithmetic in two places. A
/// `button`'s fill therefore covers the whole rect its children are centred in,
/// which is the invariant `Frame.route`'s hit test also relies on.
///
/// ## `Primitive` has a radius
///
/// `Primitive.fill_rect r radius c` already carries a corner radius, so a rounded
/// control is one call, not a hand-built path. That is why nothing here
/// constructs `PathCmd`s: the vocabulary would allow it, and the rasterizer's
/// `fill_rect` fast path is faster and better tested.
use canopy::{PathCmd, Primitive}
use canopy_layout {Point, Rect}
use canopy_paint {Color}
use canopy::types {FontId}
use lib::theme {Theme}

/// A rect for `w` x `h` at `(x, y)`.
def box (x : F64) (y : F64) (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := x, y := y, width := w, height := h } in r

/// A button's chrome: a `surface` fill with a `border` hairline.
///
/// No fill difference for hover or press: `canopy`'s `Element` carries no
/// interaction state (a shell would have to thread it), so a theme cannot react
/// to one. `Theme.raised` is the token a later version will use for hover.
pub def button (t : Theme) (r : Rect) : List Primitive :=
    let fill : Color := Theme.surface t in
    let edge : Color := Theme.border t in
    let radius : F64 := Theme.radius t in
    let width : F64 := Theme.stroke t in
    let body : Primitive := Primitive.fill_rect r radius fill in
    let rim : Primitive := Primitive.stroke_rect r radius width edge in
    List.cons body (List.cons rim List.empty)

/// A checkbox's chrome: a `surface` box with a `border` rim, `accent`-filled with
/// a tick when checked.
///
/// The box is `Theme.control` square, at the rect's left edge and vertically
/// centred, so a checkbox element can be laid out as a full-width row with its
/// label to the right and the box stays put.
pub def checkbox (t : Theme) (r : Rect) (checked : Bool) : List Primitive :=
    let size : F64 := Theme.control t in
    let b : Rect := box r.x (r.y + (r.height - size) / 2.0) size size in
    let radius : F64 := Theme.radius t / 2.0 in
    match checked {
        true => checked_box t b radius,
        false => empty_box t b radius,
    }

/// A checked box: the accent fill, with a tick in `accent_text`.
///
/// The tick is a text run of U+2713 (a check mark) rather than two line
/// segments: `canopy_raster` renders glyphs through the same coverage path as
/// everything else, and the bundled Nunito subset keeps the character. A path of
/// two strokes would need a `PathCmd` list and a stroke-width convention that
/// nothing else in this mote uses.
def checked_box (t : Theme) (b : Rect) (radius : F64) : List Primitive :=
    let fill : Color := Theme.accent t in
    let ink : Color := Theme.accent_text t in
    let body : Primitive := Primitive.fill_rect b radius fill in
    let tick : Primitive := check_run b ink in
    List.cons body (List.cons tick List.empty)

/// The tick glyph, positioned in `b` by eye rather than by metrics: it is one
/// character in a fixed-size box, and measuring it would need a `TextMetrics`
/// this module does not have.
def check_run (b : Rect) (ink : Color) : Primitive :=
    let x : F64 := b.x + b.width * 0.18 in
    let y : F64 := b.y + b.height * 0.98 in
    let origin : Point := { x := x, y := y } in
    Primitive.text_run origin (FontId.of_id 0i64) (b.width * 0.82) "✓" ink

/// An unchecked box: the surface fill with a border rim.
def empty_box (t : Theme) (b : Rect) (radius : F64) : List Primitive :=
    let fill : Color := Theme.surface t in
    let edge : Color := Theme.border t in
    let width : F64 := Theme.stroke t in
    let body : Primitive := Primitive.fill_rect b radius fill in
    let rim : Primitive := Primitive.stroke_rect b radius width edge in
    List.cons body (List.cons rim List.empty)

/// A text input's chrome: a `surface` fill, a `border` rim, and a 2x `accent`
/// rim when focused.
///
/// The caret is NOT drawn here: placing it needs the text run's advance widths,
/// which `canopy_raster`'s glyph path owns.
pub def text_input (t : Theme) (r : Rect) (focused : Bool) : List Primitive :=
    let fill : Color := Theme.surface t in
    let radius : F64 := Theme.radius t in
    let body : Primitive := Primitive.fill_rect r radius fill in
    match focused {
        true =>
            let accent : Color := Theme.accent t in
            let rim : Primitive := Primitive.stroke_rect r radius (Theme.stroke t * 2.0) accent in
            List.cons body (List.cons rim List.empty),
        false =>
            let edge : Color := Theme.border t in
            let rim : Primitive := Primitive.stroke_rect r radius (Theme.stroke t) edge in
            List.cons body (List.cons rim List.empty),
    }

/// The focus ring: an `accent` outline drawn OUTSIDE `r`, for the element the
/// focus walk currently names.
///
/// Grown by two strokes so it does not paint over the element's own rim, which is
/// what a focus ring on a focused text input would otherwise do.
pub def focus_ring (t : Theme) (r : Rect) : List Primitive :=
    let grow : F64 := Theme.stroke t * 2.0 in
    let outer : Rect := box (r.x - grow) (r.y - grow) (r.width + grow * 2.0) (r.height + grow * 2.0) in
    let accent : Color := Theme.accent t in
    let ring : Primitive := Primitive.stroke_rect outer (Theme.radius t) (Theme.stroke t) accent in
    List.cons ring List.empty
