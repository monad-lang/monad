/// Geometry and the layout vocabulary.
///
/// Everything is `F64`: text metrics are fractional, and `fill_portion`
/// weights are proportions rather than counts, so integer pixels would force a
/// rounding decision into every intermediate value. The rounding that matters
/// happens once, in `Rect.round`, on the way to a rasterizer.
///
/// The concrete types are `struct`s, as the style rules prefer, and each has a
/// HAND-WRITTEN `Copy` instance at the bottom of this file. Geometry is a
/// value, and without the instance the affine rule rejects the most ordinary
/// thing a layout routine does: `r.x + r.width` reads `r` twice.
///
/// Written by hand rather than `#[derive Copy]` because the derive is not
/// reachable from `init` in a mote that has no `std` dependency: the macro is
/// registered by `std::derive` (the self-hosted checker reports "no macro
/// named `Copy`", the bootstrap host "unknown derive target `Copy`
/// (registered targets: none)"). `motes/clap/src/spec.mo` keeps its instances
/// manual for a different reason and is the other worked example. A
/// monomorphic `struct` of floats is exactly the shape the derive would
/// produce -- `Pair.pair v v`, one value aliased twice.
///
/// `LayoutSpec` and `Length` are `type`s rather than `struct`s because they
/// are sums, and `LayoutSpec` recurses; neither gets an instance here, so an
/// affine-safe walk copies the two scalars a place needs rather than the whole
/// sub-tree.

/// A point in device pixels.
pub struct Point {
    x : F64,
    y : F64,
}

/// A width and a height.
pub struct Size {
    width : F64,
    height : F64,
}

/// An axis-aligned rectangle. `x`/`y` is the top-left corner, matching
/// Canvas and CSS.
pub struct Rect {
    x : F64,
    y : F64,
    width : F64,
    height : F64,
}

/// Insets around a box, as a container's padding or a widget's border.
pub struct Edges {
    top : F64,
    right : F64,
    bottom : F64,
    left : F64,
}

/// How a child claims space on its container's main axis.
pub type Length {
    /// Take only the intrinsic size (the default for text).
    shrink,
    /// Take an equal share of the space left after the `shrink` children.
    fill,
    /// Take a weighted share of the space left after the `shrink` children,
    /// `n` parts out of the container's total weight.
    fill_portion (n : I64),
    /// Take exactly this many pixels, regardless of the space left.
    fixed (px : F64),
}

/// The size window a parent offers a child: the measure pass carries both
/// ends, so a child can both claim its maximum and refuse to go below its
/// minimum.
pub struct Limits {
    min : Size,
    max : Size,
}

/// The main axis a flex container distributes along.
pub type Axis {
    horizontal,
    vertical,
}

/// Where the leftover main-axis space goes.
pub type Justify {
    start,
    center,
    /// Named with a trailing underscore: `end` is not a reserved word, but the
    /// prelude already uses `List.end`-style spellings and a bare `end`
    /// constructor reads like one.
    end_,
    /// Equal gaps BETWEEN children, none at the ends.
    space_between,
    /// Equal gaps between children AND at the ends, so the outer margins are
    /// half a gap.
    space_around,
}

/// Where a child sits on the CROSS axis.
pub type Align {
    align_start,
    align_center,
    align_end,
    /// Occupy the whole cross axis. A child that reports its own intrinsic
    /// cross size still stretches; the solver does not ask twice.
    stretch,
}

/// How a flex container places its children.
///
/// `wrap` turns the container into a sequence of LINES: children fill a line
/// until the next one would overflow `Limits.max` on the main axis, then a new
/// line starts. A non-wrapping container has exactly one line whatever its
/// children ask for.
pub struct LayoutStyle {
    axis : Axis,
    justify : Justify,
    align : Align,
    /// Space between two children on the main axis (and between lines when
    /// `wrap` is set, on the cross axis).
    gap : F64,
    /// Insets applied to the container's OWN content box before its children
    /// are measured or placed.
    padding : Edges,
    /// Whether a child may start a new line.
    wrap : Bool,
}

/// What the solver lays out.
///
/// Deliberately not `Element Msg`: Canopy's element tree and Monax's component
/// tree both LOWER into this, so the solver never needs either. A `leaf`
/// carries its own intrinsic size (text metrics, an image's dimensions, a
/// primitive's bounds) because the solver does no measuring of its own.
pub type LayoutSpec {
    /// A box with no children and a known intrinsic size.
    leaf (intrinsic : Size),
    /// A flex container: children placed by `style`.
    flex (style : LayoutStyle) (children : List LayoutSpec),
    /// Children stacked on top of each other, each given the full content
    /// box. Used for overlays and for a widget whose paint order differs from
    /// its layout (a tooltip over a button).
    overlay (children : List LayoutSpec),
    /// One child with an explicit `Length` per axis and its own padding. This is
    /// the only place a `Length` reaches the distribution pass from a TREE: a
    /// parent reads `width`/`height` for the extent that is its main axis (see
    /// `spec_length`), so a `container` can say `fill`/`fixed 200` without its
    /// parent knowing anything about containers.
    ///
    /// Padding lives HERE rather than on a wrapping `flex`, which is what keeps
    /// one `sized` box exactly one spec node: Canopy's `Element.container` maps
    /// to it one-for-one, and the router depends on that being total.
    sized (padding : Edges) (width : Length) (height : Length) (child : LayoutSpec),
    /// A split: one spec node, its children the two panes, laid out on `axis` with the
    /// first `size` units long and a `grip`-thick gap between them.
    ///
    /// Its own constructor rather than a `flex`, because a split is not a distribution
    /// question: the panes are NOT the children a flex would see (the grip is not an
    /// element), and both panes take the full CROSS extent rather than their intrinsic
    /// one. It is not a `box` for the same reason a `box` cannot carry children -- the
    /// panes have to get rects, or they stop being clickable.
    split (axis : Axis) (size : F64) (grip : F64)
        (first : LayoutSpec) (second : LayoutSpec),
    /// A LEAF with explicit sizing: one node, no child. This is what a `canvas`
    /// needs -- it states its extent through `Length` but has nothing to lay
    /// out inside -- and it exists so that "one spec node per element" stays
    /// true (`lower.mo`'s invariant). `sized` with a zero-size child would be
    /// two nodes and would break the router's indexing.
    box (width : Length) (height : Length) (intrinsic : Size),
}

/// One laid-out box: where it ended up, and where its own children did.
///
/// `bounds` is ABSOLUTE, in the same coordinate space as the `Rect` handed to
/// the solver. A leaf has no children, so a hit test can walk the tree and
/// stop at the first `layout_node` whose `children` is empty.
pub struct LayoutNode {
    bounds : Rect,
    children : List LayoutNode,
}

// ═══ Constructors ═══

/// A zero point.
pub def Point.origin : Point := { x := 0.0, y := 0.0 }

/// A zero size.
pub def Size.zero : Size := { width := 0.0, height := 0.0 }

/// A zero-inset edge set, the neutral padding value.
pub def Edges.zero : Edges := { top := 0.0, right := 0.0, bottom := 0.0, left := 0.0 }

/// The same inset on all four sides.
pub def Edges.all (px : F64) : Edges := { top := px, right := px, bottom := px, left := px }

/// One side inset, the other three zero. The one-inset form is what an OVERLAY
/// offset needs: a `container` whose box is `fill` in both axes pads its child to an
/// absolute position inside the parent, so `Edges.only top dy` is "start `dy` units
/// down from the top of whatever box I am given".
pub def Edges.only (top : F64) (right : F64) (bottom : F64) (left : F64) : Edges :=
    let e : Edges := { top := top, right := right, bottom := bottom, left := left } in e

/// An empty rect at the origin.
pub def Rect.zero : Rect := { x := 0.0, y := 0.0, width := 0.0, height := 0.0 }

/// `Limits` that accept anything from nothing to infinity, which is what the
/// root of a layout tree is given: the window decides the maximum.
pub def Limits.unbounded : Limits :=
    { min := Size.zero, max := { width := F64.infinity, height := F64.infinity } }

/// Exactly one size: the shape a parent imposes on a child it has already
/// sized.
pub def Limits.exactly (s : Size) : Limits := { min := s, max := s }

/// At most `s` on both axes, from nothing.
pub def Limits.loose (s : Size) : Limits := { min := Size.zero, max := s }

// ═══ Measurements ═══

/// The main-axis extent of a size.
pub def Axis.main (axis : Axis) (s : Size) : F64 :=
    match axis {
        horizontal => s.width,
        vertical => s.height,
    }

/// The cross-axis extent of a size.
pub def Axis.cross (axis : Axis) (s : Size) : F64 :=
    match axis {
        horizontal => s.height,
        vertical => s.width,
    }

/// Insets that push a child `n` units along `axis` without padding its cross axis.
///
/// The one operation a SPLIT expresses: the second pane starts one grip further along,
/// which `Rect.pad` reads as an inset on the axis the panes run on. Stating it here keeps
/// the "which side does this axis mean" question in the file that owns `Edges`.
pub def Axis.gap_insets (axis : Axis) (n : F64) : Edges :=
    match axis {
        horizontal => { top := 0.0, right := 0.0, bottom := 0.0, left := n },
        vertical => { top := n, right := 0.0, bottom := 0.0, left := 0.0 },
    }

/// The sum of the two main-axis insets.
pub def Axis.main_insets (axis : Axis) (e : Edges) : F64 :=
    match axis {
        horizontal => e.left + e.right,
        vertical => e.top + e.bottom,
    }

/// The sum of the two cross-axis insets.
pub def Axis.cross_insets (axis : Axis) (e : Edges) : F64 :=
    match axis {
        horizontal => e.top + e.bottom,
        vertical => e.left + e.right,
    }

/// A size along `axis`, from a main and a cross extent.
pub def Axis.size (axis : Axis) (main : F64) (cross : F64) : Size :=
    match axis {
        horizontal => { width := main, height := cross },
        vertical => { width := cross, height := main },
    }

/// A point along `axis`, from a main and a cross offset.
pub def Axis.point (axis : Axis) (main : F64) (cross : F64) : Point :=
    match axis {
        horizontal => { x := main, y := cross },
        vertical => { x := cross, y := main },
    }

/// Whether `outer` contains `inner` on both axes.
pub def Rect.contains (outer : Rect) (inner : Rect) : Bool :=
    inner.x >= outer.x && inner.y >= outer.y
    && inner.x + inner.width <= outer.x + outer.width
    && inner.y + inner.height <= outer.y + outer.height

/// The center of a rect.
pub def Rect.center (r : Rect) : Point :=
    { x := r.x + r.width / 2.0, y := r.y + r.height / 2.0 }

/// Shrink `r` by `e` on each side, clamping so padding can never invert a
/// rect: the size bottoms out at 0 and the origin stops at the far edge. The
/// same discipline as `tui`'s `pad_rect`, carried from cells to `F64`.
pub def Rect.pad (r : Rect) (e : Edges) : Rect :=
    let left := F64.max e.left 0.0 in
    let top := F64.max e.top 0.0 in
    let right := F64.max e.right 0.0 in
    let bottom := F64.max e.bottom 0.0 in
    let width := F64.max (r.width - left - right) 0.0 in
    let height := F64.max (r.height - top - bottom) 0.0 in
    { x := F64.min (r.x + left) (r.x + r.width),
        y := F64.min (r.y + top) (r.y + r.height),
        width := width,
        height := height }

/// Grow `r` by `e` on each side (the inverse of `Rect.pad`, used when a
/// child's margin has to come back off a slot).
pub def Rect.expand (r : Rect) (e : Edges) : Rect :=
    { x := r.x - e.left,
        y := r.y - e.top,
        width := F64.max 0.0 (r.width + e.left + e.right),
        height := F64.max 0.0 (r.height + e.top + e.bottom) }

/// `r` moved by `(dx, dy)`.
pub def Rect.offset (r : Rect) (dx : F64) (dy : F64) : Rect :=
    { x := r.x + dx, y := r.y + dy, width := r.width, height := r.height }

/// `r` moved `n` units along `axis`: right on a horizontal axis, down on a vertical one.
///
/// The counterpart of `Axis.point`, for the case where a caller has a distance along an
/// axis rather than a coordinate pair -- a split's second pane starts one grip along.
pub def Rect.offset_axis (r : Rect) (axis : Axis) (n : F64) : Rect :=
    match axis {
        Axis.horizontal => Rect.offset r n 0.0,
        Axis.vertical => Rect.offset r 0.0 n,
    }

/// `r` shrunk to `main` along `axis`, keeping its near edge. The cross axis is untouched.
///
/// What a box that states only its MAIN extent needs: a `Length` reaches a LEAF through
/// `box`, which takes one per axis, and the cross extent is the solver's business.
pub def Rect.take_main (r : Rect) (axis : Axis) (main : F64) : Rect :=
    match axis {
        Axis.horizontal => { x := r.x, y := r.y, width := main, height := r.height },
        Axis.vertical => { x := r.x, y := r.y, width := r.width, height := main },
    }

/// The overlap of `a` and `b`, or a zero-size rect at `a`'s origin when they do
/// not overlap. A clip is an intersection, not a union.
pub def Rect.intersect (a : Rect) (b : Rect) : Rect :=
    let x0 : F64 := F64.max a.x b.x in
    let y0 : F64 := F64.max a.y b.y in
    let x1 : F64 := F64.min (a.x + a.width) (b.x + b.width) in
    let y1 : F64 := F64.min (a.y + a.height) (b.y + b.height) in
    if Bool.or (F64.gt x0 x1) (F64.gt y0 y1)
    then { x := x0, y := y0, width := 0.0, height := 0.0 }
    else { x := x0, y := y0, width := x1 - x0, height := y1 - y0 }

/// Round each component inward to whole pixels, so a rasterizer's rect never
/// covers a pixel the layout did not claim. The one place the fractional
/// geometry meets an integer grid.
pub def Rect.round (r : Rect) : Rect :=
    let x := F64.floor r.x in
    let y := F64.floor r.y in
    { x := x,
        y := y,
        width := F64.max 0.0 (F64.ceil (r.x + r.width) - x),
        height := F64.max 0.0 (F64.ceil (r.y + r.height) - y) }

// ═══ Copy instances ═══
//
// `Pair.pair v v` -- the same value, aliased. Correct for immutable geometry:
// nothing in this mote mutates a `Point`, `Size`, `Rect`, `Edges`, `Limits` or
// `LayoutStyle` in place. See the note at the top of the file for why these
// are written out rather than derived.

pub instance Copy Point {
    def copy (p : Point) : Pair Point Point := Pair.pair p p
}

pub instance Copy Size {
    def copy (s : Size) : Pair Size Size := Pair.pair s s
}

pub instance Copy Rect {
    def copy (r : Rect) : Pair Rect Rect := Pair.pair r r
}

pub instance Copy Edges {
    def copy (e : Edges) : Pair Edges Edges := Pair.pair e e
}

pub instance Copy Limits {
    def copy (l : Limits) : Pair Limits Limits := Pair.pair l l
}

pub instance Copy LayoutStyle {
    def copy (s : LayoutStyle) : Pair LayoutStyle LayoutStyle := Pair.pair s s
}

// The three axis/mode enums get instances too, and not because a caller
// duplicates one on purpose: every solver routine is parameterised by an
// `Axis` and re-reads it a dozen times (`Axis.main axis a + Axis.main axis b`),
// which is ordinary code that the affine rule otherwise rejects. An enum with
// no payload is the cheapest possible `Copy`.
pub instance Copy Axis {
    def copy (a : Axis) : Pair Axis Axis := Pair.pair a a
}

pub instance Copy Justify {
    def copy (j : Justify) : Pair Justify Justify := Pair.pair j j
}

pub instance Copy Align {
    def copy (a : Align) : Pair Align Align := Pair.pair a a
}

pub instance Copy Length {
    def copy (l : Length) : Pair Length Length := Pair.pair l l
}
