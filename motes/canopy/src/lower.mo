/// Lowering `Element Msg` into the solver's `LayoutSpec`, and back out into
/// primitives and hit-testable paths.
///
/// `Element` is Canopy's view vocabulary; `LayoutSpec` is what
/// `canopy_layout` measures and arranges. This module is the one place that
/// knows the mapping, so a new `Element` constructor grows one arm per function
/// here and nothing else changes.
///
/// ## The one invariant everything else relies on
///
/// **Every element produces exactly ONE `LayoutSpec` node, whose children are
/// the spec nodes of its element children.** No element is elided and none is
/// split. That makes `canopy_layout.layout`'s output tree the same SHAPE as the
/// element tree, so a pre-order walk of the `LayoutNode` tree yields exactly
/// one rect per element in pre-order -- and `paths` (the element pre-order) is
/// therefore indexable by the same counter. Routing, drawing and focus all
/// depend on that, and `test_spec_shape_matches_element_tree` pins it.
///
/// The alternative -- eliding structural elements so only drawables get nodes
/// -- would make the two walks disagree the moment a `row` gained a background.
/// A background is exactly what a theme will add in Phase 3.
use canopy_layout {
    Align, Axis, Edges, Justify, LayoutNode, LayoutSpec, LayoutStyle, Length, Rect, Size,
    layout,
}
use canopy_layout {TextMetrics}
use lib::types {Element, Primitive}

// ═══ Element -> LayoutSpec ═══

/// The style a `row`/`column` lowers to. `justify` is `start` because a Canopy
/// row packs from the start and its `fill` children absorb the slack, which is
/// what an Elm-style view expects; `wrap` is off for the same reason.
pub def flex_style (axis : Axis) (spacing : F64) (align : Align) : LayoutStyle :=
    { axis := axis, justify := Justify.start, align := align,
        gap := spacing, padding := Edges.zero, wrap := false }

/// A zero-size intrinsic, for a leaf that states its extent through `sized`.
pub def zero_size : Size := { width := 0.0, height := 0.0 }

/// `child` sized `main` on `axis` and `cross` across it.
///
/// `LayoutSpec.sized` takes a width and a height, so a caller working in main/cross
/// terms has to put them in the right slots -- naming that here is what keeps
/// `splitter_spec` from being an axis `match` inside an arm.
pub def sized_on (axis : Axis) (main : Length) (cross : Length) (child : LayoutSpec)
    : LayoutSpec :=
    match axis {
        Axis.horizontal => LayoutSpec.sized Edges.zero main cross child,
        Axis.vertical => LayoutSpec.sized Edges.zero cross main child,
    }

/// A `container`: one `sized` child inside a padded box. Its own def because a
/// `let` cannot head a match arm.
#[terminating]
def container_spec (m : TextMetrics) (padding : Edges) (width : Length) (height : Length)
    (child : Element Msg) : LayoutSpec :=
    LayoutSpec.sized padding width height (tree_spec m child)

/// A text leaf's intrinsic size. Its own def so `tree_spec`'s arm stays a
/// call rather than a nested construction.
def text_spec (m : TextMetrics) (s : String) (px : F64) : LayoutSpec :=
    LayoutSpec.leaf (TextMetrics.size_of m s px)

/// A splitter's spec: ONE `LayoutSpec.split` node with the two panes as its children.
///
/// ## Why its own constructor
///
/// The contract is one spec node per element, and a splitter HAS two element children
/// (`direct_children` reports both panes) -- so its spec must be a node with exactly the
/// two pane specs under it. Three other shapes were tried and each fails somewhere:
///
///   * a `flex` of `[head, grip, tail]` puts the GRIP in the child list, so the tree has a
///     node with no element behind it and every index after the splitter drifts. The
///     alignment test caught precisely this.
///   * a `flex` of `[head, tail]` distributes the MAIN axis right but leaves each pane its
///     intrinsic CROSS extent, so the panes are as tall as a text run rather than as tall
///     as the box.
///   * a `box` is a leaf: the panes would lose their rects and stop being clickable.
///
/// A split is not a distribution question anyway -- the gap between the panes is not an
/// element, and both panes take the full cross extent. `canopy_layout` owns that shape
/// (`LayoutSpec.split`), so the geometry lives in one place and `event.mo`'s `grip_rect`
/// reads the same numbers.
#[terminating]
def splitter_spec (m : TextMetrics) (axis : Axis) (size : F64) (grip : F64)
    (first : Element Msg) (second : Element Msg) : LayoutSpec :=
    LayoutSpec.split axis size grip (tree_spec m first) (tree_spec m second)

/// The layout tree for `e`. One spec node per element -- see the module doc.
#[terminating]
pub def tree_spec (m : TextMetrics) (e : Element Msg) : LayoutSpec :=
    match e {
        Element.text s px colour => text_spec m s px,
        // A button gets its OWN node wrapping the label's, because `elements`
        // lists both: the one-node-per-element invariant has to hold for every
        // constructor or the router's indices drift.
        Element.button label on_press =>
            LayoutSpec.sized Edges.zero Length.shrink Length.shrink (tree_spec m label),
        // A checkbox is an interactive wrapper around whatever it labels; the
        // mark and the text are the widget builder's composition, not the core's.
        Element.checkbox label checked on_toggle =>
            LayoutSpec.sized Edges.zero Length.shrink Length.shrink (tree_spec m label),
        Element.text_input id value px ink on_input =>
            LayoutSpec.leaf (TextMetrics.size_of m value px),
        Element.row spacing align children =>
            LayoutSpec.flex (flex_style Axis.horizontal spacing align) (specs m children),
        Element.column spacing align children =>
            LayoutSpec.flex (flex_style Axis.vertical spacing align) (specs m children),
        Element.container padding width height child =>
            container_spec m padding width height child,
        Element.stack layers => LayoutSpec.overlay (specs m layers),
        Element.scrollable sid child =>
            LayoutSpec.sized Edges.zero Length.fill Length.fill (tree_spec m child),
        Element.canvas width height draw => LayoutSpec.box width height zero_size,
        // An image states its own extent like a `canvas` does: it has no intrinsic
        // size the layout could measure (the pixels live in the renderer's store), so
        // the author says `fixed`/`fill` and the renderer scales to the result.
        Element.image width height handle => LayoutSpec.box width height zero_size,
        Element.keyed key child =>
            LayoutSpec.sized Edges.zero Length.shrink Length.shrink (tree_spec m child),
        // A slider states its own extent: a track has a natural length, and a
        // `shrink` box would collapse it to nothing because it has no intrinsic
        // size to report. `box` is the LEAF form, so it stays one spec node.
        Element.slider id value lo hi colors on_change =>
            LayoutSpec.box (Length.fill) (Length.fixed slider_height) zero_size,
        // A splitter is one node whose two children are the panes: the grip is a
        // third SPEC child (so it gets a rect the router can hit-test) but it is not
        // an ELEMENT child, so `elements` still reports one node per element.
        Element.splitter id axis size grip step on_move first second =>
            splitter_spec m axis size grip first second,
        // A tag wraps without changing the layout, exactly as `keyed` does: one
        // wrapping `sized` node with the child inside, so the pre-order shape --
        // and every index the router uses -- is unchanged.
        Element.styled kind child =>
            LayoutSpec.sized Edges.zero Length.shrink Length.shrink (tree_spec m child),
    }

/// The track height a slider gives itself, in logical units. A number rather than
/// a `Theme` token because the layout pass runs before a theme exists; a themed
/// slider passes its own height through `Element.styled` + `container` instead.
pub def slider_height : F64 := 24.0

#[terminating]
def specs (m : TextMetrics) (children : List (Element Msg)) : List LayoutSpec :=
    match children {
        List.empty => List.empty,
        List.cons child rest => List.cons (tree_spec m child) (specs m rest),
    }

// ═══ Element + area -> laid-out tree ═══

/// Lay `e` out in `area`. The one entry point a caller needs: it builds the
/// spec tree and hands it to the solver, so nobody outside this mote has to
/// know both halves exist.
///
/// The root is sized EXACTLY to `area`: a view fills its window, and letting the
/// tree measure itself would make the top-level size depend on the content
/// rather than the surface.
pub def layout_of (m : TextMetrics) (e : Element Msg) (area : Rect) : LayoutNode :=
    layout (tree_spec m e) area
