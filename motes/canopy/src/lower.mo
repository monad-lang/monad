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
use lib::types {Element, Primitive}

// ═══ Text metrics ═══

/// How wide text is. The solver never measures, so a width has to arrive as a
/// size; this is the seam `canopy_text` fills in Phase 3 with per-glyph
/// advances from `hmtx`.
///
/// Until then `monospace` is an honest placeholder: it is EXACT for a
/// monospaced face, and being a pure function of the string it cannot disagree
/// with a renderer that is handed the same numbers.
pub struct TextMetrics {
    /// Width per character at 16 px. Sizes scale linearly from there.
    advance : F64,
    /// Line height at 16 px.
    line_height : F64,
}

pub def TextMetrics.monospace (advance : F64) (line_height : F64) : TextMetrics :=
    { advance := advance, line_height := line_height }

/// `s` at `px`, on one line. Canopy does no line-breaking yet (Phase 3), so a
/// `text` is exactly its run.
pub def TextMetrics.size_of (m : TextMetrics) (s : String) (px : F64) : Size :=
    let scale : F64 := px / 16.0 in
    { width := m.advance * I64.to_f64 (String.length s) * scale,
        height := m.line_height * scale }

// ═══ Element -> LayoutSpec ═══

/// The style a `row`/`column` lowers to. `justify` is `start` because a Canopy
/// row packs from the start and its `fill` children absorb the slack, which is
/// what an Elm-style view expects; `wrap` is off for the same reason.
pub def flex_style (axis : Axis) (spacing : F64) (align : Align) : LayoutStyle :=
    { axis := axis, justify := Justify.start, align := align,
        gap := spacing, padding := Edges.zero, wrap := false }

/// A zero-size intrinsic, for a leaf that states its extent through `sized`.
def zero_size : Size := { width := 0.0, height := 0.0 }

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
        Element.checkbox label checked on_toggle =>
            LayoutSpec.leaf (TextMetrics.size_of m label 14.0),
        Element.text_input id value on_input =>
            LayoutSpec.leaf (TextMetrics.size_of m value 14.0),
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
        Element.keyed key child =>
            LayoutSpec.sized Edges.zero Length.shrink Length.shrink (tree_spec m child),
    }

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
