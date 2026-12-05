// Canopy layout's library root -- bare `use canopy_layout` resolves here.
//
// Explicit re-exports, no globs, the convention every mote's `lib.mo` follows.

pub use lib::types {
    Point, Point.origin,
    Size, Size.zero,
    Rect, Rect.zero, Rect.contains, Rect.center, Rect.pad, Rect.expand, Rect.round,
    Rect.offset, Rect.offset_axis, Rect.take_main, Rect.intersect,
    Edges, Edges.zero, Edges.all,
    Length,
    Limits, Limits.unbounded, Limits.exactly, Limits.loose,
    Axis, Axis.main, Axis.cross, Axis.main_insets, Axis.cross_insets, Axis.size, Axis.point,
    Axis.gap_insets,
    Justify,
    Align,
    LayoutStyle,
    LayoutSpec,
    LayoutNode,
}

pub use lib::solver {
    measure, measure_flex, measure_items,
    layout, layout_flex,
    spec_length, fixed_or, sized_area, weight_of, total_weight,
    shrink_extent, flex_share, allocate_with, leftover_for_flex,
    justify_lead, justify_step, cross_offset_of, cross_extent_of,
    lines_of, widest_line_main, lines_cross, flex_line_cross,
    rect_in,
}

// The text-measurement seam. Declared here so `canopy` and `canopy_text` can both
// name it without depending on each other; `canopy` re-exports it so an app never
// notices which mote owns it.
pub use lib::metrics {
    TextMetrics, TextMetrics.of, TextMetrics.monospace, TextMetrics.size_of,
    TextMetrics.line_height, TextMetrics.ascent, TextMetrics.prefix,
    TextMetrics.wrap_lines, TextMetrics.wrapped, TextMetrics.font,
}
