// Canopy's library root -- bare `use canopy` resolves here.
//
// Explicit re-exports, no globs, the convention every mote's `lib.mo` follows.
//
// The layout vocabulary is re-exported too: an app that builds a `container`
// or a `row` needs `Length`, `Edges` and `Align` in the same breath as
// `Element`, and making it depend on `canopy_layout` separately would leak the
// solver's existence into every call site.

// A re-export carries the names `canopy_layout`'s own `lib.mo` DECLARES.
// A type's constructors travel with the type (`Align`, not `Align.align_start`),
// and its `def`s are listed under their own dotted names.
pub use canopy_layout {
    Align, Axis, Edges, Edges.zero, Edges.all, Justify, Length, Limits,
    Limits.unbounded, Limits.exactly, Limits.loose,
    Point, Point.origin, Size, Size.zero,
    Rect, Rect.zero, Rect.contains, Rect.center, Rect.pad, Rect.expand, Rect.round,
    Axis.main, Axis.cross, Axis.main_insets, Axis.cross_insets, Axis.size, Axis.point,
    LayoutStyle, LayoutSpec, LayoutNode,
}

pub use lib::types {
    Color, Color.rgb, Color.black, Color.white, Color.transparent, Color.with_alpha,
    FontId,
    PathCmd,
    Primitive,
    MouseButton,
    Modifiers, Modifiers.none, Modifiers.primary,
    Event, Event.pointer,
    Element, Element.map,
    Subscription, Subscription.map,
}
