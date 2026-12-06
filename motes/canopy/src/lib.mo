// Canopy's library root -- bare `use canopy` resolves here.
//
// Explicit re-exports, no globs, the convention every mote's `lib.mo` follows.
//
// The layout vocabulary is re-exported too: an app that builds a `container`
// or a `row` needs `Length`, `Edges` and `Align` in the same breath as
// `Element`, and making it depend on `canopy_layout` separately would leak the
// solver's existence into every call site.
//
// A re-export carries the names the SOURCE module DECLARES. A type's
// constructors travel with the type (`Align`, not `Align.align_start`), a
// `def` is listed under its own dotted name, and a name that a module merely
// IMPORTED does not travel -- which is why `Point`/`Rect`/`Size` come straight
// from `canopy_layout` here rather than from `lib::types`.

// The drawing vocabulary lives in `canopy_paint` so `canopy_text` can name a
// `PathCmd` without importing an element model; re-exported here because an app
// writes `Color.rgb` in the same breath as `Element`.
pub use canopy_paint {
    Color, Color.rgb, Color.grey, Color.black, Color.white, Color.transparent,
    Color.with_alpha, Color.mix, Color.to_bytes, Color.beq, ColorBytes, ColorBytes.beq,
    PathCmd, PathCmd.end_point, PathCmd.is_segment, PathCmd.point_count,
}

pub use canopy_layout {
    Align, Axis, Edges, Edges.zero, Edges.all, Justify, Length, Limits,
    Limits.unbounded, Limits.exactly, Limits.loose,
    Point, Point.origin, Size, Size.zero,
    Rect, Rect.zero, Rect.contains, Rect.center, Rect.pad, Rect.expand, Rect.round,
    Rect.offset, Rect.offset_axis, Rect.take_main, Rect.intersect,
    Axis.main, Axis.cross, Axis.main_insets, Axis.cross_insets, Axis.size, Axis.point,
    Axis.gap_insets,
    LayoutStyle, LayoutSpec, LayoutNode,
    measure, layout, spec_length, fixed_or,
    TextMetrics, TextMetrics.of, TextMetrics.monospace, TextMetrics.size_of,
    TextMetrics.line_height, TextMetrics.ascent, TextMetrics.prefix,
    TextMetrics.wrap_lines, TextMetrics.wrapped, TextMetrics.font,
}

pub use lib::types {
    FontId, FontId.of_id, FontId.id_of,
    SliderColors, SliderColors.of, SliderColors.track, SliderColors.fill, SliderColors.knob,
    SliderColors.mono,
    Primitive,
    MouseButton,
    Modifiers, Modifiers.none, Modifiers.primary,
    Event, Event.pointer,
    Element, Element.map, Element.key, Element.is_keyed,
    key_hash,
    Subscription, Subscription.map,
}

// The lowering that both the router and `draw` index by. `TextMetrics` itself is
// re-exported above with the rest of the layout vocabulary, because it lives in
// `canopy_layout` now (`motes/canopy_layout/src/metrics.mo` says why).
pub use lib::lower {tree_spec, flex_style, layout_of}

/// The accessibility tree: an `Element` tree with the roles and the state a screen
/// reader needs. Pure, so a shell publishes it and a test asserts on it.
pub use lib::a11y {
    Role, A11yNode, A11yNode.role, A11yNode.name, A11yNode.value, A11yNode.focus_index, A11yNode.focused,
    A11yNode.checked, A11yNode.range, A11yNode.bounds, A11yNode.children, A11yNode.is_focusable,
    Tree, Tree.root, Tree.size, Tree.nodes, Tree.at, Tree.focusables, Tree.focused_node,
    build, text_of, describe_node, role_name, Tree.describe,
    Attr, Attr.name, Attr.value, aria_role, aria_hidden, aria_attrs, Tree.aria, Tree.depths,
}

pub use lib::display {
    Drawn, Drawn.bounds, Drawn.prim, Drawn.key, Drawn.path, Drawn.style, Drawn.is_keyed,
    Chrome, Chrome.of, Chrome.tag, Chrome.rect, Chrome.clip, Chrome.key, Chrome.path,
    Chrome.hovered, Chrome.pressed, Chrome.focused,
    Overlay, Overlay.of, Overlay.rect, Overlay.clip, Overlay.key, Overlay.path,
    DisplayItem, DisplayList, DisplayList.empty, DisplayList.items, DisplayList.count,
    display_list_of, Drawn.offset, DisplayItem.offset, offset_items, draws_of,
    Primitive.scale, scale_rect, scale_point, scale_prims, scale_items,
    same_item, same_rect,
}

pub use lib::render {
    display_list, display_items, display_items_state, scroll_extents,
    elements, rects, rect_at, element_at, prims_of,
    damage, same_drawn, same_primitive, present_in,
    grip_rect, splitter_local_size,
}

pub use lib::route {
    hits, lt, not_lt, hit_index, interactive, clickable_from,
    route_pointer, click_at, press_message,
    focusables, next_in, advance_focus, key_of,
}

// What the runtime remembers about a widget, and the identity it is filed under.
pub use lib::widget {
    WidgetId, WidgetId.at, WidgetId.of_element, WidgetId.same, WidgetId.is_keyed,
    WidgetState, WidgetState.initial, WidgetState.text_initial,
    WidgetState.sel_start, WidgetState.sel_end, WidgetState.has_selection,
    WidgetState.with_hover, WidgetState.with_press, WidgetState.with_focus,
    WidgetState.with_scroll, WidgetState.scrolled_by, WidgetState.with_extent,
    WidgetState.with_caret, WidgetState.hovered, WidgetState.pressed, WidgetState.focused,
    WidgetState.scroll, WidgetState.caret, WidgetState.anchor, WidgetState.max_scroll,
    WidgetState.grab_at, WidgetState.dragged_to, WidgetState.release_drag,
    WidgetState.grabbed, WidgetState.dragging, WidgetState.grab_y, WidgetState.grab_scroll,
    drag_threshold, past_threshold,
    WidgetStates, WidgetStates.empty, WidgetStates.find, WidgetStates.get,
    ScrollExtent, ScrollExtent.of, ScrollExtent.path, ScrollExtent.key, ScrollExtent.content,
    ScrollExtent.viewport, ScrollExtents, ScrollExtents.empty, ScrollExtents.items,
    ScrollExtents.count, WidgetStates.record_extents,
    WidgetStates.set, WidgetStates.has, WidgetStates.items, WidgetStates.count, WidgetStates.statuses,
    Status, Status.id, Status.hovered, Status.pressed, Status.focused,
    ids_of, clamp_offset, point_of, rect_or_zero,
}

// Text editing: the caret/selection machine behind `text_input`.
pub use lib::input {
    Field, Field.of_state, Field.of_value, Field.value, Field.state, Field.caret,
    Field.selection, Field.has_selection,
    utf8_width, next_boundary, prev_boundary, snap_back, char_count, advance,
    insert, backspace, delete_forward, delete_selection,
    move, extend, to_start, to_end, select_all, caret_at_x, text_offset,
}

// Interaction: hover, press, drag, wheel and keys -> widget state + messages.
pub use lib::event {
    Routed, Routed.messages, Routed.widgets, Routed.redraw, Routed.handled,
    Routed.focus_to, Routed.clipboard,
    quiet, changed, say, repaint, repaint_consumed, changed_by, focus_on, consumed_quietly,
    clip, clip_say,
    pointer_after, reacts, focusable,
    topmost, rect_at, element_at, hover_at,
    press_at, release_all, pressed_index,
    knob_size, slider_at, slider_value,
    splitter_at, splitter_max, splitter_clamped, consumed_by, focus_and_say,
}

// Portable key names, and what each means to a text field.
pub use lib::keys {
    key_backspace, key_delete, key_enter, key_escape, key_tab,
    key_left, key_right, key_up, key_down, key_home, key_end,
    is_one_char, handle_key, consumes, shortcut_of,
    chord_copy, chord_cut, chord_paste,
}

pub use lib::headless {
    Frame, layout_frame, layout_frame_state, Frame.prims, Frame.items, Frame.prim_count,
    Frame.rect_of, Frame.element_at,
    Frame.click, Frame.route, Frame.tab, Frame.focusables, Frame.aligned,
    Runtime, Runtime.empty, Runtime.damage_since, Runtime.advance, Runtime.widgets,
    Runtime.with_widgets,
    widget_state_of, set_widget,
    Step, step,
}
