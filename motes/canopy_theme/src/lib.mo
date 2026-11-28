// `canopy_theme` -- the token set and the widget chrome painted from it.
//
// Two modules: `theme` is the record (a bag of `Color`s and three numbers) and
// `chrome` is what a control's box is drawn from. The split is what lets a
// caller use one without the other -- a headless golden can assert a theme's
// numbers, and a shell can paint a `Primitive` list without knowing a token.
pub use lib::theme {
    Theme, Theme.bg, Theme.surface, Theme.raised, Theme.text, Theme.muted,
    Theme.border, Theme.accent, Theme.accent_text, Theme.radius, Theme.stroke,
    Theme.control, light, light_of, dark, dark_of,
}

pub use lib::chrome {button, checkbox, text_input, focus_ring}

pub use lib::paint {
    Kind, Kind.button_box, Kind.checkbox_box, Kind.input_box, Kind.focus,
    Box, Box.at, Box.rect, Box.prims, DisplayList, display_of, wrap,
    themed, prims_of, boxes_of, paint, bounds_of,
}
