// `canopy_theme` -- the token set, the widget statuses, and the themed paint pass.
//
// Three modules. `theme` is the record (a bag of `Color`s and three numbers);
// `status` is `Interaction` + `Style` and the per-widget resolvers
// (`Theme -> Interaction -> Style`, the third of the widget API); `paint` applies
// them to a display list by STYLE TAG. The split is what lets a caller use one
// without the others -- a headless golden can assert a theme's numbers, and a headless
// test can check the tag pass without a window.
pub use lib::theme {
    Theme, Theme.bg, Theme.surface, Theme.raised, Theme.text, Theme.muted,
    Theme.border, Theme.accent, Theme.accent_text, Theme.caret, Theme.selection,
    Theme.radius, Theme.stroke,
    Theme.control, light, light_of, dark, dark_of,
}

// Interaction status, and the per-widget styles a theme resolves from it. This is
// the `Theme -> Status -> Style` third of the widget API.
pub use lib::status {
    Interaction, Interaction.idle, Interaction.hovered, Interaction.pressed,
    Interaction.focused, Interaction.disabled,
    Style, Style.fill, Style.border, Style.ink, Style.of_colors,
    interaction_of, box,
    Theme.button_style, Theme.primary_style, Theme.field_style, Theme.card_style,
    Theme.track_off, Theme.track_on, Theme.knob, Theme.toggler_style,
    Theme.slider_track, Theme.slider_fill, Theme.slider_knob,
    Theme.radio_on, Theme.radio_off,
    Theme.grip_idle, Theme.grip_hovered, Theme.grip_pressed, Theme.grip_focused,
    Theme.splitter_style,
}

// The tag-driven paint pass: what replaced Phase 5's index-based `Specs`.
pub use lib::paint {
    themed, plain, tag_button, tag_primary, tag_text_input, tag_card, tag_splitter,
    is_active,
}
