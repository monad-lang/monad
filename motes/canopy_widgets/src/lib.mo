/// `canopy_widgets`: the widget vocabulary built on `canopy`'s element constructors.
///
/// `plans/library-ideas/canopy.md` Phase 6. `canopy::Element` is a closed ADT of
/// PRIMITIVES -- a box, a label, a row -- and every real widget is a function over
/// them, the way `oak_ui` builds on `Oak.Node`. This mote is that vocabulary.
///
/// A builder does three things a bare `Element` does not, and each exists because the
/// theme or the runtime needs it: it **tags** its box (so `canopy_theme::paint` can
/// find it by name), it **keys** its state (so a caret follows its field across a
/// reorder), and it **composes** from element nodes (so every node has a rect and a
/// click lands where it looks like it should).
///
/// A widget builder takes no `Theme`. What an app looks like is the theme's business,
/// and anything that cannot come from a tag -- a slider's knob POSITION, which is a
/// value rather than a colour -- is drawn by `canvas` in a neutral colour the theme
/// palette matches.
pub use lib::widgets {
    key_for,
    label, muted, heading, paragraph,
    button, primary, inert,
    checkbox, toggler, radio,
    text_input, text_input_sized,
    slider, slider_labelled,
    card, divider, spaced, stack, page, spacer, scroll, field_row,
    split_pane,
    image, icon,
    pick_list, pick_menu, pick_row_key, tooltip, with_overlay,
    tag_button, tag_primary, tag_text_input, tag_card, tag_checkbox, tag_toggler,
    tag_radio, tag_slider, tag_divider, tag_tooltip, tag_splitter, tag_pick_menu,
    field_text, edit,
}
