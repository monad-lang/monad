/// Interaction status, as a chrome function's second argument.
///
/// Iced's widget functions take `Theme -> Status -> Style`; this is the `Status`
/// half. It is a small closed set on purpose: a widget's appearance has to be a
/// function of a handful of facts a runtime tracks, or a theme becomes an
/// event handler.
///
/// ## Why not `canopy::widget::Status`
///
/// `canopy::widget` already has a `Status` (id + hovered + pressed + focused), but
/// it names a WIDGET, and a chrome function is asked about a KIND of widget --
/// "a button, hovered". Those are different questions, and conflating them would
/// make every chrome call carry a `WidgetId` it does not use. The two are bridged
/// once, in `paint.mo`, where a display-list entry is matched against the table.
use canopy {Primitive}
use canopy_layout {Rect}
use canopy_paint {Color}
use lib::theme {Theme}

/// How a widget is currently being interacted with.
pub type Interaction {
    /// Nothing is happening: no pointer, no press.
    idle,
    /// The pointer is over the widget.
    hovered,
    /// The pointer went down on the widget and has not come up.
    pressed,
    /// The widget has keyboard focus (a text field, a focused button).
    focused,
    /// The widget cannot be interacted with.
    disabled,
}

/// A widget's look: the colours a chrome function needs, resolved.
///
/// `fill`/`border`/`ink` are the three a box is built from; a widget with more (a
/// slider has a track and a knob) computes its own from the theme and this.
pub struct Style {
    fill : Color,
    border : Color,
    ink : Color,
}

/// `Style` is `Copy`: three `Color`s are twelve `F64`s.
pub instance Copy Style {
    def copy (s : Style) : Pair Style Style := Pair.pair s s
}

pub def Style.fill (s : Style) : Color := s.fill
pub def Style.border (s : Style) : Color := s.border
pub def Style.ink (s : Style) : Color := s.ink

/// A style, by hand.
pub def Style.of_colors (fill : Color) (border : Color) (ink : Color) : Style :=
    let s : Style := { fill := fill, border := border, ink := ink } in s

/// The interaction a `(hovered, pressed, focused)` triple names, in the priority a
/// user reads: a held button looks pressed even though the pointer is over it, and
/// a focused field looks focused even when the pointer happens to be elsewhere.
///
/// `pressed` first is deliberate -- a press is the most specific thing the user is
/// doing, and a hover shade that outranked it would make a click look like nothing
/// happened.
pub def interaction_of (hovered : Bool) (pressed : Bool) (focused : Bool) : Interaction :=
    if pressed then Interaction.pressed
    else if focused then Interaction.focused
    else if hovered then Interaction.hovered
    else Interaction.idle

/// The style a button wears. A theme resolves this, so a caller changes one
/// function to change every button.
///
/// The shade ladder is the point of the module: `surface` at rest, `raised` under
/// the pointer, `accent` while held. Three distinguishable greys in a light theme
/// and three in a dark one, because a theme that only had two would make a press
/// look like a hover and a user would think the click was ignored.
pub def Theme.button_style (t : Theme) (i : Interaction) : Style :=
    match i {
        Interaction.idle => mk_style (Theme.surface t) (Theme.border t) (Theme.text t),
        Interaction.hovered => mk_style (Theme.raised t) (Theme.border t) (Theme.text t),
        // The label's ink is baked into the display list, so a pressed button
        // keeps a light fill and marks the press with an accent rim. Changing the
        // fill to accent would leave `Theme.text` labels unreadable.
        Interaction.pressed =>
            mk_style (Color.mix (Theme.surface t) (Theme.accent t) 0.18)
                (Theme.accent t) (Theme.text t),
        Interaction.focused => mk_style (Theme.surface t) (Theme.accent t) (Theme.text t),
        Interaction.disabled => mk_style (Theme.raised t) (Theme.border t) (Theme.muted t),
    }

/// The style a primary (call-to-action) button wears: accent at rest, so it is
/// findable without a hover.
pub def Theme.primary_style (t : Theme) (i : Interaction) : Style :=
    match i {
        Interaction.idle => mk_style (Theme.accent t) (Theme.accent t) (Theme.accent_text t),
        Interaction.hovered => mk_style (Color.mix (Theme.accent t) (Theme.text t) 0.15)
            (Theme.accent t) (Theme.accent_text t),
        Interaction.pressed => mk_style (Color.mix (Theme.accent t) (Theme.text t) 0.3)
            (Theme.accent t) (Theme.accent_text t),
        Interaction.focused => mk_style (Theme.accent t) (Theme.text t) (Theme.accent_text t),
        Interaction.disabled => mk_style (Theme.raised t) (Theme.border t) (Theme.muted t),
    }

/// The style a text input wears: `surface` at rest, a heavier rim when focused.
pub def Theme.field_style (t : Theme) (i : Interaction) : Style :=
    match i {
        Interaction.idle => mk_style (Theme.surface t) (Theme.border t) (Theme.text t),
        Interaction.hovered => mk_style (Theme.surface t) (Theme.muted t) (Theme.text t),
        Interaction.pressed => mk_style (Theme.surface t) (Theme.accent t) (Theme.text t),
        Interaction.focused => mk_style (Theme.surface t) (Theme.accent t) (Theme.text t),
        Interaction.disabled => mk_style (Theme.raised t) (Theme.border t) (Theme.muted t),
    }

/// The style a card (a panel that holds content) wears: `surface` on `bg`.
pub def Theme.card_style (t : Theme) (i : Interaction) : Style :=
    match i {
        Interaction.hovered => mk_style (Theme.raised t) (Theme.border t) (Theme.text t),
        _ => mk_style (Theme.surface t) (Theme.border t) (Theme.text t),
    }

/// The style a toggler's TRACK wears when off.
pub def Theme.track_off (t : Theme) : Color := Theme.border t

/// The style a toggler's track wears when on.
pub def Theme.track_on (t : Theme) : Color := Theme.accent t

/// The knob a toggler slides: `surface`, so it reads against either track.
pub def Theme.knob (t : Theme) : Color := Theme.surface t

/// The style a toggler wears, as one `Style`, so a chrome function can treat it
/// like any other box.
pub def Theme.toggler_style (t : Theme) (on : Bool) (i : Interaction) : Style :=
    let track : Color := if on then Theme.track_on t else Theme.track_off t in
    match i {
        Interaction.disabled => mk_style (Theme.raised t) (Theme.border t) (Theme.muted t),
        _ => mk_style track track (Theme.knob t),
    }

/// A slider's track colour at rest.
pub def Theme.slider_track (t : Theme) : Color := Theme.border t

/// A slider's filled portion (the part left of the knob).
pub def Theme.slider_fill (t : Theme) : Color := Theme.accent t

/// A slider's knob, and its rim while the pointer is on it.
pub def Theme.slider_knob (t : Theme) (i : Interaction) : Color :=
    match i {
        Interaction.pressed => Theme.accent t,
        Interaction.hovered => Theme.text t,
        _ => Theme.muted t,
    }

/// A splitter's grip at rest: the hairline colour, so the bar reads as a seam rather
/// than as a control nobody asked for.
pub def Theme.grip_idle (t : Theme) : Color := Theme.border t

/// A splitter's grip under the pointer, and while it is held.
///
/// Four distinct shades rather than two, for the reason the button ladder has three: a
/// user has to be able to tell "this bar can be dragged" from "I am dragging it", and a
/// hover that looked like a press would make the grip feel stuck.
pub def Theme.grip_hovered (t : Theme) : Color := Color.mix (Theme.border t) (Theme.accent t) 0.45

/// A splitter's grip while the pointer is held on it.
pub def Theme.grip_pressed (t : Theme) : Color := Theme.accent t

/// A splitter's grip while it has keyboard focus: the accent, at a weight the focused
/// FIELD's rim uses, so arrow-driven resizing is visibly armed.
pub def Theme.grip_focused (t : Theme) : Color := Theme.accent t

/// The grip colour for an interaction.
pub def Theme.splitter_style (t : Theme) (i : Interaction) : Color :=
    match i {
        Interaction.hovered => Theme.grip_hovered t,
        Interaction.pressed => Theme.grip_pressed t,
        Interaction.focused => Theme.grip_focused t,
        Interaction.disabled => Theme.border t,
        Interaction.idle => Theme.grip_idle t,
    }

/// A radio's dot when selected.
pub def Theme.radio_on (t : Theme) : Color := Theme.accent t

/// A radio's ring when unselected.
pub def Theme.radio_off (t : Theme) : Color := Theme.border t

/// A widget's chrome box: the fill, then the rim.
///
/// `rim_width` is `Theme.stroke` for a resting control and twice that for a
/// focused text field, so the two differences a user can see -- colour and weight
/// -- both change together and neither is load-bearing alone.
pub def box (t : Theme) (r : Rect) (s : Style) (rim_width : F64) : List Primitive :=
    let radius : F64 := Theme.radius t in
    let body : Primitive := Primitive.fill_rect r radius (Style.fill s) in
    let rim : Primitive := Primitive.stroke_rect r radius rim_width (Style.border s) in
    List.cons body (List.cons rim List.empty)

/// A style record from three colours.
def mk_style (fill : Color) (border : Color) (ink : Color) : Style :=
    let s : Style := { fill := fill, border := border, ink := ink } in s
