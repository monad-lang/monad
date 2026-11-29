/// The token set: what a Canopy widget's chrome is painted in.
///
/// Mirrored from `oak_ui`'s CSS custom properties so a designer moving between
/// the two stacks uses one vocabulary. A theme is a plain record of `Color`s and
/// three numbers, so a caller builds its own by hand; nothing here reads the
/// environment, because a library that decides its own colour scheme is a
/// library you argue with.
use canopy_paint {Color}

/// A theme.
///
/// The names are the design system, not CSS's: `bg` is the page, `surface` a
/// panel that sits on it, `raised` a hovered/selected surface, `text` and
/// `muted` the two type colours, `border` a hairline, `accent` the interactive
/// colour, and `accent_text` what sits ON the accent (white on a blue button).
pub struct Theme {
    /// The page behind everything.
    bg : Color,
    /// A panel, card or toolbar that sits on `bg`.
    surface : Color,
    /// A surface with the pointer or the focus on it.
    raised : Color,
    /// Body text.
    text : Color,
    /// Secondary text: labels, hints, disabled.
    muted : Color,
    /// A hairline: a border, a divider, an unchecked box.
    border : Color,
    /// The interactive colour: a primary button, a checked box, focus.
    accent : Color,
    /// Text drawn ON `accent`.
    accent_text : Color,
    /// A text caret.
    caret : Color,
    /// A text selection's background.
    selection : Color,
    /// The corner radius, in logical units.
    radius : F64,
    /// The width of a hairline, in logical units.
    stroke : F64,
    /// The size of a control's box, in logical units.
    control : F64,
}

/// `Theme` is `Copy`: every field is (`Color` is four `F64`s and the rest are
/// `F64`), so a chrome def may read the tokens it needs without threading a
/// `Shared` through every call. Hand-written rather than derived --
/// `#[derive Copy]` needs `std`, and this mote's only dependency above `init` is
/// `canopy_paint`.
pub instance Copy Theme {
    def copy (t : Theme) : Pair Theme Theme := Pair.pair t t
}

pub def Theme.bg (t : Theme) : Color := t.bg
pub def Theme.surface (t : Theme) : Color := t.surface
pub def Theme.raised (t : Theme) : Color := t.raised
pub def Theme.text (t : Theme) : Color := t.text
pub def Theme.muted (t : Theme) : Color := t.muted
pub def Theme.border (t : Theme) : Color := t.border
pub def Theme.accent (t : Theme) : Color := t.accent
pub def Theme.accent_text (t : Theme) : Color := t.accent_text
pub def Theme.caret (t : Theme) : Color := t.caret
pub def Theme.selection (t : Theme) : Color := t.selection
pub def Theme.radius (t : Theme) : F64 := t.radius
pub def Theme.stroke (t : Theme) : F64 := t.stroke
pub def Theme.control (t : Theme) : F64 := t.control

/// The light preset: near-white page, near-black text, a blue accent.
///
/// The numbers are the ones a document-style UI wants and nothing more
/// adventurous -- `bg` is not pure white (250,250,252) because pure white next to
/// a `surface` panel leaves the panel invisible.
pub def light : Theme :=
    light_of unit

/// `light`, built per call.
///
/// A top-level `def` whose body CALLS another def emits an undefined symbol
/// self-hosted (`canopy_raster`'s Phase 4 notes record it), so the preset is a
/// def taking `Unit` and `light` is the wrapper rather than a value.
pub def light_of (u : Unit) : Theme :=
    let t : Theme := {
        bg := Color.rgb 250i64 250i64 252i64,
        surface := Color.rgb 255i64 255i64 255i64,
        raised := Color.rgb 240i64 241i64 246i64,
        text := Color.rgb 24i64 26i64 33i64,
        muted := Color.rgb 108i64 112i64 128i64,
        border := Color.rgb 214i64 217i64 226i64,
        accent := Color.rgb 41i64 98i64 255i64,
        accent_text := Color.rgb 255i64 255i64 255i64,
        caret := Color.rgb 24i64 26i64 33i64,
        selection := Color.with_alpha (Color.rgb 41i64 98i64 255i64) 0.18,
        radius := 6.0,
        stroke := 1.0,
        control := 22.0,
    } in t

/// The dark preset: near-black page, near-white text, the same accent.
///
/// `bg` is 18,20,24 rather than pure black so a `surface` panel at 28,31,37 reads
/// as raised; pure black plus a slightly-lighter panel is the usual way to get an
/// invisible card.
pub def dark : Theme :=
    dark_of unit

pub def dark_of (u : Unit) : Theme :=
    let t : Theme := {
        bg := Color.rgb 18i64 20i64 24i64,
        surface := Color.rgb 28i64 31i64 37i64,
        raised := Color.rgb 41i64 45i64 53i64,
        text := Color.rgb 236i64 238i64 244i64,
        muted := Color.rgb 148i64 153i64 166i64,
        border := Color.rgb 56i64 61i64 72i64,
        accent := Color.rgb 96i64 144i64 255i64,
        accent_text := Color.rgb 12i64 14i64 18i64,
        caret := Color.rgb 236i64 238i64 244i64,
        selection := Color.with_alpha (Color.rgb 96i64 144i64 255i64) 0.30,
        radius := 6.0,
        stroke := 1.0,
        control := 22.0,
    } in t
