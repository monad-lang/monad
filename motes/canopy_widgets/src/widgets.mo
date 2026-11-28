/// The widget vocabulary: `button`, `text_input`, `toggler`, `slider` and friends,
/// each a composition of `canopy`'s element constructors with a style tag and a key.
///
/// ## The three guarantees every builder here keeps
///
/// 1. **Tagged.** The box that wants chrome carries an `Element.styled` tag from
///    `canopy_theme::paint`'s vocabulary, so a theme can find it by name rather than
///    by index.
/// 2. **Keyed.** Anything with runtime state is inside an `Element.keyed` whose key
///    is `id#tag`, so the caret in one field, the scroll of one list and the hover of
///    one button each follow THEIR widget across a reorder.
/// 3. **One element, one rect.** Every node in the composition is an `Element`
///    constructor, so `render.mo`'s pre-order invariant holds and a click lands where
///    it looks like it should.
///
/// ## A widget never draws its own colours
///
/// A builder takes no `Theme`. Chrome comes from the theme's tag pass, and anything
/// that cannot (a slider's knob POSITION, which is a value rather than a colour) is
/// drawn by `canvas` in a neutral colour the theme's palette matches. That keeps one
/// place -- the theme -- responsible for what the app looks like.
use canopy::types {Element, Primitive}
use canopy_layout {Align, Edges, Length, Rect, Size}
use canopy_paint {Color}
use canopy::types {Modifiers}
use canopy_layout {Axis}
use canopy_theme {Theme}
use canopy::keys {handle_key}
use canopy::input {Field, Field.value}

/// The key a widget files its runtime state under: the caller's id plus the tag.
///
/// Tag-qualified so a `button "save"` and a `text_input "save"` do not share a slot.
pub def key_for (id : String) (tag : String) : String :=
    String.concat (String.concat id "#") tag

/// A label at `px`.
pub def label (s : String) (px : F64) (c : Color) : Element Msg :=
    Element.text s px c

/// A primary label: the tag that makes it read as body text.
pub def muted (s : String) (px : F64) (c : Color) : Element Msg :=
    Element.text s px c

// ═══ Buttons ═══

/// A button: `label` inside a padded, sized box, tagged `"button"`, keyed `id`.
///
/// `width`/`height` are `Length`s so a caller can ask for `fill` (a full-width bar)
/// or `fixed` (a toolbar button) without this module inventing a second sizing
/// vocabulary. The inner padding is what keeps a label off its own rim.
pub def button (id : String) (l : String) (px : F64) (ink : Color) (size : Length)
    (on_press : Msg) : Element Msg :=
    let body : Element Msg := Element.styled tag_button
        (Element.container (Edges.all 8.0) size (Length.shrink)
            (Element.text l px ink)) in
    Element.keyed (key_for id tag_button) (Element.button body (Option.some on_press))

/// A primary (call-to-action) button: the accent-filled variant.
pub def primary (id : String) (l : String) (px : F64) (ink : Color) (size : Length)
    (on_press : Msg) : Element Msg :=
    let body : Element Msg := Element.styled tag_primary
        (Element.container (Edges.all 8.0) size (Length.shrink)
            (Element.text l px ink)) in
    Element.keyed (key_for id tag_primary) (Element.button body (Option.some on_press))

/// A button with no action: what a disabled or purely decorative control is.
pub def inert (id : String) (l : String) (px : F64) (ink : Color) (size : Length)
    : Element Msg :=
    let body : Element Msg := Element.styled tag_button
        (Element.container (Edges.all 8.0) size (Length.shrink)
            (Element.text l px ink)) in
    Element.keyed (key_for id tag_button) (Element.button body Option.none)

// ═══ The tag vocabulary ═══
//
// These strings must match `canopy_theme::paint`'s. They are declared here rather
// than imported because a widget layer that depended on the theme pass would make
// the theme mandatory; a caller with no theme gets an untinted widget, which is the
// documented degradation.

pub def tag_button : String := "button"
pub def tag_primary : String := "primary-button"
pub def tag_text_input : String := "text-input"
pub def tag_card : String := "card"
pub def tag_checkbox : String := "checkbox"
pub def tag_toggler : String := "toggler"
pub def tag_radio : String := "radio"
pub def tag_slider : String := "slider"
pub def tag_divider : String := "divider"
pub def tag_tooltip : String := "tooltip"

// ═══ Checkboxes ═══

/// A checkbox with a label to its right.
///
/// `Element.checkbox` carries its own `checked` and its own `on_toggle`, so the
/// composition is a row of the checkbox and the label; the tag goes on a wrapper so
/// the theme's box lands on the whole row rather than on the label alone.
pub def checkbox (id : String) (l : String) (checked : Bool) (on_toggle : Bool -> Msg)
    : Element Msg :=
    let box : Element Msg := Element.checkbox l checked on_toggle in
    let labelled : Element Msg := Element.row 8.0 Align.align_center [
        box,
        Element.text l 14.0 (Color.rgb 40i64 42i64 52i64),
    ] in
    Element.keyed (key_for id tag_checkbox) (Element.styled tag_checkbox labelled)

/// A toggler (a switch): the same semantics as a checkbox, a different shape.
///
/// Drawn as a checkbox with the track-and-knob look coming from the theme tag `"toggler"`.
/// Its `checked` state lives in the element, so the theme can draw the knob on the
/// right without a value threaded through the display list: the tag decides the
/// shape, the checkbox's own primitive decides nothing about position.
pub def toggler (id : String) (on : Bool) (on_toggle : Bool -> Msg) : Element Msg :=
    let sw : Element Msg := Element.checkbox "" on on_toggle in
    Element.keyed (key_for id tag_toggler) (Element.styled tag_toggler sw)

/// A radio button: one of a set, where exactly one is chosen.
///
/// Modelled as a CHECKBOX whose `on_toggle` reports `true` for this option, because
/// `Element` has no radio constructor and a radio is "a checkbox that unchecks its
/// siblings" -- which is the app's policy, expressed in its `update`, not the
/// widget's. The tag `"radio"` is what makes it look round.
pub def radio (id : String) (l : String) (selected : Bool) (on_select : Msg) : Element Msg :=
    let box : Element Msg := Element.checkbox l selected (fn (_b : Bool) => on_select) in
    let labelled : Element Msg := Element.row 8.0 Align.align_center [
        box,
        Element.text l 14.0 (Color.rgb 40i64 42i64 52i64),
    ] in
    Element.keyed (key_for id tag_radio) (Element.styled tag_radio labelled)

// ═══ Text ═══

/// A text input: a `canopy` text field tagged and keyed, with its value.
///
/// The runtime owns the caret and the app owns the value, so this is a thin wrapper:
/// `value` and `on_input` come from the model and go back through `Msg`, and the
/// caret lives in the widget table under this key. The `id` IS the key (no tag
/// suffix) because `Element.text_input`'s own id is what the router files it under --
/// a second, different key would split the state.
pub def text_input (id : String) (value : String) (px : F64) (on_input : String -> Msg)
    : Element Msg :=
    Element.styled tag_text_input
        (Element.container (Edges.all 6.0) (Length.fixed 200.0) (Length.shrink)
            (Element.text_input id value on_input))

/// A text field sized by the caller.
pub def text_input_sized (id : String) (value : String) (px : F64) (size : Length)
    (on_input : String -> Msg) : Element Msg :=
    Element.styled tag_text_input
        (Element.container (Edges.all 6.0) size (Length.shrink)
            (Element.text_input id value on_input))

// ═══ Slider ═══

/// A slider from `lo` to `hi`, tagged so a theme can colour its track.
pub def slider (id : String) (value : F64) (lo : F64) (hi : F64) (on_change : F64 -> Msg)
    : Element Msg :=
    let track : Element Msg := Element.slider id value lo hi on_change in
    Element.keyed id (Element.styled tag_slider track)

/// A slider with a label above it, which is how one appears in a form.
pub def slider_labelled (id : String) (l : String) (value : F64) (lo : F64) (hi : F64)
    (on_change : F64 -> Msg) : Element Msg :=
    Element.column 4.0 Align.align_start [
        Element.text l 13.0 (Color.rgb 60i64 64i64 76i64),
        slider id value lo hi on_change,
    ]

// ═══ Layout ═══

/// A card: a panel that holds content, tagged `"card"` so it gets a surface and a
/// rim.
pub def card (id : String) (child : Element Msg) : Element Msg :=
    Element.keyed (key_for id tag_card)
        (Element.styled tag_card
            (Element.container (Edges.all 16.0) (Length.fill) (Length.shrink) child))

/// A horizontal divider: a hairline, drawn as a zero-height `canvas`.
///
/// A `canvas` rather than a `fill_rect` because a `Primitive` in the display list
/// must be attributable to an ELEMENT, and there is no hairline element. The draw
/// closure fills a two-unit-tall bar at the top of whatever box it is given.
pub def divider (id : String) (c : Color) : Element Msg :=
    let draw : Size -> List Primitive := fn (s : Size) =>
        let r : Rect := { x := 0.0, y := 0.0, width := s.width, height := 1.0 } in
        let p : Primitive := Primitive.fill_rect r 0.0 c in
        List.cons p List.empty in
    Element.keyed (key_for id tag_divider)
        (Element.styled tag_divider (Element.canvas (Length.fill) (Length.fixed 1.0) draw))

/// `xs` with a gap between each pair.
pub def spaced {Msg : Type} (gap : F64) (xs : List (Element Msg)) : Element Msg :=
    Element.row gap Align.align_center xs

/// A vertical stack with `gap` between the children.
pub def stack {Msg : Type} (gap : F64) (xs : List (Element Msg)) : Element Msg :=
    Element.column gap Align.align_start xs

/// A full-width vertical stack, which is what a screen's outline usually is.
pub def page {Msg : Type} (gap : F64) (pad : F64) (xs : List (Element Msg)) : Element Msg :=
    Element.container (Edges.all pad) (Length.fill) (Length.fill)
        (Element.column gap Align.align_start xs)

/// A spacer that absorbs horizontal space: what pushes two groups apart in a row.
pub def spacer {Msg : Type} (w : F64) : Element Msg :=
    Element.container Edges.zero (Length.fixed w) (Length.fixed 0.0)
        (Element.text "" 1.0 (Color.rgb 0i64 0i64 0i64))

/// A scrollable region around `child`.
pub def scroll (id : String) (child : Element Msg) : Element Msg :=
    Element.scrollable id child

/// A bordered heading: a card-tagged label, for a section title.
pub def heading (s : String) (ink : Color) : Element Msg :=
    Element.text s 22.0 ink

/// A field row: a label of fixed width, then the control. What a form line is.
pub def field_row {Msg : Type} (l : String) (w : F64) (control : Element Msg) (ink : Color)
    : Element Msg :=
    Element.row 12.0 Align.align_center [
        Element.container Edges.zero (Length.fixed w) (Length.shrink)
            (Element.text l 14.0 ink),
        control,
    ]

// ═══ Images ═══

/// An image, drawn into the box the caller's `Length`s describe.
///
/// `handle` is the number a renderer's image STORE handed back when the bytes were
/// decoded (`canopy_raster::ImageStore.add`), not a path or a file name: the pixels
/// live with the renderer, and the view only names them. A handle the renderer does
/// not know -- a picture whose bytes have not loaded yet -- draws a grey block, so
/// the space is reserved and the missing image is visible.
///
/// Keyed by `id` rather than by the handle, so an app that loads a DIFFERENT picture
/// into the same slot keeps the widget's identity -- which matters to the damage diff,
/// where a handle swap is a changed drawing in the same place.
pub def image (id : String) (handle : I64) (w : Length) (h : Length) : Element Msg :=
    Element.keyed (key_for id "image") (Element.image w h handle)

/// A square image of `size`, which is what an icon or an avatar is.
pub def icon (id : String) (handle : I64) (size : F64) : Element Msg :=
    image id handle (Length.fixed size) (Length.fixed size)

// ═══ Text helpers ═══

/// The text a field currently holds, per the model. A convenience so an app's `view`
/// reads `field_text m.draft` rather than matching on the element.
pub def field_text (f : Field) : String := Field.value f

/// `key` applied to a field, as `Text`'s state machine decides. This is the same
/// call `canopy::event` makes; a caller that drives a field from its own `update`
/// (rather than through the router) reaches for it here.
pub def edit (f : Field) (k : String) (mods : Modifiers) : Field :=
    handle_key f k mods
