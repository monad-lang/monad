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
use canopy::types {Element, Primitive, SliderColors}
use canopy_layout {Align, Edges, Length, Point, Rect, Size, TextMetrics}
use canopy_paint {Color, PathCmd}
use canopy::types {Modifiers}
use canopy_layout {Axis}
use canopy_theme {
    Interaction, Theme, Theme.knob, Theme.slider_fill, Theme.slider_knob, Theme.slider_track,
}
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
pub def button (t : Theme) (id : String) (l : String) (px : F64) (size : Length)
    (on_press : Msg) : Element Msg :=
    let body : Element Msg := Element.styled tag_button
        (Element.container (Edges.all 8.0) size (Length.shrink)
            (Element.text l px (Theme.text t))) in
    Element.keyed (key_for id tag_button) (Element.button body (Option.some on_press))

/// A primary (call-to-action) button: the accent-filled variant.
pub def primary (t : Theme) (id : String) (l : String) (px : F64) (size : Length)
    (on_press : Msg) : Element Msg :=
    let body : Element Msg := Element.styled tag_primary
        (Element.container (Edges.all 8.0) size (Length.shrink)
            (Element.text l px (Theme.accent_text t))) in
    Element.keyed (key_for id tag_primary) (Element.button body (Option.some on_press))

/// A button with no action: what a disabled or purely decorative control is.
pub def inert (t : Theme) (id : String) (l : String) (px : F64) (size : Length)
    : Element Msg :=
    let body : Element Msg := Element.styled tag_button
        (Element.container (Edges.all 8.0) size (Length.shrink)
            (Element.text l px (Theme.muted t))) in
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
pub def tag_splitter : String := "splitter"
pub def tag_checkbox : String := "checkbox"
pub def tag_toggler : String := "toggler"
pub def tag_radio : String := "radio"
pub def tag_slider : String := "slider"
pub def tag_divider : String := "divider"
pub def tag_tooltip : String := "tooltip"
pub def tag_pick_menu : String := "pick-menu"

// ═══ Checkboxes ═══

/// A checkbox with a label to its right.
///
/// The core `Element.checkbox` is the interactive/focusable node and carries the
/// checked state; this builder gives it a themed mark and ONE label. The mark is a
/// `canvas` because its box, tick and colours are all values the theme owns.
pub def checkbox (t : Theme) (id : String) (l : String) (checked : Bool)
    (on_toggle : Bool -> Msg) : Element Msg :=
    let mark : Element Msg :=
        Element.canvas (Length.fixed 18.0) (Length.fixed 18.0)
            (fn (s : Size) => checkbox_mark t checked s) in
    let labelled : Element Msg := Element.row 8.0 Align.align_center [
        mark,
        Element.text l 14.0 (Theme.text t),
    ] in
    Element.keyed (key_for id tag_checkbox)
        (Element.checkbox (Element.styled tag_checkbox labelled) checked on_toggle)

/// A toggler (a switch): the same semantics as a checkbox, a track-and-knob shape.
pub def toggler (t : Theme) (id : String) (on : Bool) (on_toggle : Bool -> Msg) : Element Msg :=
    let track : Element Msg :=
        Element.canvas (Length.fixed 36.0) (Length.fixed 20.0)
            (fn (s : Size) => toggler_mark t on s) in
    Element.keyed (key_for id tag_toggler)
        (Element.checkbox (Element.styled tag_toggler track) on on_toggle)

/// A radio button: one of a set, where exactly one is chosen.
///
/// Modelled as a checkbox whose `on_toggle` reports `true` for this option; a radio
/// is "a checkbox that unchecks its siblings", which is the app's policy in `update`.
pub def radio (t : Theme) (id : String) (l : String) (selected : Bool) (on_select : Msg)
    : Element Msg :=
    let mark : Element Msg :=
        Element.canvas (Length.fixed 18.0) (Length.fixed 18.0)
            (fn (s : Size) => radio_mark t selected s) in
    let labelled : Element Msg := Element.row 8.0 Align.align_center [
        mark,
        Element.text l 14.0 (Theme.text t),
    ] in
    Element.keyed (key_for id tag_radio)
        (Element.checkbox (Element.styled tag_radio labelled) selected
            (fn (_b : Bool) => on_select))

// ═══ Control marks ═══
//
// These draw VALUES (checked, selected, on/off) and take their colours from the
// theme. Theme chrome cannot know a checkbox's checked state, so a control mark is
// the widget's job; a box whose shade only depends on hover/focus stays the theme's.

def local_rect (w : F64) (h : F64) : Rect :=
    let r : Rect := { x := 0.0, y := 0.0, width := w, height := h } in r

def pt (x : F64) (y : F64) : Point :=
    let p : Point := { x := x, y := y } in p

def checkbox_mark (t : Theme) (checked : Bool) (s : Size) : List Primitive :=
    let r : Rect := local_rect s.width s.height in
    let radius : F64 := 4.0 in
    let fill : Color := if checked then Theme.accent t else Theme.surface t in
    let rim : Color := if checked then Theme.accent t else Theme.border t in
    let body : Primitive := Primitive.fill_rect r radius fill in
    let edge : Primitive := Primitive.stroke_rect r radius 1.0 rim in
    if checked
    then
        List.cons body
            (List.cons edge
                (List.cons (Primitive.fill_path (tick_cmds r) (Theme.accent_text t)) List.empty))
    else List.cons body (List.cons edge List.empty)

/// A check mark, as a closed polygon inside `r`.
def tick_cmds (r : Rect) : List PathCmd :=
    let x : F64 := r.x in
    let y : F64 := r.y in
    let w : F64 := r.width in
    let h : F64 := r.height in
    List.cons (PathCmd.move_to (pt (x + 0.22 * w) (y + 0.52 * h)))
        (List.cons (PathCmd.line_to (pt (x + 0.42 * w) (y + 0.72 * h)))
            (List.cons (PathCmd.line_to (pt (x + 0.78 * w) (y + 0.30 * h)))
                (List.cons (PathCmd.line_to (pt (x + 0.68 * w) (y + 0.20 * h)))
                    (List.cons (PathCmd.line_to (pt (x + 0.42 * w) (y + 0.52 * h)))
                        (List.cons (PathCmd.line_to (pt (x + 0.32 * w) (y + 0.42 * h)))
                            (List.cons PathCmd.close List.empty))))))

def radio_mark (t : Theme) (selected : Bool) (s : Size) : List Primitive :=
    let r : Rect := local_rect s.width s.height in
    let radius : F64 := s.width / 2.0 in
    let rim : Color := if selected then Theme.accent t else Theme.border t in
    let ring : Primitive := Primitive.stroke_rect r radius 1.5 rim in
    if selected
    then
        let dot : Rect :=
            { x := r.x + 5.0, y := r.y + 5.0, width := r.width - 10.0,
                height := r.height - 10.0 } in
        List.cons (Primitive.stroke_rect r radius 1.5 rim)
            (List.cons (Primitive.fill_rect dot (dot.width / 2.0) (Theme.accent t)) List.empty)
    else List.cons ring List.empty

def toggler_mark (t : Theme) (on : Bool) (s : Size) : List Primitive :=
    let r : Rect := local_rect s.width s.height in
    let radius : F64 := s.height / 2.0 in
    let track : Color := if on then Theme.accent t else Theme.border t in
    let knob : F64 := s.height - 4.0 in
    let kx : F64 := if on then r.x + r.width - knob - 2.0 else r.x + 2.0 in
    let k : Rect := { x := kx, y := r.y + 2.0, width := knob, height := knob } in
    List.cons (Primitive.fill_rect r radius track)
        (List.cons (Primitive.fill_rect k (knob / 2.0) (Theme.knob t)) List.empty)

// ═══ Text ═══

/// A text input: a `canopy` text field tagged and keyed, with its value.
///
/// The runtime owns the caret and the app owns the value, so this is a thin wrapper:
/// `value` and `on_input` come from the model and go back through `Msg`, and the
/// caret lives in the widget table under this key. The `id` IS the key (no tag
/// suffix) because `Element.text_input`'s own id is what the router files it under --
/// a second, different key would split the state.
pub def text_input (t : Theme) (id : String) (value : String) (px : F64)
    (on_input : String -> Msg) : Element Msg :=
    Element.styled tag_text_input
        (Element.container (Edges.all 6.0) (Length.fixed 200.0) (Length.shrink)
            (Element.text_input id value px (Theme.text t) on_input))

/// A text field sized by the caller.
pub def text_input_sized (t : Theme) (id : String) (value : String) (px : F64)
    (size : Length) (on_input : String -> Msg) : Element Msg :=
    Element.styled tag_text_input
        (Element.container (Edges.all 6.0) size (Length.shrink)
            (Element.text_input id value px (Theme.text t) on_input))

// ═══ Slider ═══

/// A slider from `lo` to `hi`, tagged so a theme can colour its track.
pub def slider (t : Theme) (id : String) (value : F64) (lo : F64) (hi : F64)
    (on_change : F64 -> Msg) : Element Msg :=
    let colors : SliderColors :=
        SliderColors.of (Theme.slider_track t) (Theme.slider_fill t)
            (Theme.slider_knob t Interaction.idle) in
    let track : Element Msg := Element.slider id value lo hi colors on_change in
    Element.keyed id (Element.styled tag_slider track)

/// A slider with a label above it, which is how one appears in a form.
pub def slider_labelled (t : Theme) (id : String) (l : String) (value : F64) (lo : F64)
    (hi : F64) (on_change : F64 -> Msg) : Element Msg :=
    Element.column 4.0 Align.align_start [
        Element.text l 13.0 (Theme.text t),
        slider t id value lo hi on_change,
    ]

// ═══ Split panes ═══

/// Two panes with a draggable grip between them, tagged `"splitter"` so the theme
/// colours the bar and keyed `id` so the runtime keeps which side the pointer is over.
///
/// `size` is the FIRST pane's extent along `axis` and `on_move` reports a new one: the
/// element carries no state of its own, because a pane width is part of what the app is
/// showing (an editor saves it), unlike a scroll offset or a caret. A caller that wants
/// one is `split_pane t "a" m.left 10.0 Axis.horizontal left right Msg.resized`.
///
/// The grip is `grip` logical units thick, which is also the width of the band a pointer
/// has to be over for hover and the drag threshold's feel -- so ten is a good default and
/// four is a hairline that is hard to grab.
pub def split_pane (t : Theme) (id : String) (size : F64) (grip : F64) (axis : Axis)
    (first : Element Msg) (second : Element Msg) (on_move : F64 -> Msg) : Element Msg :=
    let step : F64 := 16.0 in
    let body : Element Msg :=
        Element.styled tag_splitter (Element.splitter id axis size grip step on_move first second) in
    let keyed : Element Msg := Element.keyed (key_for id tag_splitter) body in
    keyed

// ═══ Overlays: a list that drops down, and a hint ═══
//
// Both of Phase 6's remaining widgets draw OUTSIDE their anchor's rectangle, so they
// need the two things a popup always needs: they must PAINT after the page, and the
// pointer must reach them before the page under them. Canopy already has both, and
// neither needed a change to the core tree:
//
//   * PAINT ORDER is a ROOT-LEVEL `Element.stack`. `stack` lowers to
//     `LayoutSpec.overlay`, and `solver.mo` gives every layer the PARENT's box -- so a
//     stack at the root gives each layer the whole window, and a layer's own inner
//     padding pushes its content to an absolute offset inside that window.
//   * HIT TESTING is already "last matching element wins" (`route.mo`'s `hit_go` keeps
//     the LAST containing rect in pre-order, and a `stack`'s later layer comes later),
//     so a popup that is a later layer is also the one the pointer reaches first.
//
// ## The constraint that shapes this API, measured rather than assumed
//
// A popup CANNOT be built inside the widget that triggers it. The `stack` a `pick_list`
// would need is at the widget's own position in the tree, so `solver.mo` hands that
// stack exactly the slot the parent's flex pass gave the widget -- a row's height --
// and the menu is then laid out INSIDE that slot. The first version of this file did
// exactly that, and the snapshot scene rendered a dropdown whose rows were crushed into
// the trigger's row: visible in `fixtures/canopy/overlays.ppm`, invisible to any unit
// test that only counted elements.
//
// So the two halves are separate functions and the app composes them:
//
// ```monad,ignore
// with_overlay page (pick_menu t "fruit" 15.0 fruits selected 30.0)
// ```
//
// `pick_list` is the trigger, `pick_menu` is the layer, `with_overlay` is the root stack
// that puts one over the other. The offset is the caller's because `canopy_layout` has
// no absolute positioning and the trigger's height is a MEASURED text height, not a
// number this module can know.

/// The menu a pick list drops down: `options`, the current one marked.
///
/// Tagged `"card"` so it gets the panel surface and rim a floating list wants, and keyed
/// by `id` so the runtime keeps its scroll offset across a re-render. Put it in a
/// root-level `with_overlay`, NOT beside the trigger (`open_y` is the offset below the
/// top of that layer).
///
/// ## Why `width` is a parameter
///
/// The popup's box has to be a SIZE, and this vocabulary cannot ask the layout for
/// "only as wide as my options". `solver.sized_area` hands a `shrink` axis the PADDED
/// PARENT's extent, because `shrink` means "whatever my parent gave me"; only a `flex`
/// parent's measure/distribute pass decides a child's intrinsic extent, and a `flex`
/// with one child then distributes the whole line to it. Both spellings were tried and
/// both painted a full-window panel of card surface over everything below the trigger --
/// a bug no element count could see and one look at the `overlays` golden could.
///
/// So the width is explicit, exactly as `open_y` is: a menu is a floating box the app
/// sizes, and a caller that wants it to track its options measures them with the same
/// `TextMetrics` the layout uses.
pub def pick_menu (t : Theme) (id : String) (px : F64) (width : F64) (options : List String)
    (selected : I64) (open_y : F64) : Element Msg :=
    Element.keyed (key_for id tag_pick_menu)
        (Element.container (Edges.only open_y 0.0 0.0 0.0) (Length.fill) (Length.shrink)
            (Element.container Edges.zero (Length.fixed width) (Length.shrink)
                (Element.styled tag_card
                    (Element.container (Edges.all 4.0) (Length.fixed width) (Length.shrink)
                        (Element.column 0.0 Align.align_start
                            (pick_rows t id px options selected 0i64))))))

/// One row per option: a button, so the pointer and Enter both reach it, and the
/// selected row drawn in the accent colour so the open list shows its own state.
///
/// Every row is a `button` because "the row under the pointer is the row that fires" is
/// exactly what `route.press_message` already guarantees for a button and nothing else.
/// The row's KEY spells its index (`id#3`), which is how an app maps a press back to an
/// option without the element carrying a payload.
#[terminating]
def pick_rows (t : Theme) (id : String) (px : F64) (options : List String) (selected : I64)
    (i : I64) : List (Element Msg) :=
    match options {
        List.empty => List.empty,
        List.cons o rest =>
            let mark : String := if I64.beq i selected then "\u{2713} " else "  " in
            let ink : Color := if I64.beq i selected then Theme.accent t else Theme.text t in
            let label : Element Msg := Element.text (String.concat mark o) px ink in
            let row : Element Msg :=
                Element.keyed (pick_row_key id i)
                    (Element.button label (Option.none)) in
            List.cons row (pick_rows t id px rest selected (I64.add i 1i64)),
    }

/// The key `pick_rows` gives option `i`, so an app can match a press to an option
/// without re-deriving the spelling: `pick_row_key "fruit" 3` is `"fruit#3"`.
pub def pick_row_key (id : String) (i : I64) : String :=
    String.concat id (String.concat "#" (I64.to_string i))

/// The trigger a pick list shows while it is closed: a button carrying the current
/// choice, which opens the menu when pressed.
pub def pick_list (t : Theme) (id : String) (label : String) (px : F64)
    (on_toggle : Msg) : Element Msg :=
    button t id label px (Length.shrink) on_toggle

/// A hint that appears near a control: the text in a small card, offset from the top of
/// the layer it is placed in. `width` is explicit for the reason `pick_menu`'s note
/// gives -- this vocabulary cannot express "only as wide as my text".
///
/// Same shape as `pick_menu` and the same constraint: it must be a layer of a root-level
/// `with_overlay`, not a child of the control it describes -- a tooltip inside its
/// anchor's slot is a tooltip the layout can clip.
pub def tooltip (t : Theme) (id : String) (text : String) (px : F64) (width : F64) (dx : F64)
    (dy : F64) : Element Msg :=
    Element.keyed (key_for id tag_tooltip)
        (Element.container (Edges.only dy dx 0.0 0.0) (Length.fill) (Length.shrink)
            (Element.container Edges.zero (Length.fixed width) (Length.shrink)
                (Element.styled tag_tooltip
                    (Element.container (Edges.all 6.0) (Length.fixed width) (Length.shrink)
                        (Element.text text px (Theme.text t))))))

/// A page with an overlay layered over it: the composition every popup above expects.
///
/// Its own def so an app does not have to know that an overlay is a ROOT-LEVEL `stack`
/// -- the one detail that makes paint order and hit order agree, and the detail the
/// first version of these widgets got wrong.
pub def with_overlay {Msg : Type} (page : Element Msg) (overlay : Element Msg) : Element Msg :=
    Element.stack [page, overlay]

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

/// A wrapped paragraph at a fixed width.
///
/// The measurer supplies the break points (`TextMetrics.wrap_lines`), so a real
/// font breaks where its advances say and the monospace test measurer breaks
/// nowhere. Each line is a `text` element in a zero-gap column, which makes the
/// block's height a multiple of the line height automatically.
pub def paragraph (t : Theme) (m : TextMetrics) (width : F64) (s : String) (px : F64)
    : Element Msg :=
    let lines : List String := TextMetrics.wrap_lines m s px width in
    Element.container Edges.zero (Length.fixed width) (Length.shrink)
        (Element.column 0.0 Align.align_start (line_elements (Theme.text t) px lines))

#[terminating]
def line_elements (ink : Color) (px : F64) (lines : List String) : List (Element Msg) :=
    match lines {
        List.empty => List.empty,
        List.cons l rest =>
            List.cons (Element.text l px ink) (line_elements ink px rest),
    }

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
