/// Painting a theme onto a frame, driven by STYLE TAGS rather than by index.
///
/// `canopy::render` stamps every display-list entry with the nearest enclosing
/// `Element.styled` tag and its element's key. A theme's job is then a lookup:
/// "this entry is tagged `"button"`, and the widget with that key is hovered, so it
/// wants `button_style hovered`". No index arithmetic, no guess.
///
/// ## Why this replaced `Specs`
///
/// Phase 5's version took a list of `(index, kind)` pairs from the app. An index is
/// a position in the pre-order walk, so inserting one sibling above a button
/// shifted every spec below it and the chrome landed on the wrong widgets -- a bug
/// invisible headlessly and obvious on screen. A tag survives insertion for the
/// same reason a key does: it names what the widget IS.
///
/// ## What a theme does NOT draw
///
/// A slider's knob position and a toggler's on/off state are LAYOUT and VALUE
/// facts, so those widgets draw themselves (`canopy_widgets` builds them out of
/// `Element.canvas` with the theme's colours in hand). A theme that repainted them
/// would have to recover the value from the display list, which carries none -- the
/// first draft encoded the fraction in the widget's key and parsed it back out,
/// which is exactly the kind of coupling this module exists to avoid. What is left
/// here is the one thing a display list genuinely cannot draw for itself: a BOX
/// behind an entry, whose shade depends on runtime state the entry does not carry.
///
/// ## Draw order
///
/// Chrome goes UNDER the entry it decorates -- a button's fill must not cover its
/// label. `themed` emits chrome first and the entry second, so the rasterizer's
/// ordinary back-to-front order does the rest.
use canopy {Primitive}
use canopy::render {Drawn, Drawn.bounds, Drawn.key, Drawn.prim, Drawn.style}
use canopy::widget {Status, WidgetId, WidgetStates, WidgetStates.statuses}
use canopy_layout {Rect}
use lib::status {
    Interaction, Theme.button_style, Theme.card_style, Theme.field_style,
    Theme.primary_style, box, interaction_of,
}
use lib::theme {Theme}

/// A display list, as a named type.
///
/// `(List Drawn)` in a parameter position parses as `Element Drawn` by the
/// self-hosted parser -- `List` there reads as a type VARIABLE applied to `Drawn`.
/// A named wrapper sidesteps that and reads better at every call site.
pub struct DisplayList {
    items : List Drawn,
}

/// `ds` as a `DisplayList`.
pub def wrap (ds : List Drawn) : DisplayList :=
    let d : DisplayList := { items := ds } in d

/// The themed primitives for `ds` under theme `t`, given the widget table.
///
/// The whole entry point a shell needs: tags decide what wants chrome, the status
/// table decides which shade, and the theme decides the colours.
pub def themed (ds : DisplayList) (ws : WidgetStates) (t : Theme) : List Primitive :=
    themed_each ds.items (WidgetStates.statuses ws) t

#[terminating]
def themed_each (ds : List Drawn) (sts : List Status) (t : Theme) : List Primitive :=
    match ds {
        List.empty => List.empty,
        List.cons d rest =>
            List.append (paint_entry d sts t) (themed_each rest sts t),
    }

/// The chrome one entry wants, then the entry itself.
///
/// Chrome FIRST: the fill must sit under the label rather than over it.
#[terminating]
def paint_entry (d : Drawn) (sts : List Status) (t : Theme) : List Primitive :=
    let chrome : List Primitive := chrome_for d sts t in
    let own : Primitive := Drawn.prim d in
    List.append chrome (List.cons own List.empty)

/// The chrome a tagged entry wants, or nothing.
///
/// One arm per tag. This is the only place a widget kind registers its appearance,
/// and the tag vocabulary is `canopy_widgets`' -- this module knows nothing about
/// the element constructors.
def chrome_for (d : Drawn) (sts : List Status) (t : Theme) : List Primitive :=
    let tag : String := Drawn.style d in
    let r : Rect := Drawn.bounds d in
    let i : Interaction := interaction_for d sts in
    if String.is_empty tag
    then List.empty
    else chrome_tagged tag t r i

/// The tag table.
def chrome_tagged (tag : String) (t : Theme) (r : Rect) (i : Interaction) : List Primitive :=
    if String.beq tag tag_button
    then box t r (Theme.button_style t i) (Theme.stroke t)
    else if String.beq tag tag_primary
    then box t r (Theme.primary_style t i) (Theme.stroke t)
    else if String.beq tag tag_text_input
    then field_box t r i
    else if String.beq tag tag_card
    then box t r (Theme.card_style t i) (Theme.stroke t)
    else List.empty

/// The style tags this theme understands. A widget carrying any other tag gets no
/// chrome, which is the quiet failure: it still draws, just untinted.
pub def tag_button : String := "button"
pub def tag_primary : String := "primary-button"
pub def tag_text_input : String := "text-input"
pub def tag_card : String := "card"

/// A text input's box: a rim that doubles in weight when active, since colour
/// alone is easy to miss on a light theme.
def field_box (t : Theme) (r : Rect) (i : Interaction) : List Primitive :=
    let wide : F64 := if is_active i then Theme.stroke t * 2.0 else Theme.stroke t in
    box t r (Theme.field_style t i) wide

/// Whether this interaction means the widget is "on".
pub def is_active (i : Interaction) : Bool :=
    match i {
        Interaction.focused => true,
        Interaction.pressed => true,
        _ => false,
    }

// ═══ Status lookup ═══
//
// A display-list entry names its element by KEY, and the status table is filed
// under the same key. A tagged widget is one `canopy_widgets` built inside a
// `keyed`, so its entries carry a key; an UNKEYED tagged entry falls back to
// `idle`, which is the honest answer -- nothing can be hovered without an identity
// to hover.

/// The interaction of the widget a display-list entry came from, or `idle`.
def interaction_for (d : Drawn) (sts : List Status) : Interaction :=
    status_of (Drawn.key d) sts

/// The interaction named by the status filed under key `k`, or `idle`.
#[terminating]
def status_of (k : String) (sts : List Status) : Interaction :=
    match sts {
        List.empty => Interaction.idle,
        List.cons s rest =>
            if String.beq k (status_key s)
            then interaction_of (Status.hovered s) (Status.pressed s) (Status.focused s)
            else status_of k rest,
    }

/// The key a status belongs to.
def status_key (s : Status) : String := widget_key (Status.id s)

/// The key inside a `WidgetId`.
def widget_key (w : WidgetId) : String := w.key
