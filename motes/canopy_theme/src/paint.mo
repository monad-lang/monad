/// Painting a theme onto a display list.
///
/// The list is `canopy::DisplayItem`s, not bare primitives. A `chrome` item
/// carries the STYLED ELEMENT's own layout bounds, its identity and its resolved
/// interaction flags, so a button's background is the padded box the solver
/// gave it -- not the label's rect, and not one copy per descendant primitive.
/// `caret`/`selection` items are overlay geometry the theme colours; clip items
/// are passed through so a scroll viewport's contents stay inside it.
///
/// A theme is therefore a map from items to primitives, and `plain` is the same
/// map for a shell that has no theme.
use canopy {
    DisplayItem, DisplayList, DisplayList.items, Drawn, Drawn.prim, Overlay, Primitive,
}
use canopy_layout {Rect}
use canopy_paint {Color}
use lib::status {
    Interaction, Theme.button_style, Theme.card_style, Theme.field_style,
    Theme.primary_style, Theme.splitter_style, box, interaction_of,
}
use lib::theme {Theme}

/// The theme token set's tag vocabulary.
pub def tag_button : String := "button"
pub def tag_primary : String := "primary-button"
pub def tag_text_input : String := "text-input"
pub def tag_card : String := "card"
pub def tag_splitter : String := "splitter"

/// The themed primitives for `d`: chrome under its content, overlays on top,
/// clips preserved.
pub def themed (d : DisplayList) (t : Theme) : List Primitive :=
    themed_items (DisplayList.items d) t

#[terminating]
def themed_items (items : List DisplayItem) (t : Theme) : List Primitive :=
    match items {
        List.empty => List.empty,
        List.cons i rest =>
            List.append (item_prims i t) (themed_items rest t),
    }

/// One item's primitives, in draw order.
#[terminating]
def item_prims (i : DisplayItem) (t : Theme) : List Primitive :=
    match i {
        DisplayItem.draw d clip => List.cons (Drawn.prim d) List.empty,
        DisplayItem.chrome c =>
            chrome_tagged c.tag t c.rect (interaction_of c.hovered c.pressed c.focused),
        DisplayItem.caret o => caret_prims o.rect (Theme.caret t),
        DisplayItem.selection o => selection_prims o.rect (Theme.selection t),
        DisplayItem.push_clip r => List.cons (Primitive.push_clip r) List.empty,
        DisplayItem.pop_clip => List.cons Primitive.pop_clip List.empty,
    }

def caret_prims (r : Rect) (c : Color) : List Primitive :=
    List.cons (Primitive.fill_rect r 0.0 c) List.empty

def selection_prims (r : Rect) (c : Color) : List Primitive :=
    List.cons (Primitive.fill_rect r 0.0 c) List.empty

/// The display list for a shell with no theme: primitives, caret and selection in
/// neutral colours, clips preserved, chrome dropped.
#[terminating]
pub def plain (d : DisplayList) : List Primitive :=
    plain_items (DisplayList.items d)

#[terminating]
def plain_items (items : List DisplayItem) : List Primitive :=
    match items {
        List.empty => List.empty,
        List.cons i rest =>
            List.append (plain_item i) (plain_items rest),
    }

#[terminating]
def plain_item (i : DisplayItem) : List Primitive :=
    match i {
        DisplayItem.draw d clip => List.cons (Drawn.prim d) List.empty,
        DisplayItem.chrome c => List.empty,
        DisplayItem.caret o => caret_prims o.rect (Color.rgb 0i64 0i64 0i64),
        DisplayItem.selection o =>
            selection_prims o.rect (Color.with_alpha (Color.rgb 0i64 0i64 0i64) 0.15),
        DisplayItem.push_clip r => List.cons (Primitive.push_clip r) List.empty,
        DisplayItem.pop_clip => List.cons Primitive.pop_clip List.empty,
    }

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
    // A splitter's `chrome` rect is its GRIP, not its box (`render.mo` emits it that
    // way), so this fills exactly the bar the splitter's own neutral grip filled --
    // the theme replaces that colour rather than stacking a second rectangle on top.
    else if String.beq tag tag_splitter
    then grip_fill t r i
    else List.empty

/// A splitter's grip: one filled bar, coloured by the interaction.
///
/// One primitive, not `box`'s fill-plus-rim: a hairline bar with a hairline rim around it
/// reads as a widget, and a splitter's grip should read as a seam until the pointer is
/// on it.
def grip_fill (t : Theme) (r : Rect) (i : Interaction) : List Primitive :=
    let body : Primitive := Primitive.fill_rect r 0.0 (Theme.splitter_style t i) in
    List.cons body List.empty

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
