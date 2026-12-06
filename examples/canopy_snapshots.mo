// Deterministic Canopy snapshots, for visual inspection.
//
// The window/browser gates ask "did a frame reach the screen" and "is there ink
// in this rect". Neither can see a mirrored glyph, a button whose background is
// its label's size, a missing checkbox mark, or a scroll region that never
// clips. This program lays out representative scenes, themes and rasterizes
// them headlessly, and writes P6 PPM files under `target/canopy-visual/`.
//
//     monad build examples/canopy_snapshots.mo -o /tmp/canopy_snapshots
//     /tmp/canopy_snapshots
//     python3 scripts/ppm-to-png.py target/canopy-visual/*.ppm
//
// A PPM is the right golden: no encoder, no checksum, and a diff names the
// pixels. The PNGs are only for a human (or an agent) to look at.
//
// The scenes are chosen to expose the defects found in the render pipeline:
// asymmetric glyphs for the mirrored mask, padded buttons and nested cards for
// chrome geometry, a focused field for the caret/selection, a scroll region
// whose content is taller than its viewport, and a 2x canvas whose primitives
// and allocation both use the same device scale.
#![mote { name := "canopy_snapshots", deps := [init, std, canopy, canopy_layout, canopy_paint, canopy_text, canopy_raster, canopy_theme, canopy_widgets] }]

use canopy {
    Element, FontId, Frame, Frame.items, Primitive, layout_frame_state, scale_prims,
}
use canopy_layout {Align, Edges, Length, Rect, TextMetrics}
use canopy::widget {WidgetId, WidgetState, WidgetStates}
use canopy_raster {Canvas, State, draw_with, write_ppm}
use canopy_text {Font, font, metrics}
use canopy_theme {Theme, Theme.bg, Theme.border, Theme.text, dark_of, light_of, themed}
use canopy_widgets::widgets {
    button, card, checkbox, divider, field_row, heading, page, pick_list, pick_menu, radio,
    slider_labelled, spaced, paragraph, stack, text_input, toggler, tooltip, with_overlay,
}
use std::path {Path}
open IO {println}

/// The only message a snapshot needs: every handler answers it.
pub type Msg {
    noop,
}

def on_text (_s : String) : Msg := Msg.noop

def on_toggle (_b : Bool) : Msg := Msg.noop

def on_value (_v : F64) : Msg := Msg.noop

/// A widget-state slot filed under `key`.
def id_for (key : String) : WidgetId :=
    let w : WidgetId := { path := 0i64, key := key } in w

// ═══ Scenes ═══

/// The typography proof sheet. The first line is deliberately asymmetric: if
/// the glyph mask is mirrored, the L and j swap sides and the bar moves.
def type_view (t : Theme) : Element Msg :=
    Element.column 18.0 Align.align_start [
        Element.text "Ljf|Hamburgefonts" 32.0 (Theme.text t),
        Element.text "iIl1WwMm" 24.0 (Theme.text t),
        Element.text "The quick brown fox jumps" 18.0 (Theme.text t),
        Element.text "0123456789 .,:;!? @#$%&*()" 14.0 (Theme.text t),
        Element.text "small caps? No: lower case." 12.0 (Theme.text t),
    ]

/// The widget gallery, with every control in its resting state.
def widgets_view (t : Theme) : Element Msg :=
    page 12.0 16.0 [
        heading "Canopy widgets" (Theme.text t),
        card "form" (stack 10.0 [
            field_row "Name" 80.0 (text_input t "name" "canopy" 15.0 on_text) (Theme.text t),
            slider_labelled t "volume" "Volume" 40.0 0.0 100.0 on_value,
            spaced 12.0 [
                toggler t "on" true on_toggle,
                checkbox t "check" "Checkbox" true on_toggle,
                radio t "a" "A" true Msg.noop,
                radio t "b" "B" false Msg.noop,
            ],
            divider "sep" (Theme.border t),
            button t "press" "Clicked 7" 15.0 (Length.fixed 140.0) Msg.noop,
        ]),
    ]

/// Twenty rows inside a viewport that is much shorter. A correct renderer clips
/// the overflow and applies the scroll offset; the current one draws all of it.
def scroll_view (t : Theme) : Element Msg :=
    Element.container (Edges.all 12.0) (Length.fixed 260.0) (Length.fixed 120.0)
        (Element.scrollable "list" (Element.column 4.0 Align.align_start (rows 20 t)))

#[terminating]
def rows (n : I64) (t : Theme) : List (Element Msg) :=
    if I64.lt n 1i64
    then List.empty
    else
        List.cons (Element.text (String.concat "row " (I64.to_string n)) 14.0 (Theme.text t))
            (rows (I64.sub n 1i64) t)

/// The overlay scene: a form with a `pick_list` open over what is under it, and a
/// `tooltip` beside a control.
///
/// This is the one scene where PAINT ORDER is the thing being checked. The menu has to
/// cover the field row and the divider below the trigger, and the tooltip's box has to
/// sit over the card's own surface -- both of which are only true if a root-level
/// `stack` paints its later layer last. A regression that turned `stack` into a `row`
/// would still produce a picture, just the wrong one: the menu would be laid out beside
/// the form instead of over it, which is exactly what a golden catches and a unit test
/// on element counts does not.
def overlay_view (t : Theme) : Element Msg :=
    let fruits : List String := ["Apple", "Banana", "Cherry", "Date"] in
    let trigger : Element Msg := pick_list t "fruit" "Fruit: Banana" 15.0 Msg.noop in
    let form : Element Msg :=
        page 12.0 16.0 [
            heading "Pick a fruit" (Theme.text t),
            card "pick-card" (stack 10.0 [
                trigger,
                field_row "Note" 70.0 (text_input t "note" "under the menu" 15.0 on_text)
                    (Theme.text t),
                divider "sep" (Theme.border t),
                button t "ok" "Apply" 15.0 (Length.fixed 120.0) Msg.noop,
                // Room for the menu to hang down over, so the golden can show it covering
                // content rather than running off the card.
                Element.container Edges.zero (Length.fill) (Length.fixed 110.0)
                    (Element.text "" 1.0 (Theme.text t)),
            ]),
        ] in
    // The menu is a ROOT-LEVEL layer, not a child of the trigger: `with_overlay` is what
    // gives it the whole window to be positioned in, and what makes it paint last.
    let menu : Element Msg := pick_menu t "fruit" 15.0 180.0 fruits 1i64 148.0 in
    let hint : Element Msg := tooltip t "hint" "Cherries are in season" 12.0 190.0 250.0 120.0 in
    Element.stack [form, menu, hint]

// ═══ Scripted widget state ═══

/// The gallery with the button hovered and the field focused.
def gallery_states : WidgetStates :=
    let focused : WidgetStates :=
        WidgetStates.set WidgetStates.empty (id_for "name")
            (WidgetState.with_focus WidgetState.initial true) in
    WidgetStates.set focused (id_for "press#button")
        (WidgetState.with_hover WidgetState.initial true)

/// A wrapped paragraph in a card, the shape a Studio inspector uses.
def paragraph_view (t : Theme) : Element Msg :=
    Element.container (Edges.all 16.0) (Length.fill) (Length.fill)
        (paragraph t (metrics unit) 260.0
            "A long label that must wrap at the width the panel gives it, rather than running off the edge and being clipped."
            15.0)

/// A focused field with a selection: `canopy` selected in "canopy widgets".
def field_view (t : Theme) : Element Msg :=
    Element.container (Edges.all 16.0) (Length.fill) (Length.fill)
        (text_input t "name" "canopy widgets" 15.0 on_text)

def selection_states : WidgetStates :=
    let s : WidgetState :=
        { WidgetState.initial with focused := true, caret := 6i64, anchor := 0i64 } in
    WidgetStates.set WidgetStates.empty (id_for "name") s

/// A scroll region told to sit at 40 units. The snapshot bypasses routing, so it
/// builds the offset directly; the renderer clamps it against the content extent
/// it walks.
def scrolled_states : WidgetStates :=
    let s : WidgetState := { WidgetState.initial with scroll := 40.0 } in
    WidgetStates.set WidgetStates.empty (id_for "list") s

// ═══ Rendering ═══

def area_of (w : I64) (h : I64) : Rect :=
    let r : Rect := { x := 0.0, y := 0.0, width := I64.to_f64 w, height := I64.to_f64 h } in r

/// Lay `view` out at `w × h` logical units, theme it, and rasterize into a
/// canvas `pixel_scale` times that size.
///
/// The scale is applied to the primitives AND to the canvas allocation, which is
/// the same split the desktop and web shells use: layout stays logical, device
/// pixels are a raster concern.
def shot (name : String) (w : I64) (h : I64) (pixel_scale : I64) (t : Theme)
    (view : Element Msg) (ws : WidgetStates) : IO Unit := do {
    let m : TextMetrics := metrics unit;
    let f : Frame Msg := layout_frame_state m ws view (area_of w h);
    let prims : List Primitive := scale_prims (themed (Frame.items f) t) (I64.to_f64 pixel_scale);
    let c <- Canvas.new (I64.mul w pixel_scale) (I64.mul h pixel_scale);
    Canvas.clear c (Theme.bg t);
    let face : Font := font unit;
    let st : State := State.with_font (State.start c) (FontId.of_id 0i64) face;
    let _ <- draw_with c prims st;
    let dest : String := String.concat "target/canopy-visual/" (String.concat name ".ppm");
    match Path.of dest {
        Result.ok path => write_ppm c path,
        Result.err _ => do {
            println (String.concat "canopy_snapshots: cannot write " dest);
            IO.pure Unit.unit
        },
    }
}

pub def main : IO I64 := do {
    let lt : Theme := light_of unit;
    let dt : Theme := dark_of unit;
    shot "type_light" 480i64 280i64 1i64 lt (type_view lt) WidgetStates.empty;
    shot "type_dark" 480i64 280i64 1i64 dt (type_view dt) WidgetStates.empty;
    shot "widgets_light" 480i64 360i64 1i64 lt (widgets_view lt) gallery_states;
    shot "widgets_dark" 480i64 360i64 1i64 dt (widgets_view dt) gallery_states;
    shot "widgets_dpr2" 480i64 360i64 2i64 lt (widgets_view lt) gallery_states;
    shot "paragraph" 320i64 200i64 1i64 lt (paragraph_view lt) WidgetStates.empty;
    shot "text_input" 320i64 100i64 1i64 lt (field_view lt) selection_states;
    shot "scroll" 320i64 180i64 1i64 lt (scroll_view lt) scrolled_states;
    shot "overlays" 480i64 360i64 1i64 lt (overlay_view lt) WidgetStates.empty;
    shot "overlays_dark" 480i64 360i64 1i64 dt (overlay_view dt) WidgetStates.empty;
    IO.pure 0i64
}
