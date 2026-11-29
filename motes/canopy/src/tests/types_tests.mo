// The pure value layer: `Element.map`, `Subscription.map`, and the small
// predicates routing leans on. No window, no renderer, no clock.

use canopy_paint {Color, PathCmd}
use lib::types {
    Element, Event, Modifiers, MouseButton, Primitive, Subscription,
}
use canopy_layout {Align, Edges, Length, Point, Rect, Size}
use lib::display {scale_prims}
use lib::types {FontId}

// ═══ Helpers ═══

def black : Color := Color.rgb 0i64 0i64 0i64

def origin : Point := { x := 0.0, y := 0.0 }

/// A two-message vocabulary, so a map from `A` to `B` has something to change.
type Small { one, two }

/// The mapped vocabulary.
type Big { big_one, big_two }

def up (m : Small) : Big :=
    match m { Small.one => Big.big_one, Small.two => Big.big_two }

def big_beq (a : Big) (b : Big) : Bool :=
    match a {
        Big.big_one => (match b { Big.big_one => true, _ => false }),
        Big.big_two => (match b { Big.big_two => true, _ => false }),
    }

def label (s : String) : Element Small := Element.text s 16.0 black

def is_big_one (m : Big) : Bool := match m { Big.big_one => true, _ => false }

def is_big_two (m : Big) : Bool := match m { Big.big_two => true, _ => false }

def match_big_one (m : Big) : Bool := match m { Big.big_one => true, _ => false }

// ═══ Color ═══

#[test]
def test_rgb_scales_into_the_unit_square : Bool :=
    let c : Color := Color.rgb 255i64 0i64 51i64 in
    F64.beq c.r 1.0 && F64.beq c.g 0.0 && F64.beq c.b (51.0 / 255.0) && F64.beq c.a 1.0

#[test]
def test_black_and_white_are_the_ends : Bool :=
    let b : Color := Color.black in
    let w : Color := Color.white in
    F64.beq b.r 0.0 && F64.beq w.r 1.0 && F64.beq w.a 1.0

#[test]
def test_transparent_is_zero_alpha : Bool :=
    let t : Color := Color.transparent in
    F64.beq t.a 0.0

#[test]
def test_with_alpha_keeps_the_colour : Bool :=
    let c : Color := Color.black in
    let faded : Color := Color.with_alpha c 0.25 in
    F64.beq faded.a 0.25 && F64.beq faded.r 0.0

// ═══ Element.map ═══

#[test]
def test_map_rewrites_a_button_message : Bool :=
    let e : Element Small := Element.button (label "+") (Option.some Small.one) in
    match Element.map up e {
        Element.button _ on_press => is_big_one_opt on_press,
        _ => false,
    }

#[test]
def test_map_rewrites_a_checkbox_handler : Bool :=
    // The handler is a FUNCTION, so mapping has to compose rather than
    // substitute: `on_toggle true` under the mapped handler is `up` of the
    // original.
    let box : Element Small := Element.text "on" 14.0 (Color.black) in
    let e : Element Small := Element.checkbox box false (fn (_b : Bool) => Small.two) in
    match Element.map up e {
        Element.checkbox _ _ on_toggle => is_big_two (on_toggle true),
        _ => false,
    }

#[test]
def test_map_rewrites_a_text_input_handler : Bool :=
    let e : Element Small := Element.text_input "field" "hi" 14.0 (Color.black) (fn (_s : String) => Small.one) in
    match Element.map up e {
        Element.text_input id value px ink on_input =>
            String.beq id "field" && String.beq value "hi" && is_big_one (on_input "x"),
        _ => false,
    }

#[test]
def test_map_reaches_every_child_of_a_column : Bool :=
    let e : Element Small :=
        Element.column 8.0 Align.align_center [
            Element.button (label "a") (Option.some Small.one),
            Element.button (label "b") (Option.some Small.two),
        ] in
    match Element.map up e {
        Element.column spacing _ children =>
            F64.beq spacing 8.0
                && I64.beq (List.length children) 2i64
                && is_press (List.get 0i64 children) Big.big_one
                && is_press (List.get 1i64 children) Big.big_two,
        _ => false,
    }

/// Whether the element at this position is a button carrying `want`.
def is_press (slot : Option (Element Big)) (want : Big) : Bool :=
    match slot {
        Option.none => false,
        Option.some e =>
            match e {
                Element.button _ on_press =>
                    match on_press {
                        Option.some m => big_beq m want,
                        Option.none => false,
                    },
                _ => false,
            },
    }

#[test]
def test_map_leaves_a_leaf_untouched : Bool :=
    let e : Element Small := Element.text "hello" 12.0 black in
    match Element.map up e {
        Element.text s px _ => String.beq s "hello" && F64.beq px 12.0,
        _ => false,
    }

#[test]
def test_map_reaches_through_a_keyed_wrapper : Bool :=
    let e : Element Small :=
        Element.keyed "k" (Element.button (label "x") (Option.some Small.two)) in
    match Element.map up e {
        Element.keyed key child => String.beq key "k" && is_press (Option.some child) Big.big_two,
        _ => false,
    }

#[test]
def test_map_reaches_a_canvas_parent_but_not_its_draw : Bool :=
    // A `canvas` produces no messages, so mapping must not change it -- while
    // a sibling DOES change. That is the totality property: every
    // message-producing position is rewritten, and only those.
    let draw : Size -> List Primitive := fn (_s : Size) => List.empty in
    let e : Element Small :=
        Element.column 0.0 Align.align_start [
            Element.canvas Length.fill (Length.fixed 40.0) draw,
            Element.button (label "b") (Option.some Small.one),
        ] in
    match Element.map up e {
        Element.column _ _ children =>
            is_canvas (List.get 0i64 children) && is_press (List.get 1i64 children) Big.big_one,
        _ => false,
    }

def is_canvas (slot : Option (Element Big)) : Bool :=
    match slot { Option.some e => (match e { Element.canvas _ _ _ => true, _ => false }), Option.none => false }

// ═══ Subscription.map ═══

#[test]
def test_map_rewrites_a_timer_tick : Bool :=
    let s : Subscription Small := Subscription.every 100i64 Small.one in
    match Subscription.map up s {
        Subscription.every ms tick => I64.beq ms 100i64 && match_big_one tick,
        _ => false,
    }

#[test]
def test_map_rewrites_an_animation_frame : Bool :=
    let s : Subscription Small := Subscription.animation_frame (fn (_t : I64) => Small.two) in
    match Subscription.map up s {
        Subscription.animation_frame on_frame => is_big_two (on_frame 16i64),
        _ => false,
    }

#[test]
def test_map_composes_an_event_filter : Bool :=
    // The filter keeps its own Option shape: `Some` passes through the map,
    // `None` stays `None`, so a declined event does not become a message.
    let s : Subscription Small := Subscription.events only_left_clicks in
    match Subscription.map up s {
        Subscription.events filter =>
            is_big_one_opt (filter (Event.mouse_down MouseButton.left origin))
                && is_none_opt (filter (Event.cursor_moved origin)),
        _ => false,
    }

/// Accept only a press, which is what an event filter looks like in a real app.
def only_left_clicks (e : Event) : Option Small :=
    match e {
        Event.mouse_down _ _ => Option.some Small.one,
        _ => Option.none,
    }

def is_big_one_opt (m : Option Big) : Bool :=
    match m {
        Option.some v => is_big_one v,
        Option.none => false,
    }

def is_none_opt (m : Option Big) : Bool :=
    match m { Option.none => true, _ => false }

// ═══ Event.pointer ═══

#[test]
def test_pointer_answers_for_pointer_events_only : Bool :=
    let p : Point := { x := 3.0, y := 4.0 } in
    at_3_4 (Event.pointer (Event.mouse_down MouseButton.left p))
        && no_point (Event.pointer (Event.wheel 0.0 1.0))

def at_3_4 (q : Option Point) : Bool :=
    match q { Option.some v => F64.beq v.x 3.0 && F64.beq v.y 4.0, Option.none => false }

def no_point (q : Option Point) : Bool :=
    match q { Option.some _ => false, Option.none => true }

#[test]
def test_modifiers_primary_is_the_logo_bit : Bool :=
    let cmd : Modifiers := { shift := false, ctrl := false, alt := false, logo := true } in
    Modifiers.primary cmd && Bool.not (Modifiers.primary Modifiers.none)

// ═══ Device-pixel scaling ═══

#[test]
def test_scaling_a_frame_multiplies_geometry_text_and_radius : Bool :=
    // HiDPI: layout stays logical and the shell scales the primitive list once.
    // A 2x scale must double a rect's origin and extent, a stroke's width and a
    // text run's pixel size -- otherwise a Retina frame is a quarter-sized UI.
    let r : Rect := { x := 1.0, y := 2.0, width := 3.0, height := 4.0 } in
    let fill : Primitive := Primitive.fill_rect r 2.0 black in
    let text : Primitive := Primitive.text_run origin (FontId.of_id 0i64) 10.0 "x" black in
    let ps : List Primitive := scale_prims (List.cons fill (List.cons text List.empty)) 2.0 in
    match ps {
        List.cons a rest =>
            match a {
                Primitive.fill_rect r2 rad c =>
                    match rest {
                        List.cons b _ =>
                            (match b {
                                Primitive.text_run o f px s c2 =>
                                    F64.beq o.x 0.0 && F64.beq o.y 0.0
                                        && F64.beq px 20.0 && String.beq s "x",
                                _ => false,
                            })
                                && F64.beq r2.x 2.0 && F64.beq r2.y 4.0
                                && F64.beq r2.width 6.0 && F64.beq r2.height 8.0
                                && F64.beq rad 4.0,
                        _ => false,
                    },
                _ => false,
            },
        List.empty => false,
    }
