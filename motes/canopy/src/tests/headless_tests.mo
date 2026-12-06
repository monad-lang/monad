// The Phase 2 gate: real apps that click by COORDINATE and assert on both the
// model and the display list.
//
// Nothing here simulates a platform. A test builds a view, asks `Headless` to
// lay it out, works out the pixel a widget occupies from the laid-out rects,
// and presses there -- which is exactly what a shell does when a user clicks,
// minus the window.
use canopy_layout {Align, Axis, Edges, Length, Point, Rect, Size}
use canopy_paint {Color}
use lib::types {Element, Event, Modifiers, MouseButton}
use canopy_layout {TextMetrics, TextMetrics.monospace}
use lib::display {DisplayItem, DisplayList, DisplayList.items, Drawn, Overlay.rect}
use lib::headless {
    Frame, Runtime, Step, layout_frame, layout_frame_state, Frame.click, Frame.rect_of,
    Frame.prim_count, Frame.aligned, Frame.focusables, Frame.items, Frame.element_at,
    Runtime.empty, Runtime.advance, Runtime.damage_since, Step.message, Step.frame,
    Step.focused, step,
}
use lib::render {scroll_extents}
use lib::widget {
    ScrollExtent, ScrollExtent.content, ScrollExtent.key, ScrollExtent.path, ScrollExtents,
    WidgetId, WidgetState, WidgetState.max_scroll, WidgetStates,
}
use lib::route {hits, key_of}
use lib::event {topmost}
use lib::types {key_hash}

// ═══ Shared bits ═══

/// A fixed-advance measurer: 8 px per character, 16 px tall at 16 px. Exact for
/// a monospaced face, which is what makes every expected rect below a literal.
def metrics : TextMetrics := TextMetrics.monospace 8.0 16.0

def area (w : F64) (h : F64) : Rect := { x := 0.0, y := 0.0, width := w, height := h }

def black : Color := Color.rgb 0i64 0i64 0i64

/// A press at `(x, y)`, the event a shell would decode from a click.
def press (x : F64) (y : F64) : Event :=
    let p : Point := { x := x, y := y } in
    Event.mouse_down MouseButton.left p

def at (x : F64) (y : F64) : Point := { x := x, y := y }

def no_mods : Modifiers := Modifiers.none

def tab : Event := Event.key_down "Tab" no_mods false

def shift_tab : Event :=
    Event.key_down "Tab" { no_mods with shift := true } false

// ═══ The counter app ═══

type CounterMsg { increment, decrement, reset }

struct Counter {
    count : I64,
}

def counter_update (m : Counter) (msg : CounterMsg) : Counter :=
    match msg {
        CounterMsg.increment => { m with count := m.count + 1i64 },
        CounterMsg.decrement => { m with count := m.count - 1i64 },
        CounterMsg.reset => { m with count := 0i64 },
    }

/// Three buttons and a label, in a column. Each button is `fixed 100 x 30`, so
/// every rect below is arithmetic rather than a guess.
def counter_view (m : Counter) : Element CounterMsg :=
    Element.column 10.0 Align.align_start [
        Element.text (I64.to_string m.count) 16.0 black,
        Element.container Edges.zero (Length.fixed 100.0) (Length.fixed 30.0)
            (Element.button (Element.text "+" 16.0 black) (Option.some CounterMsg.increment)),
        Element.container Edges.zero (Length.fixed 100.0) (Length.fixed 30.0)
            (Element.button (Element.text "-" 16.0 black) (Option.some CounterMsg.decrement)),
        Element.container Edges.zero (Length.fixed 100.0) (Length.fixed 30.0)
            (Element.button (Element.text "reset" 16.0 black) (Option.some CounterMsg.reset)),
    ]

#[test]
def test_counter_layout_puts_the_buttons_in_a_row : Bool :=
    // Pre-order starts at the ROOT: 0 is the column, 1 the count label, 2 the
    // "+" container's `sized` box, 3 its button, 4 the button's label. The label
    // is 16 px tall, then a 10 px gap before each 30 px container.
    let f : Frame CounterMsg := layout_frame metrics (counter_view { count := 0i64 }) (area 400.0 400.0) in
    Frame.aligned f
        && rect_eq (Frame.rect_of f 0i64) 0.0 0.0 400.0 400.0
        && rect_eq (Frame.rect_of f 1i64) 0.0 0.0 8.0 16.0
        && rect_eq (Frame.rect_of f 2i64) 0.0 26.0 100.0 30.0

#[test]
def test_counter_click_increments_the_model : Bool :=
    // A press inside the FIRST button's rect (element 1) yields `increment`,
    // and the app's `update` turns that into 1 -- model and event both checked.
    let m : Counter := { count := 0i64 } in
    let f : Frame CounterMsg := layout_frame metrics (counter_view m) (area 400.0 400.0) in
    let button : Rect := Frame.rect_of f 3i64 in
    match Frame.click f (at (button.x + 5.0) (button.y + 5.0)) {
        Option.some msg =>
            let m2 : Counter := counter_update m msg in
            I64.beq m2.count 1i64,
        Option.none => false,
    }

#[test]
def test_counter_click_misses_outside_every_rect : Bool :=
    // 390, 390 is past the last button and past the column's content, so no
    // widget is hit and the model is untouched.
    let m : Counter := { count := 7i64 } in
    let f : Frame CounterMsg := layout_frame metrics (counter_view m) (area 400.0 400.0) in
    match Frame.click f (at 390.0 390.0) {
        Option.some _ => false,
        Option.none => I64.beq m.count 7i64,
    }

#[test]
def test_counter_reset_button_is_the_third_one : Bool :=
    // The three buttons are at 3, 6 and 9: each `container` contributes its own
    // node plus the button plus the button's label. Clicking inside the LAST
    // button's rect must produce `reset`, which proves the index arithmetic a
    // click relies on matches the tree's own pre-order.
    let f : Frame CounterMsg := layout_frame metrics (counter_view { count := 3i64 }) (area 400.0 400.0) in
    let last : Rect := Frame.rect_of f 9i64 in
    match Frame.click f (at (last.x + 1.0) (last.y + 1.0)) {
        Option.some msg => is_reset msg,
        Option.none => false,
    }

/// Whether this message is the reset one. A helper because a nested constructor
/// pattern inside `Option.some` is not supported.
def is_reset (msg : CounterMsg) : Bool :=
    match msg { CounterMsg.reset => true, _ => false }

#[test]
def test_counter_step_reports_the_message_and_the_model_moves : Bool :=
    // The whole loop through `Headless.step`: layout, route, update.
    let m : Counter := { count := 0i64 } in
    let rt : Runtime CounterMsg := Runtime.empty Unit.unit in
    let f : Frame CounterMsg := layout_frame metrics (counter_view m) (area 400.0 400.0) in
    let button : Rect := Frame.rect_of f 3i64 in
    let at_button : Event := press (button.x + 1.0) (button.y + 1.0) in
    let s : Step CounterMsg :=
        step metrics (counter_view m) (area 400.0 400.0) at_button rt in
    match Step.message s {
        Option.some msg =>
            let m2 : Counter := counter_update m msg in
            I64.beq m2.count 1i64,
        Option.none => false,
    }

// ═══ The display list ═══

#[test]
def test_counter_draws_one_run_per_label : Bool :=
    // The count, and one label per button. A `container`/`column`/`button` draws
    // nothing of its own this phase -- text is the only primitive.
    let f : Frame CounterMsg := layout_frame metrics (counter_view { count := 0i64 }) (area 400.0 400.0) in
    I64.beq (Frame.prim_count f) 4i64

#[test]
def test_a_changed_count_changes_the_damage : Bool :=
    // Two frames that differ in the count's text: the diff must report the
    // label's rect, which is the only thing that moved.
    let before : List Drawn := Frame.prims (layout_frame metrics (counter_view { count := 0i64 }) (area 400.0 400.0)) in
    let after : List Drawn := Frame.prims (layout_frame metrics (counter_view { count := 1i64 }) (area 400.0 400.0)) in
    let rt : Runtime CounterMsg := Runtime.advance (Runtime.empty Unit.unit) before in
    let d : List Rect := Runtime.damage_since rt after in
    I64.beq (List.length d) 1i64 && rect_eq (head_rect d) 0.0 0.0 8.0 16.0

#[test]
def test_an_unchanged_frame_has_no_damage : Bool :=
    let view : Element CounterMsg := counter_view { count := 5i64 } in
    let before : List Drawn := Frame.prims (layout_frame metrics view (area 400.0 400.0)) in
    let after : List Drawn := Frame.prims (layout_frame metrics view (area 400.0 400.0)) in
    let rt : Runtime CounterMsg := Runtime.advance (Runtime.empty Unit.unit) before in
    I64.beq (List.length (Runtime.damage_since rt after)) 0i64

def head_rect (rs : List Rect) : Rect :=
    match rs {
        List.empty => Rect.zero,
        List.cons r rest => r,
    }

// ═══ The todo app ═══

type TodoMsg {
    toggle (i : I64),
    add (text : String),
}

struct Todo {
    items : List (Pair String Bool),
}

/// Flip item `i`, leaving the rest alone. The fold is written out rather than
/// using a combinator so the test exercises an ordinary app-shaped update.
#[terminating]
def flip (i : I64) (n : I64) (items : List (Pair String Bool)) : List (Pair String Bool) :=
    match items {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Pair.pair label done =>
                    if I64.beq n i
                    then List.cons (Pair.pair label (Bool.not done)) (flip i (n + 1i64) rest)
                    else List.cons (Pair.pair label done) (flip i (n + 1i64) rest),
            },
    }

def todo_update (m : Todo) (msg : TodoMsg) : Todo :=
    match msg {
        TodoMsg.toggle i => { m with items := flip i 0i64 m.items },
        TodoMsg.add text => { m with items := add_back m.items (Pair.pair text false) },
    }

#[terminating]
def add_back (items : List (Pair String Bool)) (p : Pair String Bool)
    : List (Pair String Bool) :=
    match items {
        List.empty => List.cons p List.empty,
        List.cons x rest => List.cons x (add_back rest p),
    }

/// One checkbox per item, in a column. A checkbox is a single leaf whose label
/// is its own text, so there is exactly one rect per item.
def todo_view (m : Todo) : Element TodoMsg :=
    Element.column 8.0 Align.align_start (checkbox_rows m.items 0i64)

#[terminating]
def checkbox_rows (items : List (Pair String Bool)) (n : I64) : List (Element TodoMsg) :=
    match items {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Pair.pair label done =>
                    List.cons
                        (Element.checkbox (Element.text label 14.0 black) done (fn (_b : Bool) => TodoMsg.toggle n))
                        (checkbox_rows rest (n + 1i64)),
            },
    }

/// The first two items, both unchecked.
def two_items : Todo :=
    { items := [Pair.pair "milk" false, Pair.pair "eggs" false] }

#[test]
def test_todo_checkbox_click_toggles_the_right_item : Bool :=
    // The column is element 0; each checkbox is a wrapper (1, 3) around its label
    // text (2, 4). Clicking the SECOND checkbox's rect must toggle `eggs` and
    // leave `milk` alone.
    let m : Todo := two_items in
    let f : Frame TodoMsg := layout_frame metrics (todo_view m) (area 400.0 400.0) in
    let row1 : Rect := Frame.rect_of f 3i64 in
    match Frame.click f (at (row1.x + 2.0) (row1.y + 2.0)) {
        Option.some msg =>
            let m2 : Todo := todo_update m msg in
            match m2.items {
                List.cons milk rest =>
                    match rest {
                        List.cons eggs _ =>
                            (match milk { Pair.pair l d => String.beq l "milk" && Bool.not d })
                                && (match eggs { Pair.pair l d => String.beq l "eggs" && d }),
                        List.empty => false,
                    },
                List.empty => false,
            },
        Option.none => false,
    }

#[test]
def test_todo_rows_are_stacked_with_the_gap : Bool :=
    // A checkbox's label text is measured at 14 px, so the metric scales by
    // 14/16 = 0.875: "milk" is 4 chars * 8 px * 0.875 = 28 wide, and the line
    // height is 16 * 0.875 = 14. With an 8 px gap the rows sit at y=0 and y=22.
    // The column is 0; each checkbox wrapper (1, 3) has the same rect as the label
    // text it wraps.
    let f : Frame TodoMsg := layout_frame metrics (todo_view two_items) (area 400.0 400.0) in
    rect_eq (Frame.rect_of f 1i64) 0.0 0.0 28.0 14.0
        && rect_eq (Frame.rect_of f 3i64) 0.0 22.0 28.0 14.0

#[test]
def test_todo_toggling_twice_returns_to_the_start : Bool :=
    // The click message carries the FLIPPED value (see `press_message`), so an
    // app whose update assigns rather than flips would be idempotent. This app
    // flips, which is the round trip.
    let m : Todo := two_items in
    let msg_a : TodoMsg := TodoMsg.toggle 0i64 in
    let m2 : Todo := todo_update m msg_a in
    let m3 : Todo := todo_update m2 msg_a in
    match m3.items {
        List.cons first _ =>
            match first { Pair.pair label done => String.beq label "milk" && Bool.not done },
        List.empty => false,
    }

// ═══ Focus ═══

#[test]
def test_tab_moves_between_the_buttons : Bool :=
    // Nothing focused (-1) tabs to the first focusable, then to the second, and
    // the third wraps back to the first.
    let f : Frame CounterMsg := layout_frame metrics (counter_view { count := 0i64 }) (area 400.0 400.0) in
    let fs : List I64 := Frame.focusables f in
    I64.beq (List.length fs) 3i64
        && I64.beq (Frame.tab f (-1i64) true) 3i64
        && I64.beq (Frame.tab f 3i64 true) 6i64
        && I64.beq (Frame.tab f 9i64 true) 3i64

#[test]
def test_shift_tab_walks_backwards_and_wraps : Bool :=
    let f : Frame CounterMsg := layout_frame metrics (counter_view { count := 0i64 }) (area 400.0 400.0) in
    I64.beq (Frame.tab f 6i64 false) 3i64
        && I64.beq (Frame.tab f 3i64 false) 9i64

#[test]
def test_step_advances_focus_on_tab : Bool :=
    // Focus is runtime state, not model state, so it lives in `Step.focused`.
    let rt : Runtime CounterMsg := Runtime.empty Unit.unit in
    let s : Step CounterMsg :=
        step metrics (counter_view { count := 0i64 }) (area 400.0 400.0) tab rt in
    match Step.message s {
        Option.some _ => false,
        Option.none => I64.beq (Step.focused s) 3i64,
    }

#[test]
def test_shift_tab_from_the_first_focusable_wraps_to_the_last : Bool :=
    let rt : Runtime CounterMsg := Runtime.empty Unit.unit in
    let s : Step CounterMsg :=
        step metrics (counter_view { count := 0i64 }) (area 400.0 400.0) shift_tab rt in
    I64.beq (Step.focused s) 9i64

// ═══ Widget state ═══

#[test]
def test_widget_state_is_keyed_by_the_explicit_id : Bool :=
    // Two text inputs with different ids must not share a caret slot; two
    // anonymous widgets deliberately do.
    let a : Element CounterMsg := Element.text_input "left" "" 14.0 black (fn (_s : String) => CounterMsg.reset) in
    let b : Element CounterMsg := Element.text_input "right" "" 14.0 black (fn (_s : String) => CounterMsg.reset) in
    let anon : Element CounterMsg := Element.text "x" 16.0 black in
    String.beq (key_of a) "left"
        && String.beq (key_of b) "right"
        && String.beq (key_of anon) ""
        && Bool.not (I64.beq (key_hash (key_of a)) (key_hash (key_of b)))

// ═══ The invariant ═══

#[test]
def test_every_element_shape_keeps_the_frame_aligned : Bool :=
    // `render.mo`'s contract, over every constructor: one spec node per
    // element, so `List.length elements == List.length rects`. If this ever
    // fails, every index a click uses is wrong.
    let draw : Size -> List Drawn := fn (_s : Size) => List.empty in
    let shapes : List (Element CounterMsg) := [
        Element.text "t" 16.0 black,
        Element.button (Element.text "b" 16.0 black) (Option.some CounterMsg.reset),
        Element.checkbox (Element.text "c" 14.0 black) false (fn (_b : Bool) => CounterMsg.reset),
        Element.text_input "i" "v" 14.0 black (fn (_s : String) => CounterMsg.reset),
        Element.row 4.0 Align.align_start [Element.text "a" 16.0 black, Element.text "b" 16.0 black],
        Element.column 4.0 Align.align_start [Element.text "a" 16.0 black],
        Element.container (Edges.all 4.0) Length.fill Length.fill (Element.text "x" 16.0 black),
        Element.stack [Element.text "a" 16.0 black, Element.text "b" 16.0 black],
        Element.scrollable "s" (Element.text "y" 16.0 black),
        Element.keyed "k" (Element.text "z" 16.0 black),
        // A splitter contributes ONE spec node (its grip is a third spec CHILD, not an
        // element), so the two panes are its only element children and every index after
        // it lands where the router expects. This arm is the one that would catch a
        // splitter implemented as a `row` of three children.
        Element.splitter "sp" Axis.horizontal 60.0 10.0 16.0
            (fn (_w : F64) => CounterMsg.reset)
            (Element.text "l" 16.0 black) (Element.text "r" 16.0 black),
    ] in
    all_aligned shapes

#[terminating]
def all_aligned (shapes : List (Element CounterMsg)) : Bool :=
    match shapes {
        List.empty => true,
        List.cons e rest =>
            Frame.aligned (layout_frame metrics e (area 200.0 200.0)) && all_aligned rest,
    }

// ═══ The pre-order contract ═══
//
// `render.elements` states that the walk is pre-order and that later means on top.
// That single fact is what makes TWO separate things true at once -- the display list
// paints in this order, and `route.hit_index` keeps the last containing rect -- and if
// the walk ever stopped being pre-order, a click would land on the wrong widget with
// nothing else to show for it. So it is asserted directly here, on the smallest tree
// where "parent, then children, left to right" is a claim a reader can check by eye.

/// A stack's LATER layer is the topmost thing under a point both layers contain:
/// that is the hit-order half of the contract, and it is the half a popup depends on.
#[test]
def test_a_stacks_later_layer_is_the_topmost_hit : Bool :=
    // Two BUTTONS, because `topmost` answers the topmost INTERACTIVE element and a bare
    // text is not one -- a popup is made of pressable things, which is why this is the
    // shape the contract has to hold for.
    let lower : Element CounterMsg :=
        Element.button (Element.text "lower" 16.0 black) (Option.some CounterMsg.reset) in
    let upper : Element CounterMsg :=
        Element.button (Element.text "upper" 16.0 black) (Option.some CounterMsg.reset) in
    let v : Element CounterMsg := Element.stack [lower, upper] in
    let f : Frame CounterMsg := layout_frame metrics v (area 100.0 100.0) in
    // Both layers span the whole area, so any interior point is inside both, and the
    // topmost is whichever button's wrapper the walk reports later. The upper button's
    // wrapper is not the LAST element (its label is), so the assertion is that the hit is
    // the upper button rather than the lower one: strictly later in the walk.
    let hit : I64 := topmost (Frame.elements f) (Frame.rects_of f) (at 50.0 50.0) in
    let lower_at : I64 := button_index (Frame.elements f) "lower" 0i64 in
    let upper_at : I64 := button_index (Frame.elements f) "upper" 0i64 in
    Bool.and (I64.beq hit upper_at) (I64.lt lower_at upper_at)

/// The index of the BUTTON whose label is `s`, or -1.
#[terminating]
def button_index (es : List (Element CounterMsg)) (s : String) (i : I64) : I64 :=
    match es {
        List.empty => -1i64,
        List.cons e rest =>
            if is_button_labelled e s then i else button_index rest s (I64.add i 1i64),
    }

def is_button_labelled (e : Element CounterMsg) (s : String) : Bool :=
    match e {
        Element.button label on_press =>
            let _ : Option CounterMsg := on_press in
            is_text label s,
        _ => false,
    }

/// The walk is the tree, pre-order: the root first, and every descendant after the
/// ancestor it belongs to. Stated as an index comparison so it cannot pass by accident.
#[test]
def test_the_element_walk_is_pre_order : Bool :=
    let child_a : Element CounterMsg := Element.text "a" 16.0 black in
    let child_b : Element CounterMsg := Element.text "b" 16.0 black in
    let inner : Element CounterMsg := Element.row 4.0 Align.align_start [child_a, child_b] in
    let v : Element CounterMsg := Element.column 4.0 Align.align_start [inner] in
    let f : Frame CounterMsg := layout_frame metrics v (area 100.0 100.0) in
    let es : List (Element CounterMsg) := Frame.elements f in
    // The root, the inner row, then its two texts: four entries, in that order.
    Bool.and (I64.beq (List.length es) 4i64)
        (Bool.and (is_text (el_at 2i64 es) "a") (is_text (el_at 3i64 es) "b"))

/// The element list at `i`, or a sentinel that no assertion will match.
#[terminating]
def el_at (i : I64) (es : List (Element CounterMsg)) : Element CounterMsg :=
    match es {
        List.empty => Element.text "<none>" 1.0 black,
        List.cons e rest => if I64.beq i 0i64 then e else el_at (I64.sub i 1i64) rest,
    }

/// Whether `e` draws exactly `s`.
def is_text (e : Element CounterMsg) (s : String) : Bool :=
    match e {
        Element.text t px c =>
            let _ : F64 := px in
            let _ : Color := c in
            String.beq t s,
        _ => false,
    }

// ═══ Geometry helpers ═══

def rect_eq (r : Rect) (x : F64) (y : F64) (w : F64) (h : F64) : Bool :=
    F64.beq r.x x && F64.beq r.y y && F64.beq r.width w && F64.beq r.height h

// ═══ The display list's structural items ═══

/// Every chrome item's rect, in order.
#[terminating]
def chrome_rects (items : List DisplayItem) : List Rect :=
    match items {
        List.empty => List.empty,
        List.cons i rest =>
            match i {
                DisplayItem.chrome c => List.cons c.rect (chrome_rects rest),
                _ => chrome_rects rest,
            },
    }

#[test]
def test_chrome_is_one_item_at_the_styled_box : Bool :=
    // The failure this pins: chrome used to be emitted per primitive at the
    // primitive's own rect, so a padded button's background was label-sized and a
    // card drew one surface per line. There must be exactly ONE chrome item, and
    // its rect must be the padded box the solver gave the styled element.
    let view : Element Unit := Element.keyed "b"
        (Element.styled "button"
            (Element.container (Edges.all 8.0) (Length.shrink) (Length.shrink)
                (Element.text "Go" 16.0 black))) in
    let f : Frame Unit := layout_frame_state metrics WidgetStates.empty view (area 400.0 400.0) in
    let rects : List Rect := chrome_rects (DisplayList.items (Frame.items f)) in
    match rects {
        List.empty => false,
        List.cons cr rest =>
            let tr : Rect := Frame.rect_of f 3i64 in
            let outer : Rect := Frame.rect_of f 2i64 in
            List.length rest == 0
                && F64.gt cr.width tr.width
                && F64.beq cr.x outer.x,
    }

#[test]
def test_a_scroll_region_records_its_content_extent : Bool :=
    // `max_scroll` used to remain zero forever, so a wheel clamped to nothing and
    // the region never moved. The layout walk now records content/viewport, and
    // `record_extents` turns that into a real maximum.
    let rows : List (Element Unit) := ten_rows 10i64 in
    let view : Element Unit := Element.container (Edges.all 0.0)
        (Length.fixed 100.0) (Length.fixed 60.0)
        (Element.scrollable "list" (Element.column 0.0 Align.align_start rows)) in
    let exts : ScrollExtents := scroll_extents metrics view (area 200.0 200.0) in
    match ScrollExtents.items exts {
        List.empty => false,
        List.cons e rest =>
            let ws : WidgetStates := WidgetStates.record_extents WidgetStates.empty exts in
            let id : WidgetId := { path := ScrollExtent.path e, key := ScrollExtent.key e } in
            let s : WidgetState := WidgetStates.get ws id in
            F64.gt (ScrollExtent.content e) (ScrollExtent.viewport e)
                && F64.gt (WidgetState.max_scroll s) 0.0,
    }

#[terminating]
def ten_rows (n : I64) : List (Element Unit) :=
    if I64.lt n 1i64
    then List.empty
    else
        List.cons (Element.text "row" 16.0 black) (ten_rows (I64.sub n 1i64))

/// A scroll region below a sibling with children, so its pre-order path is not
/// simply its sibling index.
def scroll_below_a_button : Element Unit :=
    Element.column 0.0 Align.align_start [
        Element.button (Element.text "b" 16.0 black) Option.none,
        Element.container Edges.zero (Length.fixed 100.0) (Length.fixed 60.0)
            (Element.scrollable "list"
                (Element.column 0.0 Align.align_start (ten_rows 10i64))),
    ]

/// Whether `e` is a scroll region filed under `want`.
def is_scrollable_named (e : Element Unit) (want : String) : Bool :=
    match e {
        Element.scrollable sid child => String.beq sid want,
        _ => false,
    }

#[test]
def test_a_scroll_extent_reports_content_height_and_real_path : Bool :=
    // Two bugs at once: `content` was an absolute bottom, so a region below a
    // heading scrolled past its last row by the region's own y; and a sibling
    // advanced the recorded path by one instead of by the preceding subtree, so
    // the router read a different slot than `record_extents` wrote.
    let view : Element Unit := scroll_below_a_button in
    let f : Frame Unit := layout_frame metrics view (area 200.0 200.0) in
    let exts : ScrollExtents := scroll_extents metrics view (area 200.0 200.0) in
    match ScrollExtents.items exts {
        List.empty => false,
        List.cons e rest =>
            let ws : WidgetStates := WidgetStates.record_extents WidgetStates.empty exts in
            let id : WidgetId := { path := ScrollExtent.path e, key := ScrollExtent.key e } in
            let s : WidgetState := WidgetStates.get ws id in
            let points_at_region : Bool :=
                match Frame.element_at f (ScrollExtent.path e) {
                    Option.some el => is_scrollable_named el "list",
                    Option.none => false,
                } in
            F64.beq (ScrollExtent.content e) 160.0
                && F64.beq (WidgetState.max_scroll s) 100.0
                && points_at_region,
    }

/// The first caret item's rect, or `none` when the frame drew no caret.
#[terminating]
def first_caret (items : List DisplayItem) : Option Rect :=
    match items {
        List.empty => Option.none,
        List.cons i rest =>
            match i {
                DisplayItem.caret o => Option.some (Overlay.rect o),
                _ => first_caret rest,
            },
    }

#[test]
def test_the_caret_stays_inside_an_overflowing_field : Bool :=
    // A caret at the end of an overflowing value sits at the field's right edge;
    // with the clip half-open it would be clipped away entirely. The last 1.5
    // units stay inside the box.
    let id : WidgetId := { path := 0i64, key := "q" } in
    let s : WidgetState := { WidgetState.initial with focused := true, caret := 16i64 } in
    let ws : WidgetStates := WidgetStates.set WidgetStates.empty id s in
    let view : Element Unit := Element.container Edges.zero (Length.fixed 40.0)
        (Length.fixed 20.0)
        (Element.text_input "q" "abcdefghijklmnop" 14.0 black
            (fn (_s : String) => Unit.unit)) in
    let f : Frame Unit := layout_frame_state metrics ws view (area 200.0 200.0) in
    let field : Rect := Frame.rect_of f 1i64 in
    match first_caret (DisplayList.items (Frame.items f)) {
        Option.none => false,
        Option.some c =>
            Bool.not (F64.gt field.x c.x)
                && Bool.not (F64.gt (c.x + c.width) (field.x + field.width)),
    }
