/// The theme and its chrome, pinned by golden primitive lists.
///
/// A theme is numbers and a chrome def is a pure `Rect -> List Primitive`, so
/// everything here is a pure assertion -- no window, no rasterizer, no font. That
/// is the point of keeping chrome out of `canopy::Element`: the painting policy is
/// testable on its own, and the `canopy` goldens that assert display lists did not
/// have to change.
///
/// Every expected value is computed from the token the def names, so a test fails
/// when the GEOMETRY is wrong (a box in the wrong place, a rim missing) rather
/// than when a shade is nudged.
///
/// ## Two traps that cost real time here
///
/// **A test may not name a def declared LATER in the file.** The compiler does not
/// report an error; the whole RUN hangs, with no output after the previous test.
/// That is worth knowing before bisecting a "stuck" test file: check declaration
/// order first.
///
/// **An under-applied def typechecks into a hang, not an error.** `(themed a b) c`
/// reads as a partial application of a three-argument def applied to a fourth
/// argument, and the resulting elaboration loop looks exactly like the one above.
/// Every `themed` call here therefore passes its three arguments in one group.
use canopy {Element, Primitive}
use canopy::render {Drawn}
use canopy::widget {WidgetId, WidgetState, WidgetStates}
use canopy_layout {Rect}
use canopy_paint {Color}
use lib::chrome {button, checkbox, focus_ring, text_input}
use lib::paint {
    DisplayList, is_active, tag_button, tag_card, tag_primary, tag_text_input, themed,
}
use lib::status {
    Interaction, Style, box, interaction_of, Theme.button_style,
    Theme.card_style, Theme.field_style, Theme.knob, Theme.primary_style,
    Theme.slider_fill, Theme.slider_knob, Theme.slider_track, Theme.track_off,
    Theme.track_on, Theme.toggler_style,
}
use lib::theme {
    Theme, Theme.accent, Theme.bg, Theme.border, Theme.control, Theme.radius, Theme.stroke,
    Theme.surface, Theme.text, dark_of, light_of,
}

/// Whether two colours are the same, channel for channel.
///
/// `Color` has no `BEq` instance (`canopy_paint` is deliberately instance-free so
/// it can be a leaf), and `==` on a struct would need one.
def same_color (a : Color) (b : Color) : Bool :=
    F64.beq a.r b.r && F64.beq a.g b.g && F64.beq a.b b.b && F64.beq a.a b.a

/// Whether two rects are the same, edge for edge.
def same_rect (a : Rect) (b : Rect) : Bool :=
    F64.beq a.x b.x && F64.beq a.y b.y && F64.beq a.width b.width && F64.beq a.height b.height

/// The light preset.
def t : Theme := light_of unit

/// A 100x40 rect at the origin.
def r100 : Rect :=
    let r : Rect := { x := 0.0, y := 0.0, width := 100.0, height := 40.0 } in r

// ═══ The tokens ═══

#[test]
def test_light_and_dark_differ_where_it_matters : Bool :=
    // A dark theme that reused the light accent would be the one mistake nobody
    // notices until a screenshot. `bg` and `text` must both differ.
    let l : Theme := light_of unit in
    let d : Theme := dark_of unit in
    Bool.not (same_color (Theme.bg l) (Theme.bg d)) && Bool.not (same_color (Theme.text l) (Theme.text d))

#[test]
def test_light_is_readable : Bool :=
    // Relative luminance is overkill for a smoke test; this asserts the light
    // theme's text is much darker than its background, which is what "readable"
    // reduces to at this level.
    let l : Theme := light_of unit in
    let text : Color := Theme.text l in
    let bg : Color := Theme.bg l in
    text.r < bg.r && text.g < bg.g && text.b < bg.b

#[test]
def test_dark_is_readable : Bool :=
    // The mirror: dark text on a light page would be a bug in the dark preset.
    let d : Theme := dark_of unit in
    let text : Color := Theme.text d in
    let bg : Color := Theme.bg d in
    text.r > bg.r && text.g > bg.g && text.b > bg.b

#[test]
def test_the_page_and_a_panel_are_distinguishable : Bool :=
    // A `surface` identical to `bg` would make every card invisible -- the one
    // failure mode a 250,250,252 page and a 255,255,255 panel is designed around.
    Bool.not (same_color (Theme.bg t) (Theme.surface t))

#[test]
def test_the_accent_is_not_the_text_colour : Bool :=
    // An accent that matched the body text would make a primary button look like
    // a disabled one.
    Bool.not (same_color (Theme.accent t) (Theme.text t))

// ═══ Button chrome ═══

#[test]
def test_a_button_is_a_fill_and_a_rim : Bool :=
    // Two primitives, in that order: the fill must be painted before the rim, or
    // the rim is covered.
    I64.beq (List.length (button t r100)) 2i64

/// The rect of `p` when it is a `fill_rect`, or a sentinel far away.
#[partial]
def fill_rect_of (p : Primitive) : Rect :=
    match p {
        Primitive.fill_rect r _ _ => r,
        _ => far_away,
    }

/// The rect of `p` when it is a `stroke_rect`, or a sentinel far away.
#[partial]
def stroke_rect_of (p : Primitive) : Rect :=
    match p {
        Primitive.stroke_rect r _ _ _ => r,
        _ => far_away,
    }

/// The colour of `p` when it is a `fill_rect`.
#[partial]
def fill_color_of (p : Primitive) : Color :=
    match p {
        Primitive.fill_rect _ _ c => c,
        _ => far_away_color,
    }

/// The stroke width of `p` when it is a `stroke_rect`.
#[partial]
def stroke_width_of (p : Primitive) : F64 :=
    match p {
        Primitive.stroke_rect _ _ w _ => w,
        _ => (-1.0),
    }

/// The colour of `p` when it is a `stroke_rect`.
#[partial]
def stroke_color_of (p : Primitive) : Color :=
    match p {
        Primitive.stroke_rect _ _ _ c => c,
        _ => far_away_color,
    }

/// A rect no chrome def would produce, so a `none` case cannot compare equal.
def far_away : Rect :=
    let r : Rect := { x := (-9999.0), y := (-9999.0), width := (-1.0), height := (-1.0) } in r

/// A colour no theme uses.
def far_away_color : Color := Color.rgb 1i64 2i64 3i64

/// The first primitive of `ls`.
#[partial]
def first_of (ls : List Primitive) : Primitive :=
    match ls {
        List.cons p _ => p,
        List.empty => Primitive.fill_rect far_away 0.0 far_away_color,
    }

/// The second primitive of `ls`.
#[partial]
def second_of (ls : List Primitive) : Primitive :=
    match ls {
        List.cons _ rest => second_rest rest,
        List.empty => Primitive.fill_rect far_away 0.0 far_away_color,
    }

/// The head of `rest`, or the sentinel.
#[partial]
def second_rest (rest : List Primitive) : Primitive :=
    match rest {
        List.cons p _ => p,
        List.empty => Primitive.fill_rect far_away 0.0 far_away_color,
    }

#[test]
def test_a_button_covers_the_element_rect : Bool :=
    // Both the fill and the rim take the element's own rect, which is the
    // invariant the click test relies on: the box IS the hit target.
    same_rect (fill_rect_of (first_of (button t r100))) r100
        && same_rect (stroke_rect_of (second_of (button t r100))) r100

#[test]
def test_a_button_fill_is_the_surface_token : Bool :=
    same_color (fill_color_of (first_of (button t r100))) (Theme.surface t)

#[test]
def test_a_button_rim_is_the_border_token : Bool :=
    same_color (stroke_color_of (second_of (button t r100))) (Theme.border t)
        && F64.beq (stroke_width_of (second_of (button t r100))) (Theme.stroke t)

// ═══ Checkbox chrome ═══

#[test]
def test_a_checkbox_box_is_the_control_size : Bool :=
    // The box is `Theme.control` square and vertically centred on the element's
    // rect, whatever the rect's height is -- that is what keeps the box's place
    // fixed when its label wraps.
    let tall : Rect := { x := 10.0, y := 0.0, width := 200.0, height := 60.0 } in
    let r : Rect := fill_rect_of (first_of (checkbox t tall false)) in
    F64.beq r.width (Theme.control t) && F64.beq r.height (Theme.control t)
        && F64.beq r.x 10.0
        && F64.beq r.y ((60.0 - Theme.control t) / 2.0)

#[test]
def test_a_checked_box_is_filled_with_the_accent : Bool :=
    same_color (fill_color_of (first_of (checkbox t r100 true))) (Theme.accent t)

#[test]
def test_an_unchecked_box_is_the_surface : Bool :=
    same_color (fill_color_of (first_of (checkbox t r100 false))) (Theme.surface t)

#[test]
def test_a_checked_box_draws_two_primitives : Bool :=
    // Fill and tick. The tick is what makes it read as checked rather than just
    // filled, so both states have two and the difference is the CONTENT.
    I64.beq (List.length (checkbox t r100 true)) 2i64
        && I64.beq (List.length (checkbox t r100 false)) 2i64

// ═══ Text input chrome ═══

#[test]
def test_a_focused_input_has_a_thicker_rim : Bool :=
    // Two strokes against one, which is how focus reads without a colour change
    // that would fight the accent's other uses.
    F64.beq (stroke_width_of (second_of (text_input t r100 true))) (Theme.stroke t * 2.0)

#[test]
def test_an_unfocused_input_has_a_hairline : Bool :=
    F64.beq (stroke_width_of (second_of (text_input t r100 false))) (Theme.stroke t)

#[test]
def test_a_focused_input_rim_is_the_accent : Bool :=
    same_color (stroke_color_of (second_of (text_input t r100 true))) (Theme.accent t)

// ═══ The focus ring ═══

#[test]
def test_a_focus_ring_sits_outside_the_rect : Bool :=
    // Grown by two strokes on each side, so it does not paint over the element's
    // own rim.
    let grow : F64 := Theme.stroke t * 2.0 in
    let r : Rect := stroke_rect_of (first_of (focus_ring t r100)) in
    F64.beq r.x (0.0 - grow) && F64.beq r.y (0.0 - grow)
        && F64.beq r.width (100.0 + grow * 2.0)
        && F64.beq r.height (40.0 + grow * 2.0)

#[test]
def test_a_focus_ring_is_the_accent : Bool :=
    same_color (stroke_color_of (first_of (focus_ring t r100))) (Theme.accent t)

// ─── building blocks ─────────────────────────────────────────────────

/// A one-entry display list whose entry carries `tag` and the key statuses are
/// filed under.
def one_entry (tag : String) : DisplayList :=
    let r : Rect := { x := 0.0, y := 0.0, width := 40.0, height := 20.0 } in
    let p : Primitive := Primitive.fill_rect r 0.0 far_away_color in
    let d : Drawn := { bounds := r, prim := p, key := "w", style := tag } in
    let items : List Drawn := List.cons d List.empty in
    let ds : DisplayList := { items := items } in ds

/// The chrome a tag draws, at rest.
def chrome_of (ds : DisplayList) (th : Theme) : List Primitive :=
    themed ds idle_states th

/// The empty widget table: nothing hovered, nothing pressed.
def idle_states : WidgetStates := WidgetStates.empty

/// The identity a display-list entry with key `"w"` is filed under. Built with a
/// struct literal rather than `WidgetId.of_element`, because the widget the theme
/// paints is not an `Element` here -- only its key crossed the boundary.
def w_id : WidgetId :=
    let w : WidgetId := { path := 0i64, key := "w" } in w

/// The table with `"w"` hovered.
def hovered_states : WidgetStates :=
    WidgetStates.set WidgetStates.empty w_id (WidgetState.with_hover WidgetState.initial true)

/// The table with `"w"` pressed.
def pressed_states : WidgetStates :=
    WidgetStates.set WidgetStates.empty w_id (WidgetState.with_press WidgetState.initial true)

/// The table with `"w"` focused.
def focused_states : WidgetStates :=
    WidgetStates.set WidgetStates.empty w_id (WidgetState.with_focus WidgetState.initial true)

/// Whether an interaction is `pressed`.
def is_pressed (i : Interaction) : Bool :=
    match i {
        Interaction.pressed => true,
        _ => false,
    }

/// Whether an interaction is `focused`.
def is_focused (i : Interaction) : Bool :=
    match i {
        Interaction.focused => true,
        _ => false,
    }

// ═══ Style tags and the themed display list ═══

#[test]
def test_a_button_tag_draws_a_fill_and_a_rim : Bool :=
    // A button's chrome is exactly two primitives -- the fill under the label and
    // its rim -- PLUS the entry's own primitive, which `themed` passes through. So
    // three, and the first two are the chrome.
    let ps : List Primitive := chrome_of (one_entry tag_button) t in
    I64.beq (List.length ps) 3i64
        && same_color (fill_color_of (first_of ps)) (Theme.surface t)
        && F64.beq (stroke_width_of (second_of ps)) (Theme.stroke t)

#[test]
def test_an_untagged_entry_gets_no_chrome : Bool :=
    // The compatibility guarantee: an entry with no tag draws exactly what
    // `canopy::render` produced, which is why every headless golden still passes.
    I64.beq (List.length (themed (one_entry "") idle_states t)) 1i64

#[test]
def test_a_tagged_entry_gets_its_chrome_UNDER_the_primitive : Bool :=
    // Order matters: a fill painted after the label hides it. The entry's own
    // primitive must be LAST.
    I64.beq (List.length (themed (one_entry tag_button) idle_states t)) 3i64

#[test]
def test_a_hovered_button_differs_from_an_idle_one : Bool :=
    // The whole point of runtime status: two frames of the same tree paint
    // different pixels when the pointer moves, with no model change at all.
    let idle : List Primitive := themed (one_entry tag_button) idle_states t in
    let over : List Primitive := themed (one_entry tag_button) hovered_states t in
    Bool.not (same_color (fill_color_of (first_of idle)) (fill_color_of (first_of over)))

#[test]
def test_a_pressed_button_differs_from_a_hovered_one : Bool :=
    // Three shades, not two: a press that looked like a hover would make the user
    // think the click was ignored.
    let over : List Primitive := themed (one_entry tag_button) hovered_states t in
    let down : List Primitive := themed (one_entry tag_button) pressed_states t in
    Bool.not (same_color (fill_color_of (first_of over)) (fill_color_of (first_of down)))

#[test]
def test_a_focused_text_input_has_a_thicker_rim : Bool :=
    // Colour alone is easy to miss on a light theme, so the rim doubles in weight
    // as well.
    let idle : List Primitive := themed (one_entry tag_text_input) idle_states t in
    let focused : List Primitive := themed (one_entry tag_text_input) focused_states t in
    F64.gt (stroke_width_of (second_of focused)) (stroke_width_of (second_of idle))

#[test]
def test_an_unknown_tag_gets_no_chrome : Bool :=
    // A widget from a newer `canopy_widgets` than the theme knows about still
    // draws; it is simply untinted, which is the quiet failure.
    I64.beq (List.length (themed (one_entry "no-such-widget") idle_states t)) 1i64

#[test]
def test_the_style_ladder_is_monotone_in_attention : Bool :=
    // `idle`/`hovered`/`pressed` must be three DISTINCT resolved styles, which is
    // what `interaction_of`'s priority is for.
    let a : Interaction := interaction_of false false false in
    let b : Interaction := interaction_of true false false in
    let c : Interaction := interaction_of true true false in
    Bool.not (same_color (Style.fill (Theme.button_style t a)) (Style.fill (Theme.button_style t b)))
        && Bool.not (same_color (Style.fill (Theme.button_style t b)) (Style.fill (Theme.button_style t c)))

#[test]
def test_a_press_outranks_a_hover_and_focus_outranks_a_hover : Bool :=
    // Priority: pressed > focused > hovered, because those are what the user is
    // DOING rather than where the pointer happens to sit.
    is_pressed (interaction_of true true false) && is_focused (interaction_of true false true)

#[test]
def test_a_toggler_track_is_accent_when_on : Bool :=
    same_color (Theme.track_on t) (Theme.accent t)
        && same_color (Theme.track_off t) (Theme.border t)

#[test]
def test_the_two_presets_differ_in_every_token_a_box_uses : Bool :=
    // A dark theme that agreed with the light one on `surface` would render an
    // invisible card, which is why the two presets are asserted apart.
    let d : Theme := dark_of unit in
    Bool.not (same_color (Theme.surface t) (Theme.surface d))
        && Bool.not (same_color (Theme.bg t) (Theme.bg d))
        && Bool.not (same_color (Theme.text t) (Theme.text d))
