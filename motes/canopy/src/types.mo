/// Canopy's value types: colour, primitives, events, elements, subscriptions.
///
/// Nothing here knows about a window, a GPU, a font file or a clock. A shell
/// decodes platform input into `Event`, the renderer draws `Primitive`, and a
/// runtime diffs `Subscription`; the `Element` tree in between is pure data an
/// `update` can be tested against without any of them.
use canopy_layout {Align, Axis, Edges, Length, Point, Rect, Size}
use canopy_paint {Color, PathCmd}

// ═══ Colour and drawing ═══
//
// `Color` and `PathCmd` come from `canopy_paint` rather than being declared
// here: `canopy_text` turns a glyph outline into the same `PathCmd` list, and a
// second, structurally identical type would make every glyph path need a
// conversion. `canopy` re-exports them (`lib.mo`), so an app writes
// `Color.rgb` with `use canopy` alone.

/// A handle into whatever font store the shell owns. Opaque on purpose: the
/// pure layer never parses a font, it only names one, so `canopy_text` can own
/// `glyf`/`cmap`/`hmtx` without this mote depending on it.
///
/// A `struct` rather than a one-constructor `type`, per the style rule: it is
/// monomorphic with a named field, so `struct` is available and preferred.
pub struct FontId {
    id : I64,
}

/// A `FontId` naming `id`. `canopy_raster` builds one when a shell hands it a font,
/// and the accessor is what lets it match the id without a field projection from
/// another mote.
pub def FontId.of_id (id : I64) : FontId :=
    let f : FontId := { id := id } in f

/// The id a `FontId` names.
pub def FontId.id_of (f : FontId) : I64 := f.id

/// One drawing instruction. A renderer consumes a `List Primitive` in order;
/// `push_clip`/`pop_clip` nest, and `translate` carries its own body rather
/// than mutating a global transform, so a primitive list is a pure value with
/// no ambient state to get out of step.
pub type Primitive {
    fill_rect (r : Rect) (radius : F64) (c : Color),
    stroke_rect (r : Rect) (radius : F64) (width : F64) (c : Color),
    fill_path (cmds : List PathCmd) (c : Color),
    text_run (origin : Point) (font : FontId) (px : F64) (s : String) (c : Color),
    image (r : Rect) (handle : I64),
    /// Begin a clip region. Every later primitive is clipped to `r` until the
    /// matching `pop_clip`.
    push_clip (r : Rect),
    pop_clip,
    /// Draw `body` offset by `(dx, dy)`. Self-contained, so a widget can emit
    /// one without knowing where its parent put it.
    translate (dx : F64) (dy : F64) (body : List Primitive),
}

/// `p` moved by `(dx, dy)`, in every form: a canvas closure returns primitives
/// in its own box, and a scroll region offsets a whole subtree, so the display
/// list normalizes both to absolute coordinates before a renderer sees them.
pub def Primitive.offset (p : Primitive) (dx : F64) (dy : F64) : Primitive :=
    match p {
        Primitive.fill_rect r radius c =>
            Primitive.fill_rect (Rect.offset r dx dy) radius c,
        Primitive.stroke_rect r radius w c =>
            Primitive.stroke_rect (Rect.offset r dx dy) radius w c,
        Primitive.fill_path cmds c =>
            Primitive.fill_path (List.map (fn (cmd : PathCmd) => shift_cmd cmd dx dy) cmds) c,
        Primitive.text_run o f px s c =>
            Primitive.text_run (offset_point o dx dy) f px s c,
        Primitive.image r handle => Primitive.image (Rect.offset r dx dy) handle,
        Primitive.push_clip r => Primitive.push_clip (Rect.offset r dx dy),
        Primitive.pop_clip => Primitive.pop_clip,
        // A translation's body is already relative to the translation; moving the
        // translation moves the body.
        Primitive.translate ddx ddy body => Primitive.translate (dx + ddx) (dy + ddy) body,
    }

pub def offset_point (p : Point) (dx : F64) (dy : F64) : Point :=
    let q : Point := { x := p.x + dx, y := p.y + dy } in q

def shift_cmd (cmd : PathCmd) (dx : F64) (dy : F64) : PathCmd :=
    match cmd {
        PathCmd.move_to p => PathCmd.move_to (offset_point p dx dy),
        PathCmd.line_to p => PathCmd.line_to (offset_point p dx dy),
        PathCmd.quad_to c p =>
            PathCmd.quad_to (offset_point c dx dy) (offset_point p dx dy),
        PathCmd.cubic_to c1 c2 p =>
            PathCmd.cubic_to (offset_point c1 dx dy) (offset_point c2 dx dy)
                (offset_point p dx dy),
        PathCmd.close => PathCmd.close,
    }

// ═══ Events ═══

pub type MouseButton {
    left,
    middle,
    right,
}

/// Keyboard modifiers at the moment of the event. `logo` is Cmd on macOS and
/// the Windows/Super key elsewhere, which is what a "primary shortcut" test
/// wants.
pub struct Modifiers {
    shift : Bool,
    ctrl : Bool,
    alt : Bool,
    logo : Bool,
}

pub def Modifiers.none : Modifiers :=
    { shift := false, ctrl := false, alt := false, logo := false }

/// Whether the platform's primary shortcut modifier is held (Cmd on macOS,
/// Ctrl elsewhere). A shell that knows its platform sets `logo` accordingly, so
/// this stays a pure predicate.
pub def Modifiers.primary (m : Modifiers) : Bool := m.logo

/// Everything a shell can hand the runtime. Deliberately closed: a platform
/// that has an event this type cannot express decodes it into the closest one,
/// which keeps every widget's handler set exhaustive.
pub type Event {
    cursor_moved (p : Point),
    mouse_down (button : MouseButton) (p : Point),
    mouse_up (button : MouseButton) (p : Point),
    wheel (dx : F64) (dy : F64),
    /// `key` is the portable name (`"Enter"`, `"Tab"`, `"a"`), not a platform
    /// keycode; the shell translates. `repeat` is the OS auto-repeat flag, which
    /// a text field uses to allow held-backspace to delete repeatedly while a
    /// command handler ignores it.
    key_down (key : String) (mods : Modifiers) (repeat : Bool),
    key_up (key : String) (mods : Modifiers),
    /// Committed text from the platform's input method, already composed.
    text_input (text : String),
    /// Clipboard text to insert at the focused field's caret, replacing any
    /// selection.
    ///
    /// A separate constructor from `text_input` even though the EDIT is the same,
    /// because the two differ in provenance and a shell has to be able to tell
    /// them apart: a paste is a shortcut the app may want to observe (an editor
    /// records "pasted" in its undo stack), and an IME commit is not. The router
    /// treats them identically today; keeping them distinct is what lets it stop.
    paste (text : String),
    /// The platform asked to COPY the current selection (Cmd/Ctrl-C, a context
    /// menu, a browser `copy` event).
    ///
    /// The router answers with the text on `Routed.clipboard`; putting it on the
    /// system clipboard is the shell's job, because that is an effect and this
    /// type is the pure layer's vocabulary. A shell that gets a `key_down "c"
    /// (primary)` can either translate it to this constructor or let the router
    /// recognise the key itself -- both spellings exist because a browser sends a
    /// `copy` event and SDL does not.
    copy,
    /// The platform asked to CUT: copy the selection, then delete it.
    cut,
    /// The surface changed size. `scale` is the device-pixel ratio, so a
    /// renderer can pick a different glyph size without the app knowing.
    resized (s : Size) (scale : F64),
    focus_gained,
    focus_lost,
    close_requested,
}

/// The point an event happened at, if it was a pointer event. This is what
/// hit-testing needs, and having it as one function keeps routing from
/// re-matching the whole event set.
pub def Event.pointer (e : Event) : Option Point :=
    match e {
        Event.cursor_moved p => Option.some p,
        Event.mouse_down _ p => Option.some p,
        Event.mouse_up _ p => Option.some p,
        _ => Option.none,
    }

/// The three colours a slider draws with. A slider's track, filled portion and
/// knob are values the theme owns, but the core draws the geometry (the fraction
/// is a value only the core knows).
pub struct SliderColors {
    track : Color,
    fill : Color,
    knob : Color,
}

pub def SliderColors.of (track : Color) (fill : Color) (knob : Color) : SliderColors :=
    { track := track, fill := fill, knob := knob }

pub def SliderColors.track (c : SliderColors) : Color := c.track
pub def SliderColors.fill (c : SliderColors) : Color := c.fill
pub def SliderColors.knob (c : SliderColors) : Color := c.knob

/// A neutral slider, for a caller with no theme.
pub def SliderColors.mono : SliderColors :=
    let t : SliderColors :=
        { track := Color.rgb 200i64 200i64 208i64,
            fill := Color.rgb 70i64 74i64 86i64,
            knob := Color.rgb 70i64 74i64 86i64 } in
    t

// ═══ Elements ═══

/// The view tree. One closed ADT, the way Oak's `Oak.Node` and tui's `Widget`
/// are data: a widget with a new look is a function over these constructors,
/// not a trait implementation, so `Element Msg` stays inspectable by routing,
/// hit-testing and the headless harness.
///
/// `id` appears on the constructors whose RUNTIME state has to survive a
/// re-render (`text_input`'s cursor, `scrollable`'s offset, a `splitter`'s
/// position): the solver's path hash moves when a sibling is inserted, an
/// explicit id does not.
pub type Element (Msg : Type) {
    text (s : String) (px : F64) (c : Color),
    button (label : Element Msg) (on_press : Option Msg),
    checkbox (label : Element Msg) (checked : Bool) (on_toggle : Bool -> Msg),
    text_input (id : String) (value : String) (px : F64) (ink : Color)
        (on_input : String -> Msg),
    row (spacing : F64) (align : Align) (children : List (Element Msg)),
    column (spacing : F64) (align : Align) (children : List (Element Msg)),
    /// One child with insets and explicit sizing. `shrink`/`fill` come from
    /// `canopy_layout`'s `Length`, so a `container` is where an app states its
    /// flex intent.
    container (padding : Edges) (width : Length) (height : Length) (child : Element Msg),
    /// Children on top of each other, the first at the bottom.
    stack (layers : List (Element Msg)),
    scrollable (id : String) (child : Element Msg),
    /// A leaf that draws itself: `draw` is handed the space it was given and
    /// returns primitives in that box's coordinates.
    canvas (width : Length) (height : Length) (draw : Size -> List Primitive),
    /// A child whose runtime state follows the KEY rather than the position, so
    /// reordering a list does not reset a text field.
    keyed (key : String) (child : Element Msg),
    /// A continuous value picked by dragging along an axis. A separate constructor
    /// rather than a `canvas` because the pointer position has to become a value:
    /// the runtime needs to know the track's length and the value's range, and a
    /// `canvas` reports nothing.
    slider (id : String) (value : F64) (min : F64) (max : F64)
        (colors : SliderColors) (on_change : F64 -> Msg),
    /// Two panes with a grip between them that the user drags -- or nudges with an
    /// arrow key -- to move the split.
    ///
    /// `first` takes exactly `size` MAIN-axis units measured from the element's near
    /// edge and `second` takes whatever is left; `grip` is the separator's thickness,
    /// drawn in the gap between them. `axis` is the direction the panes are laid out
    /// in, so a `vertical` splitter sizes `first`'s HEIGHT and reads pointer Y.
    /// `step` is how far one arrow-key press moves the split, and `on_move` reports a
    /// new `size`.
    ///
    /// `on_move` is not decoration: the size the layout uses comes from the MODEL, so
    /// a drag that only changed runtime state would move the grip without moving the
    /// panes. Unlike a `scrollable`'s offset, a split is part of what the app is
    /// showing -- an editor saves its pane widths -- so the drag reports it and the
    /// app decides.
    ///
    /// A constructor rather than a `row` of a `container` and a `slider`, because the
    /// gesture is not a slider's: a slider maps the pointer across ITS OWN track,
    /// while a grip's pointer maps across the WHOLE box, since the thing being sized
    /// is the sibling. And not a `canvas` grip either: `reacts`/`interactive` are
    /// keyed on element constructors, so only a real one can be hovered, pressed,
    /// dragged and focused. `canopy::event`'s `splitter_at`/`splitter_max` are the
    /// whole arithmetic, and they are pure so a test can pin them with no window.
    splitter (id : String) (axis : Axis) (size : F64) (grip : F64) (step : F64)
        (on_move : F64 -> Msg) (first : Element Msg) (second : Element Msg),
    /// A decoded image, drawn into the box this element is given.
    ///
    /// `handle` names an image in the RENDERER's store (`canopy_raster`'s
    /// `ImageStore`), not the pixels themselves: a display list is a pure value that
    /// gets copied, diffed and compared, and putting a pixel block inside one would
    /// make `damage` compare megabytes per entry. A handle the renderer does not know
    /// -- a view whose file has not loaded yet -- draws the placeholder block, so a
    /// missing image is visible rather than invisible.
    ///
    /// `width`/`height` are `Length`s for the same reason a `container`'s are: an icon
    /// wants `fixed`, a banner wants `fill`, and the renderer scales to whatever the
    /// solver decided.
    image (width : Length) (height : Length) (handle : I64),
    /// A child tagged with what it IS, for a theme to paint. The tag is opaque to
    /// `canopy` -- `"button"`, `"card"`, `"toggler"` are `canopy_widgets`''
    /// vocabulary, not the core's -- and it is carried onto every display-list
    /// entry the child produces so a theme can match an entry it wants to
    /// decorate without index arithmetic.
    ///
    /// This is the alternative to naming widgets by their position in the
    /// pre-order walk (`canopy_theme`'s original `Specs`), which broke the moment
    /// a sibling was inserted. A *tag* is stable under reordering for the same
    /// reason a key is.
    styled (kind : String) (child : Element Msg),
}

/// Rewrite every message-producing position, so a component can be embedded in
/// a parent with a different `Msg`. The same operation as `Oak.Node.map`.
///
/// A `canvas`'s `draw` and a `text`'s string are untouched: neither produces a
/// message. That is what makes this total rather than best-effort, and it is
/// why the mapping function is the only argument.
#[terminating]
pub def Element.map {A : Type} {B : Type} (f : A -> B) (e : Element A) : Element B :=
    match e {
        Element.text s px c => Element.text s px c,
        Element.button label on_press =>
            Element.button (Element.map f label) (Option.map f on_press),
        Element.checkbox label checked on_toggle =>
            Element.checkbox (Element.map f label) checked (fn (b : Bool) => f (on_toggle b)),
        Element.text_input id value px ink on_input =>
            Element.text_input id value px ink (fn (s : String) => f (on_input s)),
        Element.row spacing align children =>
            Element.row spacing align (List.map (Element.map f) children),
        Element.column spacing align children =>
            Element.column spacing align (List.map (Element.map f) children),
        Element.container padding width height child =>
            Element.container padding width height (Element.map f child),
        Element.stack layers => Element.stack (List.map (Element.map f) layers),
        Element.scrollable id child => Element.scrollable id (Element.map f child),
        Element.canvas width height draw => Element.canvas width height draw,
        Element.keyed key child => Element.keyed key (Element.map f child),
        Element.slider id value lo hi colors on_change =>
            Element.slider id value lo hi colors (fn (v : F64) => f (on_change v)),
        Element.splitter id axis size grip step on_move first second =>
            Element.splitter id axis size grip step (fn (v : F64) => f (on_move v))
                (Element.map f first) (Element.map f second),
        Element.image width height handle => Element.image width height handle,
        Element.styled kind child => Element.styled kind (Element.map f child),
    }

/// The stable key of an element, as an integer a runtime can index widget state
/// by: its explicit `id`/`key` when it has one, `""` otherwise.
///
/// This lives here rather than in `route.mo` because `render.mo` needs it too:
/// a display-list entry carries its element's key so the damage diff can
/// recognise an entry that MOVED rather than redrawing everything below it, and
/// `render.mo` cannot import from `route.mo` (which imports `elements` from
/// `render.mo`).
///
/// `""` is not a "no key" sentinel so much as the one key every anonymous widget
/// shares: a `container`, a `button`, a `canvas` and a bare `text` are unnamed,
/// so the runtime falls back to matching them by position. Two anonymous
/// widgets therefore get the same widget-state slot, which is the documented
/// consequence of an unnamed widget and exactly why `Element` carries an
/// explicit `id`/`key` for the cases that matter.
pub def Element.key (e : Element Msg) : String :=
    match e {
        Element.text_input id value px ink on_input => id,
        Element.scrollable sid child => sid,
        Element.keyed key child => key,
        Element.slider id value lo hi colors on_change => id,
        Element.splitter id axis size grip step on_move first second => id,
        _ => "",
    }

/// The style tag this element carries, or `""` for an untagged one. Only
/// `Element.styled` sets one; `render.mo` propagates the innermost enclosing tag
/// onto the display-list entries below it.
pub def Element.style (e : Element Msg) : String :=
    match e {
        Element.styled kind child => kind,
        _ => "",
    }

/// Whether this element's display-list entry is matched by KEY rather than by
/// position. Every element with a non-empty key is; everything anonymous is not.
pub def Element.is_keyed (e : Element Msg) : Bool :=
    Bool.not (String.is_empty (Element.key e))

/// An element key as an integer the runtime can index widget state by.
///
/// `String.hash` is the standard library's own hash, so this agrees with every
/// other user of it; the plan's FNV-1a sketch was a stand-in written before that
/// existed.
pub def key_hash (s : String) : I64 := U64.to_i64 (String.hash s)

// ═══ Subscriptions ═══

/// What the runtime should keep running as a function of the model. Declared,
/// not performed: the runtime keys each by what it watches and diffs the new
/// list against the old, which is Oak's `apply_subs` scheme.
pub type Subscription (Msg : Type) {
    /// A message every `ms` milliseconds.
    every (ms : I64) (tick : Msg),
    /// One message per frame, carrying the frame's timestamp in milliseconds.
    animation_frame (on_frame : I64 -> Msg),
    /// Every platform event, when `filter` accepts it.
    events (filter : Event -> Option Msg),
}

/// Rewrite a subscription's messages, the companion to `Element.map`.
pub def Subscription.map {A : Type} {B : Type} (f : A -> B) (s : Subscription A)
    : Subscription B :=
    match s {
        Subscription.every ms tick => Subscription.every ms (f tick),
        Subscription.animation_frame on_frame =>
            Subscription.animation_frame (fn (t : I64) => f (on_frame t)),
        Subscription.events filter =>
            Subscription.events (fn (e : Event) => Option.map f (filter e)),
    }
