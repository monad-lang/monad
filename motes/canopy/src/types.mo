/// Canopy's value types: colour, primitives, events, elements, subscriptions.
///
/// Nothing here knows about a window, a GPU, a font file or a clock. A shell
/// decodes platform input into `Event`, the renderer draws `Primitive`, and a
/// runtime diffs `Subscription`; the `Element` tree in between is pure data an
/// `update` can be tested against without any of them.
use canopy_layout {Align, Edges, Length, Point, Rect, Size}

// ═══ Colour and drawing ═══

/// An RGBA colour in the unit square. Fractional because a theme's tints are
/// derived by mixing, and a renderer's blending wants the fraction anyway; the
/// rasterizer converts to bytes once, at its own boundary.
pub struct Color {
    r : F64,
    g : F64,
    b : F64,
    a : F64,
}

/// An opaque colour from 0-255 components, the way CSS and a design tool spell
/// one. `Color.rgb 255 0 0` is red.
pub def Color.rgb (r : I64) (g : I64) (b : I64) : Color :=
    { r := I64.to_f64 r / 255.0,
        g := I64.to_f64 g / 255.0,
        b := I64.to_f64 b / 255.0,
        a := 1.0 }

/// Black, white and full transparency: the three a widget's default style
/// needs before a theme is applied.
pub def Color.black : Color := Color.rgb 0i64 0i64 0i64
pub def Color.white : Color := Color.rgb 255i64 255i64 255i64
pub def Color.transparent : Color := { r := 0.0, g := 0.0, b := 0.0, a := 0.0 }

/// The same colour at a different opacity, for a `disabled` or hover tint.
pub def Color.with_alpha (c : Color) (a : F64) : Color := { c with a := a }

/// A handle into whatever font store the shell owns. Opaque on purpose: the
/// pure layer never parses a font, it only names one, so `canopy_text` can own
/// `glyf`/`cmap`/`hmtx` without this mote depending on it.
///
/// A `struct` rather than a one-constructor `type`, per the style rule: it is
/// monomorphic with a named field, so `struct` is available and preferred.
pub struct FontId {
    id : I64,
}

/// One path segment. `PathCmd` mirrors what both a rasterizer and a GPU
/// tessellator want, so neither renderer has to re-derive curves from a
/// higher-level shape.
pub type PathCmd {
    move_to (p : Point),
    line_to (p : Point),
    quad_to (c : Point) (p : Point),
    cubic_to (c1 : Point) (c2 : Point) (p : Point),
    close,
}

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

// ═══ Elements ═══

/// The view tree. One closed ADT, the way Oak's `Oak.Node` and tui's `Widget`
/// are data: a widget with a new look is a function over these constructors,
/// not a trait implementation, so `Element Msg` stays inspectable by routing,
/// hit-testing and the headless harness.
///
/// `id` appears on the two constructors whose RUNTIME state has to survive a
/// re-render (`text_input`'s cursor, `scrollable`'s offset): the solver's path
/// hash moves when a sibling is inserted, an explicit id does not.
pub type Element (Msg : Type) {
    text (s : String) (px : F64) (c : Color),
    button (label : Element Msg) (on_press : Option Msg),
    checkbox (label : String) (checked : Bool) (on_toggle : Bool -> Msg),
    text_input (id : String) (value : String) (on_input : String -> Msg),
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
            Element.checkbox label checked (fn (b : Bool) => f (on_toggle b)),
        Element.text_input id value on_input =>
            Element.text_input id value (fn (s : String) => f (on_input s)),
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
    }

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
