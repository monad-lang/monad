/// The window loop.
///
/// This is `plans/library-ideas/canopy.md` §4's turn. The plan described it as
/// a `Shell` record of functions (`size`, `wait`, `present`) so a second
/// platform could plug in; with exactly one platform, a record holding one
/// instantiation would be a record to satisfy a diagram, so the three
/// functions are called directly and a web or GL shell that needs the seam can
/// introduce it.
///
/// ## The turn
///
/// 1. **Check the clock**, if `quit_after_ms` is non-zero. A windowed program
///    in CI has to exit on its own, so the loop carries a deadline.
/// 2. **Wait.** `SDL_WaitEventTimeout 16` blocks until an event arrives or a
///    frame elapses, so an idle window costs one wakeup per frame rather than
///    a spin.
/// 3. **Translate and route.** `shell.to_canopy` turns SDL's event into
///    Canopy's, and `Frame.route` turns that plus the current rect list into
///    at most one `Msg`. A `Tab` moves the focused index, which is the one
///    piece of state the framework owns rather than the app.
/// 4. **Update**, then **redraw only if a message arrived.** Laying out and
///    drawing are pure; painting and presenting are the two `IO` steps.
/// 5. **Loop** until `close_requested` or the deadline.
///
/// ## What is deliberately missing
///
/// Subscriptions and timers, `after_render` commands, and a second window --
/// Phases 6 and 9. `update` returns a bare model rather than a
/// `Pair S (Command ...)` because this loop has no `Host` to perform a command
/// with; a caller that needs effects runs them inside `update`.
use canopy::headless {Frame, layout_frame}
use canopy::types {Element, Event}
use canopy_layout {Size}
use canopy {scale_prims}
use canopy_layout {Rect, TextMetrics}
use canopy_paint {Color}
use canopy_raster {Canvas, Canvas.new, Canvas.width}
use lib::shell {Painted, area_of, frame_of, paint, pixels_of, show, to_canopy}
use sdl3 {
    SdlError, SdlError.message, SdlEvent, Window, last_error, close, init, present, ticks,
    wait, Window.close, Window.create, Window.height, Window.pixel_density,
    Window.renderer_name, Window.resize, Window.width,
}
use std::io {IO.println}

/// What a run ended with: how many frames it drew, and why it stopped.
pub struct Outcome {
    frames : I64,
    stopped_by : String,
}

/// `Outcome` is `Copy`: both fields are (`I64` and `String`, an immutable
/// pointer), so a caller may read `frames` and `stopped_by` without the
/// affine rule turning that into a borrow error. Written by hand rather than
/// derived -- `#[derive Copy]` needs `std`, and this mote is compiled-only.
pub instance Copy Outcome {
    def copy (o : Outcome) : Pair Outcome Outcome := Pair.pair o o
}

pub def Outcome.frames (o : Outcome) : I64 := o.frames
pub def Outcome.stopped_by (o : Outcome) : String := o.stopped_by

/// `"7 frames, stopped by quit_after_ms"` -- the one-line summary a caller
/// prints.
///
/// A method on `Outcome` rather than two accessor calls at every call site,
/// because `Outcome` is not `Copy` under the affine rule for a VALUE use (the
/// instance exists, but an unannotated binder reading two fields is still two
/// uses), and reading both fields inside this def's own `do` block is one use
/// per binder.
pub def Outcome.summary (o : Outcome) : String :=
    summary_of (Outcome.frames o) (Outcome.stopped_by o)

/// The summary line, from the two numbers it names.
def summary_of (frames : I64) (why : String) : String :=
    String.concat (I64.to_string frames) (String.concat " frames, stopped by " why)

/// The loop's state: the model, the focus, the canvas and its pixel size.
///
/// A single-constructor `type` rather than a `struct`, because a parameterized
/// struct does not parse (`canopy/src/headless.mo` records the same constraint
/// for `Frame`/`Runtime`/`Step`).
pub type Shell (S : Type) {
    shell (model : S) (focused : I64) (canvas : Canvas) (width : I64) (height : I64),
}

pub def Shell.model (s : Shell S) : S :=
    shell_model_walk s

/// The model, via a one-field pattern.
///
/// The four-wildcard form (`Shell.shell m _ _ _ _`) is what the style ratchet's
/// `wide_positional_pattern_2plus_wildcards` counts, so this names the constructor
/// and binds only what it needs -- which it must anyway, since `Canvas` is linear
/// and discarding it in a match is exactly the shape that rule is about.
#[partial]
def shell_model_walk {S : Type} (s : Shell S) : S :=
    match s {
        Shell.shell m _ _ _ _ => m,
    }

/// The focused index.
#[partial]
pub def Shell.focused (s : Shell S) : I64 :=
    match s {
        Shell.shell _ f _ _ _ => f,
    }

/// The canvas `s` paints into.
#[partial]
pub def Shell.canvas (s : Shell S) : Canvas :=
    match s {
        Shell.shell _ _ c _ _ => c,
    }

/// `s` with a new model and focus; everything else unchanged. (`with` is a
/// reserved keyword, hence the name.)
pub def Shell.advance_to (s : Shell S) (model : S) (focused : I64) : Shell S :=
    match s {
        Shell.shell _ _ c w h => Shell.shell model focused c w h,
    }

/// `s` with a new frame buffer and its pixel size: what a resize installs.
///
/// A field pattern rather than the positional form its sibling accessors use: `Shell`'s
/// fields are named, so naming the two this keeps is what style rule 2 asks for, and it
/// is not a four-wildcard pattern.
pub def Shell.with_canvas (s : Shell S) (canvas : Canvas) (width : I64) (height : I64)
    : Shell S :=
    match s {
        Shell.shell { model, focused, .. } => Shell.shell model focused canvas width height,
    }

/// The element tree this model wants on screen.
def view_of {S : Type} {Msg : Type} (s : Shell S) (view : S -> Element Msg) : Element Msg :=
    view (Shell.model s)

/// Whether the deadline has passed. `0` means "no deadline".
def time_is_up (quit_after_ms : I64) (started : I64) : Bool :=
    Bool.not (I64.beq quit_after_ms 0i64) && I64.gt (I64.sub (ticks unit) started) quit_after_ms

/// `update` applied to `msg`, or the model unchanged for `none`.
def after {S : Type} {Msg : Type} (update : (S -> Msg -> S)) (model : S) (msg : Option Msg) : S :=
    match msg {
        Option.none => model,
        Option.some x => update model x,
    }

/// Whether a `Tab` press moves focus forward. Only an un-repeated `Tab`
/// matters; every other event leaves the direction at `true`, which `Frame.tab`
/// ignores anyway for a non-Tab event.
def tab_forward (ev : Event) : Bool :=
    match ev {
        Event.key_down key mods rep =>
            if String.beq key "Tab" && Bool.not rep
            then Bool.not mods.shift
            else true,
        _ => true,
    }

/// Lay out, paint and present the current model.
def draw_and_show {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color) (s : Shell S) (view : (S -> Element Msg)) : IO Unit := do {
    let area : Rect := area_of w;
    let parts : Painted := frame_of m (view_of s view) area;
    let scale : F64 :=
        if F64.gt area.width 0.0
        then I64.to_f64 (Canvas.width (Shell.canvas s)) / area.width
        else 1.0;
    paint (Shell.canvas s) (scale_prims (Painted.prims parts) scale) background;
    let _ <- show w (Shell.canvas s);
    IO.pure unit
}

/// Run `update`/`view` in a window until the user closes it or `quit_after_ms`
/// elapses (`0` means "never").
///
/// `Result` rather than a bare value because opening a window really can fail
/// -- no display, a missing driver -- and SDL's own message is the useful
/// thing to hand back.
pub def run {S : Type} {Msg : Type} (title : String) (width : I64) (height : I64) (m : TextMetrics)
    (background : Color) (init_model : S) (update : (S -> Msg -> S)) (view : (S -> Element Msg))
    (quit_after_ms : I64) : IO (Result String Outcome) := do {
    let inited <- init unit;
    match inited.ok {
        false => init_failed unit,
        true => start_loop title width height m background init_model update view quit_after_ms,
    }
}

def init_failed (u : Unit) : IO (Result String Outcome) := do {
    let msg <- last_error unit;
    IO.pure (Result.err (String.concat "SDL_Init failed: " msg))
}

def start_loop {S : Type} {Msg : Type} (title : String) (width : I64) (height : I64) (m : TextMetrics)
    (background : Color) (init_model : S) (update : (S -> Msg -> S)) (view : S -> Element Msg)
    (quit_after_ms : I64) : IO (Result String Outcome) := do {
    let opened <- Window.create title width height;
    match opened {
        Result.err e => window_failed e,
        Result.ok w => open_shell w m background init_model update view quit_after_ms,
    }
}

def window_failed (e : SdlError) : IO (Result String Outcome) :=
    IO.pure (Result.err (String.concat "SDL_CreateWindow failed: " (SdlError.message e)))

def open_shell {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color)
    (init_model : S) (update : (S -> Msg -> S)) (view : S -> Element Msg)
    (quit_after_ms : I64) : IO (Result String Outcome) := do {
    let name <- Window.renderer_name w;
    IO.println (String.concat "canopy: renderer " name);
    let pw : I64 := pixels_of (Window.width w) w;
    let ph : I64 := pixels_of (Window.height w) w;
    let canvas <- Canvas.new pw ph;
    let s : Shell S := Shell.shell init_model (-1i64) canvas pw ph;
    draw_and_show w m background s view;
    // The first frame is already on screen, so the count starts at 1: a run
    // that only ever draws its opening frame reports 1, not 0.
    loop w m background s update view quit_after_ms 1i64 (ticks unit)
}

/// One turn: check the deadline, then wait for something.
#[terminating]
def loop {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color)
    (s : Shell S) (update : (S -> Msg -> S)) (view : S -> Element Msg)
    (quit_after_ms : I64) (frames : I64) (started : I64) : IO (Result String Outcome) :=
    match time_is_up quit_after_ms started {
        true => finish w frames "quit_after_ms",
        false => await w m background s update view quit_after_ms frames started,
    }

#[terminating]
def await {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color)
    (s : Shell S) (update : (S -> Msg -> S)) (view : S -> Element Msg)
    (quit_after_ms : I64) (frames : I64) (started : I64) : IO (Result String Outcome) := do {
    let ev <- wait 16i64;
    match ev {
        Option.none => loop w m background s update view quit_after_ms frames started,
        Option.some raw => handle w m background s update view quit_after_ms frames started raw,
    }
}

/// Translate one SDL event, then either stop or route it.
#[terminating]
def handle {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color)
    (s : Shell S) (update : (S -> Msg -> S)) (view : S -> Element Msg)
    (quit_after_ms : I64) (frames : I64) (started : I64) (raw : SdlEvent)
    : IO (Result String Outcome) :=
    match to_canopy w raw {
        Option.none => loop w m background s update view quit_after_ms frames started,
        Option.some ev => dispatch w m background s update view quit_after_ms frames started ev,
    }

/// Stop on a close request, resize the window and its frame buffer, or route
/// anything else.
#[terminating]
def dispatch {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color)
    (s : Shell S) (update : (S -> Msg -> S)) (view : S -> Element Msg)
    (quit_after_ms : I64) (frames : I64) (started : I64) (ev : Event) : IO (Result String Outcome) :=
    match ev {
        Event.close_requested => finish w frames "close_requested",
        Event.resized size _ => resize w m background s update view quit_after_ms frames started size,
        _ => apply_event w m background s update view quit_after_ms frames started ev,
    }

/// The window's LOGICAL extent was `size`: rebuild the texture at the new
/// pixel extent, allocate a frame buffer to match, and present a fresh frame.
///
/// An unrecoverable texture means the window is gone, so a failure to resize
/// ends the run rather than drawing into a buffer the texture cannot hold --
/// which would present a cropped, sheared frame with no error at all.
#[terminating]
def resize {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color)
    (s : Shell S) (update : (S -> Msg -> S)) (view : S -> Element Msg)
    (quit_after_ms : I64) (frames : I64) (started : I64) (size : Size)
    : IO (Result String Outcome) := do {
    let lw : I64 := F64.to_i64 size.width;
    let lh : I64 := F64.to_i64 size.height;
    let resized <- Window.resize w lw lh;
    match resized {
        Result.err _ => finish w frames "resize_failed",
        Result.ok w2 => do {
            let canvas <- Canvas.new (pixels_of lw w2) (pixels_of lh w2);
            let s2 : Shell S := Shell.with_canvas s canvas (pixels_of lw w2) (pixels_of lh w2);
            draw_and_show w2 m background s2 view;
            loop w2 m background s2 update view quit_after_ms (I64.add frames 1i64) started
        },
    }
}

/// Route an event against the current frame and fold what came out.
///
/// The frame is laid out here rather than cached on `Shell`: a layout pass is
/// cheap next to a `SDL_WaitEventTimeout`, and caching would mean invalidating
/// on every model change and every resize. Moving it would be a measured
/// optimization, not a guess.
#[terminating]
def apply_event {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color)
    (s : Shell S) (update : (S -> Msg -> S)) (view : S -> Element Msg)
    (quit_after_ms : I64) (frames : I64) (started : I64) (ev : Event)
    : IO (Result String Outcome) := do {
    let f : Frame Msg := layout_frame m (view_of s view) (area_of w);
    let msg : Option Msg := Frame.route f ev;
    let focused : I64 := Frame.tab f (Shell.focused s) (tab_forward ev);
    let next : Shell S := Shell.advance_to s (after update (Shell.model s) msg) focused;
    redraw_if w m background next update view quit_after_ms frames started msg
}

/// Redraw when a message arrived, then keep looping.
///
/// "A message arrived" rather than "the model changed": comparing whole models
/// would need `[BEq S]`, and for a `Msg`-driven app the two coincide except for
/// a message that leaves the model alone -- which costs one redundant frame,
/// the cheap direction to be wrong in.
#[terminating]
def redraw_if {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color)
    (next : Shell S) (update : (S -> Msg -> S)) (view : S -> Element Msg)
    (quit_after_ms : I64) (frames : I64) (started : I64) (msg : Option Msg)
    : IO (Result String Outcome) :=
    match msg {
        Option.none => loop w m background next update view quit_after_ms frames started,
        Option.some _ => do {
            draw_and_show w m background next view;
            loop w m background next update view quit_after_ms (I64.add frames 1i64) started
        },
    }

/// Present one last time, close the window and the library, and report.
def finish (w : Window) (frames : I64) (why : String) : IO (Result String Outcome) := do {
    let _ <- present w;
    Window.close w;
    close unit;
    IO.pure (Result.ok (Outcome.mk frames why))
}
