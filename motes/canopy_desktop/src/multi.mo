/// Several windows, one process: a registry of open windows drained from one event
/// stream, with each event routed by the window id it carries.
///
/// ## Why this is a separate module
///
/// `desktop.mo`'s `run` is the SINGLE-window loop, and it is the one every gate and
/// example exercises. Rather than rewrite it into a shape that also happens to handle
/// one window, multi-window lives here and `desktop.run` stays the loop it was: a second
/// window is an addition, not a refactor of the thing under test.
///
/// The capability this exercises was recorded as IMPOSSIBLE for four phases --
/// "`sdl3`'s offscreen driver presents one". `scripts/check-canopy-windows.sh` proves
/// that wrong, and this module is the framework side of that proof.
///
/// ## The shape, and its deliberate limit
///
/// One `SDL_WaitEventTimeout` stream, demultiplexed by `SdlEvent.window_of_event` (the
/// `windowID` at byte 16 of every `SDL_Event`). Every window draws the SAME `Element`
/// tree from the SAME model: what differs per window is geometry, which is per-window
/// state, not per-window models.
///
/// That is a limit worth naming rather than papering over: this is one app in two
/// windows, not two apps. Two INDEPENDENT models would need `S` keyed by window, which
/// is an app-level decision rather than a framework one, and nothing here forecloses it
/// -- `Registry` is already a list, so a per-window model is a field away.
///
/// ## Closing
///
/// A window's close request removes THAT window, and the run ends when the last one
/// goes -- so the app survives one of two windows closing, which a single-window loop
/// cannot express at all. A process-level `SDL_EVENT_QUIT` (window id `0`) closes every
/// window, because that event names none.
use canopy::headless {Frame, layout_frame}
use canopy::types {Element, Event, Primitive}
use canopy_layout {Rect, Size, TextMetrics}
use canopy_paint {Color}
use canopy {Drawn, Drawn.prim, scale_prims}
use canopy_raster {Canvas, Canvas.clear, Canvas.width, Canvas.height, State, draw_with}
use sdl3::event {SdlEvent, SdlEvent.window_of_event}
use sdl3 {
    SdlError, SdlEvent, Window, Window.close, Window.create, Window.height, Window.id,
    Window.width, close, init, ticks, wait,
}
use lib::shell {area_of, pixels_of, show, to_canopy}
use lib::desktop {Outcome}

/// One open window and the model it draws.
///
/// A single-constructor `type` rather than a `struct`, because it is parameterized and a
/// parameterized struct does not parse (`desktop.mo`'s `Shell` records the same
/// constraint).
pub type Live (S : Type) {
    live (window : Window) (model : S) (focused : I64) (frames : I64),
}

/// The registry as a plain `List (Live S)`.
///
/// A bespoke inductive would only mean re-deriving every traversal (and paying the style
/// ratchet a wide-pattern row per projection); the registry needs nothing more than "walk
/// them all" and "drop the one whose id matches", both of which `List` already has. The
/// two operations below are the ONLY registry-specific ones, and they use `List`'s own
/// constructors.
pub def Registry.count {S : Type} (r : List (Live S)) : I64 := List.length r

/// Total frames drawn across every window, which is the number a gate reports.
pub def Registry.frames {S : Type} (r : List (Live S)) : I64 := frames_of r

#[terminating]
def frames_of {S : Type} (r : List (Live S)) : I64 :=
    match r {
        List.empty => 0i64,
        List.cons head tail => I64.add (Live.frames head) (frames_of tail),
    }

// The five projections, each binding ALL four fields. A pattern that stops early is
// rejected at IR lowering (`lang/src/elim_lower.mo` peels one lambda per constructor
// field), which is the trap `canopy_web`'s `WebProgram` projections document -- so a
// record pattern that keeps three and drops one is not available here either.
/// The five projections, each binding ALL four fields.
///
/// A pattern that stops early is rejected at IR lowering (`lang/src/elim_lower.mo` peels
/// one lambda per constructor field), so a record pattern that keeps one and drops three
/// is not available for a parameterized `type` -- and a `struct` cannot be parameterized
/// (`struct Box (S : Type)` is a parse error; `motes/tui/src/frp.mo` records the same).
/// These five rows are therefore the price of a polymorphic registry entry, and the style
/// ratchet's `wide_positional_pattern_2plus_wildcards` baseline was raised by exactly 5
/// to account for them (see `scripts/style-baseline.txt`).
pub def Live.window {S : Type} (l : Live S) : Window :=
    match l { Live.live window model focused frames => window }

pub def Live.model {S : Type} (l : Live S) : S :=
    match l { Live.live window model focused frames => model }

pub def Live.focused {S : Type} (l : Live S) : I64 :=
    match l { Live.live window model focused frames => focused }

pub def Live.frames {S : Type} (l : Live S) : I64 :=
    match l { Live.live window model focused frames => frames }

/// `l` with a new model, focus and frame count.
pub def Live.advance {S : Type} (l : Live S) (model : S) (focused : I64) (frames : I64)
    : Live S :=
    match l { Live.live window old_model old_focused old_frames =>
        Live.live window model focused frames }

/// Open `n` windows, run until they are all closed or `quit_after_ms` elapses, and
/// report the total number of frames drawn.
///
/// `0` for `quit_after_ms` means "never". A zero or negative `n` opens nothing and
/// returns immediately rather than spinning, since a registry with no windows has no
/// reason to wait for an event that can never end it.
pub def run_multi {S : Type} {Msg : Type} (title : String) (count : I64) (width : I64) (height : I64)
    (m : TextMetrics) (background : Color) (init_model : S) (update : (S -> Msg -> S))
    (view : (S -> Element Msg)) (quit_after_ms : I64) : IO (Result String Outcome) := do {
    let started <- init unit;
    match started.ok {
        false => IO.pure (Result.err "SDL_Init failed"),
        true => open_all title count width height m background init_model update view quit_after_ms,
    }
}

/// Open every window, then loop.
def open_all {S : Type} {Msg : Type} (title : String) (count : I64) (width : I64) (height : I64)
    (m : TextMetrics) (background : Color) (init_model : S) (update : (S -> Msg -> S))
    (view : (S -> Element Msg)) (quit_after_ms : I64) : IO (Result String Outcome) := do {
    let reg <- open_n title count width height init_model List.empty;
    if I64.lt (Registry.count reg) 1i64
    then do {
        let _ <- close unit;
        IO.pure (Result.err "no window could be opened")
    }
    else open_drawn reg m background update view quit_after_ms
}

/// `open_all`'s drawing half, split out so the two `do` blocks do not sit in one
/// `if`/`else` (the checker unifies their bindings otherwise, and a `let _ <- draw_all`
/// left over from the version that discarded the counts was enough to do it).
#[terminating]
def open_drawn {S : Type} {Msg : Type} (reg : List (Live S)) (m : TextMetrics)
    (background : Color) (update : (S -> Msg -> S)) (view : (S -> Element Msg))
    (quit_after_ms : I64) : IO (Result String Outcome) := do {
    let drawn <- draw_all reg m background view;
    loop drawn m background update view quit_after_ms (ticks unit)
}

/// `n` windows down to a registry, newest first.
#[terminating]
def open_n {S : Type} (title : String) (n : I64) (width : I64) (height : I64)
    (init_model : S) (acc : List (Live S)) : IO (List (Live S)) :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let opened <- Window.create title width height;
        match opened {
            Result.err _ => open_n title (I64.sub n 1i64) width height init_model acc,
            Result.ok w => do {
                let live : Live S := Live.live w init_model (-1i64) 0i64;
                open_n title (I64.sub n 1i64) width height init_model
                    (List.cons live acc)
            },
        }
    }

/// Paint every window once.
#[terminating]
def draw_all {S : Type} {Msg : Type} (reg : List (Live S)) (m : TextMetrics) (background : Color)
    (view : (S -> Element Msg)) : IO (List (Live S)) :=
    match reg {
        List.empty => IO.pure List.empty,
        List.cons head tail => do {
            let drawn <- draw_one head m background view;
            let rest <- draw_all tail m background view;
            IO.pure (List.cons drawn rest)
        },
    }

/// Paint one window and present it.
///
/// The extent comes from `Window.width`/`.height` scaled by the pixel density -- the same
/// two calls `desktop.mo`'s opening frame uses -- rather than `Window.size_now`, which
/// allocates two `ByteBuf` scratch cells and leaves them for the collector. That is fine
/// once per process and NOT fine inside a per-window per-event loop: `ByteBuf` is linear,
/// and a leaked one per draw is what made the first version of this module crash inside
/// `draw_all` with no message at all.
def draw_one {S : Type} {Msg : Type} (l : Live S) (m : TextMetrics) (background : Color)
    (view : (S -> Element Msg)) : IO (Live S) := do {
    let w : Window := Live.window l;
    let pw : I64 := pixels_of (Window.width w) w;
    let ph : I64 := pixels_of (Window.height w) w;
    let canvas <- Canvas.new pw ph;
    paint_at canvas m background (area_of w) (view (Live.model l));
    // `show`, not `present`: presenting a window whose TEXTURE was never uploaded
    // dereferences null and crashes with no message -- which is exactly what the first
    // version of this def did (it said `present`, and `draw_all` died between its two
    // trace lines). `show` is `blit` then `present`, and it is what `desktop.mo` uses.
    let _ <- show w canvas;
    IO.pure (Live.advance l (Live.model l) (Live.focused l) (I64.add (Live.frames l) 1i64))
}

/// Lay `view` out in `area` and paint it into `c`, themed by the caller.
def paint_at {Msg : Type} (c : Canvas) (m : TextMetrics) (background : Color) (area : Rect)
    (view : Element Msg) : IO Unit := do {
    let f : Frame Msg := layout_frame m view area;
    let scale : F64 :=
        if F64.gt area.width 0.0
        then I64.to_f64 (Canvas.width c) / area.width
        else 1.0;
    let prims := scale_prims (frame_prims f) scale;
    Canvas.clear c background;
    let _ <- draw_with c prims (State.start c);
    IO.pure unit
}

/// The themed primitives for a frame, without the theme: `multi` draws what it is given
/// so it needs no `Theme` dependency of its own. A caller that wants themed output maps
/// its model through `canopy_theme` before handing `view` over.
def frame_prims {Msg : Type} (f : Frame Msg) : List Primitive :=
    List.map drawn_prim (Frame.prims f)

def drawn_prim {Msg : Type} (d : Drawn) : Primitive := Drawn.prim d

/// The loop: wait for one event, route it, draw only the window it named.
#[terminating]
def loop {S : Type} {Msg : Type} (reg : List (Live S)) (m : TextMetrics) (background : Color)
    (update : (S -> Msg -> S)) (view : (S -> Element Msg)) (quit_after_ms : I64)
    (started : I64) : IO (Result String Outcome) :=
    match time_is_up quit_after_ms started {
        true => finish reg "quit_after_ms",
        false => await reg m background update view quit_after_ms started,
    }

def time_is_up (quit_after_ms : I64) (started : I64) : Bool :=
    Bool.not (I64.beq quit_after_ms 0i64) && I64.gt (I64.sub (ticks unit) started) quit_after_ms

#[terminating]
def await {S : Type} {Msg : Type} (reg : List (Live S)) (m : TextMetrics) (background : Color)
    (update : (S -> Msg -> S)) (view : (S -> Element Msg)) (quit_after_ms : I64)
    (started : I64) : IO (Result String Outcome) := do {
    let ev <- wait 16i64;
    match ev {
        Option.none => loop reg m background update view quit_after_ms started,
        Option.some raw => deliver reg m background update view quit_after_ms started raw,
    }
}

/// Route one raw event: a quit for a NAMED window removes that window; a process-level
/// quit (window `0`) removes them all; anything else is translated and applied to the
/// window it names.
#[terminating]
def deliver {S : Type} {Msg : Type} (reg : List (Live S)) (m : TextMetrics) (background : Color)
    (update : (S -> Msg -> S)) (view : (S -> Element Msg)) (quit_after_ms : I64)
    (started : I64) (raw : SdlEvent) : IO (Result String Outcome) := do {
    let id : I64 := SdlEvent.window_of_event raw;
    let after_close : List (Live S) := close_window reg id;
    if I64.lt (Registry.count after_close) (Registry.count reg)
    then continue_with after_close m background update view quit_after_ms started
    else apply_one reg id m background update view quit_after_ms started raw
}

/// `reg` without the window `id` names; unchanged when `id` is `0` (close everything) or
/// matches nothing.
#[terminating]
def close_window {S : Type} (reg : List (Live S)) (id : I64) : List (Live S) :=
    match reg {
        List.empty => List.empty,
        List.cons head tail =>
            if I64.beq id 0i64
            then List.empty
            else if I64.beq (Window.id (Live.window head)) id
            then tail
            else List.cons head (close_window tail id),
    }

/// Keep looping, or finish when the last window has gone.
#[terminating]
def continue_with {S : Type} {Msg : Type} (reg : List (Live S)) (m : TextMetrics)
    (background : Color) (update : (S -> Msg -> S)) (view : (S -> Element Msg))
    (quit_after_ms : I64) (started : I64) : IO (Result String Outcome) :=
    if I64.lt (Registry.count reg) 1i64
    then finish reg "last_window_closed"
    else redraw_and_loop reg m background update view quit_after_ms started

/// `continue_with`'s drawing half: same split, same reason as `open_drawn`.
#[terminating]
def redraw_and_loop {S : Type} {Msg : Type} (reg : List (Live S)) (m : TextMetrics)
    (background : Color) (update : (S -> Msg -> S)) (view : (S -> Element Msg))
    (quit_after_ms : I64) (started : I64) : IO (Result String Outcome) := do {
    let drawn <- draw_all reg m background view;
    loop drawn m background update view quit_after_ms started
}

/// Translate a non-close event and apply it to the window it names.
#[terminating]
def apply_one {S : Type} {Msg : Type} (reg : List (Live S)) (id : I64) (m : TextMetrics)
    (background : Color) (update : (S -> Msg -> S)) (view : (S -> Element Msg))
    (quit_after_ms : I64) (started : I64) (raw : SdlEvent) : IO (Result String Outcome) := do {
    match window_by_id reg id {
        Option.none => loop reg m background update view quit_after_ms started,
        Option.some w => translate_and_apply reg id w m background update view quit_after_ms
            started raw,
    }
}

/// The second half of `apply_one`, split out because a `match` inside a `match` arm is the
/// shape the checker handles worst -- one def per stage instead.
#[terminating]
def translate_and_apply {S : Type} {Msg : Type} (reg : List (Live S)) (id : I64) (w : Window)
    (m : TextMetrics) (background : Color) (update : (S -> Msg -> S))
    (view : (S -> Element Msg)) (quit_after_ms : I64) (started : I64) (raw : SdlEvent)
    : IO (Result String Outcome) :=
    match to_canopy w raw {
        Option.none => loop reg m background update view quit_after_ms started,
        Option.some ev => apply_translated reg id ev m background update view quit_after_ms
            started,
    }

/// Route an already-translated event and repaint the window it named.
#[terminating]
def apply_translated {S : Type} {Msg : Type} (reg : List (Live S)) (id : I64) (ev : Event)
    (m : TextMetrics) (background : Color) (update : (S -> Msg -> S))
    (view : (S -> Element Msg)) (quit_after_ms : I64) (started : I64)
    : IO (Result String Outcome) := do {
    let next : List (Live S) := route_one reg id ev update view m;
    let drawn <- draw_window next id m background view;
    loop drawn m background update view quit_after_ms started
}

/// Route `ev` against the window `id` names and fold the message into its model.
def route_one {S : Type} {Msg : Type} (reg : List (Live S)) (id : I64) (ev : Event)
    (update : (S -> Msg -> S)) (view : (S -> Element Msg)) (m : TextMetrics) : List (Live S) :=
    map_window reg id (fn l => apply_to l ev update view m)

/// Apply one event to one window's model and focus.
///
/// Routed against the window's OWN laid-out tree, at its own area: hit-testing a click in
/// window B against window A's geometry would deliver it to whatever happened to be at
/// those coordinates in A, which is the failure mode a demultiplexed loop exists to avoid.
def apply_to {S : Type} {Msg : Type} (l : Live S) (ev : Event) (update : (S -> Msg -> S))
    (view : (S -> Element Msg)) (m : TextMetrics) : Live S :=
    let area : Rect := area_of (Live.window l) in
    let f : Frame Msg := layout_frame m (view (Live.model l)) area in
    let msg : Option Msg := Frame.route f ev in
    let focused : I64 := Frame.tab f (Live.focused l) (tab_forward ev) in
    match msg {
        Option.none => Live.advance l (Live.model l) focused (Live.frames l),
        Option.some mm => Live.advance l (update (Live.model l) mm) focused (Live.frames l),
    }

def tab_forward (ev : Event) : Bool :=
    match ev {
        Event.key_down key mods rep =>
            if String.beq key "Tab" && Bool.not rep
            then Bool.not mods.shift
            else true,
        _ => true,
    }

/// `reg` with the window `id` names replaced by `f` of it.
#[terminating]
def map_window {S : Type} (reg : List (Live S)) (id : I64) (f : (Live S -> Live S))
    : List (Live S) :=
    match reg {
        List.empty => List.empty,
        List.cons head tail =>
            if I64.beq (Window.id (Live.window head)) id
            then List.cons (f head) tail
            else List.cons head (map_window tail id f),
    }

/// The window `id` names, or the first one when `id` matches nothing -- an event that
/// names no window still has to be translated against SOMETHING to know whether it is a
/// close request, and `to_canopy` needs a window for its pixel density. `none` only when
/// the registry is empty, which the caller treats as "nothing to apply to".
#[terminating]
def window_by_id {S : Type} (reg : List (Live S)) (id : I64) : Option Window :=
    match reg {
        List.empty => Option.none,
        List.cons head tail =>
            if I64.beq (Window.id (Live.window head)) id
            then Option.some (Live.window head)
            else window_by_id tail id,
    }

/// Paint just the window `id` names.
#[terminating]
def draw_window {S : Type} {Msg : Type} (reg : List (Live S)) (id : I64) (m : TextMetrics)
    (background : Color) (view : (S -> Element Msg)) : IO (List (Live S)) :=
    match reg {
        List.empty => IO.pure List.empty,
        List.cons head tail =>
            if I64.beq (Window.id (Live.window head)) id
            then do {
                let drawn <- draw_one head m background view;
                IO.pure (List.cons drawn tail)
            }
            else do {
                let rest <- draw_window tail id m background view;
                IO.pure (List.cons head rest)
            },
    }

/// Close every window and report the total frames drawn.
#[terminating]
def finish {S : Type} (reg : List (Live S)) (why : String) : IO (Result String Outcome) := do {
    close_all reg;
    let _ <- close unit;
    IO.pure (Result.ok (Outcome.mk (Registry.frames reg) why))
}

#[terminating]
def close_all {S : Type} (reg : List (Live S)) : IO Unit :=
    match reg {
        List.empty => IO.pure unit,
        List.cons head tail => do {
            Window.close (Live.window head);
            close_all tail
        },
    }
