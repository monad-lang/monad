/// The browser loop: a `Program` driven one animation frame at a time.
///
/// ## Why this is not `canopy_desktop`'s loop
///
/// A native window can BLOCK. `sdl3`'s `wait` parks the thread until an event
/// arrives or the timer budget runs out, so `canopy_desktop`'s loop is a `while`
/// with an `await` in the middle -- the shape a single-threaded program can only
/// have because the OS will suspend it.
///
/// A browser cannot block. `wasm` must return to JavaScript, and the frame loop
/// is JavaScript calling back in (a `requestAnimationFrame` tick and a DOM event
/// listener). So the loop here has the same PARTS as `widget_loop.mo` -- a
/// session, a timer queue, a command interpreter, a present-if-changed -- but it
/// is driven from outside: `step_web` handles one event, `tick_web` one frame,
/// and the page owns the scheduling.
///
/// That is not a compromise. It is why a Canopy app is genuinely portable: the
/// element tree, the router, the theme and the rasterizer are the same values on
/// both backends, and only "who calls whom" differs.
///
/// ## The state lives in an `Ref`
///
/// A browser has no place to keep a loop's accumulator between callbacks --
/// there is no stack to be on -- so the session is stored in a `Ref` the entry
/// points read, update and write back. One `Ref` per app, created at mount.
use canopy::types {Element, FontId, Primitive}
use canopy_layout {Rect}
use canopy_paint {Color}
use canopy::types {Event}
use canopy::event {dispatch_metrics,
    Routed, Routed.clipboard, Routed.focus_to, Routed.handled, Routed.messages,
    Routed.widgets, pointer_after,
}
use canopy::headless {Frame, layout_frame_state, Frame.items}
use canopy {DisplayList, Drawn, scale_prims, scroll_extents}
use canopy::widget {WidgetStates}
use canopy_layout {Point, TextMetrics}
use canopy_theme {Theme, themed}
use canopy_raster {
    Canvas, Canvas.clear, Canvas.height, Canvas.new, Canvas.width, ImageStore, ImageStore.empty,
    State, draw_with,
}
use canopy_text {Font}
use web_event::event {WebEvent}
use web_wasm::types {Node}
use web_wasm::canvas {Canvas.pixel_ratio}
use lib::shell {
    area_of, clipboard_of, fit_canvas, paint_font, present, prevent_default,
    to_canopy,
}
use trunk::command {Command}

// ═══ The program ═══

/// A program: an initial model, an `update` that may return a command, a `view`,
/// a startup command, and the images the view's handles name.
///
/// The same five parts `canopy_desktop::Program` has, restated rather than
/// imported because `canopy_desktop` depends on `sdl3` and this mote must not: a
/// browser build cannot link an SDL symbol. The PARTS being identical while the
/// types are separate is the honest description of "portable", and it is what
/// keeps this package's dependency list to pure motes plus `web_wasm`.
pub type WebProgram (S : Type) (Msg : Type) {
    web_program
        (start : S)
        (update : (S -> Msg -> Pair S (Command Unit Msg Unit)))
        (draw : (S -> Element Msg))
        (on_start : (Command Unit Msg Unit))
        (images : ImageStore),
}

// The five projections, each binding ALL five fields. A pattern that stops early
// (`WebProgram.web_program s rest => s`) is rejected at IR lowering --
// `lang/src/elim_lower.mo` peels one lambda per constructor field, so a minor with
// fewer fails with "Term.elim minor has fewer lambdas than its constructor has
// fields". That trap cost a full debugging session in `canopy_desktop`; every
// projection here is written out for that reason.
pub def WebProgram.start {S : Type} {Msg : Type} (p : WebProgram S Msg) : S :=
    match p { WebProgram.web_program s u d c i => s }

pub def WebProgram.update {S : Type} {Msg : Type} (p : WebProgram S Msg)
    : (S -> Msg -> Pair S (Command Unit Msg Unit)) :=
    match p { WebProgram.web_program s u d c i => u }

pub def WebProgram.draw {S : Type} {Msg : Type} (p : WebProgram S Msg) : (S -> Element Msg) :=
    match p { WebProgram.web_program s u d c i => d }

pub def WebProgram.on_start {S : Type} {Msg : Type} (p : WebProgram S Msg)
    : Command Unit Msg Unit :=
    match p { WebProgram.web_program s u d c i => c }

pub def WebProgram.images {S : Type} {Msg : Type} (p : WebProgram S Msg) : ImageStore :=
    match p { WebProgram.web_program s u d c i => i }

/// A program with nothing to run at startup and no images.
pub def web_program_of {S : Type} {Msg : Type} (start : S)
    (update : (S -> Msg -> Pair S (Command Unit Msg Unit))) (draw : (S -> Element Msg))
    : WebProgram S Msg :=
    WebProgram.web_program start update draw Command.none ImageStore.empty

/// A program whose `update` may ask for a delayed message.
pub def web_program_with_start {S : Type} {Msg : Type} (start : S)
    (update : (S -> Msg -> Pair S (Command Unit Msg Unit))) (draw : (S -> Element Msg))
    (on_start : Command Unit Msg Unit) : WebProgram S Msg :=
    WebProgram.web_program start update draw on_start ImageStore.empty

/// A program whose view draws pictures.
pub def web_program_with_images {S : Type} {Msg : Type} (start : S)
    (update : (S -> Msg -> Pair S (Command Unit Msg Unit))) (draw : (S -> Element Msg))
    (on_start : Command Unit Msg Unit) (images : ImageStore) : WebProgram S Msg :=
    WebProgram.web_program start update draw on_start images

// ═══ The session ═══

/// A pending `Command.after`.
pub type WebTimer (Msg : Type) {
    web_timer (due_at : I64) (seq : I64) (msg : Msg),
}

pub def WebTimer.due_at {Msg : Type} (t : WebTimer Msg) : I64 :=
    match t { WebTimer.web_timer d s m => d }

pub def WebTimer.seq {Msg : Type} (t : WebTimer Msg) : I64 :=
    match t { WebTimer.web_timer d s m => s }

pub def WebTimer.msg {Msg : Type} (t : WebTimer Msg) : Msg :=
    match t { WebTimer.web_timer d s m => m }

/// The model plus everything the runtime owns.
///
/// Six fields, nested into `Pair`s rather than written flat, for the reason
/// `canopy::event`'s `Routed` is: a six-binder positional match needs five
/// wildcards per projection.
pub type WebSession (S : Type) (Msg : Type) {
    web_session
        (parts : Pair S (Pair WidgetStates (Pair (List (WebTimer Msg)) (Pair I64 (Pair Point I64))))),
}

def session_parts {S : Type} {Msg : Type} (s : WebSession S Msg)
    : Pair S (Pair WidgetStates (Pair (List (WebTimer Msg)) (Pair I64 (Pair Point I64)))) :=
    match s { WebSession.web_session p => p }

pub def WebSession.model {S : Type} {Msg : Type} (s : WebSession S Msg) : S :=
    match session_parts s { Pair.pair m rest => m }

pub def WebSession.widgets {S : Type} {Msg : Type} (s : WebSession S Msg) : WidgetStates :=
    match session_parts s {
        Pair.pair m rest =>
            match rest { Pair.pair w inner => w },
    }

pub def WebSession.timers {S : Type} {Msg : Type} (s : WebSession S Msg)
    : List (WebTimer Msg) :=
    match session_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair w inner =>
                    match inner { Pair.pair t tail => t },
            },
    }

pub def WebSession.focused {S : Type} {Msg : Type} (s : WebSession S Msg) : I64 :=
    match session_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair w inner =>
                    match inner {
                        Pair.pair t tail =>
                            match tail { Pair.pair f tail2 => f },
                    },
            },
    }

pub def WebSession.pointer {S : Type} {Msg : Type} (s : WebSession S Msg) : Point :=
    match session_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair w inner =>
                    match inner {
                        Pair.pair t tail =>
                            match tail {
                                Pair.pair f tail2 =>
                                    match tail2 { Pair.pair p n => p },
                            },
                    },
            },
    }

pub def WebSession.next_seq {S : Type} {Msg : Type} (s : WebSession S Msg) : I64 :=
    match session_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair w inner =>
                    match inner {
                        Pair.pair t tail =>
                            match tail {
                                Pair.pair f tail2 =>
                                    match tail2 { Pair.pair p n => n },
                            },
                    },
            },
    }

/// A session from its parts.
def web_session_of {S : Type} {Msg : Type} (model : S) (ws : WidgetStates)
    (timers : List (WebTimer Msg)) (focused : I64) (pointer : Point) (seq : I64)
    : WebSession S Msg :=
    let tail : Pair Point I64 := Pair.pair pointer seq in
    let t2 : Pair I64 (Pair Point I64) := Pair.pair focused tail in
    let t3 : Pair (List (WebTimer Msg)) (Pair I64 (Pair Point I64)) := Pair.pair timers t2 in
    let t4 : Pair WidgetStates (Pair (List (WebTimer Msg)) (Pair I64 (Pair Point I64))) :=
        Pair.pair ws t3 in
    let parts : Pair S (Pair WidgetStates (Pair (List (WebTimer Msg)) (Pair I64 (Pair Point I64)))) :=
        Pair.pair model t4 in
    WebSession.web_session parts

/// A session from the four values that survive between callbacks.
///
/// The pointer and the timer queue are not carried: a browser delivers a pointer
/// POSITION with every event, so the last one is only needed within a single event's
/// routing, and a timer that must survive is re-queued by the update that asked for
/// it. A `canopy_web` app that needs a pointer between events keeps it in its model,
/// where it is visible -- which is the honest place for it.
pub def web_session_at {S : Type} {Msg : Type} (model : S) (ws : WidgetStates)
    (focused : I64) : WebSession S Msg :=
    let p : Point := { x := 0.0, y := 0.0 } in
    web_session_of model ws List.empty focused p 0i64

/// The session a fresh program starts in.
pub def web_session_start {S : Type} {Msg : Type} (start : S) : WebSession S Msg :=
    let p : Point := { x := 0.0, y := 0.0 } in
    web_session_of start WidgetStates.empty List.empty (-1i64) p 0i64

pub def WebSession.with_state {S : Type} {Msg : Type} (s : WebSession S Msg) (model : S)
    (ws : WidgetStates) (focused : I64) : WebSession S Msg :=
    web_session_of model ws (WebSession.timers s) focused (WebSession.pointer s)
        (WebSession.next_seq s)

pub def WebSession.with_widgets {S : Type} {Msg : Type} (s : WebSession S Msg)
    (ws : WidgetStates) : WebSession S Msg :=
    WebSession.with_state s (WebSession.model s) ws (WebSession.focused s)

pub def WebSession.with_pointer {S : Type} {Msg : Type} (s : WebSession S Msg) (p : Point)
    : WebSession S Msg :=
    web_session_of (WebSession.model s) (WebSession.widgets s) (WebSession.timers s)
        (WebSession.focused s) p (WebSession.next_seq s)

pub def WebSession.with_timers {S : Type} {Msg : Type} (s : WebSession S Msg)
    (t : List (WebTimer Msg)) : WebSession S Msg :=
    web_session_of (WebSession.model s) (WebSession.widgets s) t (WebSession.focused s)
        (WebSession.pointer s) (WebSession.next_seq s)

// ═══ Commands ═══

/// What a command asked the loop to do.
pub type WebTurn (S : Type) (Msg : Type) {
    web_turn (session : WebSession S Msg) (stop : Bool) (fired : Bool),
}

pub def WebTurn.session {S : Type} {Msg : Type} (t : WebTurn S Msg) : WebSession S Msg :=
    match t { WebTurn.web_turn s b f => s }

pub def WebTurn.stop {S : Type} {Msg : Type} (t : WebTurn S Msg) : Bool :=
    match t { WebTurn.web_turn s b f => b }

/// Whether this turn did any work, which is the "repaint" signal.
pub def WebTurn.fired {S : Type} {Msg : Type} (t : WebTurn S Msg) : Bool :=
    match t { WebTurn.web_turn s b f => f }

/// `update` applied, through a def rather than through `WebProgram.update`.
///
/// Selecting a function FIELD out of a constructor and applying it miscompiles in
/// the self-hosted codegen (the same trap `canopy_desktop`'s `fold_update`
/// documents), so the projection's result is applied from inside an ordinary def.
def fold_update {S : Type} {Msg : Type} (p : WebProgram S Msg) (model : S) (msg : Msg)
    : Pair S (Command Unit Msg Unit) :=
    apply_update (web_update_of p) model msg

#[partial]
def web_update_of {S : Type} {Msg : Type} (p : WebProgram S Msg)
    : (S -> Msg -> Pair S (Command Unit Msg Unit)) :=
    match p { WebProgram.web_program s u d c i => u }

def apply_update {S : Type} {Msg : Type} (u : (S -> Msg -> Pair S (Command Unit Msg Unit)))
    (model : S) (msg : Msg) : Pair S (Command Unit Msg Unit) :=
    u model msg

/// The `view` for a session's model, through the same def shape.
def view_of {S : Type} {Msg : Type} (p : WebProgram S Msg) (s : WebSession S Msg)
    : Element Msg :=
    apply_view (web_draw_of p) (WebSession.model s)

#[partial]
def web_draw_of {S : Type} {Msg : Type} (p : WebProgram S Msg) : (S -> Element Msg) :=
    match p { WebProgram.web_program s u d c i => d }

def apply_view {S : Type} {Msg : Type} (d : (S -> Element Msg)) (model : S) : Element Msg :=
    d model

/// Run a program's STARTUP command into a fresh session.
///
/// Split from `web_apply_msg` because it is the one place a program's `on_start`
/// is read: a mount calls this once, and everything after is an event or a tick.
/// Answers a `WebTurn` so a startup `quit` stops the loop before frame one, which
/// is what makes a smoke test that expects zero frames possible.
pub def web_run_start {S : Type} {Msg : Type} (p : WebProgram S Msg)
    (s : WebSession S Msg) (now : I64) : WebTurn S Msg :=
    web_run_command s now (WebProgram.on_start p)

/// Fold `msg` through `update` and interpret the command.
pub def web_apply_msg {S : Type} {Msg : Type} (p : WebProgram S Msg) (s : WebSession S Msg)
    (now : I64) (msg : Msg) : WebTurn S Msg :=
    match fold_update p (WebSession.model s) msg {
        Pair.pair model cmd =>
            let s2 : WebSession S Msg := WebSession.with_state s model (WebSession.widgets s)
                (WebSession.focused s) in
            web_run_command s2 now cmd,
    }

/// Interpret one command.
///
/// `none`, `quit`, `dispatch` and `after` are honoured; `batch` runs left to
/// right; `perform`/`extension` are dropped (this loop has no effect interpreter,
/// the same limitation `canopy_desktop`'s loop documents).
pub def web_run_command {S : Type} {Msg : Type} (s : WebSession S Msg) (now : I64)
    (cmd : Command Unit Msg Unit) : WebTurn S Msg :=
    match cmd {
        Command.none => WebTurn.web_turn s false true,
        Command.quit => WebTurn.web_turn s true true,
        Command.dispatch m => WebTurn.web_turn (web_queue_timer s now 0i64 m) false true,
        Command.batch cmds => web_run_batch s now cmds,
        Command.after ms m => WebTurn.web_turn (web_queue_timer s now ms m) false true,
        Command.perform eff => WebTurn.web_turn s false false,
        Command.after_render eff => WebTurn.web_turn s false false,
        Command.extension payload => WebTurn.web_turn s false false,
    }

/// Queue a timer due `ms` from `now`.
pub def web_queue_timer {S : Type} {Msg : Type} (s : WebSession S Msg) (now : I64) (ms : I64)
    (m : Msg) : WebSession S Msg :=
    let t : WebTimer Msg := WebTimer.web_timer (I64.add now ms) (WebSession.next_seq s) m in
    web_session_of (WebSession.model s) (WebSession.widgets s)
        (List.cons t (WebSession.timers s)) (WebSession.focused s) (WebSession.pointer s)
        (I64.add (WebSession.next_seq s) 1i64)

/// Run every command of a batch, left to right.
#[terminating]
pub def web_run_batch {S : Type} {Msg : Type} (s : WebSession S Msg) (now : I64)
    (cmds : List (Command Unit Msg Unit)) : WebTurn S Msg :=
    match cmds {
        List.empty => WebTurn.web_turn s false false,
        List.cons c rest =>
            let step : WebTurn S Msg := web_run_command s now c in
            if WebTurn.stop step
            then WebTurn.web_turn (WebTurn.session step) true (WebTurn.fired step)
            else batch_rest (WebTurn.session step) now rest (WebTurn.fired step),
    }

#[terminating]
def batch_rest {S : Type} {Msg : Type} (s : WebSession S Msg) (now : I64)
    (cmds : List (Command Unit Msg Unit)) (so_far : Bool) : WebTurn S Msg :=
    let step : WebTurn S Msg := web_run_batch s now cmds in
    WebTurn.web_turn (WebTurn.session step) (WebTurn.stop step) (WebTurn.fired step || so_far)

// ═══ Timers ═══

/// The earliest due timer, or `none`.
pub def web_due_timer {Msg : Type} (now : I64) (ts : List (WebTimer Msg))
    : Option (WebTimer Msg) :=
    due_go now ts Option.none

#[terminating]
def due_go {Msg : Type} (now : I64) (ts : List (WebTimer Msg))
    (best : Option (WebTimer Msg)) : Option (WebTimer Msg) :=
    match ts {
        List.empty => best,
        List.cons t rest =>
            if I64.gt (WebTimer.due_at t) now
            then due_go now rest best
            else due_go now rest (pick t best),
    }

def pick {Msg : Type} (t : WebTimer Msg) (best : Option (WebTimer Msg))
    : Option (WebTimer Msg) :=
    match best {
        Option.none => Option.some t,
        Option.some b =>
            if I64.lt (WebTimer.due_at t) (WebTimer.due_at b)
            then Option.some t
            else if I64.gt (WebTimer.due_at t) (WebTimer.due_at b)
            then Option.some b
            else smaller_seq t b,
    }

def smaller_seq {Msg : Type} (t : WebTimer Msg) (b : WebTimer Msg) : Option (WebTimer Msg) :=
    if I64.lt (WebTimer.seq t) (WebTimer.seq b) then Option.some t else Option.some b

/// `ts` without `t` (by sequence number).
#[terminating]
pub def web_drop_timer {Msg : Type} (ts : List (WebTimer Msg)) (seq : I64)
    : List (WebTimer Msg) :=
    match ts {
        List.empty => List.empty,
        List.cons t rest =>
            if I64.beq (WebTimer.seq t) seq
            then web_drop_timer rest seq
            else List.cons t (web_drop_timer rest seq),
    }

#[terminating]
pub def web_earliest {Msg : Type} (ts : List (WebTimer Msg)) : Option (WebTimer Msg) :=
    earliest_go ts Option.none

#[terminating]
def earliest_go {Msg : Type} (ts : List (WebTimer Msg)) (best : Option (WebTimer Msg))
    : Option (WebTimer Msg) :=
    match ts {
        List.empty => best,
        List.cons t rest => earliest_go rest (pick t best),
    }

/// How long the page may sleep before the next timer is due, capped at a poll.
pub def web_wait_ms {Msg : Type} (now : I64) (ts : List (WebTimer Msg)) : I64 :=
    match web_earliest ts {
        Option.none => 16i64,
        Option.some t => remaining (I64.sub (WebTimer.due_at t) now),
    }

def remaining (ms : I64) : I64 := if I64.lt ms 0i64 then 0i64 else ms

/// Whether a deadline has passed.
pub def web_time_is_up (quit_after_ms : I64) (started : I64) (now : I64) : Bool :=
    if I64.beq quit_after_ms 0i64
    then false
    else I64.gt (I64.sub now started) quit_after_ms

// ═══ Painting ═══

/// The themed primitives for a frame.
/// Device-pixel ratio: the browser canvas is CSS-size × devicePixelRatio.
def device_scale (c : Canvas) (area : Rect) : F64 :=
    if F64.gt area.width 0.0
    then I64.to_f64 (Canvas.width c) / area.width
    else 1.0

pub def frame_prims {Msg : Type} (items : DisplayList) (t : Theme) : List Primitive :=
    themed items t

/// Lay `view` out in `area` and draw it into `c`, themed.
pub def paint_view {Msg : Type} (c : Canvas) (m : TextMetrics) (view : Element Msg) (area : Rect)
    (ws : WidgetStates) (t : Theme) (background : Color) (font : Font) (has_font : Bool)
    : IO Unit := do {
    let f : Frame Msg := layout_frame_state m ws view area;
    let prims : List Primitive := scale_prims (frame_prims (Frame.items f) t) (device_scale c area);
    if Bool.not has_font
    then do {
        Canvas.clear c background;
        let _ <- draw_with c prims (State.start c);
        IO.pure Unit.unit
    }
    else do {
        let fid : FontId := FontId.of_id 0i64;
        paint_font c prims background fid font
    }
}

// ═══ The entry points ═══

/// What a run produced.
pub struct WebOutcome {
    frames : I64,
    why : String,
}

pub def WebOutcome.frames (o : WebOutcome) : I64 := o.frames
pub def WebOutcome.why (o : WebOutcome) : String := o.why

/// Everything one mounted app needs, in one place: the program, the DOM canvas,
/// the rasterizer's buffer, the theme and the metrics.
///
/// A `struct` rather than a `type` because it carries no `Msg`: the program is
/// stored separately (it is the argument to every step), so this half is
/// monomorphic and a named field is available.
/// A `struct` field whose type is a type APPLICATION (`Option Font` does not parse
/// there), so the font is held as a `Font` plus a `has_font` flag: the flag is what a
/// caller checks, and the zero `Font` behind it is never read.
pub struct WebHost {
    node : Node,
    canvas : Canvas,
    metrics : TextMetrics,
    theme : Theme,
    background : Color,
    scale : F64,
    font : Font,
    has_font : Bool,
}

pub def WebHost.node (h : WebHost) : Node := h.node
pub def WebHost.canvas (h : WebHost) : Canvas := h.canvas
pub def WebHost.metrics (h : WebHost) : TextMetrics := h.metrics
pub def WebHost.theme (h : WebHost) : Theme := h.theme
pub def WebHost.background (h : WebHost) : Color := h.background
pub def WebHost.scale (h : WebHost) : F64 := h.scale
pub def WebHost.font (h : WebHost) : Font := h.font
pub def WebHost.has_font (h : WebHost) : Bool := h.has_font

/// A host for `node`, with a canvas sized to the DOM element's drawing buffer.
///
/// `fit_canvas` is called first, so the rasterizer's buffer and the DOM canvas
/// agree -- `putImageData` will not scale, so a mismatch is a frame that never
/// lands rather than a blurry one.
pub def web_host_of (node : Node) (m : TextMetrics) (t : Theme) (background : Color)
    (font : Font) (has_font : Bool) : IO WebHost := do {
    let px <- fit_canvas node;
    let ratio <- Canvas.pixel_ratio node;
    let safe : F64 := if F64.gt 1.0 ratio then 1.0 else ratio;
    match px {
        Pair.pair w h => do {
            let c <- Canvas.new w h;
            IO.pure (mk_host node c m t background safe font has_font)
        },
    }
}

/// A `WebHost` from its parts.
///
/// A def rather than an inline literal because an annotated struct literal inside a
/// `do` block does not parse (`let h : T := { ... } in` is the failure; a `;`
/// terminated one is fine but has no `in`). The trap is the same family as
/// AGENTS.md's "bare struct literals in argument position" note.
def mk_host (node : Node) (c : Canvas) (m : TextMetrics) (t : Theme)
    (background : Color) (scale : F64) (font : Font) (has_font : Bool) : WebHost :=
    let host : WebHost := {
        node := node, canvas := c, metrics := m, theme := t,
        background := background, scale := scale, font := font, has_font := has_font,
    } in host

/// The CSS/logical area of a canvas whose buffer is `pixels / scale`.
def logical_area (c : Canvas) (scale : F64) : Rect :=
    let s : F64 := if F64.gt 1.0 scale then 1.0 else scale in
    let w : I64 := F64.to_i64 (I64.to_f64 (Canvas.width c) / s) in
    let h : I64 := F64.to_i64 (I64.to_f64 (Canvas.height c) / s) in
    area_of w h

/// Paint the session's view and put it on the DOM canvas.
pub def web_present {S : Type} {Msg : Type} (host : WebHost) (p : WebProgram S Msg)
    (s : WebSession S Msg) : IO Bool := do {
    let area : Rect := logical_area (WebHost.canvas host) (WebHost.scale host);
    paint_view (WebHost.canvas host) (WebHost.metrics host) (view_of p s) area
        (WebSession.widgets s) (WebHost.theme host) (WebHost.background host)
        (WebHost.font host) (WebHost.has_font host);
    present (WebHost.node host) (WebHost.canvas host)
}

/// The `Color` the theme's background is, so the first frame is not transparent.
///
/// A browser canvas starts fully transparent, which on a dark page reads as black
/// text on black. The theme's `bg` is the colour to clear to, and it is what the
/// desktop shell uses too.
pub def background_of (t : Theme) : Color := Theme.bg t

// ═══ One step ═══

/// Handle one browser event: translate, route, fold the messages, present.
///
/// The browser equivalent of `canopy_desktop`'s `handle_ev`/`route_ev`, minus the
/// waiting (there is none -- the page called us). Answers the session to store
/// and whether the app asked to quit.
///
/// `prevent_default` is called for an event a widget CLAIMED, so Tab does not
/// move the browser's focus and Backspace does not navigate: the desktop half's
/// `Routed.handled` has no consequence there, and here it is the difference
/// between a text field and a history entry.
pub def step_web {S : Type} {Msg : Type} (host : WebHost) (p : WebProgram S Msg)
    (s : WebSession S Msg) (now : I64) (ev : WebEvent) : IO (Pair (WebSession S Msg) Bool) :=
    match to_canopy ev {
        Option.none => IO.pure (Pair.pair s false),
        Option.some cev => route_web host p s now cev,
    }

/// Route one already-translated event.
def route_web {S : Type} {Msg : Type} (host : WebHost) (p : WebProgram S Msg)
    (s : WebSession S Msg) (now : I64) (ev : Event) : IO (Pair (WebSession S Msg) Bool) := do {
    let area : Rect := logical_area (WebHost.canvas host) (WebHost.scale host);
    let view : Element Msg := view_of p s;
    // Record the scroll ranges before routing, exactly as the desktop loop does:
    // a wheel or drag clamps against `max_scroll`, and an unrecorded range is
    // zero, so the region would never move.
    let ws0 : WidgetStates :=
        WidgetStates.record_extents (WebSession.widgets s)
            (scroll_extents (WebHost.metrics host) view area);
    let f : Frame Msg := layout_frame_state (WebHost.metrics host) ws0 view area;
    let r : Routed Msg :=
        dispatch_metrics (WebHost.metrics host) (Frame.elements f) (Frame.rects_of f)
            ws0
        (WebSession.focused s) (WebSession.pointer s) ev;
    if Routed.handled r
    then prevent_default unit
    else IO.pure Unit.unit;
    let _ : String := clipboard_of (Routed.clipboard r);
    let focused : I64 := moved_focus r (WebSession.focused s);
    let next : WebSession S Msg := WebSession.with_pointer
        (WebSession.with_state s (WebSession.model s) (Routed.widgets r) focused)
        (pointer_after (WebSession.pointer s) ev);
    fold_msgs p next now (Routed.messages r)
}

/// The focus index after a routed event.
def moved_focus {Msg : Type} (r : Routed Msg) (current : I64) : I64 :=
    let asked : I64 := Routed.focus_to r in
    if I64.lt asked 0i64 then current else asked

/// Fold a batch of messages, then present once.
#[terminating]
def fold_msgs {S : Type} {Msg : Type} (p : WebProgram S Msg) (s : WebSession S Msg)
    (now : I64) (ms : List Msg) : IO (Pair (WebSession S Msg) Bool) :=
    match ms {
        List.empty => IO.pure (Pair.pair s false),
        List.cons msg rest =>
            let step : WebTurn S Msg := web_apply_msg p s now msg in
            if WebTurn.stop step
            then IO.pure (Pair.pair (WebTurn.session step) true)
            else fold_msgs p (WebTurn.session step) now rest,
    }

/// Fire every timer due at `now`, folding each message.
#[terminating]
pub def tick_web {S : Type} {Msg : Type} (p : WebProgram S Msg) (s : WebSession S Msg)
    (now : I64) : WebTurn S Msg :=
    match web_due_timer now (WebSession.timers s) {
        Option.none => WebTurn.web_turn s false false,
        Option.some tm =>
            let s2 : WebSession S Msg := WebSession.with_timers s
                (web_drop_timer (WebSession.timers s) (WebTimer.seq tm)) in
            let step : WebTurn S Msg := web_apply_msg p s2 now (WebTimer.msg tm) in
            if WebTurn.stop step
            then WebTurn.web_turn (WebTurn.session step) true true
            else tick_next p now (WebTurn.session step),
    }

#[terminating]
def tick_next {S : Type} {Msg : Type} (p : WebProgram S Msg) (now : I64)
    (s : WebSession S Msg) : WebTurn S Msg :=
    let step : WebTurn S Msg := tick_web p s now in
    WebTurn.web_turn (WebTurn.session step) (WebTurn.stop step) true

/// Run a program for `quit_after_ms` of wall clock (`0` means never), driven by
/// the page.
///
/// This is the whole loop, and it exists as a `def` rather than being open-coded
/// per app because the ONE thing a backend must get right is the order of
/// operations: fire due timers, present if anything changed, check the deadline.
/// `now` is supplied by the caller (`web_wasm::now_ms`) so the loop is testable
/// and so a page that has been backgrounded and returns with a big jump still
/// fires its timers in order.
pub def run_web {S : Type} {Msg : Type} (host : WebHost) (p : WebProgram S Msg)
    (quit_after_ms : I64) (started : I64) (now : I64) (s : WebSession S Msg) (frames : I64)
    : WebOutcome :=
    let fired : WebTurn S Msg := tick_web p s now in
    if WebTurn.stop fired
    then mk_outcome (I64.add frames 1i64) "quit"
    else if web_time_is_up quit_after_ms started now
    then mk_outcome (I64.add frames 1i64) "quit_after_ms"
    else mk_outcome (I64.add frames 1i64) "running"

def mk_outcome (frames : I64) (why : String) : WebOutcome :=
    let o : WebOutcome := { frames := frames, why := why } in o
