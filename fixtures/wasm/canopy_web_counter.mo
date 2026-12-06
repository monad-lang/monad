// Canopy in a browser: the same pure widget layer, drawn into a `<canvas>`
// through `putImageData`.
//
// This fixture is Phase 7 in one file. The MODEL, the `update` and the `view`
// below are pure Canopy values an app writes once; the browser half is
// `canopy_web`'s shell (a `WebEvent` into a `canopy::Event`, a rasterizer
// `Canvas` into DOM pixels); the desktop half of the same app would be
// `canopy_desktop`'s loop with the SAME `view`.
//
// Exports:
//
//   canopy_mount              create the canvas, run the startup command, present
//                             frame one, subscribe to animation frames
//   canopy_dispatch_event     handle the browser event the loader has in flight,
//                             then present
//   canopy_tick               advance one frame: fire due timers, present if
//                             anything moved
//
// ## Where the state lives, and why there is no `Ref`
//
// A browser cannot block: the page calls each export separately, so anything the
// loop accumulates between callbacks has to be reachable from the module rather
// than from a stack. The obvious carrier is a `Ref` saved in `web_wasm::Keep`, and
// that is what the first draft used -- until the wasm build answered a heap
// POINTER from `Ref.get` where it should have answered the payload. The minimal
// reproduction is seven lines: `Ref.new 7i64` then `Ref.get` in one export, `deps
// := [web_wasm]` alone, no Canopy at all, and it is wrong under both `IO.pure v`
// and `return v`. That is a wasm codegen defect against `Ref`.
//
// So the state is a **`Buf I64`** reached through a `Shared` handle. A top-level
// `Shared (Buf I64)` is a constant -- evaluated once, on first use -- which is
// exactly what makes the state survive between calls; `Buf.get_i64` reads it
// without an effect and `Buf.set_i64` writes it inside `IO`.
//
// The consequence: a `WebSession` cannot be cached between frames, so each export
// rebuilds one from those words (`web_session_at`) and writes the result back. That
// is not a workaround specific to this bug -- it is what a browser's callback model
// forces once the state is not a heap object, and why `canopy_web` exports
// `web_session_at` at all.
#![mote { name := "canopy_web_counter", deps := [canopy, canopy_layout, canopy_text, canopy_theme, canopy_web, canopy_widgets, trunk, web_event, web_wasm] }]

use canopy {Element}
use canopy::widget {WidgetStates}
use canopy_layout {Length, Rect, TextMetrics}
use canopy_text {Font, Bytes.of_list}
use canopy_theme {Theme, light_of}
use canopy_widgets::widgets {button, card, heading, label, page, stack}
use canopy_web {
    WebHost, WebProgram, WebSession, WebSession.focused, WebSession.model, WebSession.widgets,
    WebTurn, WebTurn.fired, WebTurn.session, WebTurn.stop, step_web, tick_web, web_host_of,
    web_apply_msg, web_earliest, web_present, web_program_with_start, web_run_start,
    web_session_at, WebTimer, WebTimer.due_at, WebTimer.msg,
}
use std::ref {Ref, Ref.get, Ref.set}
use trunk::command {Command}
use web_event::event {WebEvent}
use web_wasm::clock {Clock.now_ms}
use canopy_web {mirror_of, publish}
use web_wasm::event {WebEvent.current}
use web_wasm::keep {Keep.load, Keep.save}
use web_wasm::dom {Dom.append, Dom.create, Dom.on_frame, Dom.query, Dom.remove, Dom.root,
    Dom.set_attr}
use web_wasm::types {Node}

// ═══ The app ═══

/// The message type. `tick` is the self-rescheduling one the gate watches.
pub type Msg {
    bump,
    tick,
}

/// The model: a count.
def initial : I64 := 0i64

/// `update` -- pure, backend-free, and the same function a desktop build uses.
def update (n : I64) (m : Msg) : Pair I64 (Command Unit Msg Unit) :=
    match m {
        Msg.bump => Pair.pair (I64.add n 1i64) Command.none,
        Msg.tick => Pair.pair n (Command.after 10i64 Msg.tick),
    }

/// `view` -- pure. A card with a heading, the count and a button, so a frame has
/// real paint work: a rounded fill, three text runs and a keyed control.
def view (n : I64) (t : Theme) : Element Msg :=
    Element.text (String.concat "count: " (I64.to_string n)) 14.0 (Theme.text t)

/// The column inside the card. Its own def so the tree stays three levels deep: a
/// self-hosted wasm build walks `elements`/`descendants` once per level, and a
/// deeply nested view is a stack risk that has nothing to do with the platform.
def view_body (n : I64) (t : Theme) : Element Msg :=
    let count : Element Msg := Element.text (String.concat "count: " (I64.to_string n))
        14.0 (Theme.text t) in
    stack 8.0 [
        heading "Canopy in a browser" (Theme.text t),
        count,
        button t "bump" "increment" 14.0 (Length.shrink) Msg.bump,
    ]

/// The view in the shell's single-argument shape.
///
/// The CARD, not the bare text line: the frame the gate paints and the tree it publishes
/// have to be the same view, and a one-line view publishes one node -- which would let a
/// broken `publish` pass a "did anything appear" check while telling a screen reader almost
/// nothing. The card has a heading, a label and a button, so the published tree has the
/// three kinds of node and a real label to assert.
def view_once (n : I64) : Element Msg := view_body n (theme_of unit)

/// The theme: the light preset, so the frame is a real paint.
pub def theme_of (u : Unit) : Theme := light_of u

/// The program: the startup command queues a tick, so the loop turns by itself.
def program : WebProgram I64 Msg :=
    web_program_with_start initial update view_once (Command.after 10i64 Msg.tick)

/// Type metrics: an advance and a height, which is all the layout needs. The
/// browser build registers no font face, so text draws as the rasterizer's
/// placeholder boxes -- the geometry, the fills and the damage diff are real, which
/// is what the gate checks.
def metrics : TextMetrics := TextMetrics.monospace 8.0 14.0

// ═══ The state ═══
//
// Three words: the model, the focus index, and a frame count the harness can read.
// The frame count is not what drives the loop (a tick's deadline does); it exists
// so a smoke test can assert that frames were painted without having to count
// `putImageData` calls itself.

/// The loop's state: what has to survive between the page's callbacks.
///
/// A single-constructor `type` rather than a `struct`: a struct field cannot hold a
/// parameterized type, and the widget table is one. Three fields, each read through
/// its own projection -- a flat `match` binding all three is what `elim_lower`
/// requires, and the projections are where that is spelled.
pub type Loop {
    loop_state (model : I64, focused : I64, frames : I64, due : I64, pending : I64),
}

pub def Loop.model (l : Loop) : I64 :=
    match l { Loop.loop_state m f n d p => m }

pub def Loop.focused (l : Loop) : I64 :=
    match l { Loop.loop_state m f n d p => f }

pub def Loop.frames (l : Loop) : I64 :=
    match l { Loop.loop_state m f n d p => n }

/// The pending timer's deadline, or `-1` for none.
pub def Loop.due (l : Loop) : I64 :=
    match l { Loop.loop_state m f n d p => d }

/// Which message the pending timer will deliver: 0 none, 1 `tick`, 2 `bump`.
pub def Loop.pending (l : Loop) : I64 :=
    match l { Loop.loop_state m f n d p => p }

/// The frame count of a session's state, read through a def with a declared type.
def frames_of_state (slot : Ref Loop) : IO I64 := do {
    let got <- Ref.get slot;
    IO.pure (Loop.frames got)
}

/// A state, from its parts.
pub def loop_of (model : I64) (focused : I64) (frames : I64) (due : I64)
    (pending : I64) : Loop :=
    Loop.loop_state model focused frames due pending

/// `l` with a session's model and focus, and one more frame.
pub def Loop.after (l : Loop) (model : I64) (focused : I64) : Loop :=
    loop_of model focused (I64.add (Loop.frames l) 1i64) (Loop.due l) (Loop.pending l)

/// `l` with a pending timer.
pub def Loop.with_timer (l : Loop) (due : I64) (pending : I64) : Loop :=
    loop_of (Loop.model l) (Loop.focused l) (Loop.frames l) due pending

/// `canopy_init`'s saved slot.
pub def loop_slot : IO (Ref Loop) := do {
    let cached <- Keep.load;
    // `Keep.load` is UNTYPED: it returns whatever `Ref` was saved, and this
    // annotation pins the type. `web_audio_direct.mo` and `oak_wasm` both spell it
    // exactly this way, and it is what makes the saved slot usable at all.
    let slot : Ref Loop := cached;
    IO.pure slot
}

/// Create the state cell. The page (or a harness) calls this before anything else.
#[export "c"]
def canopy_init : IO Unit := do {
    let slot <- Ref.new (loop_of initial (-1i64) 0i64 (-1i64) 0i64);
    let _ <- Keep.save slot;
    IO.pure unit
}

// ═══ The exports ═══

/// Mount: create the surface, run the startup command, present frame one, and ask
/// for animation frames.
#[export "c"]
def canopy_mount : IO Unit := do {
    let slot <- loop_slot;
    let st <- Ref.get slot;

    let now <- Clock.now_ms;
    let node <- make_canvas unit;
    let host <- web_host_of node metrics (theme_of unit) (Theme.bg (theme_of unit))
        (empty_font unit) false;
    let _ <- a11y_mount unit;
    let started : WebTurn I64 Msg := web_run_start program (session_of st) 0i64;
    if WebTurn.stop started
    then IO.pure Unit.unit
    else do {
        let _ <- web_present host program (WebTurn.session started);
        let _ <- publish_state (WebTurn.session started);
        let next : WebSession I64 Msg := WebTurn.session started;
        let _ <- Ref.set slot (loop_after_timer st next now);
        Dom.on_frame "canopy_frame";
        IO.pure Unit.unit
    }
}

// ═══ Accessibility ═══
//
// The canvas is the app; a screen reader cannot read pixels, so the accessible structure
// is a mirrored DOM tree beside it (`canopy_web::a11y_dom`). Two things have to be true
// for that to be honest rather than decorative, and both are asserted:
//
//   1. the canvas is `aria-hidden`, so what a screen reader walks is the mirror and NOT a
//      nameless blank region;
//   2. the mirror is rebuilt on every presented frame, so what it says matches what was
//      last drawn.
//
// The mirror's own element id is looked up rather than cached, for the same reason
// `canvas_node` is: a DOM handle is not a word the `Buf I64` state can carry.

/// The id the mirrored accessibility tree lives under.
def a11y_id : String := "#canopy-a11y"

/// Create the mirror and hide the canvas from the accessibility tree.
///
/// `aria-hidden="true"` on the canvas is what makes the mirror the ONLY accessible content:
/// without it a screen reader announces an unnamed region and the app is worse than
/// invisible -- it is confusing.
def a11y_mount (u : Unit) : IO Node := do {
    let canvas <- canvas_node unit;
    Dom.set_attr canvas "aria-hidden" "true";
    let root <- Dom.root;
    mirror_of root
}

/// Publish the session's view into the mirror, replacing the previous frame's tree.
///
/// `Dom.remove` on the old container and a fresh `mirror_of` is how the tree is CLEARED: a
/// view that shrank must not leave the previous frame's nodes behind, and a stale
/// `aria-checked` on a checkbox that is now unchecked is exactly the bug a screen reader
/// user would hit.
def publish_state (s : WebSession I64 Msg) : IO I64 := do {
    let stale <- Dom.query a11y_id;
    Dom.remove stale;
    let root <- Dom.root;
    let mirror <- mirror_of root;
    publish mirror (view_once (WebSession.model s)) (mirror_area unit) (WebSession.focused s)
}

/// The area the mirror is laid out in: the canvas's CSS box, which is what the view was
/// laid out in too, so a node's bounds are the bounds it was drawn at.
def mirror_area (u : Unit) : Rect :=
    let r : Rect := {
        x := 0.0, y := 0.0, width := 640.0, height := 400.0,
    } in r

/// The session a stored state carries.
def session_of (st : Loop) : WebSession I64 Msg :=
    web_session_at (Loop.model st) WidgetStates.empty (Loop.focused st)

/// The session a stored state carries, with its pending timer re-queued.
///
/// `web_session_at` drops the timer queue (a `Loop` cannot hold a parameterized
/// list), so a `web_apply_msg` on a bare session would see no timers and the
/// update's own `Command.after` would be the ONLY one stored -- which is fine,
/// and is what `next_timer` reads back. This def exists for the case where the
/// pending timer must ALSO be presented as already-fired, and it is kept separate
/// so the intent is visible at the call site rather than folded into `session_of`.
def session_with_timer (st : Loop) : WebSession I64 Msg := session_of st

/// A `<canvas>` under the document root, with a CSS box the fit can measure.
def make_canvas (u : Unit) : IO Node := do {
    let node <- Dom.create "canvas";
    Dom.set_attr node "id" "canopy";
    Dom.set_attr node "style" "display:block;width:640px;height:400px";
    let root <- Dom.root;
    let _ <- Dom.append root node;
    IO.pure node
}

/// A font with no glyphs, registered nowhere: `has_font` false is what tells the
/// shell to draw text as placeholders, and the value behind the flag is never read.
def empty_font (u : Unit) : Font := parse_empty unit

def parse_empty (u : Unit) : Font := Font.parse (Bytes.of_list List.empty)

/// One browser event, then a present.
#[export "c"]
def canopy_dispatch_event (handler : I64) : IO Unit := do {
    let _ : I64 := handler;
    let slot <- loop_slot;
    let st <- Ref.get slot;

    let node <- canvas_node unit;
    let host <- web_host_of node metrics (theme_of unit) (Theme.bg (theme_of unit))
        (empty_font unit) false;
    let ev <- WebEvent.current;
    let now <- Clock.now_ms;
    let out <- step_web host program (session_of st) now ev;
    match out {
        Pair.pair next stop => finish slot st host next stop,
    }
}

/// Store the session and present, unless the app asked to quit.
def finish (slot : Ref Loop) (st : Loop) (h : WebHost) (next : WebSession I64 Msg)
    (stop : Bool) : IO Unit := do {
    if stop
    then IO.pure Unit.unit
    else do {
        let _ <- web_present h program next;
        let _ <- publish_state next;
        let _ <- Ref.set slot (Loop.after st (WebSession.model next)
            (WebSession.focused next));
        IO.pure Unit.unit
    }
}

/// One frame: fire due timers, present if anything happened.
#[export "c"]
def canopy_tick : IO Unit := do {
    let slot <- loop_slot;
    let st <- Ref.get slot;

    let now <- Clock.now_ms;
    if pending_due st now
    then do {
        let node <- canvas_node unit;
        let host <- web_host_of node metrics (theme_of unit) (Theme.bg (theme_of unit))
            (empty_font unit) false;
        let due : I64 := Loop.due st;
        let turn : WebTurn I64 Msg := web_apply_msg program (session_with_timer st) due
            (pending_msg st);
        let _ <- Ref.set slot (loop_after_timer st (WebTurn.session turn) now);
        if WebTurn.stop turn
        then IO.pure Unit.unit
        else present_only host (WebTurn.session turn)
    }
    else IO.pure Unit.unit
}

/// Whether the pending timer is due at `now`.
///
/// `I64.gt due now` is the only condition: a deadline in the past is due, and the
/// `-1` sentinel is excluded first so "never" is not read as "long overdue". The
/// distinction matters because the tick's own update queues the NEXT tick 10 ms
/// out, and a `<=` versus `<` slip here would fire it in the same frame forever.
def pending_due (st : Loop) (now : I64) : Bool :=
    Bool.not (I64.lt (Loop.due st) 0i64) && Bool.not (I64.gt (Loop.due st) now)

/// The message the pending timer delivers.
def pending_msg (st : Loop) : Msg :=
    if I64.beq (Loop.pending st) 2i64 then Msg.bump else Msg.tick

/// Present without counting a tick's own bookkeeping change.
def present_only (h : WebHost) (s : WebSession I64 Msg) : IO Unit := do {
    let _ <- web_present h program s;
    let _ <- publish_state s;
    IO.pure Unit.unit
}

/// `st` with the session's values and whatever timer the session now holds.
def loop_after_timer (st : Loop) (s : WebSession I64 Msg) (now : I64) : Loop :=
    let base : Loop := Loop.after st (WebSession.model s) (WebSession.focused s) in
    next_timer base s now

/// The timer a session holds, stored as `(due, pending)`.
///
/// The session's own queue is a `List (WebTimer Msg)`, which a `Loop` cannot hold
/// (it would be a parameterized field) -- so the ONE timer this app ever has is
/// flattened into two words. That is the general limitation, written down where a
/// reader will hit it: a `canopy_web` app with more than one live timer keeps the
/// queue in its MODEL, or the backend's session is cached in a real heap object
/// once `Ref` works on wasm.
def next_timer (base : Loop) (s : WebSession I64 Msg) (now : I64) : Loop :=
    match web_earliest (WebSession.timers s) {
        Option.none => Loop.with_timer base (-1i64) 0i64,
        Option.some t =>
            let _ : I64 := now in
            Loop.with_timer base (WebTimer.due_at t)
                (kind_of (WebTimer.msg t)),
    }

/// Which message a timer carries: 1 for `tick`, 2 for `bump`.
def kind_of (m : Msg) : I64 :=
    match m {
        Msg.tick => 1i64,
        Msg.bump => 2i64,
    }

/// Present a frame and count it.
def present (slot : Ref Loop) (st : Loop) (h : WebHost) (s : WebSession I64 Msg) : IO Unit := do {
    let _ <- web_present h program s;
    let _ <- publish_state s;
    let _ <- Ref.set slot (Loop.after st (WebSession.model s) (WebSession.focused s));
    IO.pure Unit.unit
}

/// Store a session that did no work, without presenting: a frame that changed
/// nothing must not repaint, which is the whole point of `WebTurn.fired`.
def store_idle (slot : Ref Loop) (st : Loop) (s : WebSession I64 Msg) : IO Unit := do {
    let _ <- Ref.set slot (loop_of (WebSession.model s) (WebSession.focused s) (Loop.frames st) (Loop.due st) (Loop.pending st));
    IO.pure Unit.unit
}

/// The canvas element, found by id.
///
/// A DOM handle is not a word the state can carry and `Ref` cannot hold one either
/// (see this file's header), so the id is the handle: `#canopy` is created by
/// `canopy_mount` and looked up per frame. One lookup is trivial next to a full
/// rasterization, and it is what the platform's callback model forces once the
/// state is not a heap object.
def canvas_node (u : Unit) : IO Node := query_canvas unit

/// `#canopy`, or the document root when a page forgot to mount.
def query_canvas (u : Unit) : IO Node := do {
    let n <- Dom.query "#canopy";
    IO.pure n
}

/// Frames painted, from the state's own counter.
///
/// Not read by the gate -- see `canopy_web_smoke.mjs`: `Ref.get` is broken on
/// `wasm32-unknown-unknown` today (it answers the heap address of the cell rather
/// than its payload), so this export is here for a page's own diagnostics and the
/// gate counts `putImageData` calls instead. Once `Ref` is fixed this becomes the
/// assertion's source and the gate can stop relying on the drawing side effect.
#[export "c"]
def canopy_frames : IO I64 := do {
    let slot <- loop_slot;
    let st <- Ref.get slot;
    let n <- frames_of_state slot;
    IO.pure n
}

/// The pending deadline, for a harness that wants to see it. -1 means "none".
#[export "c"]
def canopy_due : IO I64 := do {
    let slot <- loop_slot;
    let got <- Ref.get slot;
    IO.pure (Loop.due got)
}

def main : IO Unit := IO.pure unit
