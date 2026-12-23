// Terminal UI Library - the application loop (Phase 7, v3: async performs)
//
// `run_app` is the Elm-architecture entry point: the app is a record
// of `init`/`on_event`/`update`/`view` plus a frame clock, and the loop
// wires the pull reader (input.mo), the fold semantics (frp.mo pins
// them) and the renderer (render.mo) around it. One loop, one write per
// changed model:
//
//   poll_turns (pending async turns)                   ->  drained Msgs
//   Input.produce (poll/read/decode + resize + tick)  ->  List Event
//   on_event lifts each Event into the app's own Msg
//   fold update over the model (dispatch/perform -> next frame)  ->  S * Cmd
//   view -> render -> diff (or a forced full repaint) -> apply_deltas  ->  write
//
// `Cmd` is the side-channel: `update` returns commands rather than
// performing them itself. `dispatch` re-enters the message list one frame
// later (the same step semantics `EventStream.fold` table-tests); `perform`
// runs real IO INLINE, during the same fold, and feeds its result back the
// same way `dispatch` does -- the one thing `update` cannot express on its
// own, since `update` itself stays pure.
//
// v2 shape change, recorded here so it is a decision, not drift: `App`/
// `Cmd` gained a second type parameter `M` (the app's own message type),
// and `App` gained `on_event : Event -> M`. v1 had
// `update : S -> Event -> Pair S Cmd` -- update consumed the terminal's own
// event type directly, and there was no way for an app to drive real IO (a
// network call, a subprocess) from inside the loop at all. `Cmd.perform
// (action : Unit -> IO M)` closes that gap without reaching for
// concurrency: `std/concurrent` has no non-blocking fiber-poll primitive on
// either backend (confirmed when weaver's interactive TUI needed exactly
// this), so `perform`'s action runs synchronously, blocking the frame it
// was returned from -- the same trade-off a line-based UI already makes
// over `IO.read_line`.
//
// v3, same reasoning in the other direction: `pollFiber` (async-threading
// 7a.5) landed, and `Cmd.perform_async action on_error` is its
// adoption. The action FORKS (`forkIO`); the result folds back whenever the
// loop's `poll_turns` sees the fiber complete -- a frame boundary the
// action's own turn never blocks (weaver's model turn runs on it, and a
// spinner animates while it does). The loop owns every pending handle:
// fork/poll happen only there, and each handle has exactly one consumer
// (poll), which is what keeps the host's "already consumed / cancelled" eval
// errors structurally unreachable. While a turn is pending the loop
// still reads stdin UNLESS the app's `reads_input` says a modal dialog on
// the fiber owns it (produce_poll_only) -- a second stdin reader would
// race that dialog for every byte and, on a lost poll wake, block the
// whole UI in `read_stdin_exact` (a blocking read). Weaver's dialogs use
// a small file handshake (`overlay.mo`): the dialog asks for stdin, the
// app acks from `reads_input` only once it has stopped drawing, and the
// loop clears + repaints when the dialog releases it.
//
// A `perform` that renders to the real terminal outside this loop's own
// `view`/`render`/`diff` pipeline (an approval overlay is exactly this use
// case) leaves `prev` stale: the next diff would compare the model's
// screen against a `prev` that no longer matches what is actually on the
// terminal, and could leave stray pixels behind. `step_batch`/`step_cmd`
// thread a `forced : Bool` alongside the model and the queued messages, set
// whenever ANY `perform` fired during that batch's fold, and `draw_frame`
// repaints from a blank SCREEN MODEL for it. That is not enough to erase
// whatever the action wrote: blank cells emit no delta. The contract is
// therefore that a perform which writes the terminal clears it (ESC[2J)
// before returning its message; a resize is cleared by `draw_frame` itself,
// because the old geometry cannot be mapped onto the new one.
//
// v1 shape deviations, still true in v2:
//   * `update` is PURE (`S -> M -> Pair S (Cmd M)`), not
//     `TuiT M Raw Raw (S * Cmd)` -- the transformer (tuit.mo) lifts this
//     loop's halves; the pure update is the 90% case the plan's App record
//     is for.
//   * `tick_ms` is a field of `App`: a frame clock has to live somewhere,
//     and negative = block until input, no ticks.
//   * `run_frp` is deferred: the cold FRP core deliberately has no live
//     signals, and `run_app` IS the live composition point.
//   * Panic recovery is the honest v1 version: the terminal is restored on
//     every CONTROLLED exit (quit, EOF). A hard crash still strands the alt
//     screen -- unwinding through the restore path needs the error-effect
//     story (tuit.mo's `ResultT` stack).
//
// `Cmd`'s `beep`/`set_clipboard`/`open_url` from the plan's original sketch
// need natives that do not exist yet; they stay unimplemented rather than
// stubbed.

use lib::types {Cell, CellDelta, Event, Screen}
use lib::core {empty_screen, mk_rect}
use lib::render {apply_deltas, diff, render}
use lib::widget {Widget}
use lib::input {Input.produce, Input.produce_poll_only, InputReader, input_reader}
use lib::terminal {
    Terminal.clear_screen, Terminal.cursor_hide, Terminal.cursor_move, Terminal.cursor_show,
    Terminal.enable_mouse, Terminal.disable_mouse, Terminal.enable_focus, Terminal.disable_focus,
    Terminal.enable_bracketed_paste, Terminal.disable_bracketed_paste,
    Terminal.enable_keyboard_enhancement, Terminal.disable_keyboard_enhancement,
    Terminal.enter_alt_screen, Terminal.enter_raw_mode, Terminal.leave_alt_screen,
    Terminal.disable_autowrap, Terminal.enable_autowrap,
    Terminal.leave_raw_mode, Terminal.reset_style, Terminal.size
}
use std::concurrent::fiber {Fiber, FiberError, forkIO, pollFiber}
use std::io {IO.flush_stdout, IO.write_stdout}
use std::list {}

/// Commands `update` returns instead of performing. `none` is the
/// ordinary case, `quit` stops the loop (the terminal is restored),
/// `dispatch` injects a message into the NEXT frame's batch, `perform`
/// runs real IO now and folds its result message in as if it had been
/// dispatched.
pub type Cmd (M : Type) {
    /// Nothing to do.
    none,
    /// Stop the app; the terminal is restored.
    quit,
    /// Inject `msg` into the next frame's message batch.
    dispatch (msg : M),
    /// Run `action` now (blocking this frame) and fold its result message
    /// in immediately, the same way a `dispatch`ed message is folded.
    perform (action : Unit -> IO M),
    /// Like `perform`, but WITHOUT forcing a repaint. For a cheap poll
    /// whose result touches only a small part of the frame (a live usage
    /// read): a `perform` would repaint the whole screen every second.
    inspect (action : Unit -> IO M),
    /// Fork `action` as a fiber (never blocks the frame); the loop polls
    /// it every iteration and folds its result message in the moment the
    /// fiber completes. The loop owns the pending handle: fork and poll
    /// happen only there, so the fiber is consumed exactly once. While a
    /// turn this command started is pending, the loop keeps reading
    /// stdin unless the app's `reads_input` yields it to a modal dialog
    /// (see the header). If the fiber has no result -- in practice, the
    /// runtime could not create its thread -- `on_error` turns the reason
    /// into the message folded in instead.
    perform_async (action : Unit -> IO M) (on_error : FiberError -> M)
}

/// An Elm-architecture app: the initial model, how a raw terminal `Event`
/// becomes the app's own message type `M`, the pure step, the view, and
/// the frame clock. `tick_ms` is the poll timeout driving `Event.tick` --
/// 100 is a snappy UI, negative blocks until input (no ticks at all).
///
/// A single-constructor `type`, not a `struct`: parameterized structs do
/// not parse on the current nightly (the plan's own note, and
/// `init/transformers.mo`'s `StateT` header says the same).
pub type App (S : Type) (M : Type) {
    app (init : S)
        (on_event : Event -> M)
        (update : S -> M -> Pair S (Cmd M))
        (view : S -> Widget)
        (tick_ms : I64),
    /// Like `app`, but a tick-only batch draws ONLY when `tick_redraw`
    /// says the state moved (weaver: the spinner while a turn runs). An
    /// idle app then allocates no frames at all -- the immutable screen
    /// copies are the renderer's largest cost. The predicate sees the
    /// state BEFORE the batch folds: a tick whose effect only becomes
    /// visible after folding draws on the following tick.
    ///
    /// `reads_input` decides, once per iteration and only while a fiber
    /// is pending, whether THIS loop may read stdin. Weaver returns false
    /// while a modal dialog on the fiber owns stdin; the app must ack
    /// only after it has stopped drawing (see `produce_for`).
    ///
    /// `paints` says, on the folded state, whether this loop owns the
    /// screen. While it is false the loop writes nothing at all -- not a
    /// diff, not a resize's repaint -- because another painter (weaver's
    /// approval dialog on a fiber) is drawing, and a diff against this
    /// loop's own last frame would paint over it unrepaired. The first
    /// frame after it turns true again clears and repaints in full.
    app_ticked (init : S)
        (on_event : Event -> M)
        (update : S -> M -> Pair S (Cmd M))
        (view : S -> Widget)
        (tick_ms : I64)
        (tick_redraw : S -> Bool)
        (reads_input : S -> IO Bool)
        (paints : S -> Bool)
}

/// The app loop. Enters the alternate screen and cbreak, then folds
/// each event batch through `update` and redraws whenever the batch
/// was nonempty (so ticks animate, real keys move, resize reflows).
/// Restores the terminal on quit or EOF -- every exit from `loop_app`
/// lands in `after_frame`'s one `restore_terminal`.
pub def run_app {S : Type} {M : Type} (a : App S M) : IO Unit := do {
    let size <- Terminal.size;
    let _ <- Terminal.enter_raw_mode;
    Terminal.enter_alt_screen;
    Terminal.disable_autowrap;
    Terminal.cursor_hide;
    Terminal.enable_mouse;
    Terminal.enable_focus;
    Terminal.enable_bracketed_paste;
    // The kitty keyboard protocol's "disambiguate" flag: without it a
    // terminal sends the same `\r` for Enter and Ctrl+Enter, so an app
    // cannot bind the second (weaver's "newline, do not submit").
    // Terminals without the protocol ignore the sequence and keep the
    // legacy bytes, which the decoder still accepts.
    Terminal.enable_keyboard_enhancement;
    Terminal.clear_screen;
    Terminal.cursor_move 0 0;
    run_with_size a size
}

/// The loop proper: build the reader from the probed size, fold frames
/// until quit/EOF, then restore. The back buffer starts as a
/// same-sized blank screen: `diff` refuses to diff different-sized
/// screens, so a wrong seed would swallow the first frame.
def run_with_size {S : Type} {M : Type} (a : App S M) (size : Pair I64 I64) : IO Unit :=
    match size {
        Pair.pair rows cols =>
            match a {
                App.app init _ _ vw _ => run_loop a (fn (_ : S) => true) init vw rows cols,
                App.app_ticked init _ _ vw _ redraw _ _ => run_loop a redraw init vw rows cols,
            }
    }

def run_loop {S : Type} {M : Type} (a : App S M) (redraw : S -> Bool) (init : S) (vw : S -> Widget) (rows : I64) (cols : I64) : IO Unit := do {
    let reader : InputReader := input_reader rows cols;
    // An initial frame BEFORE the first `Input.produce`: with no ticks
    // (`tick_ms < 0`) the first produce blocks until a key, and the
    // screen stayed blank until then (the recorded UI-repair finding).
    // This draw also flushes run_app's setup writes, which otherwise sat
    // in the stdout buffer behind it.
    let prev <- draw_frame vw init reader (empty_screen rows cols) true false;
    let start : LoopOutcome S M := LoopOutcome.loop_more init prev reader List.empty List.empty;
    drive_frames a redraw start
}

/// Frames, one at a time, as plain recursion. Each `frame_step` returns
/// before the next starts, and the back-edge the self-tail-call rewrite
/// gives `drive_frames` (`lang/src/codegen/tco.mo`) is what keeps the
/// loop constant-stack -- the IO do-bind fusion turns `let next <-
/// frame_step ...` into straight-line code, so nothing nests a frame per
/// redraw (`plans/bootstrapping/heapless-loops.md` H1).
#[partial]
def drive_frames {S : Type} {M : Type} (a : App S M) (redraw : S -> Bool) (st : LoopOutcome S M) : IO Unit := do {
    let next <- frame_step a redraw st;
    // Annotated local: the do-binder's own type is not inferred, and bare
    // `none` is ambiguous between `Option.none` and `Cmd.none`.
    let decided : Option (LoopOutcome S M) := next;
    match decided {
        Option.none => IO.pure unit,
        Option.some s => drive_frames a redraw s,
    }
}

/// One frame: `loop_app` folds one batch and hands the live state back,
/// so each frame's IO returns before the next starts.
def frame_step {S : Type} {M : Type} (a : App S M) (redraw : S -> Bool) (st : LoopOutcome S M) : IO (Option (LoopOutcome S M)) :=
    match st {
        LoopOutcome.loop_more model prev reader pending turns =>
            Monad.bind (loop_app a redraw reader model prev pending turns) (fn (res : LoopOutcome S M) => after_frame res),
        LoopOutcome.loop_done => IO.pure (Option.none : Option (LoopOutcome S M)),
    }

/// Quit/EOF restores the terminal and ends the iteration.
def after_frame {S : Type} {M : Type} (res : LoopOutcome S M) : IO (Option (LoopOutcome S M)) :=
    match res {
        LoopOutcome.loop_done => do {
            restore_terminal;
            IO.pure (Option.none : Option (LoopOutcome S M))
        },
        LoopOutcome.loop_more _ _ _ _ _ => IO.pure (Option.some res),
    }

/// Whether a batch needs a frame: queued messages and real input always
/// do; a tick-only batch only when the app says the tick moved it.
pub def App.should_draw {S : Type} {M : Type} (redraw : S -> Bool) (model : S) (pending : List M) (evs : List Event) : Bool :=
    if Bool.not (List.length pending < 1) then true
    else if App.has_non_tick evs then true
    else if App.has_tick evs then redraw model
    else false

#[partial]
pub def App.has_non_tick (evs : List Event) : Bool :=
    match evs {
        List.empty => false,
        List.cons e rest => match e {
            Event.tick => App.has_non_tick rest,
            _ => true,
        },
    }

#[partial]
pub def App.has_tick (evs : List Event) : Bool :=
    match evs {
        List.empty => false,
        List.cons e rest => match e {
            Event.tick => true,
            _ => App.has_tick rest,
        },
    }

/// One iteration: poll the pending turn fibers, produce a batch of raw
/// events, lift them to `M`, fold, draw if it was nonempty (or forced),
/// recurse with the dispatched/performed messages as the next batch's
/// prefix and the pending handles still owned here, handed back to
/// `frame_step` (see that def for why every frame returns).
/// `#[terminating]`: the loop's progress is the reader's stream, not a
/// structural argument.
#[terminating]
def loop_app {S : Type} {M : Type} (a : App S M) (redraw : S -> Bool) (reader : InputReader) (model : S) (prev : Screen) (pending : List M) (turns : List (PendingTurn M)) : IO (LoopOutcome S M) :=
    match a {
        // Explicit `Monad.bind` on the poll (the do-block form's binder
        // is untyped on the self-hosted side, and a
        // polymorphic-`.mo`-def result is exactly where its inference
        // goes wrong -- `poll_turns`'s own comment).
        App.app _ on_ev upd vw tick_ms =>
            loop_body redraw on_ev upd vw (fn (_ : S) => true) tick_ms (fn (_ : S) => IO.pure true) reader model prev pending turns,
        App.app_ticked _ on_ev upd vw tick_ms _ reads paints =>
            loop_body redraw on_ev upd vw paints tick_ms reads reader model prev pending turns,
    }

#[terminating]
def loop_body {S : Type} {M : Type} (redraw : S -> Bool) (on_ev : Event -> M) (upd : S -> M -> Pair S (Cmd M)) (vw : S -> Widget) (paints : S -> Bool) (tick_ms : I64) (reads : S -> IO Bool) (reader : InputReader) (model : S) (prev : Screen) (pending : List M) (turns : List (PendingTurn M)) : IO (LoopOutcome S M) :=
    Monad.bind (poll_turns turns) (fn (polled : Pair (List M) (List (PendingTurn M))) => do {
        match polled {
            Pair.pair tmsgs turns2 => do {
                // Polling comes BEFORE the produce: with `tick_ms < 0`
                // the produce can block until a key, and the host's poll
                // (which RUNS the deferred action) would then hang behind
                // it.
                let batched : List M := List.append pending tmsgs;
                let out <- produce_for turns2 reader tick_ms model reads;
                after_produce redraw upd vw paints on_ev model prev batched turns2 out
            }
        }
    })

/// The cycle's read half. With no pending fiber the loop always reads.
/// While one runs, the app's `reads_input` decides: weaver returns true
/// unless a modal dialog on the fiber owns stdin (it acks from inside
/// that predicate only after its poll marked the overlay open, so its
/// last draw is behind the ack). Declining the read uses
/// `produce_poll_only` -- the frame clock and resizes keep flowing, and
/// the fiber's dialog is the only stdin reader (a second reader would
/// race it and, on a lost wake, block the UI in a blocking read).
def produce_for {S : Type} {M : Type} (turns : List (PendingTurn M)) (reader : InputReader) (timeout_ms : I64) (model : S) (reads : S -> IO Bool) : IO (Pair (List Event) InputReader) := do {
    // The app's read gate is consulted on EVERY iteration, not only
    // while a fiber is pending. A modal dialog opened by a fiber must
    // own stdin even on a loop whose pending-turn bookkeeping is stale
    // (a poll-only cycle keeps the frame clock and resizes flowing
    // without racing the dialog for bytes).
    let may <- reads model;
    if may then Input.produce reader timeout_ms else Input.produce_poll_only reader timeout_ms
}

/// A pending `perform_async`: its fiber and the handler for a fiber
/// error. A one-constructor `type` rather than a `struct` because it is
/// generic over the message type.
type PendingTurn (M : Type) {
    waiting (fiber : Fiber M) (on_error : FiberError -> M)
}

def PendingTurn.fiber {M : Type} (t : PendingTurn M) : Fiber M :=
    match t { PendingTurn.waiting f _ => f }

/// The message a finished turn folds in: its result, or `on_error` of
/// why there is none.
def PendingTurn.message {M : Type} (t : PendingTurn M) (r : Result FiberError M) : M :=
    match r {
        Result.ok m => m,
        Result.err e => match t { PendingTurn.waiting _ on_error => on_error e }
    }

/// One frame's result. `loop_more` is the live state the next frame starts
/// from; `loop_done` is quit/EOF.
/// A two-constructor `type`, not a `struct`: it is generic over both `S`
/// and `M` (the same reason `PendingTurn` above is one), and `Option`
/// cannot carry it unambiguously (`none` collides with `Cmd.none`).
type LoopOutcome (S : Type) (M : Type) {
    loop_done,
    loop_more (model : S) (prev : Screen) (reader : InputReader) (pending : List M) (turns : List (PendingTurn M))
}

/// Every pending turn fiber, polled once. A fiber that has completed
/// drops from the list and its result message joins the next batch
/// (messages in fork order); one still running stays. Entries never see
/// a cancelled or already-consumed poll: fork, poll and drop live only
/// here and in `continue_step`, and each handle has exactly this one
/// consumer (`pollFiber`) -- that is what keeps the host's eval errors
/// structurally unreachable. `#[terminating]`: recursion on the list
/// tail; a `pollFiber` never waits.
#[terminating]
def poll_turns {M : Type} (turns : List (PendingTurn M)) : IO (Pair (List M) (List (PendingTurn M))) :=
    match turns {
        List.empty => IO.pure (Pair.pair List.empty List.empty),
        List.cons t rest =>
            // Explicit `Monad.bind`, NOT a do-block: this file's binds
            // dispatch `Monad` over the (polymorphic-native) result the
            // self-hosted checker resolves wrongly here -- mock.mo
            // recorded the same failure and the same cure.
            Monad.bind (pollFiber (PendingTurn.fiber t)) (fn (head : Option (Result FiberError M)) =>
                Monad.bind (poll_turns rest) (fn (tail : Pair (List M) (List (PendingTurn M))) =>
                    IO.pure (split_head head t tail)))
    }

/// `poll_turns`'s fold: a completed fiber's message conses in FRONT of
/// the rest's messages (fork order preserved); a running one stays.
#[partial]
def split_head {M : Type} (head : Option (Result FiberError M)) (t : PendingTurn M) (tail : Pair (List M) (List (PendingTurn M))) : Pair (List M) (List (PendingTurn M)) :=
    match tail {
        Pair.pair tmsgs tturns =>
            match head {
                Option.none => Pair.pair tmsgs (List.cons t tturns),
                Option.some r => Pair.pair (List.cons (PendingTurn.message t r) tmsgs) tturns
            }
    }

/// The produce step: a closed reader folds and draws its FINAL batch
/// (a piped script's last keystrokes still count) and then stops -- a
/// controlled exit, `after_frame` restores after us.
#[terminating]
def after_produce {S : Type} {M : Type} (redraw : S -> Bool) (upd : S -> M -> Pair S (Cmd M)) (vw : S -> Widget) (paints : S -> Bool) (on_ev : Event -> M) (model : S) (prev : Screen) (pending : List M) (turns : List (PendingTurn M)) (out : Pair (List Event) InputReader) : IO (LoopOutcome S M) :=
    match out {
        Pair.pair evs reader2 =>
            let msgs : List M := List.map on_ev evs in
            let dirty : Bool := App.should_draw redraw model pending evs in
            if reader2.closed
            then final_frame upd vw paints reader2 model prev pending msgs
            else step_loop upd vw paints reader2 model prev turns pending msgs dirty
    }

/// The exit draw: one fold, one frame, no recursion -- the loop is over
/// and any `dispatch`/`perform` commands die with it (there is no next
/// frame). A surviving `perform_async` dies too, unforked: a turn
/// nobody will poll -- and the host never runs a dropped action (fork
/// defers), which makes this exit the CHEAPEST of the two backends.
#[terminating]
def final_frame {S : Type} {M : Type} (upd : S -> M -> Pair S (Cmd M)) (vw : S -> Widget) (paints : S -> Bool) (reader : InputReader) (model : S) (prev : Screen) (pending : List M) (msgs : List M) : IO (LoopOutcome S M) := do {
    let batch : List M := List.append pending msgs;
    let stepped <- step_batch upd model batch;
    let _ <- final_draw vw paints reader prev batch stepped;
    IO.pure (LoopOutcome.loop_done : LoopOutcome S M)
}

def final_draw {S : Type} {M : Type} (vw : S -> Widget) (paints : S -> Bool) (reader : InputReader) (prev : Screen) (batch : List M) (stepped : Pair (Pair S (Cmd M)) (Pair (List M) Bool)) : IO Unit :=
    match stepped {
        Pair.pair inner tail => match inner {
            Pair.pair model2 _ => match tail {
                Pair.pair _ forced => do {
                    let frame <- draw_owned vw paints model2 reader prev (List.length batch > 0) forced;
                    return Unit.unit
                }
            }
        }
    }

/// The batch `step_loop` folds: `pending` (last frame's
/// dispatched/performed messages) in front of the freshly produced ones.
#[terminating]
def step_loop {S : Type} {M : Type} (upd : S -> M -> Pair S (Cmd M)) (vw : S -> Widget) (paints : S -> Bool) (reader : InputReader) (model : S) (prev : Screen) (turns : List (PendingTurn M)) (pending : List M) (msgs : List M) (dirty : Bool) : IO (LoopOutcome S M) :=
    let batch : List M := List.append pending msgs in
    do {
        let stepped <- step_batch upd model batch;
        after_step vw paints reader prev turns batch stepped dirty
    }

/// The fold's continuation: `quit` ends the loop, anything else draws
/// the frame (when the batch was nonempty, or `perform` forced a
/// repaint) and recurses with the queued `dispatch`/`perform` messages.
#[terminating]
def after_step {S : Type} {M : Type} (vw : S -> Widget) (paints : S -> Bool) (reader : InputReader) (prev : Screen) (turns : List (PendingTurn M)) (batch : List M) (stepped : Pair (Pair S (Cmd M)) (Pair (List M) Bool)) (dirty : Bool) : IO (LoopOutcome S M) :=
    match stepped {
        Pair.pair inner tail => continue_step vw paints reader prev turns batch inner tail dirty
    }

/// One frame's end: hand the live state back to `frame_step`.
def hand_back {S : Type} {M : Type} (reader : InputReader) (model : S) (prev : Screen) (pending : List M) (turns : List (PendingTurn M)) : IO (LoopOutcome S M) :=
    IO.pure (LoopOutcome.loop_more model prev reader pending turns : LoopOutcome S M)

/// Draw the frame, then continue (or hand back) -- a typed def rather than a
/// do-block in a `match` arm, which the checker mis-infers (AGENTS' recorded
/// "let x <- inside a do-block inside a match arm" shape).
#[terminating]
def resume_after_draw {S : Type} {M : Type} (vw : S -> Widget) (paints : S -> Bool) (reader : InputReader) (prev : Screen) (turns : List (PendingTurn M)) (model2 : S) (pending2 : List M) (dirty : Bool) (forced : Bool) : IO (LoopOutcome S M) := do {
    let frame <- draw_owned vw paints model2 reader prev dirty forced;
    hand_back reader model2 frame pending2 turns
}

/// The `perform_async` arm: fork, draw, and continue with the new handle
/// joined to the pending set.
#[terminating]
def resume_after_fork {S : Type} {M : Type} (vw : S -> Widget) (paints : S -> Bool) (reader : InputReader) (prev : Screen) (turns : List (PendingTurn M)) (model2 : S) (pending2 : List M) (f : Fiber M) (on_error : FiberError -> M) (dirty : Bool) (forced : Bool) : IO (LoopOutcome S M) := do {
    let frame <- draw_owned vw paints model2 reader prev dirty forced;
    hand_back reader model2 frame pending2 (List.cons (PendingTurn.waiting f on_error) turns)
}

/// The `perform_async` arm's fork. Its own def, not a `let f <- ...` in a
/// do-block in a match arm: that shape is a recorded checker trap, and with
/// a generic outcome here it solved the outcome's `M` as the monad (`IO`).
#[terminating]
def resume_after_fork_start {S : Type} {M : Type} (vw : S -> Widget) (paints : S -> Bool) (reader : InputReader) (prev : Screen) (turns : List (PendingTurn M)) (model2 : S) (pending2 : List M) (action : Unit -> IO M) (on_error : FiberError -> M) (dirty : Bool) (forced : Bool) : IO (LoopOutcome S M) := do {
    // The fork IS this frame's delivery: the handle joins the loop's
    // pending set, and the next `loop_app` polls it before it produces.
    // The handle is consumed exactly once -- here it is born, in
    // `poll_turns` it dies.
    let f <- forkIO action;
    resume_after_fork vw paints reader prev turns model2 pending2 f on_error dirty forced
}

#[terminating]
def continue_step {S : Type} {M : Type} (vw : S -> Widget) (paints : S -> Bool) (reader : InputReader) (prev : Screen) (turns : List (PendingTurn M)) (batch : List M) (inner : Pair S (Cmd M)) (tail : Pair (List M) Bool) (dirty : Bool) : IO (LoopOutcome S M) :=
    match inner {
        Pair.pair model2 cmd =>
            match cmd {
                Cmd.quit => IO.pure (LoopOutcome.loop_done : LoopOutcome S M),
                Cmd.perform_async action on_error =>
                    match tail {
                        Pair.pair pending2 forced =>
                            resume_after_fork_start vw paints reader prev turns model2 pending2 action on_error dirty forced
                    },
                _ => match tail {
                    Pair.pair pending2 forced =>
                        resume_after_draw vw paints reader prev turns model2 pending2 dirty forced
                }
            }
    }

/// Fold `update` over the batch: the final model, the surviving command
/// (`quit` short-circuits), the messages the batch's `dispatch`/
/// `perform` commands queued for the next frame, and whether any
/// `perform` fired (which forces the next draw to repaint from blank --
/// see the header comment). `perform` runs real IO, so this (and
/// `step_cmd`) is an `IO` action now, not a pure fold.
#[partial]
def step_batch {S : Type} {M : Type} (upd : S -> M -> Pair S (Cmd M)) (model : S) (msgs : List M) : IO (Pair (Pair S (Cmd M)) (Pair (List M) Bool)) :=
    match msgs {
        List.empty => return (Pair.pair (Pair.pair model Cmd.none) (Pair.pair List.empty false)),
        List.cons m rest =>
            match upd model m {
                Pair.pair model2 cmd => step_cmd upd model2 rest cmd
            }
    }

/// `#[partial]`: `step_batch` and `step_cmd` are mutually recursive
/// on the tail of the message list.
#[partial]
def step_cmd {S : Type} {M : Type} (upd : S -> M -> Pair S (Cmd M)) (model : S) (rest : List M) (cmd : Cmd M) : IO (Pair (Pair S (Cmd M)) (Pair (List M) Bool)) :=
    match cmd {
        Cmd.quit => return (Pair.pair (Pair.pair model Cmd.quit) (Pair.pair List.empty false)),
        Cmd.dispatch d => do {
            let stepped <- step_batch upd model rest;
            return (queue_dispatched d stepped)
        },
        Cmd.perform action => do {
            let m2 <- action unit;
            let stepped <- step_batch upd model (List.cons m2 rest);
            return (force_repaint stepped)
        },
        Cmd.inspect action => do {
            let m2 <- action unit;
            step_batch upd model (List.cons m2 rest)
        },
        // Pass-through, not a fork: `step_cmd`'s shape has no room for a
        // fiber handle, and its `rest` has nowhere to go but the
        // unprocessed-message queue. The cmd rides back OUT as this
        // batch's survivor (`continue_step` consumes it there and forks);
        // `rest` re-queues as the next frame's pending, so a SECOND
        // perform_async in the same batch forks, in order, one iteration
        // later.
        Cmd.perform_async action on_error =>
            return (Pair.pair (Pair.pair model (Cmd.perform_async action on_error)) (Pair.pair rest false)),
        Cmd.none => step_batch upd model rest
    }

/// `dispatch`'s queueing: `d` rides in FRONT of whatever the rest of the
/// batch already queued (the same order `step_cmd`'s own recursion
/// produces one message at a time).
def queue_dispatched {S : Type} {M : Type} (d : M) (stepped : Pair (Pair S (Cmd M)) (Pair (List M) Bool)) : Pair (Pair S (Cmd M)) (Pair (List M) Bool) :=
    match stepped {
        Pair.pair inner tail => match tail {
            Pair.pair pend forced => Pair.pair inner (Pair.pair (List.cons d pend) forced)
        }
    }

/// `perform` fired: force the forward flag on, whatever the rest of the
/// batch decided.
def force_repaint {S : Type} {M : Type} (stepped : Pair (Pair S (Cmd M)) (Pair (List M) Bool)) : Pair (Pair S (Cmd M)) (Pair (List M) Bool) :=
    match stepped {
        Pair.pair inner tail => match tail {
            Pair.pair pend _ => Pair.pair inner (Pair.pair pend true)
        }
    }

/// One frame's plan: whether the terminal must be cleared first, and the
/// deltas to write after that.
///
/// THREE CASES, and the third is why `repaint` exists.
///
/// A size change cannot be diffed cell-by-cell (the terminal may have reflowed
/// the old content), so it clears and repaints from a blank model. An ordinary
/// frame diffs against `prev`, which is exact. A FORCED frame knows `prev` no
/// longer describes the terminal -- a `perform` wrote to it directly -- so it
/// must repaint EVERY cell.
///
/// Diffing against a blank screen is not that repaint, and believing it was is
/// what left the picker's text on screen after the list went away: a cell that
/// is blank in the new frame EQUALS the blank baseline, so it produced no
/// delta, and the glyph underneath survived. `repaint` emits a delta for every
/// cell instead.
pub def frame_plan (prev : Screen) (screen : Screen) (forced : Bool) : Pair Bool (List CellDelta) :=
    let same : Bool := Bool.and (prev.rows == screen.rows) (prev.cols == screen.cols) in
    let clear : Bool := Bool.not same in
    let deltas : List CellDelta :=
        if clear
        then diff (empty_screen screen.rows screen.cols) screen
        else if forced
        then repaint screen
        else diff prev screen in
    Pair.pair clear deltas

/// Every cell of `screen`, as deltas -- a repaint that assumes nothing about
/// what is on the terminal.
///
/// A BLANK CELL STILL GETS A DELTA, which is the whole point: `apply_one` emits
/// a space for it, so a region the new frame leaves empty is genuinely erased.
/// A wide glyph's continuation cell is the exception `apply_one` already
/// handles (its left neighbour paints both columns).
pub def repaint (screen : Screen) : List CellDelta :=
    repaint_rows screen.row_cells 0 List.empty

/// The rows of a repaint, in order. `#[terminating]` because the recursion is
/// on the row list, which the checker cannot see through the nested walk.
///
/// THE ROW IS PREPENDED REVERSED, SO THE FINAL REVERSE MAKES IT ASCENDING.
/// `repaint_row` accumulates each row LAST CELL FIRST, and `acc` holds the rows
/// already done the same way; reversing the whole list at the end therefore
/// turns each row ascending and the rows into reading order. That ordering is
/// not cosmetic: `apply_deltas` tracks the cursor across the list, so a cell
/// that is exactly where the previous one left the cursor costs ONE byte
/// instead of a ten-byte `ESC[r;cH`. Emitting the row backwards meant every
/// cell paid for a cursor move -- measured on a 120x40 frame, 61804 bytes
/// against 610 for the same screen in order.
#[terminating]
def repaint_rows (rows : List (List Cell)) (row : I64) (acc : List CellDelta) : List CellDelta :=
    match rows {
        List.empty => List.reverse acc,
        List.cons cells rest =>
            repaint_rows rest (row + 1) (List.append (repaint_row cells row 0 List.empty) acc)
    }

/// One row's cells as deltas, right to left so `acc` stays in reverse order.
#[terminating]
def repaint_row (cells : List Cell) (row : I64) (col : I64) (acc : List CellDelta) : List CellDelta :=
    match cells {
        List.empty => acc,
        List.cons cell rest =>
            repaint_row rest row (col + 1) (List.cons (CellDelta.set row col cell) acc)
    }

/// ESC[2J + home: a real erase before repainting at a new geometry.
def clear_before_paint : IO Unit := do {
    Terminal.clear_screen;
    Terminal.cursor_move 0 0
}

/// A screen no terminal has: the `prev` a frame leaves when it did not
/// own the screen. Its size never matches, so the next owned frame takes
/// `frame_plan`'s clear branch and repaints everything the other painter
/// left behind.
pub def App.stale_screen : Screen := empty_screen 0 0

/// Whether this frame may write: false while another painter owns the
/// screen (the `app_ticked` `paints` predicate, on the folded state).
pub def App.draw_plan {S : Type} (paints : S -> Bool) (model : S) (prev : Screen) : Option Screen :=
    if paints model then Option.some prev else Option.none

/// `draw_frame` behind the ownership gate: a frame that does not own the
/// screen writes nothing and leaves `App.stale_screen` as the next `prev`.
def draw_owned {S : Type} (vw : S -> Widget) (paints : S -> Bool) (model : S) (reader : InputReader) (prev : Screen) (dirty : Bool) (forced : Bool) : IO Screen :=
    match App.draw_plan paints model prev {
        Option.none => IO.pure App.stale_screen,
        // Back from a stale frame: draw even an otherwise quiet batch.
        Option.some p => draw_frame vw model reader p (Bool.or dirty (p.rows == 0)) forced,
    }

/// Render the model into a fresh screen and write the diff against
/// `prev` -- unless the batch was empty AND no `perform` forced a
/// repaint (nothing moved, no write). See `frame_plan` for the clear rule.
def draw_frame {S : Type} (vw : S -> Widget) (model : S) (reader : InputReader) (prev : Screen) (dirty : Bool) (forced : Bool) : IO Screen :=
    if Bool.not dirty && Bool.not forced
    then return prev
    else do {
        let screen : Screen :=
            render (vw model) (mk_rect 0 0 reader.last_cols reader.last_rows)
                (empty_screen reader.last_rows reader.last_cols);
        match frame_plan prev screen forced {
            Pair.pair clear deltas => do {
                let _ <- if clear then clear_before_paint else IO.pure Unit.unit;
                IO.write_stdout (apply_deltas deltas);
                IO.flush_stdout;
                return screen
            }
        }
    }

/// The exit handshake: alternate screen off, cursor back, cooked
/// mode. Every controlled exit lands here; nothing else writes these
/// sequences, so an app cannot half-restore.
def restore_terminal : IO Unit := do {
    // Reset the SGR state FIRST: the app's last frame may have ended on a
    // styled cell (plan mode's status bar is green), and the shell must
    // never inherit it.
    Terminal.reset_style;
    // Pop the keyboard-protocol flag this app pushed (a POP, not an
    // "off", so a shell that set its own flags gets them back).
    Terminal.disable_keyboard_enhancement;
    Terminal.disable_bracketed_paste;
    Terminal.disable_mouse;
    Terminal.disable_focus;
    Terminal.enable_autowrap;
    Terminal.leave_alt_screen;
    Terminal.cursor_show;
    let _ <- Terminal.leave_raw_mode;
    // The setup/restore writes bypass draw_frame's flush; without this
    // an app that never drew (immediate EOF) would lose its restore.
    IO.flush_stdout;
    return Unit.unit
}
