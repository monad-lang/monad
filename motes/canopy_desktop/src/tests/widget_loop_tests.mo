// The widget loop's pure half: the timer queue and the command interpreter.
//
// The loop's IO (a window, a wait) can only be gated by the windowed example;
// everything that decides WHICH message fires WHEN is pure, and that is where the bugs
// are. A timer queue that fires late, a `dispatch` that runs out of order, an `after`
// that never fires -- each is invisible in a windowed run until the app simply stops
// updating.
use canopy::types {Element}
use canopy_paint {Color}
use lib::widget_loop {
    Program, Program.on_start, Session, Session.model, Session.timers, Timer, Timer.due_at, Timer.msg,
    Timer.seq, Turn, Turn.session, Turn.stop, apply_msg, drop_timer, due_timer, earliest, program_of,
    program_with_start, queue_timer, run_batch, session_start, wait_ms,
}
use trunk::command {Command}

/// A message type with a payload, so "which message" is observable.
type Tick {
    tick (n : I64),
    stop_now,
}

/// A model that counts.
def start_model : I64 := 0i64

/// Fold a tick.
def update (n : I64) (m : Tick) : Pair I64 (Command Unit Tick Unit) :=
    match m {
        Tick.tick k => Pair.pair (I64.add n k) (Command.none),
        Tick.stop_now => Pair.pair n (Command.quit),
    }

/// A view nothing draws.
def view (n : I64) : Element Tick :=
    Element.text "x" 12.0 (Color.black)

/// A program that counts.
def prog : Program I64 Tick := program_of start_model update view

/// An empty session.
def empty : Session I64 Tick := session_start start_model

/// One tick of `k`, due at `ms`.
def t_at (ms : I64) (k : I64) (seq : I64) : Timer Tick :=
    Timer.timer ms seq (Tick.tick k)

// ═══ The queue ═══

#[test]
def test_nothing_is_due_before_its_time : Bool :=
    let s : Session I64 Tick := queue_timer empty 0i64 100i64 (Tick.tick 1i64) in
    match due_timer 50i64 (Session.timers s) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_a_timer_fires_at_its_deadline : Bool :=
    // "At", not "after": a due instant is inclusive. Excluding it would make a
    // zero-delay `dispatch` never fire and every one of them hang the loop.
    let s : Session I64 Tick := queue_timer empty 0i64 100i64 (Tick.tick 1i64) in
    match due_timer 100i64 (Session.timers s) {
        Option.none => false,
        Option.some tm => I64.beq (Timer.due_at tm) 100i64,
    }

#[test]
def test_the_earliest_due_timer_wins : Bool :=
    // Two due; the smaller deadline fires first, whatever order it was queued in.
    let s : Session I64 Tick := queue_timer empty 0i64 300i64 (Tick.tick 3i64) in
    let s2 : Session I64 Tick := queue_timer s 0i64 100i64 (Tick.tick 1i64) in
    match due_timer 500i64 (Session.timers s2) {
        Option.none => false,
        Option.some tm => I64.beq (Timer.due_at tm) 100i64,
    }

#[test]
def test_ties_break_in_submission_order : Bool :=
    // Two zero-delay dispatches must run in the order they were queued. The list is
    // kept newest-first, so "take the list head" would run them backwards -- which is
    // why this is asserted rather than assumed.
    let s : Session I64 Tick := queue_timer empty 0i64 0i64 (Tick.tick 1i64) in
    let s2 : Session I64 Tick := queue_timer s 0i64 0i64 (Tick.tick 2i64) in
    match due_timer 0i64 (Session.timers s2) {
        Option.none => false,
        Option.some tm => I64.beq (Timer.seq tm) 0i64,
    }

#[test]
def test_earliest_takes_the_smallest_deadline : Bool :=
    let ts : List (Timer Tick) := List.cons (t_at 300i64 3i64 0i64)
        (List.cons (t_at 10i64 1i64 1i64) List.empty) in
    match earliest ts {
        Option.none => false,
        Option.some tm => I64.beq (Timer.due_at tm) 10i64,
    }

#[test]
def test_the_wait_is_capped_by_the_next_deadline : Bool :=
    // A wait longer than the next timer would miss it; a wait of 16 ms regardless would
    // burn a core. `wait_ms` is the smaller of the two.
    let ts : List (Timer Tick) := List.cons (t_at 100i64 1i64 0i64) List.empty in
    I64.beq (wait_ms 60i64 ts) 40i64

#[test]
def test_an_overdue_timer_waits_no_longer : Bool :=
    let ts : List (Timer Tick) := List.cons (t_at 100i64 1i64 0i64) List.empty in
    I64.beq (wait_ms 200i64 ts) 0i64

#[test]
def test_no_timers_means_the_poll_interval : Bool :=
    I64.beq (wait_ms 0i64 List.empty) 16i64

#[test]
def test_dropping_a_timer_removes_exactly_one : Bool :=
    let ts : List (Timer Tick) := List.cons (t_at 10i64 1i64 0i64)
        (List.cons (t_at 20i64 2i64 1i64) List.empty) in
    I64.beq (List.length (drop_timer ts 0i64)) 1i64
        && I64.beq (List.length (drop_timer ts 9i64)) 2i64

// ═══ Commands ═══

#[test]
def test_an_update_that_returns_none_just_changes_the_model : Bool :=
    let turn : Turn I64 Tick := apply_msg prog empty 0i64 (Tick.tick 1i64) in
    Bool.not (Turn.stop turn) && I64.beq (Session.model (Turn.session turn)) 1i64

#[test]
def test_quit_stops_the_loop : Bool :=
    Turn.stop (apply_msg prog empty 0i64 Tick.stop_now)

#[test]
def test_after_queues_a_timer_rather_than_firing_now : Bool :=
    // The distinction that makes `after` useful: it must NOT deliver the message in
    // this batch, or a self-rescheduling update recurses forever.
    let p : Program I64 Tick := program_of start_model
        (fn (_n : I64) (_m : Tick) => Pair.pair 0i64 (Command.after 50i64 (Tick.tick 1i64)))
        view in
    let turn : Turn I64 Tick := apply_msg p empty 1000i64 (Tick.tick 0i64) in
    let s : Session I64 Tick := Turn.session turn in
    Bool.not (Turn.stop turn)
        && I64.beq (List.length (Session.timers s)) 1i64
        && I64.beq (Timer.due_at (first_timer (Session.timers s))) 1050i64

#[test]
def test_a_batch_runs_every_command : Bool :=
    let cmds : List (Command Unit Tick Unit) :=
        List.cons (Command.after 10i64 (Tick.tick 1i64))
            (List.cons (Command.after 20i64 (Tick.tick 2i64)) List.empty) in
    let turn : Turn I64 Tick := run_batch empty 0i64 cmds in
    Bool.not (Turn.stop turn) && I64.beq (List.length (Session.timers (Turn.session turn))) 2i64

#[test]
def test_a_batch_stops_at_a_quit : Bool :=
    let cmds : List (Command Unit Tick Unit) :=
        List.cons Command.quit (List.cons (Command.after 10i64 (Tick.tick 1i64)) List.empty) in
    Turn.stop (run_batch empty 0i64 cmds)

#[test]
def test_dispatch_queues_a_zero_delay_message : Bool :=
    // `dispatch` is "the next message in this batch". It becomes a zero-delay timer, so
    // it fires on the loop's next turn rather than recursing inside `update`, which is
    // what keeps a self-dispatching update from blowing the stack.
    let p : Program I64 Tick := program_of start_model
        (fn (_n : I64) (_m : Tick) => Pair.pair 0i64 (Command.dispatch (Tick.tick 1i64)))
        view in
    let s : Session I64 Tick := Turn.session (apply_msg p empty 0i64 (Tick.tick 0i64)) in
    I64.beq (List.length (Session.timers s)) 1i64
        && I64.beq (Timer.due_at (first_timer (Session.timers s))) 0i64

#[test]
def test_a_dispatched_message_then_folds_into_the_model : Bool :=
    // End to end: turn 1 queues, turn 2 fires and changes the model.
    let p : Program I64 Tick := program_of start_model
        (fn (n : I64) (m : Tick) =>
            match m {
                Tick.tick k => Pair.pair (I64.add n k) (Command.dispatch (Tick.tick 10i64)),
                Tick.stop_now => Pair.pair n (Command.quit),
            }) view in
    let s1 : Session I64 Tick := Turn.session (apply_msg p empty 0i64 (Tick.tick 1i64)) in
    match due_timer 0i64 (Session.timers s1) {
        Option.none => false,
        Option.some tm =>
            let s2 : Session I64 Tick :=
                Session.with_timers s1 (drop_timer (Session.timers s1) (Timer.seq tm)) in
            let s3 : Session I64 Tick := Turn.session (apply_msg p s2 0i64 (Timer.msg tm)) in
            I64.beq (Session.model s3) 11i64,
    }

#[test]
def test_the_startup_command_is_available : Bool :=
    // A program that begins on its own. The widget gate depends on this: an offscreen
    // SDL window produces no events at all, so an app that only reacted to input would
    // present one frame and exit.
    let p : Program I64 Tick := program_with_start start_model update view
        (Command.after 100i64 Tick.stop_now) in
    match Program.on_start p {
        Command.after ms m => I64.beq ms 100i64,
        _ => false,
    }

/// The first timer of a list, or a zero timer.
def first_timer (ts : List (Timer Tick)) : Timer Tick :=
    match ts {
        List.empty => Timer.timer 0i64 0i64 (Tick.tick 0i64),
        List.cons t rest => t,
    }
