/// A widget-aware desktop loop: the window from `desktop.mo`, with runtime widget
/// state, themed painting, keyboard focus and a `Command`-returning `update`.
///
/// `desktop.mo`'s `run` is the loop the counter gate uses: lay the tree out, route a
/// press to a message, fold the model. That is all a counter needs. A widget app
/// needs four more things, and each is a separate concern:
///
///   1. **Widget state.** A caret, a scroll offset, a hover flag. The runtime owns
///      them (`canopy::widget`), so the loop carries a `WidgetStates` beside the
///      model.
///   2. **The widget-aware router.** `canopy::event::dispatch`, because hover, drag,
///      wheel and keys are state changes rather than messages.
///   3. **Themed painting.** `canopy_theme::themed` over the display list, so a
///      tagged widget gets its chrome. A caller with no theme gets the untinted
///      display list, which is the documented degradation.
///   4. **Commands.** An `update` returning `Command` can ask for a delayed message
///      or a second one, which is what makes an app's own timers expressible without
///      the runtime knowing about them.
///
/// ## What is interpreted, and what is dropped
///
/// `none`, `quit`, `dispatch`, `batch` and `after` -- the portable core, the same
/// set `trunk`'s pure fold treats as meaningful. `perform` and `extension` are host
/// effects and are DROPPED: this loop has no effect interpreter, and a canopy app
/// that needs one should express it as a message. That is a deliberate limitation
/// rather than an oversight -- `Command`'s `E` parameter exists so a host with an
/// effect type can use it, and canopy's host effect type would be `Unit`.
///
/// `after` is honoured with a deadline queue: the loop keeps a list of due timers and
/// fires whatever is due before each wait. As simple as a scheduler can be and still
/// be one.
///
/// ## Frames are damage-driven, redraws are not
///
/// A frame is redrawn when the router says so (a message, a hover change, a drag) or
/// when a timer fires. The damage list is reported so a caller can upload less, but
/// the paint path here still uploads the whole canvas: `SDL_UpdateTexture` takes one
/// rectangle, and the plan's note is right that batching several is the next step.
/// Correct first.
use canopy::types {Element, Event, FontId, Modifiers, Primitive}
use canopy_layout {Rect}
use canopy_paint {Color}
use canopy::event {dispatch_metrics,
    Routed, Routed.clipboard, Routed.focus_to, Routed.handled, Routed.messages, Routed.redraw,
    Routed.widgets, pointer_after,
}
use canopy::headless {Frame, layout_frame, layout_frame_state, Frame.elements, Frame.items, Frame.prims, Frame.rects_of}
use canopy::keys {key_escape, key_tab}
use canopy {DisplayList, Drawn, scale_prims, scroll_extents}
use canopy::widget {
    Status, Status.focused, Status.hovered, Status.pressed, WidgetId, WidgetState,
    WidgetStates, WidgetStates.count, WidgetStates.set, WidgetState.with_focus,
    WidgetStates.statuses,
}
use canopy_layout {Point, Size, TextMetrics, TextMetrics.font}
use canopy_theme {Theme, light_of, themed}
use canopy_raster {Canvas, Canvas.new, Canvas.width, ImageStore, ImageStore.empty, MaskEntry}
use canopy_text {Font, font}
use sdl3 {
    SdlError, SdlError.message, SdlEvent, Window, close, init, last_error, present, ticks, wait,
    Window.close, Window.create, Window.height, Window.renderer_name, Window.resize, Window.width,
    start_text_input, stop_text_input,
}
use trunk::command {Command}
use lib::shell {
    Painted, area_of, clipboard_event, copy_to_clipboard, frame_of, paint, paint_images,
    paint_font_images, paint_font_images_cached, Caches, pixels_of, show, to_canopy,
}

/// A pending `Command.after`, as the loop stores it.
///
/// A parameterized `type` because it carries `Msg`; a `struct` cannot, which is why
/// this is not one.
pub type Timer (Msg : Type) {
    timer (due_at : I64) (seq : I64) (msg : Msg),
}

/// The instant this timer is due, in milliseconds since the loop started.
pub def Timer.due_at {Msg : Type} (t : Timer Msg) : I64 :=
    timer_due t

/// The message this timer will deliver.
pub def Timer.msg {Msg : Type} (t : Timer Msg) : Msg :=
    timer_msg t

/// The submission order, which breaks ties between timers due at the same instant.
pub def Timer.seq {Msg : Type} (t : Timer Msg) : I64 :=
    timer_seq t

#[partial]
def timer_due {Msg : Type} (t : Timer Msg) : I64 :=
    match t { Timer.timer d _ _ => d }

#[partial]
def timer_msg {Msg : Type} (t : Timer Msg) : Msg :=
    match t { Timer.timer _ _ m => m }

#[partial]
def timer_seq {Msg : Type} (t : Timer Msg) : I64 :=
    match t { Timer.timer _ s _ => s }

/// A program: an initial model, an `update` that may return a command, and a `view`.
// The closures live in a flat constructor rather than nested in `Pair`s, because a
// function type inside a `Pair` type argument does not parse -- `Pair S (Pair (S -> R) ...)`
// reads its arrow as the end of the argument list. Plain fields are the shape that
// works, and each projection below is written once.
pub type Program (S : Type) (Msg : Type) {
    program
        (start : S)
        (update : (S -> Msg -> Pair S (Command Unit Msg Unit)))
        (draw : (S -> Element Msg))
        (on_start : (Command Unit Msg Unit))
        /// The images the view's `Primitive.image` handles name.
        ///
        /// The STORE belongs to the program rather than to the loop's session: the
        /// pixels are decoded once, at startup, and every frame draws the same ones.
        /// A view is pure and cannot allocate, so a picture has to be registered before
        /// the first frame -- which is what `program_with_images` is for. The default is
        /// empty, and an unknown handle draws the placeholder block.
        (images : ImageStore)
        /// The face the renderer draws with.
        ///
        /// Carried by the PROGRAM rather than parsed per frame: `canopy_text::font`
        /// rebuilds the byte array and the cmap every call, which measured at
        /// 0.45-0.6 s per frame on the widget gallery -- more than the drawing
        /// itself. The constructors use `canopy_text`'s bundled face, which is what
        /// `canopy_text::metrics` measured with, so layout and glyphs agree.
        (face : Font)
        /// How a keystroke no widget claimed becomes a message.
        ///
        /// `None` is "this app has no shortcut table" and is what every constructor
        /// below defaults to, so an app that ignores keys costs nothing. `Some k` is
        /// what makes an app-level shortcut expressible at all: `canopy::event` routes
        /// a key to the focused FIELD or SPLITTER, and everything else is a key nothing
        /// claimed -- Escape included, which the runtime also uses to release focus.
        /// Both may act on it: the router releases focus and the app quits, and that is
        /// the behaviour a user expects from Escape in a window with no modal state.
        (on_key : Option (String -> Msg)),
}

/// The model a program starts from.
pub def Program.start {S : Type} {Msg : Type} (p : Program S Msg) : S :=
    program_start p

/// The `view` function.
pub def Program.draw {S : Type} {Msg : Type} (p : Program S Msg) : (S -> Element Msg) :=
    program_draw p

/// The `update` function.
pub def Program.update {S : Type} {Msg : Type} (p : Program S Msg)
    : (S -> Msg -> Pair S (Command Unit Msg Unit)) :=
    program_fn p

/// What the loop runs once, before the first event.
///
/// This is how an app starts work without a user action: an `after` that kicks off a
/// tick, a `dispatch` that seeds the model. Elm gets it for free (the initial `Cmd` is
/// part of `Program`); without it a timer-driven app cannot start, because a `Program`
/// is otherwise inert until the first event -- and an offscreen window has no events.
pub def Program.on_start {S : Type} {Msg : Type} (p : Program S Msg) : Command Unit Msg Unit :=
    program_on_start p

// The projections. Every pattern binds ALL fields -- the ones it does not answer to
// `_` -- rather than stopping early with a rest pattern.
//
// That is not style, it is a codegen requirement: `lang/src/elim_lower.mo` peels one
// lambda per constructor field and rejects a minor with fewer (`Term.elim minor has fewer
// lambdas than its constructor has fields`). So `Program.program s rest => s` fails to
// compile while `Program.program s u d c => s` is fine. Nothing catches it until a def is
// REACHABLE from a built binary, which is why only the windowed gate ever saw it: the
// unit tests reach the other three projections and never `Program.start`.
#[partial]
def program_start {S : Type} {Msg : Type} (p : Program S Msg) : S :=
    match p { Program.program s u d c i f k => s }

#[partial]
def program_fn {S : Type} {Msg : Type} (p : Program S Msg)
    : (S -> Msg -> Pair S (Command Unit Msg Unit)) :=
    match p { Program.program s u d c i f k => u }

#[partial]
def program_draw {S : Type} {Msg : Type} (p : Program S Msg) : (S -> Element Msg) :=
    match p { Program.program s u d c i f k => d }

#[partial]
def program_on_start {S : Type} {Msg : Type} (p : Program S Msg) : Command Unit Msg Unit :=
    match p { Program.program s u d c i f k => c }

/// The images the view's `Primitive.image` handles name.
#[partial]
def program_images {S : Type} {Msg : Type} (p : Program S Msg) : ImageStore :=
    match p { Program.program s u d c i f k => i }

/// The images the view's `Primitive.image` handles name.
pub def Program.images {S : Type} {Msg : Type} (p : Program S Msg) : ImageStore :=
    program_images p

/// The face the renderer draws the view with.
#[partial]
def program_face {S : Type} {Msg : Type} (p : Program S Msg) : Font :=
    match p { Program.program s u d c i f k => f }

pub def Program.font {S : Type} {Msg : Type} (p : Program S Msg) : Font :=
    program_face p

/// How a keystroke no widget claimed becomes a message.
#[partial]
def program_on_key {S : Type} {Msg : Type} (p : Program S Msg) : Option (String -> Msg) :=
    match p { Program.program s u d c i f k => k }

pub def Program.on_key {S : Type} {Msg : Type} (p : Program S Msg) : Option (String -> Msg) :=
    program_on_key p

/// Build a program from its four parts, with no images and no key handler.
def program_mk {S : Type} {Msg : Type} (start : S)
    (update : (S -> Msg -> Pair S (Command Unit Msg Unit))) (draw : (S -> Element Msg))
    (on_start : Command Unit Msg Unit) : Program S Msg :=
    Program.program start update draw on_start ImageStore.empty (font unit) Option.none

/// A program from its three parts, with nothing to run at startup.
///
/// The common case: an app that waits for the user. `program_with_start` is for one that
/// wants to begin on its own (a clock, a poll, an animated splash).
pub def program_of {S : Type} {Msg : Type} (start : S)
    (update : (S -> Msg -> Pair S (Command Unit Msg Unit))) (draw : (S -> Element Msg))
    : Program S Msg :=
    program_mk start update draw Command.none

/// A program that also does something before the first event.
pub def program_with_start {S : Type} {Msg : Type} (start : S)
    (update : (S -> Msg -> Pair S (Command Unit Msg Unit))) (draw : (S -> Element Msg))
    (on_start : Command Unit Msg Unit) : Program S Msg :=
    program_mk start update draw on_start

/// A program whose view draws pictures.
///
/// `images` is the store the view's handles name -- `canopy_raster::ImageStore.add`'s
/// answer, decoded once before the loop starts. Kept as its own constructor rather than
/// a parameter on `program_of` because most apps have no pictures, and a `Program` built
/// with an empty store is the same value either way.
pub def program_with_images {S : Type} {Msg : Type} (start : S)
    (update : (S -> Msg -> Pair S (Command Unit Msg Unit))) (draw : (S -> Element Msg))
    (on_start : Command Unit Msg Unit) (images : ImageStore) : Program S Msg :=
    Program.program start update draw on_start images (font unit) Option.none

/// A program that also wants every keystroke no widget claimed.
///
/// The app-level shortcut table: `on_key` is called with the portable key name
/// (`"Escape"`, `"q"`, `"ArrowLeft"`) and answers the message to fold, so quitting on
/// Escape or toggling a panel with a letter needs no new event type and no access to the
/// loop. A key a FIELD or SPLITTER claimed never reaches it.
pub def program_with_keys {S : Type} {Msg : Type} (start : S)
    (update : (S -> Msg -> Pair S (Command Unit Msg Unit))) (draw : (S -> Element Msg))
    (on_start : Command Unit Msg Unit) (on_key : String -> Msg) : Program S Msg :=
    Program.program start update draw on_start ImageStore.empty (font unit) (Option.some on_key)

/// The images-and-keys form, which is what the widget gallery uses: a decoded picture
/// in the view and an Escape that quits.
pub def program_with_images_keys {S : Type} {Msg : Type} (start : S)
    (update : (S -> Msg -> Pair S (Command Unit Msg Unit))) (draw : (S -> Element Msg))
    (on_start : Command Unit Msg Unit) (images : ImageStore) (on_key : String -> Msg)
    : Program S Msg :=
    Program.program start update draw on_start images (font unit) (Option.some on_key)

/// The model plus everything the runtime owns: the widget table, the pending timers,
/// and the loop's own bookkeeping.
///
/// A parameterized `type` (one constructor, one projection each) rather than a
/// struct, because it carries `S`. The alternative -- a one-field wrapper struct plus
/// loose parameters -- is what `desktop.mo`'s loop does and it makes every recursive
/// call eleven arguments long.
pub type Session (S : Type) (Msg : Type) {
    session (parts : Pair S (Pair WidgetStates (Pair (List (Timer Msg)) (Pair I64 (Pair Point I64))))),
}

/// The session's parts, unpacked once.
///
/// Six fields, nested rather than written flat, because a six-binder positional match
/// needs five wildcards per projection -- and the style ratchet counts exactly that.
/// This is the same shape `Turn` and `canopy::event`'s `Routed` use.
def session_parts {S : Type} {Msg : Type} (s : Session S Msg)
    : Pair S (Pair WidgetStates (Pair (List (Timer Msg)) (Pair I64 (Pair Point I64)))) :=
    match s { Session.session p => p }

pub def Session.model {S : Type} {Msg : Type} (s : Session S Msg) : S :=
    session_model s

pub def Session.widgets {S : Type} {Msg : Type} (s : Session S Msg) : WidgetStates :=
    session_widgets s

pub def Session.focused {S : Type} {Msg : Type} (s : Session S Msg) : I64 :=
    session_focused s

pub def Session.pointer {S : Type} {Msg : Type} (s : Session S Msg) : Point :=
    session_pointer s

pub def Session.timers {S : Type} {Msg : Type} (s : Session S Msg) : List (Timer Msg) :=
    session_timers s

pub def Session.next_seq {S : Type} {Msg : Type} (s : Session S Msg) : I64 :=
    session_next_seq s

def session_model {S : Type} {Msg : Type} (s : Session S Msg) : S :=
    match session_parts s {
        Pair.pair m rest => m,
    }

def session_widgets {S : Type} {Msg : Type} (s : Session S Msg) : WidgetStates :=
    match session_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair w inner => w,
            },
    }

def session_timers {S : Type} {Msg : Type} (s : Session S Msg) : List (Timer Msg) :=
    match session_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair w inner =>
                    match inner {
                        Pair.pair t tail => t,
                    },
            },
    }

def session_focused {S : Type} {Msg : Type} (s : Session S Msg) : I64 :=
    match session_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair w inner =>
                    match inner {
                        Pair.pair t tail =>
                            match tail {
                                Pair.pair f tail2 => f,
                            },
                    },
            },
    }

def session_pointer {S : Type} {Msg : Type} (s : Session S Msg) : Point :=
    match session_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair w inner =>
                    match inner {
                        Pair.pair t tail =>
                            match tail {
                                Pair.pair f tail2 =>
                                    match tail2 {
                                        Pair.pair p n => p,
                                    },
                            },
                    },
            },
    }

def session_next_seq {S : Type} {Msg : Type} (s : Session S Msg) : I64 :=
    match session_parts s {
        Pair.pair m rest =>
            match rest {
                Pair.pair w inner =>
                    match inner {
                        Pair.pair t tail =>
                            match tail {
                                Pair.pair f tail2 =>
                                    match tail2 {
                                        Pair.pair p n => n,
                                    },
                            },
                    },
            },
    }

/// Build a session from its six parts.
def session_of {S : Type} {Msg : Type} (model : S) (ws : WidgetStates)
    (timers : List (Timer Msg)) (focused : I64) (pointer : Point) (seq : I64)
    : Session S Msg :=
    let tail : Pair Point I64 := Pair.pair pointer seq in
    let t2 : Pair I64 (Pair Point I64) := Pair.pair focused tail in
    let t3 : Pair (List (Timer Msg)) (Pair I64 (Pair Point I64)) := Pair.pair timers t2 in
    let t4 : Pair WidgetStates (Pair (List (Timer Msg)) (Pair I64 (Pair Point I64))) :=
        Pair.pair ws t3 in
    let parts : Pair S (Pair WidgetStates (Pair (List (Timer Msg)) (Pair I64 (Pair Point I64)))) :=
        Pair.pair model t4 in
    Session.session parts

/// The session a fresh program starts in.
pub def session_start {S : Type} {Msg : Type} (start : S) : Session S Msg :=
    let p : Point := { x := 0.0, y := 0.0 } in
    session_of start WidgetStates.empty List.empty (-1i64) p 0i64

/// `s` with a new model, table and focus -- what a routed event produces.
pub def Session.with_state {S : Type} {Msg : Type} (s : Session S Msg) (model : S)
    (ws : WidgetStates) (focused : I64) : Session S Msg :=
    session_of model ws (Session.timers s) focused (Session.pointer s) (Session.next_seq s)

/// `s` with a new widget table.
pub def Session.with_widgets {S : Type} {Msg : Type} (s : Session S Msg) (ws : WidgetStates)
    : Session S Msg :=
    Session.with_state s (Session.model s) ws (Session.focused s)

/// `s` with a new pointer position.
pub def Session.with_pointer {S : Type} {Msg : Type} (s : Session S Msg) (p : Point)
    : Session S Msg :=
    session_of (Session.model s) (Session.widgets s) (Session.timers s)
        (Session.focused s) p (Session.next_seq s)

/// `s` with new pending timers.
pub def Session.with_timers {S : Type} {Msg : Type} (s : Session S Msg) (t : List (Timer Msg))
    : Session S Msg :=
    session_of (Session.model s) (Session.widgets s) t (Session.focused s)
        (Session.pointer s) (Session.next_seq s)

// ═══ Running a command ═══

/// What a command asked the loop to do: continue, or stop.
pub type Turn (S : Type) (Msg : Type) {
    turn (session : Session S Msg) (stop : Bool) (fired : Bool),
}

pub def Turn.session {S : Type} {Msg : Type} (st : Turn S Msg) : Session S Msg :=
    turn_session st

/// Whether the program asked to quit.
pub def Turn.stop {S : Type} {Msg : Type} (st : Turn S Msg) : Bool :=
    turn_stop st

/// Whether this turn did any work -- a timer fired, or a message was folded.
///
/// The loop uses it as the "repaint" signal. It cannot compare two MODELS (no `Eq S`),
/// so a turn that ran `update` has to say so itself. Comparing timer-queue lengths does
/// not work either: a self-rescheduling timer (`after n tick` from inside `tick`) leaves
/// the length unchanged and the window would freeze on its first frame.
pub def Turn.fired {S : Type} {Msg : Type} (st : Turn S Msg) : Bool :=
    turn_fired st

#[partial]
def turn_session {S : Type} {Msg : Type} (st : Turn S Msg) : Session S Msg :=
    match st { Turn.turn s _ _ => s }

#[partial]
def turn_stop {S : Type} {Msg : Type} (st : Turn S Msg) : Bool :=
    match st { Turn.turn _ b f => b }

#[partial]
def turn_fired {S : Type} {Msg : Type} (st : Turn S Msg) : Bool :=
    match st { Turn.turn _ _ f => f }

/// Fold `msg` through `update` and interpret the command it returned.
///
/// `now` is the loop's current instant, so an `after` can be stamped without the
/// folding code calling `ticks` (which would make it untestable).
pub def apply_msg {S : Type} {Msg : Type} (p : Program S Msg) (s : Session S Msg) (now : I64)
    (msg : Msg) : Turn S Msg :=
    match fold_update p (Session.model s) msg {
        Pair.pair model cmd =>
            let s2 : Session S Msg := Session.with_state s model (Session.widgets s)
                (Session.focused s) in
            run_command s2 now cmd,
    }

/// `update` applied, through a def rather than through `Program.update`.
///
/// `Program.update p (model) msg` -- selecting a function FIELD out of a constructor and
/// then applying it -- MISCOMPILES in the self-hosted codegen: the call returns garbage
/// and the test binary segfaults with no diagnostic. Applying the projection's result
/// from inside an ordinary def works. Every other `Program` projection is read, never
/// applied, so this is the one place the shape matters.
def fold_update {S : Type} {Msg : Type} (p : Program S Msg) (model : S) (msg : Msg)
    : Pair S (Command Unit Msg Unit) :=
    apply_update (program_fn p) model msg

/// A closure applied from a local binder, which is the shape the codegen handles.
def apply_update {S : Type} {Msg : Type} (u : (S -> Msg -> Pair S (Command Unit Msg Unit)))
    (model : S) (msg : Msg) : Pair S (Command Unit Msg Unit) :=
    u model msg

/// Interpret one command.
///
/// `dispatch` folds IMMEDIATELY (it is "this batch's next message"), `after` queues a
/// timer, and `batch` runs left to right. `perform`/`extension` are dropped, as the
/// module note says.
pub def run_command {S : Type} {Msg : Type} (s : Session S Msg) (now : I64)
    (cmd : Command Unit Msg Unit) : Turn S Msg :=
    match cmd {
        Command.none => Turn.turn s false true,
        Command.quit => Turn.turn s true true,
        Command.dispatch m => apply_msg_from s now m,
        Command.batch cmds => run_batch s now cmds,
        Command.after ms m => Turn.turn (queue_timer s now ms m) false true,
        Command.perform eff => Turn.turn s false false,
        Command.after_render eff => Turn.turn s false false,
        Command.extension payload => Turn.turn s false false,
    }

/// `dispatch` needs the program, which `run_command` does not have; the loop folds a
/// dispatched message on the next turn instead, by queueing it as a zero-delay timer.
/// That keeps `run_command` free of the program and loses nothing: a zero-delay timer
/// fires before the next wait.
def apply_msg_from {S : Type} {Msg : Type} (s : Session S Msg) (now : I64) (m : Msg)
    : Turn S Msg :=
    Turn.turn (queue_timer s now 0i64 m) false true

/// Queue a timer due `ms` from `now`.
pub def queue_timer {S : Type} {Msg : Type} (s : Session S Msg) (now : I64) (ms : I64) (m : Msg)
    : Session S Msg :=
    let t : Timer Msg := Timer.timer (I64.add now ms) (Session.next_seq s) m in
    let s2 : Session S Msg := session_of (Session.model s) (Session.widgets s)
        (List.cons t (Session.timers s)) (Session.focused s) (Session.pointer s)
        (I64.add (Session.next_seq s) 1i64) in
    s2

/// Run every command of a batch, left to right, stopping if one asks to quit.
#[terminating]
pub def run_batch {S : Type} {Msg : Type} (s : Session S Msg) (now : I64)
    (cmds : List (Command Unit Msg Unit)) : Turn S Msg :=
    match cmds {
        List.empty => Turn.turn s false false,
        List.cons c rest =>
            let step : Turn S Msg := run_command s now c in
            if Turn.stop step
            then Turn.turn (Turn.session step) true (Turn.fired step)
            else batch_rest (Turn.session step) now rest (Turn.fired step),
    }

/// The tail of `run_batch`: keep the `fired` flag from earlier commands.
#[terminating]
def batch_rest {S : Type} {Msg : Type} (s : Session S Msg) (now : I64)
    (cmds : List (Command Unit Msg Unit)) (so_far : Bool) : Turn S Msg :=
    let step : Turn S Msg := run_batch s now cmds in
    Turn.turn (Turn.session step) (Turn.stop step) (Turn.fired step || so_far)

// ═══ Timers ═══

/// The message of the earliest due timer, if one is due at or before `now`.
///
/// Earliest first, ties broken by submission order (`seq`), so a queue of zero-delay
/// dispatches runs in the order it was built rather than backwards -- the list is
/// kept newest-first, so both parts of that matter.
pub def due_timer {Msg : Type} (now : I64) (ts : List (Timer Msg)) : Option (Timer Msg) :=
    due_go now ts Option.none

#[terminating]
def due_go {Msg : Type} (now : I64) (ts : List (Timer Msg)) (best : Option (Timer Msg))
    : Option (Timer Msg) :=
    match ts {
        List.empty => best,
        List.cons t rest =>
            if Bool.not (Bool.not (I64.gt (Timer.due_at t) now))
            then due_go now rest best
            else due_go now rest (pick t best),
    }

/// Whether `t` should replace `best` as the earliest due timer.
def pick {Msg : Type} (t : Timer Msg) (best : Option (Timer Msg)) : Option (Timer Msg) :=
    match best {
        Option.none => Option.some t,
        Option.some b =>
            if I64.lt (Timer.due_at t) (Timer.due_at b)
            then Option.some t
            else if I64.gt (Timer.due_at t) (Timer.due_at b)
            then Option.some b
            else smaller_seq t b,
    }

/// The earlier of two timers with the same deadline.
def smaller_seq {Msg : Type} (t : Timer Msg) (b : Timer Msg) : Option (Timer Msg) :=
    if I64.lt (Timer.seq t) (Timer.seq b) then Option.some t else Option.some b

/// `ts` without `t` (by sequence number).
#[terminating]
pub def drop_timer {Msg : Type} (ts : List (Timer Msg)) (seq : I64) : List (Timer Msg) :=
    match ts {
        List.empty => List.empty,
        List.cons t rest =>
            if I64.beq (Timer.seq t) seq then drop_timer rest seq
            else List.cons t (drop_timer rest seq),
    }

/// How long the loop may wait before the next timer is due, capped at the poll
/// interval. `0` means "do not wait".
pub def wait_ms {Msg : Type} (now : I64) (ts : List (Timer Msg)) : I64 :=
    match earliest ts {
        Option.none => 16i64,
        Option.some t => remaining (I64.sub (Timer.due_at t) now),
    }

/// The timer with the smallest deadline (or, at equal deadlines, sequence number).
///
/// Deliberately NOT `due_go` with an ancient `now`: `due_go` asks "is anything due at or
/// before this instant", and passing a very small instant makes nothing due at all. This
/// asks about the whole queue, which is what the wait budget needs.
#[terminating]
pub def earliest {Msg : Type} (ts : List (Timer Msg)) : Option (Timer Msg) :=
    earliest_go ts Option.none

#[terminating]
def earliest_go {Msg : Type} (ts : List (Timer Msg)) (best : Option (Timer Msg))
    : Option (Timer Msg) :=
    match ts {
        List.empty => best,
        List.cons t rest => earliest_go rest (pick t best),
    }

/// `ms` as a wait interval: negative is "do not wait".
def remaining (ms : I64) : I64 := if I64.lt ms 0i64 then 0i64 else ms

// ═══ Painting ═══

/// The primitives for a frame, themed when `t` is present.
///
/// The display list carries the key and style tag of every entry; the theme turns a
/// tag plus its widget's status into chrome. Without a theme the display list passes
/// through unchanged, which is what every headless golden asserts.
/// The device-pixel ratio a frame is drawn at: canvas pixels / logical units.
/// A shell that allocated a `logical × density` canvas scales the primitives once
/// here; layout and input stay logical.
def device_scale (c : Canvas) (area : Rect) : F64 :=
    if F64.gt area.width 0.0
    then I64.to_f64 (Canvas.width c) / area.width
    else 1.0

pub def frame_prims {Msg : Type} (items : DisplayList) (t : Theme) : List Primitive :=
    themed items t

/// Lay `view` out and paint it, with the theme.
///
/// `frame_of` gives the display list AND its damage; the themed pass needs the display
/// list, which `frame_of` does not expose, so this lays the frame out once more. That
/// is one extra `layout` pass per frame, which is the honest cost of drawing chrome
/// under a label: the display list and the themed list have different lengths, so they
/// cannot share a walk.
def paint_frame {Msg : Type} (c : Canvas) (m : TextMetrics) (view : Element Msg) (area : Rect)
    (ws : WidgetStates) (t : Theme) (images : ImageStore) (background : Color) (face : Font)
    (caches : Caches) : IO Caches := do {
    let f : Frame Msg := layout_frame_state m ws view area;
    let prims : List Primitive := frame_prims (Frame.items f) t;
    let scale : F64 := device_scale c area;
    // `face` is what the LAYOUT measured with: `TextMetrics` names the face its
    // answers came from, and a `text_run` drawing under any other id would fall
    // back to placeholder boxes even though the layout reserved real glyph widths.
    //
    // `masks` carries the last frame's glyph masks in and this frame's out. Without
    // it every frame re-rasterized every glyph of every text run (`State.start`
    // begins with an empty cache), which is the single largest per-frame cost in
    // the renderer.
    paint_font_images_cached c (scale_prims prims scale) images (Caches.masks caches)
        (Caches.shaped caches) background (FontId.of_id (TextMetrics.font m)) face
}

// ═══ The loop ═══

/// What a run produced.
pub struct WidgetOutcome {
    frames : I64,
    why : String,
}

pub def WidgetOutcome.frames (o : WidgetOutcome) : I64 := o.frames
pub def WidgetOutcome.why (o : WidgetOutcome) : String := o.why

/// Run `program` in a window until it quits, the user closes it, or `quit_after_ms`
/// elapses (`0` means never).
///
/// The `Result` is because opening a window really can fail -- no display, a missing
/// driver -- and SDL's own message is the useful thing to hand back.
pub def run_widgets {S : Type} {Msg : Type} (title : String) (width : I64) (height : I64)
    (m : TextMetrics) (background : Color) (p : Program S Msg) (quit_after_ms : I64)
    : IO (Result String WidgetOutcome) := do {
    let inited <- init unit;
    match inited.ok {
        false => init_failed unit,
        true => open_window title width height m background p quit_after_ms,
    }
}

def init_failed (u : Unit) : IO (Result String WidgetOutcome) := do {
    let msg <- last_error unit;
    IO.pure (Result.err (String.concat "SDL_Init failed: " msg))
}

def open_window {S : Type} {Msg : Type} (title : String) (width : I64) (height : I64)
    (m : TextMetrics) (background : Color) (p : Program S Msg) (quit_after_ms : I64)
    : IO (Result String WidgetOutcome) := do {
    let opened <- Window.create title width height;
    match opened {
        Result.err e => window_failed e,
        Result.ok w => open_canvas w m background p quit_after_ms,
    }
}

def window_failed (e : SdlError) : IO (Result String WidgetOutcome) :=
    IO.pure (Result.err (String.concat "SDL_CreateWindow failed: " (SdlError.message e)))

def open_canvas {S : Type} {Msg : Type} (w : Window) (m : TextMetrics) (background : Color)
    (p : Program S Msg) (quit_after_ms : I64) : IO (Result String WidgetOutcome) := do {
    let name <- Window.renderer_name w;
    IO.println (String.concat "canopy: renderer " name);
    let pw : I64 := pixels_of (Window.width w) w;
    let ph : I64 := pixels_of (Window.height w) w;
    let c <- Canvas.new pw ph;
    // The startup command is stamped with the instant the window opened. The
    // RUNTIME BUDGET starts after the first frame is on the screen instead: a
    // first frame that takes a while (a large surface, a slow machine, a HiDPI
    // canvas) must not eat the whole budget, or the loop exits before it ever
    // runs and the window is only ever a still frame.
    let opened : I64 := ticks unit;
    let s0 : Session S Msg := session_start (Program.start p);
    // The startup command runs at `opened`, so an `after 0` fires on the first
    // turn -- which is what makes a timer-driven app begin without waiting for an
    // event.
    let first : Turn S Msg := run_command s0 opened (Program.on_start p);
    let s : Session S Msg := Turn.session first;
    let t : Theme := light_of unit;
    let caches <- paint_frame c m (view_of p s) (area_of w) (Session.widgets s) t
        (Program.images p) background (Program.font p) Caches.empty;
    let _ <- show w c;
    let started : I64 := ticks unit;
    loop w c m background t p quit_after_ms 1i64 started s caches
}

/// The `view` for a session's model.
///
/// Through `apply_view` for the same reason `fold_update` exists: applying a closure
/// selected out of a constructor field miscompiles, and a closure applied from an
/// ordinary def's parameter does not.
def view_of {S : Type} {Msg : Type} (p : Program S Msg) (s : Session S Msg) : Element Msg :=
    apply_view (program_draw p) (Session.model s)

/// A view closure applied from a local binder.
def apply_view {S : Type} {Msg : Type} (d : (S -> Element Msg)) (model : S) : Element Msg :=
    d model

/// One turn: fire anything due, then check the deadline, then wait.
#[terminating]
def loop {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics) (background : Color)
    (t : Theme) (p : Program S Msg) (quit_after_ms : I64) (frames : I64) (started : I64)
    (s : Session S Msg) (caches : Caches) : IO (Result String WidgetOutcome) := do {
    let now : I64 := ticks unit;
    let fired : Turn S Msg := fire_due p now s;
    match Turn.stop fired {
        true => finish w frames "quit",
        false => after_fire w c m background t p quit_after_ms frames started now fired s caches,
    }
}

/// The post-timer half of `loop`: repaint if a timer fired, check the deadline, then
/// wait for an event.
#[terminating]
def after_fire {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (quit_after_ms : I64) (frames : I64)
    (started : I64) (now : I64) (fired : Turn S Msg) (before : Session S Msg)
    (caches : Caches) : IO (Result String WidgetOutcome) := do {
    let s : Session S Msg := Turn.session fired;
    // A turn that FIRED a timer always has something new on screen: either the model
    // changed (this module cannot see that) or a queued dispatch moved the schedule. The
    // timer list is the observable proxy, and comparing it is what makes a self-ticking app
    // repaint -- without it a clock's window would sit frozen on frame one.
    let after <- present_if w c m background t p frames s before (Turn.fired fired) caches;
    match time_is_up quit_after_ms started {
        true => finish w (shown_count after) "quit_after_ms",
        false => await w c m background t p quit_after_ms (shown_count after) started s (shown_caches after),
    }
}

/// A presented frame's count and glyph masks, paired so a `do` block can carry both
/// through one `<-` (a tuple binder in a `do` block is not available here).
pub struct Shown {
    count : I64,
    caches : Caches,
}

def shown_count (s : Shown) : I64 := s.count

def shown_caches (s : Shown) : Caches := s.caches

/// Present a frame if `s` differs from `before` in a way a user can see -- the model,
/// the widget table, or the pointer. Returns the new frame count.
///
/// Comparing the SESSION rather than a dirty flag is what makes a timer-driven app
/// repaint: an `after` fires, `update` changes the model, and nothing else would say
/// "redraw". The model comparison is a `Pair` of the two: `Msg`-driven apps get it
/// for free because a message that changed nothing still counts as a change, which is
/// the cheap direction to be wrong in.
def present_if {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (frames : I64) (s : Session S Msg)
    (before : Session S Msg) (forced : Bool) (caches : Caches) : IO Shown :=
    if forced || Bool.not (same_session s before)
    then present_now w c m background t p frames s caches
    else IO.pure { count := frames, caches := caches }

/// Present after handling an event or a message, unconditionally.
///
/// Separate from `present_if` because an EVENT that produced a message always has work to
/// show -- the model changed -- while an event that produced nothing may have changed only
/// a hover flag, which `same_session` catches. Calling this after a fold is what makes a
/// message repaint even though this module cannot compare two models.
def present_always {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (frames : I64) (s : Session S Msg)
    (caches : Caches) : IO Shown :=
    present_now w c m background t p frames s caches

/// Present `s` and bump the frame count.
///
/// `IO I64`, not "call the IO and return a number": the first version returned `I64`
/// while calling an `IO Bool` for its side effect, which typechecks in neither host and
/// MISCOMPILES in the self-hosted one -- the binary segfaulted at exit after drawing a
/// single frame, with the crash landing in the GC's teardown rather than anywhere
/// useful. A `let x : I64 := <an IO action>` is never what you mean.
def present_now {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (frames : I64) (s : Session S Msg)
    (caches : Caches) : IO Shown := do {
    let kept <- show_frame w c m background t p s caches;
    IO.pure { count := I64.add frames 1i64, caches := kept }
}

/// Paint and present one frame. `IO Bool`, so a caller that only wants the side effect
/// can ignore the result without a `let _ <-`.
def show_frame {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (s : Session S Msg)
    (caches : Caches) : IO Caches := do {
    let kept <- paint_frame c m (view_of p s) (area_of w) (Session.widgets s) t
        (Program.images p) background (Program.font p) caches;
    let _ <- show w c;
    IO.pure kept
}

/// Whether two sessions are visibly the same: same widget table and same pointer.
///
/// The MODEL is deliberately not compared. `S` is the app's type and this module has no
/// `Eq S` to compare it with, so "did the model change" is not a question it can ask --
/// which is why a message is treated as a reason to repaint whether or not it changed
/// anything. That is the cheap direction to be wrong in (one extra frame), and the
/// expensive direction (a message that changed the model but not the pixels the runtime
/// tracks, and therefore no repaint at all) is what a stale window looks like.
///
/// So: every message repaints, and a timer-fire repaints even when it delivers no
/// message. `same_session` only suppresses the repaint for an idle event -- a pointer
/// move over nothing, a key nothing claimed.
def same_session {S : Type} {Msg : Type} (a : Session S Msg) (b : Session S Msg) : Bool :=
    same_pointer (Session.pointer a) (Session.pointer b)
        && same_widgets (Session.widgets a) (Session.widgets b)

/// Whether two widget tables carry the same visible state.
def same_widgets (a : WidgetStates) (b : WidgetStates) : Bool :=
    I64.beq (WidgetStates.count a) (WidgetStates.count b)
        && same_status (WidgetStates.statuses a) (WidgetStates.statuses b)

/// Whether two status lists agree, pair by pair and in order.
#[terminating]
def same_status (a : List Status) (b : List Status) : Bool :=
    match a {
        List.empty => is_nil b,
        List.cons x rest =>
            match b {
                List.empty => false,
                List.cons y rest_b => same_one x y && same_status rest rest_b,
            },
    }

/// Whether two statuses agree on everything a theme reads.
def same_one (a : Status) (b : Status) : Bool :=
    same_bool (Status.hovered a) (Status.hovered b)
        && same_bool (Status.pressed a) (Status.pressed b)
        && same_bool (Status.focused a) (Status.focused b)

/// Whether a list is empty, without `List.isEmpty` (which this module's `use` list does
/// not bring in).
def is_nil (xs : List a) : Bool :=
    match xs {
        List.empty => true,
        List.cons x rest => false,
    }

/// Whether two booleans agree.
///
/// `Bool.eq` does not exist in the prelude -- there is no `BEq Bool` instance to reach
/// -- so every boolean comparison in this mote goes through here.
def same_bool (a : Bool) (b : Bool) : Bool :=
    if a then b else Bool.not b

/// Whether two pointer positions agree.
def same_pointer (a : Point) (b : Point) : Bool :=
    F64.beq a.x b.x && F64.beq a.y b.y

/// Wait for an event, then route it.
#[terminating]
def await {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics) (background : Color)
    (t : Theme) (p : Program S Msg) (quit_after_ms : I64) (frames : I64) (started : I64)
    (s : Session S Msg) (caches : Caches) : IO (Result String WidgetOutcome) := do {
    let now : I64 := ticks unit;
    let budget : I64 := wait_ms now (Session.timers s);
    let raw <- wait budget;
    match raw {
        Option.none => loop w c m background t p quit_after_ms frames started s caches,
        Option.some sev => handle_raw w c m background t p quit_after_ms frames started s sev caches,
    }
}

/// Translate one SDL event, then either stop or route it.
#[terminating]
def handle_raw {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (quit_after_ms : I64) (frames : I64)
    (started : I64) (s : Session S Msg) (sev : SdlEvent) (caches : Caches)
    : IO (Result String WidgetOutcome) :=
    match to_canopy w sev {
        Option.none => loop w c m background t p quit_after_ms frames started s caches,
        Option.some ev => handle_ev w c m background t p quit_after_ms frames started s ev caches,
    }

/// Stop on a close request; route anything else.
#[terminating]
def handle_ev {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (quit_after_ms : I64) (frames : I64)
    (started : I64) (s : Session S Msg) (ev : Event) (caches : Caches)
    : IO (Result String WidgetOutcome) :=
    match ev {
        Event.close_requested => finish w frames "close_requested",
        Event.resized size _ =>
            resize w m background t p quit_after_ms frames started s size caches,
        _ => route_ev w c m background t p quit_after_ms frames started s ev caches,
    }

/// The window's LOGICAL extent became `size`: rebuild the streaming texture at
/// the new pixel extent, allocate a frame buffer to match, and present.
///
/// The old canvas cannot be reused. `Canvas` is a `Buf U8` sized once at
/// allocation, so a shrunk window would draw into a buffer whose row stride is
/// wider than the texture's (a sheared frame) and a grown one would leave the
/// new band untouched. `WidgetStates` is carried over unchanged: the scroll
/// extents it holds are re-recorded by the next `route_ev`'s layout pass, which
/// re-clamps an offset that the new viewport left past the end.
#[terminating]
def resize {S : Type} {Msg : Type} (w : Window) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (quit_after_ms : I64) (frames : I64)
    (started : I64) (s : Session S Msg) (size : Size) (caches : Caches)
    : IO (Result String WidgetOutcome) := do {
    let lw : I64 := F64.to_i64 size.width;
    let lh : I64 := F64.to_i64 size.height;
    let resized <- Window.resize w lw lh;
    match resized {
        Result.err _ => finish w frames "resize_failed",
        Result.ok w2 => do {
            let pw : I64 := pixels_of lw w2;
            let ph : I64 := pixels_of lh w2;
            let c2 <- Canvas.new pw ph;
            let after <- present_now w2 c2 m background t p frames s caches;
            loop w2 c2 m background t p quit_after_ms (shown_count after) started s
                (shown_caches after)
        },
    }
}

/// Start SDL's text input when focus lands on a field, and stop it otherwise.
/// Without this an IME never shows a composition window and committed text never
/// arrives; printable keys alone are not text input.
def sync_text_input {Msg : Type} (w : Window) (es : List (Element Msg))
    (focused : I64) : IO Bool :=
    match focused_element es focused 0i64 {
        Option.none => stop_text_input w,
        Option.some e => sync_one_text_input w e,
    }

def sync_one_text_input {Msg : Type} (w : Window) (e : Element Msg) : IO Bool :=
    match e {
        Element.text_input id value px ink on_input => start_text_input w,
        _ => stop_text_input w,
    }

#[terminating]
def focused_element {Msg : Type} (es : List (Element Msg)) (wanted : I64) (i : I64)
    : Option (Element Msg) :=
    match es {
        List.empty => Option.none,
        List.cons e rest =>
            if I64.beq i wanted then Option.some e else focused_element rest wanted (I64.add i 1i64),
    }

/// Route one event: the router updates the widget table, produces messages, and says
/// whether focus moved. Then fold each message through `update`.
#[terminating]
def route_ev {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (quit_after_ms : I64) (frames : I64)
    (started : I64) (s : Session S Msg) (ev : Event) (caches : Caches)
    : IO (Result String WidgetOutcome) := do {
    let view : Element Msg := view_of p s;
    let area : Rect := area_of w;
    // Layout first, so scroll regions know how far their content runs. A wheel
    // or drag then clamps against a real maximum instead of zero.
    let ws0 : WidgetStates :=
        WidgetStates.record_extents (Session.widgets s) (scroll_extents m view area);
    let f : Frame Msg := layout_frame_state m ws0 view area;
    // A Cmd/Ctrl-C chord arrives as an ordinary `key_down`. `clipboard_event` reads the
    // system clipboard for a paste and answers "not a chord" for everything else; what
    // is routed is the CHORD's event, never the key as well, because the field would
    // then also see "c" as text -- exactly what `canopy::keys` claims the chord to stop.
    let chord <- chord_for ev (Frame.elements f) (Session.focused s);
    let routed_ev : Event := match chord { Option.some cev => cev, Option.none => ev };
    let r : Routed Msg := dispatch_metrics m (Frame.elements f) (Frame.rects_of f) ws0
        (Session.focused s) (Session.pointer s) routed_ev;
    // A copy or a cut reports its text here; the system clipboard is the shell's, so
    // this is where the pure answer becomes an effect.
    copy_to_clipboard (Routed.clipboard r);
    let focused : I64 := moved_focus r (Session.focused s);
    let _ <- sync_text_input w (Frame.elements f) focused;
    let next : Session S Msg := Session.with_pointer
        (Session.with_state s (Session.model s) (Routed.widgets r) focused)
        (pointer_after (Session.pointer s) routed_ev);
    // A key nothing claimed is the app's, if it has a shortcut table: `handled` is the
    // router's "a widget took this", and an app-level `on_key` exists precisely for the
    // keys where the answer is no. Escape is BOTH -- the router releases focus and the
    // app may quit -- so this is not exclusive with the focus change above.
    let keyed : List Msg := app_key_messages p routed_ev (Routed.handled r);
    fold_msgs w c m background t p quit_after_ms frames started (ticks unit) next
        (List.append (Routed.messages r) keyed) caches;
}

/// The messages an app's `on_key` answers for a keystroke no widget claimed.
///
/// Empty for every event that is not a `key_down`, for a program with no handler, and
/// for a key a field or splitter took. Auto-repeat is passed through: a held letter in a
/// shortcut table should not fire once and stop.
def app_key_messages {S : Type} {Msg : Type} (p : Program S Msg) (ev : Event) (handled : Bool)
    : List Msg :=
    let _ : Bool := handled in
    match ev {
        Event.key_down key mods repeat =>
            if handled then List.empty else on_key_message (Program.on_key p) key,
        _ => List.empty,
    }

/// `on_key`'s answer for `key`, or nothing when the app has no table.
def on_key_message {Msg : Type} (f : Option (String -> Msg)) (key : String) : List Msg :=
    match f {
        Option.none => List.empty,
        Option.some k => List.cons (k key) List.empty,
    }

/// The `Event` a keystroke should be routed AS: the clipboard event when the key is a
/// primary-modified chord and a text field has focus, otherwise nothing.
///
/// Focus matters twice over. With nothing focused there is no caret to paste at and no
/// selection to copy, and swallowing Cmd-C would also hide the chord from an app-level
/// shortcut table -- so a chord is only claimed when a FIELD is what has focus.
///
/// The platform delivers no `copy`/`cut`/`paste` event on SDL, which is why this
/// translation exists at all; the browser half of the story is Phase 7's, where those
/// three are real events.
def chord_for {Msg : Type} (ev : Event) (es : List (Element Msg)) (focused : I64)
    : IO (Option Event) :=
    match ev {
        Event.key_down key mods repeat =>
            if Bool.not repeat && field_at es focused
            then clipboard_event key mods
            else IO.pure Option.none,
        _ => IO.pure Option.none,
    }

/// Whether the element at `i` is a text field -- the only widget a clipboard chord
/// belongs to today.
#[terminating]
def field_at {Msg : Type} (es : List (Element Msg)) (i : I64) : Bool :=
    match es {
        List.empty => false,
        List.cons e rest =>
            if I64.beq i 0i64
            then is_text_field e
            else field_at rest (I64.sub i 1i64),
    }

def is_text_field {Msg : Type} (e : Element Msg) : Bool :=
    match e {
        Element.text_input id value px ink on_input => true,
        _ => false,
    }

/// The focus index after a routed event: the router's request when it made one,
/// otherwise where focus already was.
///
/// `-1` is the router's "no opinion" -- a press on anything but a text field does not
/// take focus away from the field the user is typing in, which is why this is not
/// "focus whatever was clicked".
def moved_focus {Msg : Type} (r : Routed Msg) (current : I64) : I64 :=
    let asked : I64 := Routed.focus_to r in
    if I64.lt asked 0i64 then current else asked

/// Fold a batch of messages through `update`, then present and loop.
///
/// The present is not optional. An event that produced a message CHANGED THE MODEL, and
/// nothing else in the loop can tell -- `present_if` compares the widget table and the
/// pointer, precisely because it has no `Eq S`. So the turn that ran `update` is the one
/// that must repaint, or the window shows the state before the click forever. The first
/// version of this went straight back to `loop` and every event was invisible.
#[terminating]
def fold_msgs {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (quit_after_ms : I64) (frames : I64)
    (started : I64) (now : I64) (s : Session S Msg) (ms : List Msg) (caches : Caches)
    : IO (Result String WidgetOutcome) :=
    match ms {
        List.empty => loop w c m background t p quit_after_ms frames started s caches,
        List.cons msg rest =>
            let step : Turn S Msg := apply_msg p s now msg in
            if Turn.stop step
            then finish w frames "quit"
            else fold_and_present w c m background t p quit_after_ms frames started now
                (Turn.session step) rest caches,
    }

/// The message-after half of `fold_msgs`: present, then continue folding.
///
/// `IO I64` for the frame count, so a batch of three messages costs one present only if
/// each one is presented -- which it is, because each may change the model and the view is
/// what `update` produced. Three presents for three messages is one per visible change,
/// which is right.
#[terminating]
def fold_and_present {S : Type} {Msg : Type} (w : Window) (c : Canvas) (m : TextMetrics)
    (background : Color) (t : Theme) (p : Program S Msg) (quit_after_ms : I64) (frames : I64)
    (started : I64) (now : I64) (s : Session S Msg) (ms : List Msg) (caches : Caches)
    : IO (Result String WidgetOutcome) := do {
    let after <- present_now w c m background t p frames s caches;
    fold_msgs w c m background t p quit_after_ms (shown_count after) started now s ms (shown_caches after)
}

/// Fire every timer that is due at `now`, folding each message in turn.
#[terminating]
def fire_due {S : Type} {Msg : Type} (p : Program S Msg) (now : I64) (s : Session S Msg)
    : Turn S Msg :=
    match due_timer now (Session.timers s) {
        Option.none => Turn.turn s false false,
        Option.some tm =>
            let s2 : Session S Msg := Session.with_timers s
                (drop_timer (Session.timers s) (Timer.seq tm)) in
            let step : Turn S Msg := apply_msg p s2 now (Timer.msg tm) in
            if Turn.stop step
            then Turn.turn (Turn.session step) true true
            else fire_next p now (Turn.session step),
    }

/// Continue firing, always reporting that this turn did work.
#[terminating]
def fire_next {S : Type} {Msg : Type} (p : Program S Msg) (now : I64) (s : Session S Msg)
    : Turn S Msg :=
    let step : Turn S Msg := fire_due p now s in
    Turn.turn (Turn.session step) (Turn.stop step) true

/// Present one last time, close the window and the library, and report.
def finish (w : Window) (frames : I64) (why : String) : IO (Result String WidgetOutcome) := do {
    let _ <- present w;
    Window.close w;
    close unit;
    IO.pure (Result.ok (WidgetOutcome.mk frames why))
}

/// Whether the run's deadline has passed.
pub def time_is_up (quit_after_ms : I64) (started : I64) : Bool :=
    if I64.beq quit_after_ms 0i64
    then false
    else I64.gt (I64.sub (ticks unit) started) quit_after_ms
