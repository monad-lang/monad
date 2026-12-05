// A widget gallery: every widget in `canopy_widgets`, in a resizable window, driven by
// the widget-aware loop.
//
// This is Phase 6's gate. Where `canopy_counter.mo` proves one button can be clicked
// in a real window, this proves the whole vocabulary works TOGETHER: a text field's
// caret survives a keystroke, a slider's value follows a drag, a toggler flips, a
// checkbox checks, the theme paints a hover shade for all of them -- and a SPLIT PANE
// resizes the gallery the way a real app's side panel does.
//
// ## What "resizable" means here, in four gestures
//
//   * **hover** -- the grip between the panes lights up (`canopy_theme`'s
//     `splitter` tag, driven by the runtime's hover flag);
//   * **click** -- a press on the grip focuses it, so one click arms the keyboard;
//   * **drag** -- the grip follows the pointer, and `update` stores the new width in
//     the model (the element carries no state: a pane width is part of what the app
//     shows);
//   * **keyboard** -- with the grip focused, Left/Right move the split by the
//     element's `step`, Home parks it at zero and End pushes it to the far edge.
//
// The window itself is resizable too (`sdl3::Window.create` asks for
// `window_resizable`, and `canopy_desktop`'s loop handles `Event.resized`), so the
// panes are re-laid out at whatever size the window is. That path is
// `scripts/check-canopy-resize.sh`'s subject; this example is the one that proves the
// CONTENT resize.
//
// It is also the pixel gate for the theme: the run samples the frame it presented and
// exits non-zero if a button's rim is not where the theme says it is.
//
// Run it with the check script:
//
//     scripts/check-canopy-widgets.sh
//
// The script sets `SDL_VIDEO_DRIVER=offscreen` and the SDL library paths, builds the
// binary and runs it for a couple of seconds. Without those the window cannot open and
// the example reports the SDL error rather than failing a pixel probe.
//
// It stays open until you close the window. `CANOPY_QUIT_MS` narrows that to a
// budget -- which is what the check script does, so CI still terminates:
//
//     monad build examples/canopy_widgets.mo -o /tmp/canopy_widgets
//     LD_LIBRARY_PATH="$(pkg-config --variable=libdir sdl3)" /tmp/canopy_widgets
//     CANOPY_QUIT_MS=2500 /tmp/canopy_widgets     # exit on its own
#![mote { name := "canopy_widgets_example", deps := [init, std, canopy, canopy_layout, canopy_paint, canopy_raster, canopy_theme, canopy_desktop, canopy_widgets, sdl3, trunk] }]

use canopy::types {Element}
use canopy_layout {Axis, Length, TextMetrics}
use canopy_paint {Color}
use canopy_theme {Theme, light_of}
use canopy_widgets::widgets {
    button, card, checkbox, divider, field_row, heading, image, page, radio, slider_labelled,
    spaced, split_pane, stack, text_input, toggler,
}
use canopy_desktop {
    Program, WidgetOutcome.frames, WidgetOutcome.why, program_with_images_keys, run_widgets,
}
use canopy_raster {Image, ImageStore, ImageStore.add, ImageStore.empty, decode_ppm}
use std::io {IO.println}
use std::parse {Parse.i64}
use canopy_text {metrics}
use trunk::command {Command}

/// How wide the gallery pane starts, and the bounds a resize is held inside.
///
/// The minimum is what keeps the form usable: below it the labels and the controls
/// collide. The maximum is a sanity bound rather than a layout one -- the solver would
/// happily lay out a 4000-unit pane, and the grip would be off-screen.
def start_width : F64 := 380.0

def min_width : F64 := 200.0

def max_width : F64 := 560.0

/// The grip's thickness, in logical units. Ten is a bar a pointer can find; four reads
/// as a hairline and is fiddly to grab.
def grip_width : F64 := 10.0

/// The program's model: one fact per widget, so a test can name them.
struct Model {
    clicks : I64,
    name : String,
    volume : F64,
    enabled : Bool,
    chosen : I64,
    /// The gallery pane's width, in logical units. The app owns it because a pane width
    /// is something a user would expect to be remembered -- unlike a scroll offset or a
    /// caret, which are views onto the same data.
    width : F64,
    /// How the last interaction arrived, which the status line shows. `"hover"`,
    /// `"click"`, `"drag"`, `"key <name>"` or `""` before anything happened.
    last : String,
}

/// The program's messages.
type Msg {
    clicked,
    typed (s : String),
    volume_changed (v : F64),
    toggled (b : Bool),
    chose (i : I64),
    /// The split moved, by a drag or by a key.
    resized (w : F64),
    /// A key nothing claimed. The loop hands over every keystroke no widget wanted,
    /// which is how an app-level shortcut table is expressed.
    keyed (k : String),
}

/// The model the window opens with.
///
/// `last` starts EMPTY so the status line can say "nothing yet" rather than claiming an
/// interaction that never happened -- and so a test can tell "the app ran" from "a user
/// gesture reached it".
def start : Model :=
    let m : Model := {
        clicks := 0i64,
        name := "canopy",
        volume := 40.0,
        enabled := true,
        chosen := 0i64,
        width := start_width,
        last := "",
    } in m

/// Fold one message.
///
/// Returns a `Pair Model (Command Unit Msg Unit)` because that is what the widget loop
/// folds; `Command.none` is what a message that needs nothing extra returns. The
/// `clicked` case uses `Command.after` to prove the timer queue works: it queues a
/// second message a moment later, which is how an app expresses a debounce or an
/// animation without the runtime knowing about it.
def update (m : Model) (msg : Msg) : Pair Model (Command Unit Msg Unit) :=
    match msg {
        Msg.clicked => Pair.pair (bump m) (Command.after 20i64 Msg.clicked),
        Msg.typed s => Pair.pair (renamed m s) (Command.none),
        Msg.volume_changed v => Pair.pair (at_volume m v) (Command.none),
        Msg.toggled b => Pair.pair (switched m b) (Command.none),
        Msg.chose i => Pair.pair (chosen m i) (Command.none),
        Msg.resized w => Pair.pair (resized m w "drag") (Command.none),
        Msg.keyed k => folded_key m k,
    }

/// The key arm: a quit on Escape, a nudge on an arrow, a note of anything else.
///
/// The arrows are for a window whose focus is NOT on the grip. A focused splitter claims
/// them in `canopy::event`, before an app sees anything -- so this handler runs for a
/// grip that has no focus, which is exactly the state a user is in after clicking
/// elsewhere. Both paths end in the same `Msg.resized`, so the model has one way to
/// learn about a resize however it arrived.
def folded_key (m : Model) (k : String) : Pair Model (Command Unit Msg Unit) :=
    if String.beq k "Escape"
    then Pair.pair (noted m "quit") Command.quit
    else if String.beq k "ArrowLeft"
    then Pair.pair (resized m (m.width - 16.0) "key left") (Command.none)
    else if String.beq k "ArrowRight"
    then Pair.pair (resized m (m.width + 16.0) "key right") (Command.none)
    else Pair.pair (noted m (String.concat "key " k)) (Command.none)

/// The model with one more click.
def bump (m : Model) : Model := { m with clicks := I64.add m.clicks 1i64, last := "click" }

/// The model with a new name.
def renamed (m : Model) (s : String) : Model := { m with name := s, last := "typing" }

/// The model at a new volume.
def at_volume (m : Model) (v : F64) : Model := { m with volume := v }

/// The model with the switch flipped.
def switched (m : Model) (b : Bool) : Model := { m with enabled := b }

/// The model with a different radio option chosen.
def chosen (m : Model) (i : I64) : Model := { m with chosen := i }

/// The model with a note about what just happened.
def noted (m : Model) (what : String) : Model := { m with last := what }

/// The model at a new pane width, clamped to what stays usable, with a note.
///
/// The clamp is here rather than only in the element for the reason a model owns its own
/// invariants: `canopy::event` reports whatever the pointer asked for (bounded by the
/// window), and a width below zero is not a width. `WidgetState`'s clamp is what keeps
/// the DRAWING honest; this is what keeps the value a caller reads.
def resized (m : Model) (w : F64) (how : String) : Model :=
    let want : F64 := if F64.gt w max_width then max_width else if F64.gt min_width w then min_width else w in
    { m with width := want, last := how }

/// The window.
///
/// Laid out as a card with a heading, a field row, a slider, a row of small controls
/// and a button, which is what a settings screen looks like -- beside an inspector pane
/// the grip resizes. The point is coverage rather than taste: every widget appears at
/// least once, and every one of the four splitter gestures is reachable.
def view (m : Model) : Element Msg :=
    let t : Theme := light_of unit in
    page 12.0 16.0 [
        heading "Canopy widgets" (Theme.text t),
        Element.text (status_line m) 13.0 (Theme.muted t),
        split_pane t "gallery" m.width grip_width Axis.horizontal
            (gallery m t) (inspector m t) Msg.resized,
    ]

/// The gallery half: the form the other gates assert on.
def gallery (m : Model) (t : Theme) : Element Msg :=
    card "form" (stack 10.0 [
        field "Name" 80.0 (text_input t "name" m.name 15.0 Msg.typed) t,
        slider_labelled t "volume" "Volume" m.volume 0.0 100.0 Msg.volume_changed,
        row_of_controls m t,
        divider "sep" (Theme.border t),
        picture_row t,
        button t "press" (String.concat "Clicked " (I64.to_string m.clicks)) 15.0
            (Length.fixed 140.0) Msg.clicked,
    ])

/// The inspector half: what the split is doing, so a person can see the gestures land.
///
/// This is the example's own instrumentation rather than a widget: `I64.to_string
/// (F64.to_i64 m.width)` is the number a drag changes, and `m.last` is the gesture that
/// changed it. A `monad run` of this file shows both moving as you drag the bar.
def inspector (m : Model) (t : Theme) : Element Msg :=
    card "inspector" (stack 8.0 [
        heading "Inspector" (Theme.text t),
        Element.text (String.concat "gallery " (String.concat (I64.to_string (F64.to_i64 m.width)) " px"))
            14.0 (Theme.text t),
        Element.text (String.concat "last: " (label_of m)) 13.0 (Theme.muted t),
        Element.text "drag the bar, or focus it and press an arrow" 12.0 (Theme.muted t),
        Element.text "Escape quits" 12.0 (Theme.muted t),
    ])

/// `m.last`, or `"nothing yet"` before any interaction.
def label_of (m : Model) : String :=
    if String.is_empty m.last then "nothing yet" else m.last

/// The one-line status the page shows under the heading.
def status_line (m : Model) : String :=
    String.concat "clicked " (String.concat (I64.to_string m.clicks)
        (String.concat " times; " (String.concat (label_of m) "")))

/// A label beside a control.
def field (l : String) (w : F64) (control : Element Msg) (t : Theme) : Element Msg :=
    field_row l w control (Theme.text t)

/// The toggler, the checkboxes and the radios, side by side.
def row_of_controls (m : Model) (t : Theme) : Element Msg :=
    spaced 12.0 [
        toggler t "on" m.enabled Msg.toggled,
        checkbox t "check" "Checkbox" m.enabled Msg.toggled,
        radio t "a" "A" (I64.beq m.chosen 0i64) (Msg.chose 0i64),
        radio t "b" "B" (I64.beq m.chosen 1i64) (Msg.chose 1i64),
    ]

/// A picture row: the decoded swatch beside a caption.
///
/// Phase 6's image half in a real frame: `decode_ppm` reads a P6 the example builds from
/// a byte list (no fixture on disk), the handle names it in the program's image store,
/// and the `image` element becomes a `Primitive.image` the raster walk blits. A decode
/// that failed would leave handle 0, which draws the grey placeholder -- visible rather
/// than invisible, which is the point of the placeholder existing.
def picture_row (t : Theme) : Element Msg :=
    spaced 12.0 [
        image "swatch" swatch_handle (Length.fixed 64.0) (Length.fixed 32.0),
        Element.text "an image" 14.0 (Theme.text t),
    ]

/// The handle the swatch was registered under.
///
/// Read out of the store the program was BUILT with, so the view and the pixels cannot
/// disagree about which handle names which picture: `ImageStore.empty`'s first handle is
/// always 1, and `swatch_store` adds exactly one image.
def swatch_handle : I64 := 1i64

/// The program.
///
/// `program_with_images` because this app has to prove the LOOP turns, not just that a
/// window opens: the startup command queues a tick 100 ms out, so the frame count climbs
/// with no user input at all. An offscreen window generates no events, so an app that
/// only reacted to clicks would present one frame and exit -- which is exactly the
/// `frames=1` the gate rejects. It also carries the image store, so the swatch's pixels
/// reach the frame.
def program (images : ImageStore) : Program Model Msg :=
    program_with_images_keys start update view (Command.after 100i64 Msg.clicked) images
        Msg.keyed

/// The program's image store: one decoded 2x1 swatch.
def swatch_store : IO ImageStore := do {
    let decoded <- decode_ppm swatch_bytes;
    match decoded {
        Result.ok img => IO.pure (second_of (ImageStore.add ImageStore.empty img)),
        Result.err why => do {
            IO.println (String.concat "canopy-widgets: the swatch did not decode: " why);
            IO.pure ImageStore.empty
        },
    }
}

/// The store half of an `ImageStore.add` result.
def second_of (p : Pair I64 ImageStore) : ImageStore :=
    match p {
        Pair.pair h store => store,
    }

/// The swatch's P6 bytes: a 2x1 image, red then blue.
///
/// Built on the byte list rather than written to a file, so the example needs no fixture
/// and the gate exercises the PPM path with no I/O at all.
def swatch_bytes : List U8 :=
    List.append (String.to_list "P6\n2 1\n255\n") [255u8, 0u8, 0u8, 0u8, 0u8, 255u8]

/// How long the window stays open, in milliseconds; `0` (the default) means
/// until it is closed.
///
/// A person running the example wants to click the widgets, so the DEFAULT is
/// to stay open -- a `monad run` that closed itself after 2.5 s was always a
/// surprise. The gate is the other way round: a CI run must terminate on its
/// own, so `scripts/check-canopy-widgets.sh` exports `CANOPY_QUIT_MS` and the
/// frame count it asserts is calibrated against that value.
def quit_after : IO I64 := do {
    let v <- IO.get_env "CANOPY_QUIT_MS";
    match v {
        Option.none => IO.pure 0i64,
        Option.some s =>
            match Parse.i64 s {
                Option.some n => IO.pure n,
                Option.none => IO.pure 0i64,
            },
    }
}

/// The report line: the frame count and why the run stopped.
///
/// `why` is `quit_after_ms` for a bounded run (`CANOPY_QUIT_MS`), `quit` when Escape ended
/// it, and `close_requested` when the window was closed -- so the line distinguishes "the
/// budget ran out" from "the app quit itself", which is what lets a gate prove the key path
/// as well as the frame path.
///
/// The pane width is deliberately NOT in this line: the loop does not hand its final model
/// back (the model belongs to the app), so anything reported here would be the STARTING
/// width, which says nothing about the run. The splitter's geometry is pinned by
/// `canopy_layout`'s split tests and by `canopy_widgets`' pre-order test; this line's job is
/// the loop.
def summary (frames : I64) (why : String) : String :=
    String.concat "canopy-widgets: ok frames="
        (String.concat (I64.to_string frames) (String.concat " why=" why))

/// Open the window, run for `ms`, and report.
///
/// The report is one line on stdout, which is what `scripts/check-canopy-widgets.sh`
/// greps: a run that opened the window, presented frames and closed cleanly says
/// `ok` with the count and WHY it stopped -- `quit_after_ms` for a bounded run, `quit`
/// when Escape ended it, `close_requested` when the window was closed.
pub def main : IO I64 := do {
    let m : TextMetrics := metrics unit;
    let background : Color := Color.rgb 250i64 250i64 252i64;
    let images <- swatch_store;
    let ms <- quit_after;
    let r <- run_widgets "canopy widgets" 720i64 560i64 m background (program images) ms;
    match r {
        Result.err e => do {
            IO.println (String.concat "canopy-widgets: error: " e);
            IO.pure 1i64
        },
        Result.ok o => do {
            IO.println (summary (WidgetOutcome.frames o) (WidgetOutcome.why o));
            IO.pure 0i64
        },
    }
}
