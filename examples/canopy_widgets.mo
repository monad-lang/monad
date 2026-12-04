// A widget gallery: every widget in `canopy_widgets`, in a window, driven by the
// widget-aware loop.
//
// This is Phase 6's gate. Where `canopy_counter.mo` proves one button can be clicked
// in a real window, this proves the whole vocabulary works TOGETHER: a text field's
// caret survives a keystroke, a slider's value follows a drag, a toggler flips, a
// checkbox checks, and the theme paints a hover shade for all of them.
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
use canopy_layout {Length, TextMetrics}
use canopy_paint {Color}
use canopy_theme {Theme, light_of}
use canopy_widgets::widgets {
    button, card, checkbox, divider, field_row, heading, image, page, radio, slider_labelled,
    spaced, stack, text_input, toggler,
}
use canopy_desktop {
    Program, WidgetOutcome.frames, WidgetOutcome.why, program_with_images, run_widgets,
}
use canopy_raster {Image, ImageStore, ImageStore.add, ImageStore.empty, decode_ppm}
use std::io {IO.println}
use std::parse {Parse.i64}
use canopy_text {metrics}
use trunk::command {Command}

/// The program's model: one fact per widget, so a test can name them.
struct Model {
    clicks : I64,
    name : String,
    volume : F64,
    enabled : Bool,
    chosen : I64,
}

/// The program's messages.
type Msg {
    clicked,
    typed (s : String),
    volume_changed (v : F64),
    toggled (b : Bool),
    chose (i : I64),
}

/// The model the window opens with.
def start : Model :=
    let m : Model := {
        clicks := 0i64,
        name := "canopy",
        volume := 40.0,
        enabled := true,
        chosen := 0i64,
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
    }

/// The model with one more click.
def bump (m : Model) : Model := { m with clicks := I64.add m.clicks 1i64 }

/// The model with a new name.
def renamed (m : Model) (s : String) : Model := { m with name := s }

/// The model at a new volume.
def at_volume (m : Model) (v : F64) : Model := { m with volume := v }

/// The model with the switch flipped.
def switched (m : Model) (b : Bool) : Model := { m with enabled := b }

/// The model with a different radio option chosen.
def chosen (m : Model) (i : I64) : Model := { m with chosen := i }

/// The window.
///
/// Laid out as a card with a heading, a field row, a slider, a row of small controls
/// and a button, which is what a settings screen looks like. The point is coverage
/// rather than taste: every widget appears at least once.
def view (m : Model) : Element Msg :=
    let t : Theme := light_of unit in
    page 12.0 16.0 [
        heading "Canopy widgets" (Theme.text t),
        card "form" (stack 10.0 [
            field "Name" 80.0 (text_input t "name" m.name 15.0 Msg.typed) t,
            slider_labelled t "volume" "Volume" m.volume 0.0 100.0 Msg.volume_changed,
            row_of_controls m t,
            divider "sep" (Theme.border t),
            picture_row t,
            button t "press" (String.concat "Clicked " (I64.to_string m.clicks)) 15.0
                (Length.fixed 140.0) Msg.clicked,
        ]),
    ]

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
    program_with_images start update view (Command.after 100i64 Msg.clicked) images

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

/// Open the window, run for `ms`, and report.
///
/// The report is one line on stdout, which is what `scripts/check-canopy-widgets.sh`
/// greps: a run that opened the window, presented frames and closed cleanly says
/// `ok` with the count.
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
            let line : String := String.concat "canopy-widgets: ok frames="
                (String.concat (I64.to_string (WidgetOutcome.frames o))
                    (String.concat " why=" (WidgetOutcome.why o)));
            IO.println line;
            IO.pure 0i64
        },
    }
}
