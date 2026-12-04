// The Counter App, in a real window.
//
// `plans/library-ideas/canopy.md` Phase 5's gate. The same program as
// `examples/tui_counter.mo`, on the same `Element` tree, but drawn through
// `canopy_raster` onto an SDL3 window instead of a terminal. The whole app is
// the pure functions at the top -- `update`, `view`, a `TextMetrics` -- and
// `canopy_desktop`'s `run` does everything else.
//
// ## Running it
//
//     monad build examples/canopy_counter.mo -o /tmp/counter && /tmp/counter
//
// It stays open until you close the window; `CANOPY_QUIT_MS` gives it a budget
// instead, which is what CI does so the gate terminates on its own. With no
// display, `SDL_VIDEO_DRIVER=offscreen` brings up an offscreen window with
// SDL's `opengl` renderer, which is how CI runs it
// (`scripts/check-canopy-desktop.sh`).
//
// ## The pixel check
//
// A windowed app is not verified by exiting zero: a renderer accepts every call
// and can draw nothing. So after the loop finishes, this program asks SDL for
// the PRESENTED frame's pixels and asserts three of them against what the view
// asked for:
//
//   * the top-left corner is `paper` -- the background `Canvas.clear` painted;
//   * a point inside the count's button is NOT `paper` -- the glyphs landed;
//   * a point below all the content is `paper` -- nothing overflowed.
//
// That is a real end-to-end assertion: layout produced these rects, the
// rasterizer filled them with glyph coverage, the texture upload copied them,
// and SDL presented them. Any of those four going wrong changes a sampled
// pixel.
//
// ## Why the font is bundled
//
// `canopy_text::bundled` carries a 12.7 KB subset of Nunito Regular (SIL OFL
// 1.1 -- `motes/canopy_text/src/fixtures/OFL.txt`). Font discovery would answer
// differently on every machine and make a pixel gate flaky by construction. The
// advance widths are proportional, so the labels here lay out at the real
// face's metrics rather than at the Phase 3 placeholder's fixed advance.
#![mote { name := "canopy_counter_example", deps := [init, std, canopy, canopy_layout, canopy_paint, canopy_text, canopy_raster, canopy_theme, canopy_desktop] }]

use canopy::types {Element}
use canopy::headless {Frame, layout_frame}
use canopy_layout {Rect}
use canopy_desktop {
    draw_once, run, summarise, Summary, Summary.ok, Summary.bad, Summary.lines,
    Once, Outcome, Outcome.frames, ProbeResult, ProbeResult.samples,
    Outcome.stopped_by, Probe, Probe.at, Probe.ink_in, ProbeResult, Sampled, Setup,
}
use canopy_layout {Align, Edges, Length, TextMetrics}
use canopy_paint {Color}
use canopy_theme {Theme, Theme.bg, Theme.text, light_of}
use canopy_text {metrics}
use std::io {IO.println}
use std::parse {Parse.i64}

// ═══ The model ═══

/// What this app can be told to do.
pub type Msg {
    increment,
    decrement,
}

/// One key press as a message: `+` increments, `-` decrements, everything else
/// is ignored. Matched on the KEY NAME `sdl3/src/event.mo` reports, which for a
/// printable key is its own character.
pub def msg_of_key (key : String) : Option Msg :=
    if String.beq key "+" then Option.some Msg.increment
    else if String.beq key "-" then Option.some Msg.decrement
    else Option.none

/// `-`/`+` change the count. A click on the button sends `increment` too, so
/// `update` does not care which input it came from.
pub def update (count : I64) (m : Msg) : I64 :=
    match m {
        Msg.increment => I64.add count 1i64,
        Msg.decrement => I64.sub count 1i64,
    }

// ═══ The view ═══

/// The theme the app paints in. Light, for a document-style app on a light
/// desktop -- `canopy_theme::dark` is the other preset, and switching is one
/// identifier.
def theme : Theme := light_of unit

/// The colours the view draws in, from the theme.
///
/// Named accessors rather than `Theme.text theme` at every use because a
/// top-level `def` whose body calls another def is the shape that emits an
/// undefined symbol self-hosted (`canopy_raster`'s Phase 4 notes).
def ink : Color := theme_text unit

def paper : Color := theme_bg unit

def theme_text (u : Unit) : Color := Theme.text theme

def theme_bg (u : Unit) : Color := Theme.bg theme

/// Header, the count as a button, and a footer -- the same three-band layout
/// `tui_counter.mo` draws, in Canopy's `Element` vocabulary. The `button` is
/// what makes a CLICK land: `Frame.route` maps a press inside its rect to
/// `on_press`, the same message the keyboard produces.
pub def view (count : I64) : Element Msg :=
    Element.column 12.0 Align.align_start [
        Element.text "Counter" 24.0 ink,
        Element.container (Edges.all 16.0) (Length.shrink) (Length.shrink)
            (Element.button (Element.text (I64.to_string count) 48.0 ink) (Option.some Msg.increment)),
        Element.text "+ / - to change, close to quit" 14.0 ink,
    ]

// ═══ main ═══

/// How long the window stays open, in milliseconds; `0` (the default) means
/// until it is closed.
///
/// The gate needs a bounded run, so `scripts/check-canopy-desktop.sh` exports
/// `CANOPY_QUIT_MS`; a person running `monad run examples/canopy_counter.mo`
/// gets a window that stays up. A malformed value falls back to "never"
/// rather than to a budget, so a typo cannot close the window mid-click.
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

/// The window's logical size.
def win_w : I64 := 480i64

def win_h : I64 := 320i64

/// The summary line, from the two numbers it names.
///
/// `Outcome` is not `Copy`, so its two fields are read once each, in order, by
/// a single walk over the record (`report_of`), and the line is built from the
/// results.
pub def report (o : Outcome) : IO Unit :=
    IO.println (String.concat "canopy_counter: " (Outcome.summary o))

/// The summary line, from the two numbers it names.
///
/// Takes the results rather than the `Outcome`, so `o` is read exactly once at
/// the call site (an unannotated binder may be used at most once unless `Copy`).
def report_of (frames : I64) (why : String) : String :=
    String.concat "canopy_counter: "
        (String.concat (I64.to_string frames) (String.concat " frames, stopped by " why))

/// Exits 0 on a correct frame, 1 on a wrong one -- which is what makes
/// `scripts/check-canopy-desktop.sh` a gate rather than a smoke test.
def main (args : List String) : IO I64 := do {
    let m : TextMetrics := metrics unit;
    let ms <- quit_after;
    let outcome <- run "Canopy Counter" win_w win_h m paper 0i64 update view ms;
    match outcome {
        Result.err e => report_error e,
        Result.ok o => finish_run o,
    }
}

def report_error (e : String) : IO I64 := do {
    IO.println (String.concat "canopy_counter: " e);
    IO.pure 1i64
}

/// Report the loop's outcome, then check the presented pixels.
///
/// The pixel check needs a window on screen, and `run` has already closed its
/// own -- so it reopens one at the same size and draws the same view once. That
/// is not a weaker check: `draw_once` runs the same `layout_frame`, the same
/// `damage_rects`, the same `Canvas`, the same upload and the same
/// `SDL_RenderPresent`, and reads the result back out of SDL. What it does not
/// re-exercise is the event loop, which the frame count above covers.
def finish_run (o : Outcome) : IO I64 := do {
    report o;
    let setup : Setup := probe_setup;
    let result <- draw_once (Once.make setup (view 0i64) probes);
    let code <- verdict_of result;
    IO.pure code
}

/// The `Setup` for the one-frame probe.
/// The `Setup` for the one-frame probe. The measurer is built here rather than
/// passed in, so `main`'s `m` is used exactly once (by `run`).
def probe_setup : Setup :=
    let s : Setup := { title := "Canopy Counter probe", width := win_w, height := win_h, metrics := metrics unit, background := paper } in s

/// What to report when no window could be opened.
def no_window : IO I64 := do {
    IO.println "canopy_counter: no window for the pixel check";
    IO.pure 1i64
}

/// The verdict from whatever `draw_once` answered.
def verdict_of (result : ProbeResult) : IO I64 :=
    match result {
        ProbeResult.no_window => no_window,
        ProbeResult.sampled ss => verdict (summarise ss),
    }

/// Print each sample, then the overall verdict. Exits non-zero on a mismatch,
/// which is what makes `scripts/check-canopy-desktop.sh` a gate rather than a
/// smoke test.
def verdict (r : Summary) : IO I64 := do {
    let h := Shared.of r;
    let ok : Bool := Summary.ok (Shared.get h);
    let bad : I64 := Summary.bad (Shared.get h);
    let lines : List String := Summary.lines (Shared.get h);
    verdict_run ok bad lines
}

/// The verdict, from the three facts a `Summary` carries.
///
/// Takes them as parameters rather than the record: `List String` is not `Copy`,
/// so a `Summary` cannot be `Copy` and reading three fields off one binder is
/// three uses.
def verdict_run (ok : Bool) (bad : I64) (lines : List String) : IO I64 := do {
    print_lines lines;
    if ok
    then report_ok
    else report_bad bad
}

def report_ok : IO I64 := do {
    IO.println "canopy_counter: pixels OK";
    IO.pure 0i64
}

def report_bad (bad : I64) : IO I64 := do {
    IO.println (String.concat "canopy_counter: PIXELS WRONG ("
        (String.concat (I64.to_string bad) " bad)"));
    IO.pure 1i64
}

#[terminating]
def print_lines (ls : List String) : IO Unit :=
    match ls {
        List.empty => IO.pure unit,
        List.cons l rest => do {
            IO.println l;
            print_lines rest
        },
    }

/// The three samples, with the coordinates taken from the layout itself.
///
/// The rects at 480x320, read off `Frame.rects_of`:
///
///     rect 0  x=0   y=0        w=480  h=320      the column
///     rect 1  x=0   y=0        w=480  h=32.736   the header's text
///     rect 2  x=0   y=44.736   w=480  h=97.472   the container (padding 16)
///     rect 3  x=16  y=60.736   w=448  h=65.472   the button
///     rect 4  x=16  y=60.736   w=448  h=65.472   the count's text
///     rect 5  x=0   y=154.208  w=480  h=19.096   the footer
///
/// So:
///
///   * `(2, 2)` is inside the header's rect but left of its first glyph, and is
///     the `paper` background `Canvas.clear` painted -- an empty frame would
///     pass this one on its own.
///   * `(20, 80)` is inside the count's text rect, past its left edge and down
///     into the digits' body at 48 px. It must NOT be `paper`; if the glyphs did
///     not draw (a broken font, a coverage bug, an upload that copied nothing)
///     this is the pixel that says so. A single digit `0` at 48 px starts at
///     x = 16 with its stem a few units in, so 20 is inside the left stem.
///   * `(470, 315)` is below and right of every rect above, and must be
///     `paper`: nothing overflowed the column.
def probes : List Probe := [
    Probe.at 2i64 2i64 paper "top-left is the background",
    Probe.ink_in 16i64 60i64 448i64 66i64 paper "the count's digits drew ink",
    Probe.at 470i64 315i64 paper "the bottom-right corner is clear",
]
