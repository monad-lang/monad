// Resizing: the window's texture, frame buffer and layout must all follow it.
//
// A resize is the one window event whose failure is INVISIBLE in every other
// gate: the loop keeps running, the frame count keeps climbing, and the pixels
// sampled at the old coordinates are still right -- because what broke is the
// part of the screen the old frame never covered. The bugs this pins, in the
// order they used to bite:
//
//   1. `Event.resized` was decoded by `sdl3`, translated by `shell.to_canopy`,
//      and then dropped by `canopy::event`'s catch-all arm -- so nothing below
//      ever saw it.
//   2. `sdl3::Window` carried the size it was CREATED with, so even a loop that
//      handled the event would have laid the tree out at the old size.
//   3. The streaming texture was allocated once, at the logical size, and never
//      recreated -- so a shrunk window drew the top-left corner of an old frame
//      and a grown one left the new band untouched.
//
// The assertions are therefore geometric: a frame buffer filled to the window's
// current extent must leave the background at the far corner. That is false for
// every one of the three failures above, because each leaves that corner
// holding something the current frame never wrote.
//
// ## Why the grow-back is checked and not a grow beyond the start
//
// `SDL_VIDEO_DRIVER=offscreen` will not grow a window past the backbuffer it
// allocated at creation: `SDL_SetWindowSize` updates the reported size but the
// surface stays at the original extent, so a sample outside it is black no
// matter what the loop did. Growing BACK to the starting size is inside that
// backbuffer and still catches the bug -- a stale texture would leave the
// re-exposed band showing the previous frame.
//
// Run it with `scripts/check-canopy-resize.sh`.
#![mote {
    name := "canopy_resize",
    deps := [init, std, canopy, canopy_layout, canopy_paint, canopy_raster, canopy_text, canopy_desktop, sdl3]
}]

use canopy::types {Element}
use canopy_layout {Align, Rect, TextMetrics}
use canopy_paint {Color}
use canopy_raster {Canvas, Canvas.new}
use canopy_desktop {Painted, area_of, frame_of, paint, pixel_is, pixels_of, show}
use canopy_text {metrics}
use sdl3 {
    SdlError, SdlError.message, Window, Window.close, Window.create, Window.resize,
    close, init,
}
use std::io {IO.println}

/// The frame's background, and a distinctly different ink -- so "cleared" and
/// "drew something" are never the same pixel by accident.
def paper : Color := Color.rgb 250i64 250i64 252i64

def ink : Color := Color.rgb 10i64 10i64 40i64

/// A message type this app never uses: the view is a function of nothing.
type Msg {
    noop,
}

/// One label in the top-left corner. Everything else is the cleared background,
/// which is what makes "did the frame reach the far corner?" a real question.
def view (u : Unit) : Element Msg :=
    Element.column 0.0 Align.align_start [
        Element.text "resized" 14.0 ink,
    ]

/// The window's starting logical size, and the size it shrinks to.
def start_w : I64 := 480i64

def start_h : I64 := 320i64

def small_w : I64 := 320i64

def small_h : I64 := 200i64

/// Draw one frame of `view` at the window's CURRENT size and present it.
///
/// The frame buffer is allocated from the window's current pixel extent, so the
/// only way this can draw at the wrong size is if the window itself reports the
/// wrong size.
def paint_now (w : Window) (m : TextMetrics) (c : Canvas) : IO Bool := do {
    let area : Rect := area_of w;
    let parts : Painted := frame_of m (view unit) area;
    paint c (Painted.prims parts) paper;
    show w c
}

/// A frame buffer at the window's CURRENT pixel extent.
def canvas_for (w : Window) (width : I64) (height : I64) : IO Canvas :=
    Canvas.new (pixels_of width w) (pixels_of height w)

/// One assertion, printing `ok` or `FAIL`. Answers whether it held.
def expect (w : Window) (x : I64) (y : I64) (want : Color) (what : String) : IO Bool := do {
    let ok <- pixel_is w x y want;
    if ok
    then do {
        IO.println (String.concat "ok   " what);
        IO.pure true
    }
    else do {
        IO.println (String.concat "FAIL " what);
        IO.pure false
    }
}

/// Report an SDL failure.
def report (e : SdlError) : IO Unit :=
    IO.println (String.concat "canopy-resize: " (SdlError.message e))

/// The verdict, from the six assertions. Closes the window first so no path
/// leaves SDL's state behind.
def finish (w : Window) (ok : Bool) : IO I64 := do {
    Window.close w;
    close unit;
    if ok
    then do {
        // One line, not two: a `do` block whose statements are two bare
        // `IO.println` calls with no `;` between them miscompiles -- the second
        // call's result is bound where the first's should be and the process
        // segfaults in this block, after the assertions have already passed.
        IO.println
            ("canopy-resize: OK -- the texture, the frame buffer and the layout"
                ++ " all followed the window through a resize");
        IO.pure 0i64
    }
    else do {
        IO.println
            "canopy-resize: FAILED -- a resize did not reach the frame";
        IO.pure 1i64
    }
}

/// Open at `start`, draw, assert, shrink, draw, assert, grow back, draw, assert.
///
/// One `do` block per size, one buffer per size. The buffer is allocated by the
/// def that paints into it, so a linear `Canvas` never crosses a boundary it
/// must survive.
def main (_args : List String) : IO I64 := do {
    let inited <- init unit;
    match inited.ok {
        false => no_window unit,
        true => checks unit,
    }
}

def no_window (u : Unit) : IO I64 := do {
    let _ : Unit := u;
    IO.println "canopy-resize: SDL_Init failed";
    IO.pure 1i64
}

def checks (u : Unit) : IO I64 := do {
    let _ : Unit := u;
    let m : TextMetrics := metrics unit;
    let opened <- Window.create "canopy resize" start_w start_h;
    match opened {
        Result.err e => do {
            report e;
            IO.pure 1i64
        },
        Result.ok w => start_frame w m,
    }
}

/// The frame at the starting size, then the shrink.
def start_frame (w : Window) (m : TextMetrics) : IO I64 := do {
    let c <- canvas_for w start_w start_h;
    let _ <- paint_now w m c;
    let a <- expect w (I64.sub start_w 2i64) (I64.sub start_h 2i64) paper
        "the starting window's far corner is the background";
    let b <- expect w 2i64 2i64 paper "the starting window's top-left is the background";
    let shrunk <- Window.resize w small_w small_h;
    match shrunk {
        Result.err e => do {
            report e;
            Window.close w;
            IO.pure 1i64
        },
        Result.ok w2 => small_frame w2 m a b,
    }
}

/// The frame at the shrunk size, then the grow back.
def small_frame (w : Window) (m : TextMetrics) (a : Bool) (b : Bool) : IO I64 := do {
    let c <- canvas_for w small_w small_h;
    let _ <- paint_now w m c;
    let d <- expect w (I64.sub small_w 2i64) (I64.sub small_h 2i64) paper
        "after shrinking, the NEW far corner is the background";
    let e <- expect w 2i64 2i64 paper "after shrinking, the top-left is the background";
    let grown <- Window.resize w start_w start_h;
    match grown {
        Result.err err => do {
            report err;
            Window.close w;
            IO.pure 1i64
        },
        Result.ok w2 => final_frame w2 m a b d e,
    }
}

/// The frame at the starting size again -- the corner the shrink had covered up.
def final_frame (w : Window) (m : TextMetrics) (a : Bool) (b : Bool) (d : Bool) (e : Bool)
    : IO I64 := do {
    let c <- canvas_for w start_w start_h;
    let _ <- paint_now w m c;
    let f <- expect w (I64.sub start_w 2i64) (I64.sub start_h 2i64) paper
        "after growing back, the original far corner is the background";
    let g <- expect w 2i64 2i64 paper "after growing back, the top-left is the background";
    finish w (all_six a b d e f g)
}

/// Whether all six assertions held.
def all_six (a : Bool) (b : Bool) (c : Bool) (d : Bool) (e : Bool) (f : Bool) : Bool :=
    if a then (if b then (if c then (if d then (if e then f else false) else false) else false) else false) else false
