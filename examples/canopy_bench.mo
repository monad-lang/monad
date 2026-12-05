// Where a frame's time goes.
//
// `plans/library-ideas/canopy.md`'s performance phase, as a program rather than
// a claim: it times each stage of one frame of a realistic view and prints the
// milliseconds, so "make canopy faster" has a number to move and a way to tell
// which stage moved it.
//
// The stages are the ones the loop actually runs, in order:
//
//   1. `metrics`     -- parse the bundled font. `canopy_text.metrics` and
//                      `canopy_text.font` both rebuild the byte array and the
//                      cmap, so this is paid once per CALL, not once per program.
//   2. `layout`      -- `frame_of`: the layout solve plus the display list.
//   3. `raster`      -- `paint`: clear, then every primitive into the canvas.
//   4. `upload`      -- `blit`: the whole frame buffer into the texture.
//   5. `readback`    -- `pixel_is`, one probe. This is a WHOLE-SURFACE
//                      `SDL_RenderReadPixels` per pixel, which is why the pixel
//                      gates are slow; it is measured so nobody mistakes the
//                      gate's cost for the loop's.
//
// Every stage is run `ITERATIONS` times (except the first and the probe), and
// the reported number is the TOTAL, so a stage that costs microseconds shows as
// 0 rather than as rounding noise.
//
// Run it with `scripts/check-canopy-bench.sh`, which asserts a budget.
#![mote {
    name := "canopy_bench",
    deps := [init, std, canopy, canopy_layout, canopy_paint, canopy_raster, canopy_theme,
        canopy_text, canopy_desktop, sdl3]
}]

use canopy::types {Element, FontId, Primitive}
use canopy_layout {Align, Edges, Length, Rect, TextMetrics}
use canopy_paint {Color}
use canopy_raster {Canvas, Canvas.clear, Canvas.new, ImageStore}
use canopy_desktop {
    Caches, Painted, area_of, blit, frame_of, paint_font_images_cached, pixel_is,
    pixels_of, show,
}
use canopy_text {Font, font, metrics}
use sdl3 {
    SdlError, SdlError.message, Window, Window.close, Window.create, close, init, ticks,
}
use std::io {IO.println}

/// How many times each repeatable stage runs.
///
/// 20 is enough that a stage costing ~50 µs totals 1 ms and is visible, while a
/// full run still finishes in a couple of seconds on a slow CI machine.
def iterations : I64 := 20i64

def paper : Color := Color.rgb 250i64 250i64 252i64

def ink : Color := Color.rgb 20i64 20i64 30i64

def accent : Color := Color.rgb 30i64 90i64 200i64

type Msg {
    noop,
}

/// A view with the shapes a real app draws: headers, a card with a nested row of
/// buttons, paragraphs of proportional text, and a divider.
///
/// Deliberately text-heavy: the rasterizer's per-glyph work is what the phase is
/// about, and a view of empty rectangles would measure the wrong thing.
def view (n : I64) : Element Msg :=
    Element.column 12.0 Align.align_start [
        Element.text "Canopy benchmark" 28.0 ink,
        Element.text "Layout, glyph coverage, upload" 14.0 accent,
        Element.container (Edges.all 16.0) (Length.shrink) (Length.shrink)
            (Element.column 8.0 Align.align_start [
                Element.text "A card with a paragraph of proportional text inside it." 16.0 ink,
                Element.text "The quick brown fox jumps over the lazy dog, twice." 16.0 ink,
                Element.row 8.0 Align.align_start [
                    Element.button (Element.text "First" 15.0 ink) (Option.some Msg.noop),
                    Element.button (Element.text "Second" 15.0 ink) (Option.some Msg.noop),
                    Element.button (Element.text "Third" 15.0 ink) (Option.some Msg.noop),
                ],
            ]),
        Element.text (String.concat "Frame " (I64.to_string n)) 13.0 ink,
        Element.text "Nine 0123456789 digits, and a line of small text to shape." 12.0 ink,
    ]

/// The window's logical size -- the size every canopy gate uses.
def win_w : I64 := 720i64

def win_h : I64 := 560i64

/// The `fill_rect`/`stroke_rect` primitives of `ps`.
#[terminating]
def only_rects (ps : List Primitive) : List Primitive :=
    match ps {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Primitive.fill_rect r rad col =>
                    List.cons p (only_rects rest),
                Primitive.stroke_rect r rad w col =>
                    List.cons p (only_rects rest),
                _ => only_rects rest,
            },
    }

/// The `text_run` primitives of `ps`.
#[terminating]
def only_text (ps : List Primitive) : List Primitive :=
    match ps {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Primitive.text_run o f px t col =>
                    List.cons p (only_text rest),
                _ => only_text rest,
            },
    }

/// Milliseconds from `t0` to now.
def ms_since (t0 : I64) : I64 :=
    I64.sub (ticks unit) t0

/// One labelled line.
def line (label : String) (value : I64) (unit : String) : String :=
    String.concat label (String.concat "=" (String.concat (I64.to_string value)
        (String.concat unit "")))

/// A parenthesised note naming the iteration count, e.g. ` (20 calls)`.
///
/// Its own def rather than inline at each of the eight report lines: the inline form
/// nested three `String.concat`s per line and pushed every one of them past the 120
/// column limit the style ratchet counts.
def unit_note (what : String) : String :=
    String.concat " (" (String.concat (I64.to_string iterations) what ++ ")")

/// Time `iterations` layout passes.
def time_layout (m : TextMetrics) (area : Rect) : I64 :=
    time_layout_go m area iterations 0i64

#[terminating]
def time_layout_go (m : TextMetrics) (area : Rect) (n : I64) (acc : I64) : I64 :=
    if I64.lt n 1i64
    then acc
    else layout_once m area n acc

/// One timed layout pass, then the rest.
#[terminating]
def layout_once (m : TextMetrics) (area : Rect) (n : I64) (acc : I64) : I64 :=
    let t0 : I64 := ticks unit in
    let parts : Painted := frame_of m (view n) area in
    let prims : List Primitive := Painted.prims parts in
    let count : I64 := I64.mul 0i64 (List.length prims) in
    let spent : I64 := I64.sub (I64.sub (ticks unit) t0) count in
    time_layout_go m area (I64.sub n 1i64) (I64.add acc spent)

/// Time `iterations` rasterizations into one canvas.
///
/// `paint` clears and draws, so this is the whole raster stage -- and it is the
/// stage the plan's "damage drives the present" work depends on being small.
/// Draw `prims` with the real bundled face registered, carrying `caches`, and
/// answer the caches the walk built.
///
/// The font matters: `canopy_desktop.paint_cached` registers none, so every `text_run` takes the
/// PLACEHOLDER path (`draw_placeholders`) and the measurement says nothing about
/// glyph rasterization -- which is where a real frame's time goes. This is the same
/// entry point the widget loop uses.
def paint_face (c : Canvas) (prims : List Primitive) (background : Color) (caches : Caches)
    (m : TextMetrics) (face : Font) : IO Caches :=
    paint_font_images_cached c prims ImageStore.empty (Caches.masks caches)
        (Caches.shaped caches) background (FontId.of_id (TextMetrics.font m)) face

/// Time `iterations` clears alone -- the whole surface, no primitives.
def time_clear (c : Canvas) : IO I64 := time_clear_go c iterations 0i64

#[terminating]
def time_clear_go (c : Canvas) (n : I64) (acc : I64) : IO I64 :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let t0 : I64 := ticks unit;
        Canvas.clear c paper;
        let spent : I64 := I64.sub (ticks unit) t0;
        time_clear_go c (I64.sub n 1i64) (I64.add acc spent)
    }

/// Time `iterations` drawing of `prims` with NO clear, so a round measures the
/// primitives rather than the surface clear.
def time_prims (c : Canvas) (prims : List Primitive) (m : TextMetrics) (face : Font)
    (caches : Caches) : IO I64 :=
    time_prims_go c m face prims iterations 0i64 caches

#[terminating]
def time_prims_go (c : Canvas) (m : TextMetrics) (face : Font) (prims : List Primitive)
    (n : I64) (acc : I64) (caches : Caches) : IO I64 :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let t0 : I64 := ticks unit;
        let kept <- paint_face c prims paper caches m face;
        let spent : I64 := I64.sub (ticks unit) t0;
        time_prims_go c m face prims (I64.sub n 1i64) (I64.add acc spent) kept
    }

pub struct Raster {
    ms : I64,
    caches : Caches,
}

def time_raster (c : Canvas) (m : TextMetrics) (area : Rect) (caches : Caches) (face : Font)
    : IO Raster := do {
    let parts : Painted := frame_of m (view 0i64) area;
    let prims : List Primitive := Painted.prims parts;
    time_raster_go c m face prims iterations 0i64 caches
}

#[terminating]
def time_raster_go (c : Canvas) (m : TextMetrics) (face : Font) (prims : List Primitive)
    (n : I64) (acc : I64) (caches : Caches) : IO Raster :=
    if I64.lt n 1i64
    then IO.pure { ms := acc, caches := caches }
    else do {
        let t0 : I64 := ticks unit;
        let kept <- paint_face c prims paper caches m face;
        let spent : I64 := I64.sub (ticks unit) t0;
        time_raster_go c m face prims (I64.sub n 1i64) (I64.add acc spent) kept
    }

/// Time `iterations` full-frame uploads.
def time_upload (w : Window) (c : Canvas) : IO I64 :=
    time_upload_go w c iterations 0i64

#[terminating]
def time_upload_go (w : Window) (c : Canvas) (n : I64) (acc : I64) : IO I64 :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let t0 : I64 := ticks unit;
        let _ <- blit w c;
        let spent : I64 := I64.sub (ticks unit) t0;
        time_upload_go w c (I64.sub n 1i64) (I64.add acc spent)
    }

/// The main sequence.
def main (_args : List String) : IO I64 := do {
    let inited <- init unit;
    match inited.ok {
        false => no_window unit,
        true => run unit,
    }
}

def no_window (u : Unit) : IO I64 := do {
    let _ : Unit := u;
    IO.println "canopy-bench: SDL_Init failed";
    IO.pure 1i64
}

def report (e : SdlError) : IO I64 := do {
    IO.println (String.concat "canopy-bench: " (SdlError.message e));
    IO.pure 1i64
}

def run (u : Unit) : IO I64 := do {
    let _ : Unit := u;
    // Stage 1: the font parse, which every `metrics`/`font` call repeats.
    let t0 : I64 := ticks unit;
    let m : TextMetrics := metrics unit;
    let metrics_ms : I64 := ms_since t0;
    let opened <- Window.create "canopy bench" win_w win_h;
    match opened {
        Result.err e => report e,
        Result.ok w => stages w m metrics_ms (font unit),
    }
}

/// Stages 2-5, with a window open.
def stages (w : Window) (m : TextMetrics) (metrics_ms : I64) (face : Font) : IO I64 := do {
    let c <- Canvas.new (pixels_of win_w w) (pixels_of win_h w);
    let area : Rect := area_of w;
    let layout_ms : I64 := time_layout m area;
    let first <- time_raster c m area Caches.empty face;
    let raster_ms : I64 := first.ms;
    // The steady state: the same frame again with the FIRST pass's glyph masks. A
    // redrawing window is always in this state from frame two on, so this second
    // number -- not the first -- is what a running app pays per frame.
    let reuse <- time_raster c m area first.caches face;
    let warm_ms : I64 := reuse.ms;
    let clear_ms <- time_clear c;
    // The primitives split by kind, so the report says WHICH stage is the frame.
    let parts : Painted := frame_of m (view 0i64) area;
    let all : List Primitive := Painted.prims parts;
    let rects_only : List Primitive := only_rects all;
    let text_only : List Primitive := only_text all;
    let rects_ms <- time_prims c rects_only m face first.caches;
    let text_ms <- time_prims c text_only m face first.caches;
    let upload_ms <- time_upload w c;
    // One probe, timed separately: it is a whole-surface readback, and the pixel
    // gates pay it per sampled pixel.
    let p0 : I64 := ticks unit;
    let _ <- pixel_is w 2i64 2i64 paper;
    let readback_ms : I64 := ms_since p0;
    let _ <- show w c;
    IO.println (line "canopy-bench: metrics_ms " metrics_ms " (1 call)");
    IO.println (line "canopy-bench: layout_ms " layout_ms (unit_note " calls"));
    IO.println (line "canopy-bench: raster_ms " raster_ms (unit_note " calls, cold glyph cache"));
    IO.println (line "canopy-bench: warm_ms " warm_ms (unit_note " calls, cached masks"));
    IO.println (line "canopy-bench: upload_ms " upload_ms (unit_note " calls"));
    IO.println (line "canopy-bench: clear_ms " clear_ms (unit_note " calls, no prims"));
    IO.println (line "canopy-bench: rects_ms " rects_ms (unit_note " calls"));
    IO.println (line "canopy-bench: text_ms " text_ms (unit_note " calls"));
    IO.println (line "canopy-bench: readback_ms " readback_ms " (1 probe)");
    Window.close w;
    close unit;
    IO.println "canopy-bench: done";
    IO.pure 0i64
}
