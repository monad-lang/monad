/// Draw one frame in a window, present it, and read pixels back -- the gate.
///
/// `desktop.run` closes its window when it returns, so there is no surface left
/// to read afterwards. This module is the other half: it opens a window at a
/// given size, lays out one `Element Msg` tree, paints it with a registered
/// font, presents it, samples points the caller asks about, and closes. That is
/// the check a headless golden cannot make -- the pixels come back out of SDL's
/// PRESENTED surface, so the texture upload and the present call are both
/// covered.
///
/// ## Where it is used
///
/// `examples/canopy_counter.mo` and `scripts/check-canopy-desktop.sh`, under
/// `SDL_VIDEO_DRIVER=offscreen`. No `#[test]` can cover this: `#[extern "c"]` is
/// the self-hosted compiled path only, so the gate is a `monad build` + run.
///
/// ## Two probe shapes
///
///   * `point` -- "this exact pixel is this colour". Right for a background,
///     where the answer is a single known value.
///   * `ink` -- "at least one pixel in this rect differs from `background`".
///     Right for TEXT, and a single-pixel `point` was the wrong tool for it: a
///     first attempt sampled one coordinate inside the count's digit rect and
///     got background, because that coordinate lands in the HOLE of the "0". Any
///     individual pixel of a glyph is a coin flip; the honest assertion is that
///     glyph coverage exists somewhere in the box the layout reserved. It is
///     also stronger: it fails if the font failed to parse, if coverage came out
///     empty, if the upload copied nothing, or if the text landed elsewhere.
use canopy::headless {Frame, layout_frame}
use canopy {Drawn, Drawn.prim}
use canopy::types {Element, FontId, Primitive}
use canopy {scale_prims}
use canopy_layout {Rect, TextMetrics}
use canopy_paint {Color}
use canopy_raster {Canvas, Canvas.new, Canvas.width, State, damage_rects, draw_with}
use canopy_text {Font}
use lib::probe_font {the_font}
use lib::shell {paint_font, pixel_is, show}
use sdl3 {
    Rgba, SdlError, SdlError.message, Window, close, init, last_error, read_pixel,
    Window.close, Window.create, Window.height, Window.pixel_density, Window.width,
}

// ═══ What to sample ═══

/// A probe's geometry: one pixel, or a rect.
///
/// Nested in `Probe` rather than inlined as four coordinates, so neither arm
/// binds four or more fields -- the style ratchet's
/// `wide_positional_pattern_2plus_wildcards` counts a pattern with four binders
/// and two wildcards, and a rect needs both corners.
pub type Where {
    at (x : I64) (y : I64),
    box (x : I64) (y : I64) (size : Extent),
}

/// A rect probe's width and height.
pub struct Extent {
    width : I64,
    height : I64,
}

/// A single-pixel `Where`.
pub def Where.point_at (x : I64) (y : I64) : Where := Where.at x y

/// A rect `Where`.
pub def Where.rect_at (x : I64) (y : I64) (width : I64) (height : I64) : Where :=
    let e : Extent := { width := width, height := height } in
    Where.box x y e

pub def Where.x (w : Where) : I64 :=
    match w {
        Where.at x _ => x,
        Where.box x _ _ => x,
    }

pub def Where.y (w : Where) : I64 :=
    match w {
        Where.at _ y => y,
        Where.box _ y _ => y,
    }

/// The rect's width; `1` for a point, so both scan the same way.
pub def Where.width (w : Where) : I64 :=
    match w {
        Where.at _ _ => 1i64,
        Where.box _ _ e => e.width,
    }

/// The rect's height; `1` for a point.
pub def Where.height (w : Where) : I64 :=
    match w {
        Where.at _ _ => 1i64,
        Where.box _ _ e => e.height,
    }

/// What a probe asks about the presented frame.
pub type Probe {
    point (where : Where) (expect : Color) (what : String),
    ink (where : Where) (background : Color) (what : String),
}

/// A single pixel that must be `expect`.
pub def Probe.at (x : I64) (y : I64) (expect : Color) (what : String) : Probe :=
    Probe.point (Where.point_at x y) expect what

/// A rect that must contain at least one pixel differing from `background`.
pub def Probe.ink_in (x : I64) (y : I64) (w : I64) (h : I64) (background : Color) (what : String) : Probe :=
    Probe.ink (Where.rect_at x y w h) background what

pub def Probe.what (p : Probe) : String :=
    match p {
        Probe.point _ _ what => what,
        Probe.ink _ _ what => what,
    }

// ═══ What was found ═══

/// The samples `draw_once` collected, or `none`.
pub def ProbeResult.samples (r : ProbeResult) : (Option (List Sampled)) :=
    match r {
        ProbeResult.no_window => Option.none,
        ProbeResult.sampled ss => Option.some ss,
    }

/// One sample's result.
pub struct Sampled {
    what : String,
    ok : Bool,
}

pub def Sampled.what (s : Sampled) : String := s.what
pub def Sampled.ok (s : Sampled) : Bool := s.ok

/// One sample's failure line.
pub def Sampled.line (s : Sampled) : String :=
    line_of_sampled s

/// The line for `s`, reading each field once.
#[partial]
def line_of_sampled (s : Sampled) : String :=
    line_of (Sampled.ok s) (Sampled.what s)

/// The verdict word and the name.
def line_of (ok : Bool) (what : String) : String :=
    let verdict : String := if ok then "ok  " else "FAIL" in
    String.concat verdict (String.concat " " what)

/// `draw_once`'s answer: the samples, or "no window".
///
/// A named sum rather than `Option (List Sampled)` in every signature: a nested
/// type in return position does not parse once a signature wraps.
pub type ProbeResult {
    no_window,
    sampled (ss : List Sampled),
}

/// Everything the gate reports about a sample list, in ONE walk.
///
/// The verdict needs three facts -- all matched?, how many did not, one line per
/// sample -- and folding them together means the list is consumed once. A caller
/// that read it three times would need `Copy` on `List Sampled`, which it does
/// not have.
pub struct Summary {
    ok : Bool,
    bad : I64,
    lines : List String,
}

pub def Summary.ok (r : Summary) : Bool := r.ok
pub def Summary.bad (r : Summary) : I64 := r.bad
pub def Summary.lines (r : Summary) : List String := r.lines

/// Fold a sample list into one record.
pub def summarise (ss : List Sampled) : Summary :=
    summarise_go ss true 0i64 List.empty

#[terminating]
def summarise_go (rest : List Sampled) (ok : Bool) (bad : I64) (lines : List String) : Summary :=
    match rest {
        List.empty => Summary.mk ok bad (List.reverse lines),
        List.cons s tl =>
            summarise_go tl
                (ok && Sampled.ok s)
                (sum_add (Sampled.ok s) bad)
                (List.cons (Sampled.line s) lines),
    }

/// `bad + 1` for a failed sample.
def sum_add (ok : Bool) (bad : I64) : I64 :=
    if ok then bad else I64.add bad 1i64

// ═══ Drawing one frame ═══

/// A frame to draw and sample: everything a probe run needs.
pub struct Setup {
    title : String,
    width : I64,
    height : I64,
    metrics : TextMetrics,
    background : Color,
}

pub def Setup.title (s : Setup) : String := s.title
pub def Setup.width (s : Setup) : I64 := s.width
pub def Setup.height (s : Setup) : I64 := s.height
pub def Setup.metrics (s : Setup) : TextMetrics := s.metrics
pub def Setup.background (s : Setup) : Color := s.background

/// One probe run: the frame, plus what to sample in it.
pub type Once (Msg : Type) {
    once (setup : Setup) (view : Element Msg) (probes : List Probe),
}

/// A `Once` from its parts.
pub def Once.make {Msg : Type} (s : Setup) (view : Element Msg) (probes : List Probe) : Once Msg :=
    Once.once s view probes

/// `o`'s setup.
def once_setup {Msg : Type} (o : Once Msg) : Setup :=
    match o {
        Once.once s _ _ => s,
    }

/// `o`'s element tree.
def once_view {Msg : Type} (o : Once Msg) : Element Msg :=
    match o {
        Once.once _ v _ => v,
    }

/// `o`'s probes.
def once_probes {Msg : Type} (o : Once Msg) : List Probe :=
    match o {
        Once.once _ _ p => p,
    }

/// Draw one frame in a window, present it, sample `o`'s probes, and close.
pub def draw_once {Msg : Type} (o : Once Msg) : IO ProbeResult := do {
    let inited <- init unit;
    match inited.ok {
        false => report_init_failure unit,
        true => start_sampling o,
    }
}

/// The `SDL_Init` failure line.
def report_init_failure (u : Unit) : IO ProbeResult := do {
    let msg <- last_error unit;
    IO.println (String.concat "canopy_desktop: SDL_Init failed: " msg);
    IO.pure ProbeResult.no_window
}

/// Open, sample, and close.
def start_sampling {Msg : Type} (o : Once Msg) : IO ProbeResult := do {
    let setup : Setup := once_setup o;
    let t : String := Setup.title setup;
    let w : I64 := Setup.width setup;
    let h : I64 := Setup.height setup;
    let opened <- Window.create t w h;
    match opened {
        Result.err e => report_window_failure e,
        Result.ok win => sample_in win setup o,
    }
}

/// The window-failure line.
def report_window_failure (e : SdlError) : IO ProbeResult := do {
    IO.println (String.concat "canopy_desktop: SDL_CreateWindow failed: " (SdlError.message e));
    IO.pure ProbeResult.no_window
}

/// The frame, sampled while the window is still open.
///
/// The canvas is the size the `run` loop would use: logical size times the
/// display scale, so a Retina machine samples the right pixels rather than half
/// of them.
def sample_in {Msg : Type} (w : Window) (setup : Setup) (o : Once Msg) : IO ProbeResult := do {
    let m : TextMetrics := Setup.metrics setup;
    let bg : Color := Setup.background setup;
    let pw : I64 := scaled (Setup.width setup) w;
    let ph : I64 := scaled (Setup.height setup) w;
    let canvas <- Canvas.new pw ph;
    let area : Rect := window_area w;
    let prims : List Primitive := display_of m (once_view o) area;
    let scale : F64 :=
        if F64.gt area.width 0.0
        then I64.to_f64 (Canvas.width canvas) / area.width
        else 1.0;
    paint_font canvas (scale_prims prims scale) bg (FontId.of_id 0i64) (the_font unit);
    let shown <- show w canvas;
    samples w shown (once_probes o)
}

/// Logical to pixel on this display, never below 1.
def scaled (logical : I64) (w : Window) : I64 :=
    let d : F64 := Window.pixel_density w in
    let s : F64 := if d < 1.0 then 1.0 else d in
    F64.to_i64 (I64.to_f64 logical * s)

/// The layout area of `w`, in logical units.
def window_area (w : Window) : Rect :=
    let x : F64 := 0.0 in
    let y : F64 := 0.0 in
    let width : F64 := I64.to_f64 (Window.width w) in
    let height : F64 := I64.to_f64 (Window.height w) in
    let r : Rect := { x := x, y := y, width := width, height := height } in r

/// Sample each probe and close the window.
///
/// `shown` is `false` when the upload or present failed, which makes every sample
/// fail: a frame that was not presented cannot be read, and reporting "ok" for it
/// would be exactly the bug this gate exists to catch.
def samples (w : Window) (shown : Bool) (probes : List Probe) : IO ProbeResult := do {
    let result <- collect w shown probes List.empty;
    Window.close w;
    IO.pure (ProbeResult.sampled result)
}

#[terminating]
def collect (w : Window) (shown : Bool) (probes : List Probe) (acc : List Sampled) : IO (List Sampled) :=
    match probes {
        List.empty => IO.pure (reverse acc List.empty),
        List.cons p rest => do {
            let s <- sample_one w shown p;
            collect w shown rest (List.cons s acc)
        },
    }

def sample_one (w : Window) (shown : Bool) (p : Probe) : IO Sampled :=
    match shown {
        false => IO.pure (Sampled.mk (Probe.what p) false),
        true => match p {
            Probe.point where expect what => do {
                let ok <- pixel_is w (Where.x where) (Where.y where) expect;
                IO.pure (Sampled.mk what ok)
            },
            Probe.ink where background what => do {
                let ok <- any_ink w where background;
                IO.pure (Sampled.mk what ok)
            },
        },
    }

/// Whether any pixel in the probe's rect differs from `background`.
///
/// Walks rows then columns and stops at the first hit, so a glyph with ink in its
/// first few pixels costs almost nothing and a blank rect costs the whole scan.
/// The rects a probe names are glyph boxes, tens of pixels on a side.
#[terminating]
def any_ink (w : Window) (where : Where) (background : Color) : IO Bool :=
    scan_rows w background (Where.x where) (Where.y where)
        (I64.add (Where.x where) (Where.width where))
        (I64.add (Where.y where) (Where.height where))

#[terminating]
def scan_rows (w : Window) (background : Color) (x0 : I64) (y : I64) (x_end : I64) (y_end : I64) : IO Bool :=
    if I64.gt y_end y
    then do {
        let hit <- scan_cols w y x0 x_end background;
        match hit {
            true => IO.pure true,
            false => scan_rows w background x0 (I64.add y 1i64) x_end y_end,
        }
    } else IO.pure false

#[terminating]
def scan_cols (w : Window) (y : I64) (x : I64) (x_end : I64) (background : Color) : IO Bool :=
    if I64.gt x_end x
    then do {
        let differs <- pixel_differs w x y background;
        match differs {
            true => IO.pure true,
            false => scan_cols w y (I64.add x 1i64) x_end background,
        }
    } else IO.pure false

def pixel_differs (w : Window) (x : I64) (y : I64) (background : Color) : IO Bool := do {
    let same <- pixel_is w x y background;
    IO.pure (Bool.not same)
}

/// `reverse` with an accumulator, since `collect` conses.
#[terminating]
def reverse (xs : List Sampled) (acc : List Sampled) : List Sampled :=
    match xs {
        List.empty => acc,
        List.cons x rest => reverse rest (List.cons x acc),
    }

/// The primitives of a display list, dropping the bounds each carries.
///
/// `Frame.prims` answers `List Drawn` (bounds + primitive pairs), which is what
/// routing needs and what `draw_with` does not: it takes `List Primitive` and
/// clips against its own state. A `Drawn` read as a `Primitive` dereferences the
/// wrong field and segfaults, which is exactly what this def prevents.
#[terminating]
def prims_of (ds : List Drawn) : List Primitive :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (Drawn.prim d) (prims_of rest),
    }

/// One frame's display list and damage, without a window.
///
/// `shell.frame_of` does the same thing, but this module cannot import it without
/// a cycle (`shell` imports nothing from here, so the direction is fine -- this
/// exists because `frame_of` returns `shell.Painted`, a type this module has no
/// business knowing).
pub def display_of (m : TextMetrics) (view : Element Msg) (area : Rect) : List Primitive :=
    let f : Frame Msg := layout_frame m view area in
    prims_of (Frame.prims f)

/// `Canvas.width` re-exported so a caller sizing a probe against the canvas need
/// not import `canopy_raster` too.
pub def canvas_width (c : Canvas) : I64 := Canvas.width c
