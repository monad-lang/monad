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
// ## Two frames, and why they are different
//
// `raster_ms` and `warm_ms` are both totals of 20 calls, but they do NOT measure the
// same thing, and reading them as "the frame is N ms" is wrong in both directions.
// `time_raster_go` threads the glyph cache across its iterations, so it is ONE cold
// frame followed by NINETEEN warm ones; and `warm_ms` reuses the first pass's caches,
// so it is twenty warm ones. The per-frame numbers are therefore
//
//     cold frame  ~= mask1_ms                      (build every distinct glyph's mask)
//     warm frame  ~= blit_ms / iterations
//
// and they answer different questions. A WARM frame -- what a running app pays while
// nothing scrolls -- draws text from cached masks: it shapes nothing, rasterizes
// nothing, and never calls `coverage.pixel_coverage` at all. A COLD frame pays for
// one rasterization of each distinct glyph, and THAT is where coverage sits.
//
// Attribution, on this workstation (20 iterations unless noted):
//
//   stage        ms/iter   what it isolates
//   ----------   -------   -------------------------------------------------------
//   layout          1.4    `frame_of`: the solve plus the display list
//   mask1_ms      238      ONE pass of `glyph_mask` over the distinct glyphs --
//                          i.e. the coverage integrator, and the cold frame
//   shape_ms        0.6    `shape` over every run (cold frame only)
//   blit_ms        31      compositing the cached masks (the warm frame)
//   clip_ms         3      the same walk with an empty clip: per-GLYPH overhead,
//                          i.e. the cache lookup plus the traversal
//   lookup_ms       2.5    `find_shaped` + `find_mask` over the warm caches
//   clear_ms        0.5    the whole-surface clear
//   rects_ms        0.5    every `fill_rect`/`stroke_rect` primitive
//   upload_ms       0.5    the whole-frame texture upload
//
// So coverage is ~87% of a COLD frame and ~0% of a warm one, and this benchmark
// exists because the plan used to assert "text is ~90% of a frame" without saying
// which frame.
//
// Run it with `scripts/check-canopy-bench.sh`, which asserts a budget.
#![mote {
    name := "canopy_bench",
    deps := [init, std, canopy, canopy_layout, canopy_paint, canopy_raster, canopy_theme,
        canopy_text, canopy_desktop, sdl3]
}]

use canopy::types {Element, FontId, Primitive}
use canopy_layout {Align, Edges, Length, Point, Rect, TextMetrics}
use canopy_paint {Color}
use canopy_raster {
    Canvas, Canvas.clear, Canvas.new, Clip, Clip.full, ImageStore, MaskEntry, ShapedRun, blit_mask,
    find_mask, find_shaped, font_key, glyph_mask,
}
use canopy_desktop {
    Caches, Painted, area_of, blit, frame_of, paint_font_images_cached, pixel_is,
    pixels_of, show,
}
use canopy_text {Font, font, metrics, Glyph, Glyph.gid, Shaped, Shaped.glyphs, shape}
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

// ═══ Attribution ═══
//
// `warm_ms` and `raster_ms` say what a frame COSTS but not where the cost sits, and
// the difference matters: the plan blamed the coverage integrator for text being
// "~90% of a frame", but a WARM frame draws text from cached glyph masks and so
// never calls `pixel_coverage` at all. Attributing the frame needs three separate
// measurements, each isolating one stage:
//
//   * `shape_ms`  -- `shape` over every run. What a frame pays to turn its strings
//                    into positioned glyphs, with no outline touched.
//   * `mask_ms`   -- `glyph_mask` over every DISTINCT glyph job. This is the one that
//                    contains `pixel_coverage`, so it is the number the plan's
//                    scanline-accumulator question is actually about.
//   * `lookup_ms` -- `find_shaped` + `find_mask` over the warm caches. A warm frame
//                    pays this INSTEAD of shaping and masking, and both lookups are
//                    linear scans of association lists, so it is not free.
//
// The glyphs are gathered ONCE (`jobs_of`), outside every timed loop, so `mask_ms`
// cannot silently include the shaping that found them -- the same class of mistake
// as a benchmark that registers no font and measures placeholder boxes.

/// One text run of the frame, as the timing loops replay it.
pub struct Run {
    text : String,
    px : F64,
}

/// One glyph to rasterize: the id and the pixel size. `mask_ms` walks these.
pub struct Job {
    gid : I64,
    px : F64,
}

/// The frame's text runs, gathered once.
#[terminating]
def runs_of (prims : List Primitive) (acc : List Run) : List Run :=
    match prims {
        List.empty => List.reverse acc,
        List.cons p rest =>
            match p {
                Primitive.text_run o f px t col =>
                    let _ : Point := o in
                    let _ : FontId := f in
                    let _ : Color := col in
                    // The literal is bound with its type rather than written inline: a
                    // bare struct literal in ARGUMENT position is the one shape the Rust
                    // bootstrap host mis-resolves (it reads the fields as `List.cons`'s),
                    // so `List.cons { .. }` is an error there. AGENTS.md names the fix.
                    //
                    // The binder is `r` and not `run`: the host's call graph
                    // (`find_callees` in `rust/core/src/eval/termination.rs`) collects
                    // `Var` references without tracking local binders, so a binder named
                    // after a top-level def invents an edge -- here `runs_of -> run`,
                    // which made this def and `run` look mutually recursive and reported
                    // the frame walk as non-terminating.
                    let r : Run := { text := t, px := px } in
                    runs_of rest (List.cons r acc),
                _ => runs_of rest acc,
            },
    }

/// Every glyph of `rs`, flattened -- the jobs `lookup_ms` replays.
#[terminating]
def jobs_of (face : Font) (rs : List Run) : List Job :=
    jobs_go face rs List.empty

/// The DISTINCT glyphs of `rs`: one job per `(gid, px)`.
///
/// This is what a cold frame actually rasterizes. `jobs_of` answers one job per glyph
/// INSTANCE (233 of them in this view, against 23 distinct), and a frame masks the
/// first instance of each and finds the rest in its cache -- so timing `glyph_mask`
/// over the instance list measured a cold frame about ten times over. Deduping here
/// is what makes `mask_ms` and `raster_ms` the same quantity.
#[terminating]
pub def distinct_jobs (jobs : List Job) (acc : List Job) : List Job :=
    match jobs {
        List.empty => List.reverse acc,
        List.cons j rest =>
            if have_job acc j (List.length acc)
            then distinct_jobs rest acc
            else distinct_jobs rest (List.cons j acc),
    }

/// Whether `acc` already holds `j`, by `(gid, px)`.
#[terminating]
def have_job (acc : List Job) (j : Job) (fuel : I64) : Bool :=
    if I64.lt fuel 1i64
    then false
    else
        match acc {
            List.empty => false,
            List.cons k rest =>
                if Bool.and (I64.beq k.gid j.gid) (F64.beq k.px j.px)
                then true
                else have_job rest j (I64.sub fuel 1i64),
        }

#[terminating]
def jobs_go (face : Font) (rs : List Run) (acc : List Job) : List Job :=
    match rs {
        List.empty => List.reverse acc,
        List.cons r rest =>
            let sh : Shaped := shape face r.text r.px in
            jobs_go face rest (jobs_of_run (Shaped.glyphs sh) r.px acc),
    }

#[terminating]
def jobs_of_run (gs : List Glyph) (px : F64) (acc : List Job) : List Job :=
    match gs {
        List.empty => acc,
        List.cons g rest =>
            let job : Job := { gid := Glyph.gid g, px := px } in
            jobs_of_run rest px (List.cons job acc),
    }

/// Time `shape` over every run, `iterations` times.
def time_shape (face : Font) (rs : List Run) : I64 := time_shape_go face rs iterations 0i64

#[terminating]
def time_shape_go (face : Font) (rs : List Run) (n : I64) (acc : I64) : I64 :=
    if I64.lt n 1i64
    then acc
    else
        let t0 : I64 := ticks unit in
        let width : F64 := shape_all face rs in
        let spent : I64 := I64.sub (ticks unit) t0 in
        time_shape_go face rs (I64.sub n 1i64) (I64.add acc (I64.add spent (I64.mul 0i64 (F64.to_i64 width))))

/// The summed width of every run shaped once, so the walk cannot be dropped.
#[terminating]
def shape_all (face : Font) (rs : List Run) : F64 :=
    match rs {
        List.empty => 0.0,
        List.cons r rest =>
            let sh : Shaped := shape face r.text r.px in
            let here : F64 := sh.width in
            here + shape_all face rest,
    }

/// Time `glyph_mask` over every job, `n` times: the coverage integrator.
def time_masks (face : Font) (jobs : List Job) (n : I64) : IO I64 :=
    time_masks_go face jobs n 0i64

#[terminating]
def time_masks_go (face : Font) (jobs : List Job) (n : I64) (acc : I64) : IO I64 :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let t0 : I64 := ticks unit;
        let built <- masks_all face jobs 0i64;
        let spent : I64 := I64.sub (ticks unit) t0;
        time_masks_go face jobs (I64.sub n 1i64) (I64.add acc (I64.add spent (I64.mul 0i64 built)))
    }

#[terminating]
def masks_all (face : Font) (jobs : List Job) (acc : I64) : IO I64 :=
    match jobs {
        List.empty => IO.pure acc,
        List.cons j rest => do {
            let m <- glyph_mask face j.gid j.px 0.0 0.0;
            let _ : MaskEntry := m;
            masks_all face rest (I64.add acc 1i64)
        },
    }

/// Time blitting every glyph's ALREADY-BUILT mask, `iterations` times.
///
/// This is the other half of a warm frame: the masks are in the cache, so the frame
/// pays no rasterization and no shaping -- only the composite of each mask onto the
/// canvas. Measured separately because it is the number the plan's coverage question
/// turns out NOT to be about.
///
/// THIS IS THE STAGE PHASE 13 CHANGED, and the numbers are worth keeping: 651 ms for
/// 20 passes when the composite was a Monad loop over pixels, 62 ms once it became one
/// `Buf.blend_mask` native call per glyph. Per warm frame that is 33.5 ms -> 4.4 ms,
/// which is what "the blit and the coverage walk are both dominated by interpreter
/// overhead, not by their algorithms" meant: the arithmetic did not change at all (the
/// ten goldens are byte-identical), only who ran the loop.
def time_blits (c : Canvas) (face : Font) (jobs : List Job) (cache : List MaskEntry) : IO I64 :=
    time_blits_go c face jobs cache iterations 0i64

#[terminating]
def time_blits_go (c : Canvas) (face : Font) (jobs : List Job) (cache : List MaskEntry) (n : I64)
    (acc : I64) : IO I64 :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let t0 : I64 := ticks unit;
        let drawn <- blits_all c face jobs cache 0i64;
        let spent : I64 := I64.sub (ticks unit) t0;
        time_blits_go c face jobs cache (I64.sub n 1i64) (I64.add acc (I64.add spent (I64.mul 0i64 drawn)))
    }

/// Blit every job's cached mask, one glyph position apart along a line.
#[terminating]
def blits_all (c : Canvas) (face : Font) (jobs : List Job) (cache : List MaskEntry) (i : I64)
    : IO I64 :=
    match jobs {
        List.empty => IO.pure i,
        List.cons j rest =>
            match find_mask cache face j.gid j.px {
                Option.none => blits_all c face rest cache i,
                Option.some m => do {
                    let x : F64 := I64.to_f64 (I64.mul (I64.sub i (I64.mul (I64.div i 40i64) 40i64)) 16i64);
                    let y : F64 := I64.to_f64 (I64.mul (I64.div i 40i64) 18i64);
                    let _ <- blit_mask c m (F64.add x 8.0) (F64.add y 14.0) paper (Clip.full c);
                    blits_all c face rest cache (I64.add i 1i64)
                },
            },
    }

/// Time the same walk with a clip that admits no pixel: the blit's per-GLYPH cost
/// (traversal plus cache lookup) with none of its per-PIXEL cost.
def time_blits_clipped (c : Canvas) (face : Font) (jobs : List Job) (cache : List MaskEntry)
    : IO I64 :=
    time_blits_clipped_go c face jobs cache iterations 0i64

#[terminating]
def time_blits_clipped_go (c : Canvas) (face : Font) (jobs : List Job)
    (cache : List MaskEntry) (n : I64) (acc : I64) : IO I64 :=
    if I64.lt n 1i64
    then IO.pure acc
    else do {
        let t0 : I64 := ticks unit;
        let seen <- clipped_all c face jobs cache 0i64;
        let spent : I64 := I64.sub (ticks unit) t0;
        time_blits_clipped_go c face jobs cache (I64.sub n 1i64)
            (I64.add acc (I64.add spent (I64.mul 0i64 seen)))
    }

#[terminating]
def clipped_all (c : Canvas) (face : Font) (jobs : List Job) (cache : List MaskEntry) (i : I64)
    : IO I64 :=
    match jobs {
        List.empty => IO.pure i,
        List.cons j rest =>
            match find_mask cache face j.gid j.px {
                Option.none => clipped_all c face rest cache i,
                Option.some m => do {
                    let _ <- blit_mask c m 8.0 14.0 paper Clip.none;
                    clipped_all c face rest cache (I64.add i 1i64)
                },
            },
    }

/// The total number of pixels the glyph masks cover, so `mask_ms` can be reported as
/// a per-pixel cost rather than an opaque total. Uses the warm cache (a mask's own
/// `w` x `h` is the area the coverage walk visited).
#[terminating]
def mask_pixels (face : Font) (jobs : List Job) (cache : List MaskEntry) : I64 :=
    match jobs {
        List.empty => 0i64,
        List.cons j rest =>
            let here : I64 :=
                match find_mask cache face j.gid j.px {
                    Option.some m => I64.mul m.w m.h,
                    Option.none => 0i64,
                } in
            I64.add here (mask_pixels face rest cache),
    }

/// Time the WARM frame's lookups: `find_shaped` per run, `find_mask` per job.
def time_lookup (face : Font) (rs : List Run) (jobs : List Job) (caches : Caches) : I64 :=
    time_lookup_go face rs jobs caches iterations 0i64

#[terminating]
def time_lookup_go (face : Font) (rs : List Run) (jobs : List Job) (caches : Caches) (n : I64)
    (acc : I64) : I64 :=
    if I64.lt n 1i64
    then acc
    else
        let t0 : I64 := ticks unit in
        let hits : I64 := I64.add (shaped_hits face rs (Caches.shaped caches))
            (mask_hits face jobs (Caches.masks caches)) in
        let spent : I64 := I64.sub (ticks unit) t0 in
        time_lookup_go face rs jobs caches (I64.sub n 1i64)
            (I64.add acc (I64.add spent (I64.mul 0i64 hits)))

#[terminating]
def shaped_hits (face : Font) (rs : List Run) (cache : List ShapedRun) : I64 :=
    match rs {
        List.empty => 0i64,
        List.cons r rest =>
            let key : I64 := font_key face in
            let hit : Option Shaped := find_shaped cache key r.px r.text in
            let here : I64 :=
                match hit {
                    Option.some sh => I64.add 1i64 (I64.mul 0i64 (List.length (Shaped.glyphs sh))),
                    Option.none => 0i64,
                } in
            I64.add here (shaped_hits face rest cache),
    }

#[terminating]
def mask_hits (face : Font) (jobs : List Job) (cache : List MaskEntry) : I64 :=
    match jobs {
        List.empty => 0i64,
        List.cons j rest =>
            let hit : Option MaskEntry := find_mask cache face j.gid j.px in
            let here : I64 :=
                match hit {
                    Option.some m => I64.add 1i64 (I64.mul 0i64 m.w),
                    Option.none => 0i64,
                } in
            I64.add here (mask_hits face rest cache),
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
    // Attributed: WHERE inside the text stage the time goes. A warm frame pays
    // `lookup_ms` instead of `shape_ms + mask_ms`, so those three numbers are mutually
    // exclusive states of one frame, not additive slices.
    let rs : List Run := runs_of text_only List.empty;
    let jobs : List Job := jobs_of face rs;
    let shape_ms : I64 := time_shape face rs;
    let uniq : List Job := distinct_jobs jobs List.empty;
    let mask_ms <- time_masks face uniq iterations;
    // One iteration as well: if 20 iterations are not ~20x this, the loop itself is
    // measuring allocation pressure rather than glyph coverage.
    let mask1_ms <- time_masks face uniq 1i64;
    let blit_ms <- time_blits c face jobs (Caches.masks first.caches);
    let clip_ms <- time_blits_clipped c face jobs (Caches.masks first.caches);
    let lookup_ms : I64 := time_lookup face rs jobs first.caches;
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
    IO.println (line "canopy-bench: shape_ms " shape_ms (unit_note " calls, cold frame"));
    IO.println (line "canopy-bench: mask_ms " mask_ms (unit_note " calls, cold frame"));
    IO.println (line "canopy-bench: mask1_ms " mask1_ms " (1 call, the same glyphs)");
    IO.println (line "canopy-bench: blit_ms " blit_ms (unit_note " calls, warm frame"));
    IO.println (line "canopy-bench: clip_ms " clip_ms (unit_note " calls, empty clip"));
    IO.println (line "canopy-bench: lookup_ms " lookup_ms (unit_note " calls, warm frame"));
    IO.println (line "canopy-bench: glyphs " (I64.mul (List.length jobs) 1i64) "( instances)");
    IO.println (line "canopy-bench: distinct " (I64.mul (List.length uniq) 1i64) " (glyphs)");
    let pixels : I64 := mask_pixels face uniq (Caches.masks first.caches);
    IO.println (line "canopy-bench: maskpx " pixels " (glyph pixels)");
    IO.println (line "canopy-bench: readback_ms " readback_ms " (1 probe)");
    Window.close w;
    close unit;
    IO.println "canopy-bench: done";
    IO.pure 0i64
}
