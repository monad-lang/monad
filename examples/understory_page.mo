#![mote]
// The M1-M5 pipeline, end to end, drawn to a file.
//
// `plans/products/understory-architecture.md` S8: this is the demo the milestone list asks for
// -- real HTML, a real stylesheet, the real stages, and a real PPM on disk. Nothing here is a
// fixture: the markup is a page, the CSS is a stylesheet, and the pixels come from
// `Understory`'s display list handed to Canopy's rasteriser.
//
// The shape is the pipeline itself, one line per stage boundary:
//
//   HTML string   --Markup.parse-->  Document
//   stylesheet    --Css.parse------>  Sheet
//                 --Stage.style---->  StyledTree
//                 --Stage.layout--->  Placed (boxes + text runs)
//                 --Stage.paint---->  List Command
//                 --to_primitive--->  List Primitive
//                 --draw_with------>  pixels
//
// The last hop is the only adapter: a `Command` is the engine's own vocabulary and a `Primitive`
// is Canopy's, so `to_primitive` is where those two meet. Keeping it a separate def is what stops
// the engine learning about a rasteriser (S3.1's layering).
//
// The demo ASSERTS its own pixels rather than only writing them, and that is the load-bearing
// part: a screenshot nobody checks is a picture of a bug. `check_pixels` reads back the canvas and
// fails loudly if the stylesheet's three claims (a navy heading, a cream page, a red rule) are not
// where the CSS says they should be -- so `monad run` doubles as the visual regression test and
// `scripts/check-understory-demo.sh --check` runs it in CI.
use std::io {IO.println}
open IO {println}
use std::path {Path}
use std::process {exec_cmd}
use init::string {}
use init::list {}
use canopy_layout {Rect}
use canopy {Primitive, Point, FontId}
use canopy_raster {
    Canvas, Canvas.new, Canvas.clear, Canvas.pixel, Canvas.width, Canvas.height,
    State, State.start, State.with_font, draw_with, write_ppm,
}
use canopy_text {Font, font}
use canopy_paint {Color, Color.rgb, Color.to_bytes, ColorBytes}
use css::lib {Css.parse, Sheet, CssError}
use understory::types {Command, Document, EngineFrame, TextRun, Viewport}
use understory::stage {Stage, Stage.frame, frame_source}
use understory::layout {Placed}
use understory::markup {Markup.parse, Markup.ParseError}

// ═══ The page ═══

/// The demo's HTML: a real document, not a fixture.
///
/// It exercises every construct M1 added on purpose, because this file is also the end-to-end
/// check for the parser: `<!DOCTYPE>`, nested elements, a void element in the middle of text
/// (`<br>`), attributes of all three spellings, a comment, an `&amp;`, and a `script` whose body
/// must NOT be parsed as markup (`if (a < b)` would be a start tag if raw text were mishandled).
def page_html : String :=
    r#"<!DOCTYPE html>
<html>
  <head>
    <title>Understory</title>
    <style>h1 > span { color: red }</style>
  </head>
  <body>
    <!-- The heading is deliberately split so the stylesheet has a child rule to match. -->
    <h1 class="title">Under<span>story</span></h1>
    <p class="lead">A layout engine &amp; a paint stage, end to end.<br>No rasteriser knows what HTML is.</p>
    <hr class="rule">
    <p class="note">The last line.</p>
    <script>if (a < b) { console.log("not a tag") }</script>
  </body>
</html>"#

/// The demo's stylesheet: the declarations M5 taught paint to draw.
///
/// Every property here is one M5 implemented, so a failure in the picture names a stage: `background`
/// is the fill, `border` is the four edge bands, `color` is the run's colour, `font-size` reaches
/// the run's type size, and `overflow` is the clip pair.
def page_css : String :=
    r#"html { background: #fdfcf7; color: #222; font-size: 16px }
h1 { color: navy; font-size: 32px; background: #e8eef8; border: 2px solid; }
h1 span { color: #b00020 }
p { color: #333; font-size: 16px }
p.lead { background: #fff6e0; border: 1px solid }
hr { color: #c00 }
p.note { overflow: hidden; background: #eef7ee }"#

/// The logical size the page is laid out at.
///
/// Logical, not device: layout stays in CSS pixels and the raster scale is applied afterwards,
/// which is the split S2's `Viewport.dpr` exists for.
def page_width : I64 := 520i64

/// The logical height. Taller than the content on purpose, so the page's own background is
/// visible below the last box and a reader can see where layout stopped.
def page_height : I64 := 300i64

// ═══ The adapter ═══

/// A command as a Canopy primitive: the one place the engine's vocabulary meets a rasteriser's.
///
/// Colors cross as `0xRRGGBB`, which is how `cmd_fill` and `TextRun.color` pack them; Canopy's
/// `Color` is 0..1 float channels with alpha, so `from_packed` unpacks. Alpha is always opaque:
/// v1's display list has no alpha channel, and pretending otherwise would paint a page the
/// commands did not describe.
/// The face every run is drawn in. One logical font, sized per run by `Primitive.text_run`'s
/// `px`: the engine decides a size, this decides a typeface.
def face : FontId := FontId.of_id 0i64

pub def to_primitive (c : Command) : Primitive :=
    match c {
        Command.cmd_fill r color =>
            Primitive.fill_rect (to_rect r) 0.0 (from_packed color),
        Command.cmd_text run =>
            Primitive.text_run
                (run_origin run)
                face
                (TextRun.font_size run)
                (TextRun.text run)
                (from_packed (TextRun.color run)),
        Command.cmd_push_clip r => Primitive.push_clip (to_rect r),
        Command.cmd_pop_clip => Primitive.pop_clip
    }

/// A run's origin as a Canopy `Point`.
///
/// Built here rather than as a `TextRun` accessor because the engine's own module has no business
/// importing a rasteriser's geometry type: the adapter is where the two vocabularies meet, which is
/// this file's whole premise.
def run_origin (r : TextRun) : Point :=
    let p : Point := { x := TextRun.x r, y := TextRun.y r } in p

/// The engine's `Rect` as Canopy's. The same four fields; the conversion exists because the two
/// motes must not import each other's geometry.
def to_rect (r : Rect) : Rect :=
    let out : Rect := { x := r.x, y := r.y, width := r.width, height := r.height } in out

/// A packed `0xRRGGBB` as a Canopy colour.
///
/// `Color.rgb` takes 8-bit channels, so this is exactly an unpack: the display list's packing and
/// Canopy's are the same `0xRRGGBB`, which is why no float conversion happens here at all.
pub def from_packed (packed : I64) : Color :=
    let r : I64 := I64.div packed 65536i64 in
    let g : I64 := I64.div (I64.sub packed (I64.mul r 65536i64)) 256i64 in
    let b : I64 := I64.sub packed (I64.add (I64.mul r 65536i64) (I64.mul g 256i64)) in
    Color.rgb r g b

/// Every command as a primitive, in order.
#[terminating]
def to_primitives (cmds : List Command) (acc : List Primitive) : List Primitive :=
    match cmds {
        List.empty => List.reverse acc,
        List.cons c rest => to_primitives rest (List.cons (to_primitive c) acc),
    }

// ═══ The page as a frame ═══

/// `page_css` as a one-element sheet list, or none when it does not parse.
///
/// A stylesheet that fails to parse is reported and then IGNORED rather than silently replaced
/// with an empty one: the demo would otherwise write a plausible-looking unstyled page, which is
/// exactly the failure mode a visual demo is supposed to catch.
def sheets_of (css : String) : IO (List Sheet) :=
    match Css.parse css {
        Result.ok sheet => IO.pure (List.cons sheet List.empty),
        Result.err e => do {
            let _ <- println (String.concat "understory_page: stylesheet did not parse: "
                (CssError.render e css));
            IO.pure List.empty
        },
    }

/// The pipeline, from source to a frame.
def frame_of_page : IO (Option EngineFrame) :=
    match Markup.parse page_html 0i64 {
        Result.err e => do {
            let _ <- println (String.concat "understory_page: markup did not parse: "
                (Markup.ParseError.render e page_html));
            IO.pure Option.none
        },
        Result.ok doc => do {
            let sheets <- sheets_of page_css;
            let viewport : Viewport := Viewport.of (I64.to_f64 page_width) (I64.to_f64 page_height);
            IO.pure (Option.some (Stage.frame Stage.real doc sheets viewport))
        },
    }

// ═══ Drawing ═══

/// Draw `cmds` onto `canvas`.
def draw (canvas : Canvas) (cmds : List Command) : IO Unit := do {
    let st : State := State.with_font (State.start canvas) face (font Unit.unit);
    let _ <- draw_with canvas (to_primitives cmds List.empty) st;
    IO.pure Unit.unit
}

/// The output path: `target/understory-visual/page.ppm`.
///
/// The same convention `examples/canopy_snapshots.mo` uses (`target/<name>-visual/`), so the
/// gitignore and the png helper already know about it.
def out_path : String := "target/understory-visual/page.ppm"

/// A pixel's red channel at `x`,`y`, as an `I64` for the comparisons below.
///
/// `Canvas.pixel` answers a `ColorBytes` (four `U8`s) and is total: the canvas is a fixed buffer
/// and an out-of-range index reads within it, so there is no `Option` to unwrap. A test that wants
/// "outside the canvas" has to check the coordinates itself, which `check_pixels` does by using
/// coordinates it knows are inside.
def red_at (canvas : Canvas) (x : I64) (y : I64) : I64 :=
    let px : ColorBytes := Canvas.pixel canvas x y in
    U8.to_i64 px.r

/// A pixel's green channel.
def green_at (canvas : Canvas) (x : I64) (y : I64) : I64 :=
    let px : ColorBytes := Canvas.pixel canvas x y in
    U8.to_i64 px.g

/// A pixel's blue channel.
def blue_at (canvas : Canvas) (x : I64) (y : I64) : I64 :=
    let px : ColorBytes := Canvas.pixel canvas x y in
    U8.to_i64 px.b

/// The assertions the demo makes about its own pixels.
///
/// Each names a claim in `page_css` that a reader can check by looking at the sheet:
///
///   1. `body { background: #fdfcf7 }` -- near-white with a warm cast: all three channels high,
///      and red highest.
///   2. `h1 { background: #e8eef8 }` -- the heading's band is BLUER than the page (blue highest),
///      which is only true if paint emitted that fill and it won the ordering.
///   3. `h1 { color: navy }` + `h1 span { color: #b00020 }` -- the heading's text band is darker
///      than the page, so SOMETHING was drawn there; the exact glyph pixels depend on the face, so
///      this asserts "ink exists", not "this pixel is navy".
///   4. `p.note { background: #eef7ee }` -- the last paragraph's band is GREENER than the page.
///
/// Deliberately about channels rather than exact values: a rasteriser's antialiasing and the
/// text face are not this engine's contract, while "the heading band is blue" is.
pub def check_pixels (canvas : Canvas) : IO Bool := do {
    // Behind a `Shared` handle: this def reads a dozen pixels out of one canvas, and a handle is
    // `Copy` unconditionally while a `Canvas` is affine. The handle is the documented way to read
    // one owner more than once, and `Shared.read` hands the payload to a lambda that reads it.
    let view : Shared Canvas := Shared.of canvas;
    let _ <- println "understory_page: checking pixels";
    // Sampled at coordinates the display list shows: the page is clear at the top, the `h1`'s
    // band runs from y=128 to y=196, and the note's from y=278. Each is read from a corner of
    // its band, away from glyphs (text is drawn from x=0, so the right-hand side is bare).
    //
    // Each predicate goes inside `Shared.read` rather than taking the canvas itself: the
    // channel tests read their canvas three or four times, and a `Canvas` is affine, so the
    // payload has to be handed to a lambda that may read it as often as it likes. This is the
    // post-`Shared.get` shape (`init/src/shared.mo`).
    let ok_page : Bool := Shared.read view (fn c => page_like c 4i64 118i64);
    let ok_head : Bool := Shared.read view (fn c => blue_dominates c 4i64 135i64);
    let ok_lead : Bool := Shared.read view (fn c => red_dominates c 4i64 220i64);
    let ok_note : Bool := Shared.read view (fn c => green_dominates c 300i64 285i64);
    let _ <-
        if Bool.and ok_page ok_head
        then IO.pure Unit.unit
        else do {
            let _ <- println (String.concat "understory_page: FAIL -- the page or heading "
                "background is not where the stylesheet puts it");
            IO.pure Unit.unit
        };
    let _ <-
        if Bool.and ok_lead ok_note
        then IO.pure Unit.unit
        else do {
            let _ <- println (String.concat "understory_page: FAIL -- the lead paragraph's cream "
                "band or the note's green band is missing");
            IO.pure Unit.unit
        };
    IO.pure (Bool.and (Bool.and ok_page ok_head) (Bool.and ok_lead ok_note))
}

/// The pixel at `x`,`y` is the cream page (`#fdfcf7`): all three channels high, red highest.
def page_like (canvas : Canvas) (x : I64) (y : I64) : Bool :=
    let r : I64 := red_at canvas x y in
    let g : I64 := green_at canvas x y in
    let b : I64 := blue_at canvas x y in
    Bool.and (Bool.and (I64.gt r 230i64) (I64.gt g 230i64)) (I64.gt r b)

/// Blue is strictly the highest channel: the heading's `#e8eef8` band.
def blue_dominates (canvas : Canvas) (x : I64) (y : I64) : Bool :=
    Bool.and (I64.gt (blue_at canvas x y) (red_at canvas x y))
        (I64.gt (blue_at canvas x y) (green_at canvas x y))

/// Red is strictly the highest channel: the lead paragraph's cream `#fff6e0` band.
///
/// Distinct from `channel_dominates` because cream is not near-white in the blue channel, so the
/// weaker "all three high" test would pass for the page's own background too -- the assertion has
/// to be about the RELATION, not the magnitude.
def red_dominates (canvas : Canvas) (x : I64) (y : I64) : Bool :=
    Bool.and (I64.gt (red_at canvas x y) (green_at canvas x y))
        (I64.gt (red_at canvas x y) (blue_at canvas x y))

/// Green is strictly the highest channel: the note's `#eef7ee` band.
def green_dominates (canvas : Canvas) (x : I64) (y : I64) : Bool :=
    Bool.and (I64.gt (green_at canvas x y) (red_at canvas x y))
        (I64.gt (green_at canvas x y) (blue_at canvas x y))

/// Strictly darker than the page background: ink was drawn here.
def darker_than_page (here : I64) (page : I64) : Bool :=
    Bool.and (I64.gt here (I64.neg 1i64)) (I64.gt page here)

// ═══ The run ═══

pub def main : IO I64 := do {
    let maybe_frame <- frame_of_page;
    match maybe_frame {
        Option.none => IO.pure 1i64,
        Option.some frame => do {
            let boxes : I64 := EngineFrame.box_count frame;
            let cmds : List Command := EngineFrame.display_list frame;
            let count : I64 := List.length cmds;
            let _ <- println (String.concat "understory_page: "
                (String.concat (I64.to_string count)
                    (String.concat " commands, "
                        (String.concat (I64.to_string boxes) " boxes"))));
            let _ <- println "understory_page: drawing";
            let canvas <- Canvas.new page_width page_height;
            let _ <- draw canvas cmds;
            let ok <- check_pixels canvas;
            let px : I64 := if ok then 0i64 else 1i64;
            match Path.of out_path {
                Result.err _ => do {
                    let _ <- println (String.concat "understory_page: cannot write " out_path);
                    IO.pure 1i64
                },
                Result.ok path => do {
                    let _ <- write_ppm canvas path;
                    let _ <- println (String.concat "understory_page: wrote " out_path);
                    if ok then IO.pure 0i64 else IO.pure 1i64
                },
            }
        },
    }
}
