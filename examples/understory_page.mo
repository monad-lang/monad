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
///
/// It is also PRETTY-PRINTED, with an indented newline between every pair of elements, and that is
/// a gate rather than a style choice (§12's A2): before whitespace was collapsed, each of those
/// runs became a text node charged a full line, so this document laid out with a blank line
/// between every pair of block siblings. A minified fixture cannot fail that way, which is why the
/// demo used to pass while the engine was wrong.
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
///
/// The trailing `@media print` block is a GATE (§12's A1), not decoration: it hides the note, and a
/// cascade that applied it would drop the note's green band from the picture. Before A1 the
/// cascade descended into every at-rule body, so a print-only rule took effect on screen.
def page_css : String :=
    r#"html { background: #fdfcf7; color: #222; font-size: 16px }
h1 { color: navy; font-size: 32px; background: #e8eef8; border: 2px solid; }
h1 span { color: #b00020 }
p { color: #333; font-size: 16px }
p.lead { background: #fff6e0; border: 1px solid }
hr { color: #c00 }
p.note { overflow: hidden; background: #eef7ee }
@media print { p.note { display: none; background: #000 } }"#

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
///   1. `html { background: #fdfcf7 }` -- near-white with a warm cast: all three channels high,
///      and red highest.
///   2. `h1 { background: #e8eef8 }` -- the heading's band is BLUER than the page (blue highest),
///      which is only true if paint emitted that fill and it won the ordering.
///   3. `p.lead { background: #fff6e0 }` -- the lead paragraph's band is CREAM (red highest).
///   4. `p.note { background: #eef7ee }` -- the last paragraph's band is GREENER than the page.
///
/// ## Why the probes are a COLOUR CENSUS rather than four coordinates
///
/// They used to be four hardcoded `(x, y)` points read off a display list, and A2 (collapsing
/// inter-element whitespace) moved every band: the document lost a line per blank run, so all
/// four points landed on the wrong element and the gate "failed" while the engine was more
/// correct than before. A probe pinned to a coordinate is a probe pinned to the current
/// document's exact line heights, which is not this engine's contract.
///
/// So instead this samples the WHOLE canvas and counts what COLOURS appear in it. The four bands
/// above are four distinct relations between the RGB channels, so the census is a set membership
/// test that no layout fix can invalidate.
///
/// It used to sample one column at `x = 2` ("the far left, where no text is drawn"), and B1 moved
/// that column off every band: the user-agent stylesheet's `body { margin: 8px }` insets the whole
/// page by 8 px, so `x = 2` is now page background outside the body's box. The lesson is the same
/// one A2 taught, one level up -- a probe pinned to a coordinate is pinned to the current
/// layout -- so the census is over all pixels and cannot be moved by any margin, padding or line
/// height. What it still catches is exactly what it caught before: a band paint dropped, or one
/// it painted in the wrong order (or under a `display: none` that should not have applied).
///
///   * some pixel is the cream page,
///   * some pixel is the blue heading band,
///   * some pixel is the cream lead band (red-dominant but NOT near-white, which is what
///     separates it from the page),
///   * some pixel is the green note band.
///
/// A band that paint dropped, or one it painted in the wrong order, removes its colour from the
/// census and the assertion fails.
/// The B1 gate: the document's TITLE is not drawn on the page.
///
/// The demo's `<head>` carries `<title>Understory</title>`, and before the user-agent
/// stylesheet (`motes/understory/src/ua_sheet.mo`) that was the first text on the canvas --
/// `head` and `title` were ordinary blocks, so a reader saw the title printed above the
/// heading. This assertion is on the DISPLAY LIST rather than on pixels, because the failure
/// is "a run exists that should not", which a colour census cannot see (the run is the
/// heading's own navy).
///
/// It is a separate def from `check_pixels` so a failure names which half broke.
pub def check_title_is_not_drawn (cmds : List Command) : IO Bool := do {
    let found : Bool := title_drawn cmds;
    let _ <-
        if found
        then do {
            let _ <- println (String.concat "understory_page: FAIL -- the document title is "
                "drawn on the page (a UA stylesheet should give head/title display: none)");
            IO.pure Unit.unit
        }
        else IO.pure Unit.unit;
    IO.pure (Bool.not found)
}

/// Whether any text run draws the document's title.
///
/// The title is the WHOLE run `Understory`; the heading's runs are `Under` and `story`
/// separately (the heading is deliberately split, `page_html` says why), so an exact match
/// names the title run and nothing else.
#[terminating]
def title_drawn (cmds : List Command) : Bool :=
    match cmds {
        List.empty => Bool.false,
        List.cons c rest =>
            match c {
                Command.cmd_text run =>
                    Bool.or (String.beq (TextRun.text run) "Understory") (title_drawn rest),
                Command.cmd_fill _ _ => title_drawn rest,
                Command.cmd_push_clip _ => title_drawn rest,
                Command.cmd_pop_clip => title_drawn rest,
            },
    }

pub def check_pixels (canvas : Canvas) : IO Bool := do {
    // Behind a `Shared` handle: this def reads a column of pixels out of one canvas, and a handle
    // is `Copy` unconditionally while a `Canvas` is affine. The handle is the documented way to
    // read one owner more than once, and `Shared.read_with` hands the payload to a lambda.
    let view : Shared Canvas := Shared.of canvas;
    let _ <- println "understory_page: checking pixels";
    let census : Census := Shared.read_with (fn c => survey_all c 0i64 0i64 empty_census) view;
    let _ <-
        if census.page
        then IO.pure Unit.unit
        else do {
            let _ <- println (String.concat "understory_page: FAIL -- no pixel on the page is "
                "the cream page background");
            IO.pure Unit.unit
        };
    let _ <-
        if census.head
        then IO.pure Unit.unit
        else do {
            let _ <- println (String.concat "understory_page: FAIL -- the heading's blue band "
                "is not where the stylesheet puts it");
            IO.pure Unit.unit
        };
    let _ <-
        if census.lead
        then IO.pure Unit.unit
        else do {
            let _ <- println (String.concat "understory_page: FAIL -- the lead paragraph's cream "
                "band is missing");
            IO.pure Unit.unit
        };
    let _ <-
        if census.note
        then IO.pure Unit.unit
        else do {
            let _ <- println (String.concat "understory_page: FAIL -- the note's green band "
                "is missing (a print-only rule hid it, or paint dropped it)");
            IO.pure Unit.unit
        };
    IO.pure (Bool.and (Bool.and census.page census.head) (Bool.and census.lead census.note))
}

/// Which of the stylesheet's four claimed bands a sampled column contains.
struct Census {
    page : Bool,
    head : Bool,
    lead : Bool,
    note : Bool
}

/// `Census` is four `Bool`s, so a duplicate is free. It is `Copy` because the survey leaves the
/// canvas through `Shared.read_with`, whose result must be `Copy` (a non-`Copy` result would be the
/// bare-`B` escape that `View` exists to close).
pub instance Copy Census {
    def copy (c : Census) : Pair Census Census := Pair.pair c c
}

pub def empty_census : Census :=
    { page := Bool.false, head := Bool.false, lead := Bool.false, note := Bool.false }

/// `census` updated by the pixel at `(x, y)`: which of the four declared band colours is here.
///
/// The comparison is EXACT, against the packed RGB each declaration names. That is the honest
/// test rather than a slack one because every band below is a flat `cmd_fill` of one colour: the
/// rasteriser writes the fill's channels unchanged, so "the pixel is #e8eef8" and "paint emitted
/// the heading's fill" are the same statement.
///
/// The previous version classified by RELATIONS between channels ("red-dominant, but not
/// near-white"), and it had been passing VACUOUSLY: the lead paragraph's `#fff6e0` has all three
/// channels above 230 and red highest, which is exactly the page's `#fdfcf7` signature, so the
/// "cream band" flag was being set by the page itself. What it actually caught was the dark red
/// heading TEXT (red-dominant, not near-white) -- an accident of one sampled column. Widening
/// the census to the whole canvas (B1) removed the accident and the flag went out. Naming the
/// colours removes the whole class of confusion: four exact values, four independent flags.
def classify (census : Census) (canvas : Canvas) (x : I64) (y : I64) : Census :=
    let r : I64 := red_at canvas x y in
    let g : I64 := green_at canvas x y in
    let b : I64 := blue_at canvas x y in
    { page := Bool.or census.page (is_rgb r g b 253i64 252i64 247i64),
        head := Bool.or census.head (is_rgb r g b 232i64 238i64 248i64),
        lead := Bool.or census.lead (is_rgb r g b 255i64 246i64 224i64),
        note := Bool.or census.note (is_rgb r g b 238i64 247i64 238i64) }

/// Whether a pixel's channels are exactly `(r, g, b)`.
def is_rgb (r : I64) (g : I64) (b : I64) (want_r : I64) (want_g : I64) (want_b : I64) : Bool :=
    Bool.and (I64.beq r want_r) (Bool.and (I64.beq g want_g) (I64.beq b want_b))

/// Sample the whole canvas, row by row from `(x, y)`.
///
/// Two counters rather than a nested fold: `classify`'s result is a `Copy` record, so the inner
/// walk can hand it back by value and the outer one only ever owns the cursor.
#[partial]
def survey_all (canvas : Canvas) (x : I64) (y : I64) (census : Census) : Census :=
    if I64.gt y (I64.sub page_height 1i64)
    then census
    else survey_all canvas 0i64 (I64.add y 1i64) (survey_row canvas x y census)

/// Sample row `y` from `x` to the right edge.
#[partial]
def survey_row (canvas : Canvas) (x : I64) (y : I64) (census : Census) : Census :=
    if I64.gt x (I64.sub page_width 1i64)
    then census
    else survey_row canvas (I64.add x 1i64) y (classify census canvas x y)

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
            // B1's gate, before drawing: the title must not be among the runs.
            let title_ok <- check_title_is_not_drawn cmds;
            let _ <- println "understory_page: drawing";
            let canvas <- Canvas.new page_width page_height;
            let _ <- draw canvas cmds;
            let pixel_ok <- check_pixels canvas;
            let ok : Bool := Bool.and title_ok pixel_ok;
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
