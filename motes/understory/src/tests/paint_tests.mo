// The M5 gate: paint turns what layout decided into a display list.
//
// `plans/products/understory-architecture.md` S8's M5 row -- "Background/border/text commands,
// nested clips" -- spelled as tests, plus S4.2's rule that paint reads only what layout already
// decided. What is pinned here, in the order the milestones arrive:
//
//   * S4.2's RULE, structurally: paint takes `Placed`, never the document, so it cannot invent
//     geometry. The tests observe the consequence -- every fill's rect is a rect layout produced.
//   * DECORATION: a declared background becomes one fill, a border becomes four edge bands (with
//     the right rects, and a corner painted once), a declared text colour reaches the run.
//   * ORDER: backgrounds and borders before text, which is CSS's painting order and the only
//     order in which a page is readable.
//   * P8: every `cmd_push_clip` has exactly one `cmd_pop_clip`, and the pop comes after
//     everything the clip is supposed to constrain.
//   * The reference stage still draws nothing, so the differential shape S4.3 asks for survives
//     M5.
use std::list {}
use init::shared {Shared, Shared.read_with}
use init::string {}
use canopy_layout {Edges, Rect}
use css::lib {
    Component, Component.ident, Component.number, Component.hash, CssDecl, CssDecl.plain, Css.parse,
    Item, Rule, Rule.one, Sheet, Sheet.of,
}
use understory::types {
    Box, Command, Document, EngineFrame, NodeKey, Stylesheet, TextRun, Viewport,
}
use understory::style {StyledTree}
use understory::stage {Stage, Stage.frame, frame_real, frame_source, sheets_of}
use understory::layout {Placed, layout_placed, default_text_color}
use understory::paint {paint_placed, default_border_color}
use understory::computed {CssOverflow, color_of_rgb, color_of_name, color_is_set}
use understory::reference {Reference.stage, node_container, node_leaf, node_literal, Attr.of}
use understory::markup {Markup.parse}

// ─── Fixtures ───

/// `css` as one parsed sheet, or none when it does not parse.
///
/// A separate def because a `let … in` inside a `match` ARM is not the shape this parser
/// accepts (the arm body must be one expression), so the pieces are named at def boundaries.
def sheets_of_css (css : String) : List Sheet :=
    match Css.parse css {
        Result.err _ => List.empty,
        Result.ok sheet => one_sheet sheet
    }

/// `sheet` as a one-element sheet list.
def one_sheet (sheet : Sheet) : List Sheet := List.cons sheet List.empty

/// A source string styled by one sheet, run through the real pipeline.
///
/// `frame_real` takes an already-parsed document, so this is parse-then-frame: the same two
/// steps the demo takes, wired here once.
def render (source : String) (css : String) (vp : Viewport) : EngineFrame :=
    match Markup.parse source 0i64 {
        Result.err _ => EngineFrame.empty,
        Result.ok doc => frame_real doc (sheets_of_css css) vp
    }

/// The styled tree and placed boxes for `source` under `css` -- what paint consumes.
def placed_of (source : String) (css : String) (vp : Viewport) : Placed :=
    match Markup.parse source 0i64 {
        Result.err _ => Placed.empty,
        Result.ok doc => layout_placed (Stage.style Stage.real (sheets_of_css css) doc) vp
    }

/// The styled tree for `source` under `css`.
def tree_of (source : String) (css : String) : StyledTree :=
    match Markup.parse source 0i64 {
        Result.err _ => StyledTree.of List.empty,
        Result.ok doc => Stage.style Stage.real (sheets_of_css css) doc
    }

/// The display list for `source` under `css`.
def commands_of (source : String) (css : String) (vp : Viewport) : List Command :=
    EngineFrame.display_list (render source css vp)

/// How many commands of each kind, as `(fills, texts, pushes, pops)` flattened into a record.
struct Tally {
    fills : I64,
    texts : I64,
    pushes : I64,
    pops : I64
}

pub instance Copy Tally {
    def copy (t : Tally) : Pair Tally Tally := Pair.pair t t
}

/// The four counts, read through accessors so a test can name one field without a record
/// pattern in expression position (which the compiler lowers wrongly for a def result).
pub def Tally.fills (t : Tally) : I64 := t.fills
pub def Tally.texts (t : Tally) : I64 := t.texts
pub def Tally.pushes (t : Tally) : I64 := t.pushes
pub def Tally.pops (t : Tally) : I64 := t.pops

def tally (cmds : List Command) : Tally :=
    tally_go cmds { fills := 0i64, texts := 0i64, pushes := 0i64, pops := 0i64 }

#[terminating]
def tally_go (cmds : List Command) (acc : Tally) : Tally :=
    match cmds {
        List.empty => acc,
        List.cons c rest =>
            tally_go rest
                (match c {
                    Command.cmd_fill _ _ =>
                        { fills := I64.add acc.fills 1i64,
                            texts := acc.texts,
                            pushes := acc.pushes,
                            pops := acc.pops },
                    Command.cmd_text _ =>
                        { fills := acc.fills,
                            texts := I64.add acc.texts 1i64,
                            pushes := acc.pushes,
                            pops := acc.pops },
                    Command.cmd_push_clip _ =>
                        { fills := acc.fills,
                            texts := acc.texts,
                            pushes := I64.add acc.pushes 1i64,
                            pops := acc.pops },
                    Command.cmd_pop_clip =>
                        { fills := acc.fills,
                            texts := acc.texts,
                            pushes := acc.pushes,
                            pops := I64.add acc.pops 1i64 },
                }),
    }

/// Whether the command is a fill whose rect equals `r`.
def fills_rect (cmds : List Command) (r : Rect) : Bool :=
    any_fill cmds r

#[terminating]
def any_fill (cmds : List Command) (r : Rect) : Bool :=
    match cmds {
        List.empty => false,
        List.cons c rest =>
            match c {
                Command.cmd_fill rect _ => Bool.or (rect_eq rect r) (any_fill rest r),
                Command.cmd_text _ => any_fill rest r,
                Command.cmd_push_clip _ => any_fill rest r,
                Command.cmd_pop_clip => any_fill rest r,
            },
    }

/// Whether two rects are the same rectangle.
def rect_eq (a : Rect) (b : Rect) : Bool :=
    Bool.and
        (Bool.and (f_eq a.x b.x) (f_eq a.y b.y))
        (Bool.and (f_eq a.width b.width) (f_eq a.height b.height))

/// Exact float equality, for the geometry a solver produced against a constant it was written
/// with. Both sides are the same decimal literal or the same sum of literals, so this is exact
/// rather than approximate -- and a test that needed a tolerance would be testing the wrong
/// thing.
def f_eq (a : F64) (b : F64) : Bool := Bool.not (Bool.or (F64.gt a b) (F64.gt b a))

/// The first fill's colour, or -1 when there is none.
def first_fill (cmds : List Command) : I64 :=
    match cmds {
        List.empty => I64.neg 1i64,
        List.cons c rest =>
            match c {
                Command.cmd_fill _ color => color,
                Command.cmd_text _ => first_fill rest,
                Command.cmd_push_clip _ => first_fill rest,
                Command.cmd_pop_clip => first_fill rest,
            },
    }

/// The first text run, or a blank one when there is none.
def first_run (cmds : List Command) : TextRun :=
    match cmds {
        List.empty => TextRun.of 0.0 0.0 "" 0.0 (I64.neg 1i64),
        List.cons c rest =>
            match c {
                Command.cmd_fill _ _ => first_run rest,
                Command.cmd_text r => r,
                Command.cmd_push_clip _ => first_run rest,
                Command.cmd_pop_clip => first_run rest,
            }
    }

/// Whether every push has a pop after it and the nesting never goes negative.
#[terminating]
def clips_balanced (cmds : List Command) (depth : I64) : Bool :=
    if I64.lt depth 0i64
    then false
    else
        match cmds {
            List.empty => I64.beq depth 0i64,
            List.cons c rest =>
                match c {
                    Command.cmd_fill _ _ => clips_balanced rest depth,
                    Command.cmd_text _ => clips_balanced rest depth,
                    Command.cmd_push_clip _ => clips_balanced rest (I64.add depth 1i64),
                    Command.cmd_pop_clip => clips_balanced rest (I64.sub depth 1i64),
                },
        }

/// The index of the first command that is a text run, or -1.
#[terminating]
def first_text_at (cmds : List Command) (at : I64) : I64 :=
    match cmds {
        List.empty => I64.neg 1i64,
        List.cons c rest =>
            match c {
                Command.cmd_text _ => at,
                Command.cmd_fill _ _ => first_text_at rest (I64.add at 1i64),
                Command.cmd_push_clip _ => first_text_at rest (I64.add at 1i64),
                Command.cmd_pop_clip => first_text_at rest (I64.add at 1i64),
            },
    }

/// The index of the LAST fill, or -1.
#[terminating]
def last_fill_at (cmds : List Command) (at : I64) (last : I64) : I64 :=
    match cmds {
        List.empty => last,
        List.cons c rest =>
            match c {
                Command.cmd_fill _ _ => last_fill_at rest (I64.add at 1i64) at,
                Command.cmd_text _ => last_fill_at rest (I64.add at 1i64) last,
                Command.cmd_push_clip _ => last_fill_at rest (I64.add at 1i64) last,
                Command.cmd_pop_clip => last_fill_at rest (I64.add at 1i64) last,
            },
    }

def vp : Viewport := Viewport.of 800.0 600.0

// ═══ The empty page draws nothing ═══

#[test]
def test_an_unstyled_page_draws_no_fills : Bool :=
    I64.beq (Tally.fills (tally (commands_of "<div>x</div>" "" vp))) 0i64

#[test]
def test_an_unstyled_page_still_draws_its_text : Bool :=
    // A page with no stylesheet is still a page: the text is there, in the default colour.
    I64.beq (Tally.texts (tally (commands_of "<div>x</div>" "" vp))) 1i64

#[test]
def test_an_empty_document_draws_nothing : Bool :=
    I64.beq (List.length (commands_of "" "" vp)) 0i64

// ═══ Backgrounds ═══

#[test]
def test_a_declared_background_becomes_one_fill : Bool :=
    I64.beq (Tally.fills (tally (commands_of "<div>x</div>" "div { background: red }" vp))) 1i64

#[test]
def test_the_background_colour_reaches_the_command : Bool :=
    I64.beq (first_fill (commands_of "<div>x</div>" "div { background: #ff0000 }" vp))
        (color_of_rgb 255i64 0i64 0i64)

#[test]
def test_a_named_background_colour_resolves : Bool :=
    I64.beq (first_fill (commands_of "<div>x</div>" "div { background: navy }" vp))
        (color_of_name "navy")

#[test]
def test_background_color_property_also_works : Bool :=
    I64.beq (Tally.fills (tally (commands_of "<div>x</div>" "div { background-color: #00ff00 }" vp))) 1i64

#[test]
def test_a_three_digit_hex_background_widens : Bool :=
    I64.beq (first_fill (commands_of "<div>x</div>" "div { background: #f80 }" vp))
        (color_of_rgb 255i64 136i64 0i64)

#[test]
def test_a_six_digit_hex_with_a_non_hex_byte_paints_no_fill : Bool :=
    // `color_of_hex`'s doc comment says a non-hex byte is `color_none`, and the 3-digit path
    // enforces it. The 6-digit path passed `hex_pair`'s `-1` straight into `color_of_rgb`, which
    // packs it into a real channel: `#gg0000` became `color_of_rgb (-1) 0 0` = -65536, a value
    // `color_is_set` reports as a colour because it only tests against `color_none` (-1). So a
    // malformed hex painted a bogus opaque fill instead of nothing.
    I64.beq (Tally.fills (tally (commands_of "<div>x</div>" "div { background: #gg0000 }" vp))) 0i64

#[test]
def test_an_unparseable_hex_widens_nothing_at_three_digits_too : Bool :=
    // The same rule on the OTHER path, which always checked: a bad digit in `#fgh` must not
    // reach `widen` and pack `-1` into a channel either.
    I64.beq (Tally.fills (tally (commands_of "<div>x</div>" "div { background: #fgh }" vp))) 0i64

#[test]
def test_no_background_declaration_paints_no_fill : Bool :=
    // The distinction `color_none` exists for: "nothing declared" is not "white".
    I64.beq (Tally.fills (tally (commands_of "<div>x</div>" "div { color: red }" vp))) 0i64

#[test]
def test_the_background_rect_is_the_box_layout_produced : Bool :=
    // S4.2's rule, observed: paint invented no geometry. The div is the viewport's WIDTH with
    // no padding or border, and its height comes from its content -- one 16 px line, so 16.
    fills_rect (commands_of "<div>x</div>" "div { background: red }" vp)
        { x := 0.0, y := 0.0, width := 800.0, height := 16.0 }

// ═══ Borders ═══

#[test]
def test_a_uniform_border_becomes_four_fills : Bool :=
    I64.beq (Tally.fills (tally (commands_of "<div>x</div>" "div { border: 2px solid }" vp))) 4i64

#[test]
def test_the_top_border_band_is_at_the_top : Bool :=
    fills_rect (commands_of "<div>x</div>" "div { border: 2px solid }" vp)
        { x := 0.0, y := 0.0, width := 800.0, height := 2.0 }

#[test]
def test_the_bottom_border_band_is_at_the_bottom : Bool :=
    // The box is 20 tall (16 px of line plus 2 px of border on each side), so the bottom band
    // starts at 18.
    fills_rect (commands_of "<div>x</div>" "div { border: 2px solid }" vp)
        { x := 0.0, y := 18.0, width := 800.0, height := 2.0 }

#[test]
def test_the_left_border_band_is_at_the_left : Bool :=
    fills_rect (commands_of "<div>x</div>" "div { border: 2px solid }" vp)
        { x := 0.0, y := 2.0, width := 2.0, height := 16.0 }

#[test]
def test_the_right_border_band_is_at_the_right : Bool :=
    fills_rect (commands_of "<div>x</div>" "div { border: 2px solid }" vp)
        { x := 798.0, y := 2.0, width := 2.0, height := 16.0 }

#[test]
def test_the_border_default_colour_is_grey : Bool :=
    I64.beq (first_fill (commands_of "<div>x</div>" "div { border: 2px solid }" vp))
        default_border_color

#[test]
def test_a_declared_text_colour_is_the_border_colour : Bool :=
    // CSS's initial `border-color` is `currentColor`, so a border follows the text colour.
    I64.beq (first_fill (commands_of "<div>x</div>" "div { border: 2px solid; color: #123456 }" vp))
        (color_of_rgb 18i64 52i64 86i64)

#[test]
def test_a_border_colour_declaration_is_honoured : Bool :=
    I64.beq (first_fill (commands_of "<div>x</div>" "div { border: 2px solid; border-color: #0000ff }" vp))
        (color_of_rgb 0i64 0i64 255i64)

#[test]
def test_no_border_declaration_paints_no_edge : Bool :=
    I64.beq (Tally.fills (tally (commands_of "<div>x</div>" "div { background: red }" vp))) 1i64

// ═══ Text ═══

#[test]
def test_a_text_run_carries_the_node_s_colour : Bool :=
    I64.beq (TextRun.color (first_run (commands_of "<div>x</div>" "div { color: #ff0000 }" vp)))
        (color_of_rgb 255i64 0i64 0i64)

#[test]
def test_a_named_text_colour_reaches_the_run : Bool :=
    I64.beq (TextRun.color (first_run (commands_of "<div>x</div>" "div { color: navy }" vp)))
        (color_of_name "navy")

#[test]
def test_a_text_run_defaults_to_black : Bool :=
    I64.beq (TextRun.color (first_run (commands_of "<div>x</div>" "" vp))) default_text_color

#[test]
def test_a_text_run_carries_the_text : Bool :=
    String.beq (TextRun.text (first_run (commands_of "<div>hello</div>" "" vp))) "hello"

#[test]
def test_a_text_run_carries_its_font_size : Bool :=
    f_eq (TextRun.font_size (first_run (commands_of "<div>x</div>" "" vp))) 16.0

#[test]
def test_a_declared_font_size_reaches_the_run : Bool :=
    f_eq (TextRun.font_size (first_run (commands_of "<div>x</div>" "div { font-size: 32px }" vp))) 32.0

#[test]
def test_text_baseline_is_below_the_line_top : Bool :=
    // The run's `y` is a BASELINE, so it sits inside the line box, not at its top.
    F64.gt (TextRun.y (first_run (commands_of "<div>x</div>" "" vp))) 0.0

#[test]
def test_text_comes_after_every_fill : Bool :=
    // CSS's painting order: backgrounds and borders, then inline content. If a background
    // painted after its text the text would be erased.
    // Queried twice from the source rather than bound once: `List Command` is affine, so one
    // binding cannot be walked twice in one expression.
    let source : String := "<div>x</div>" in
    let css : String := "div { background: red; border: 1px solid }" in
    let text_at : I64 := first_text_at (commands_of source css vp) 0i64 in
    let fill_at : I64 := last_fill_at (commands_of source css vp) 0i64 (I64.neg 1i64) in
    Bool.and (I64.gt text_at (I64.neg 1i64)) (I64.gt text_at fill_at)

// ═══ Clips (P8) ═══

#[test]
def test_a_clipping_box_pushes_and_pops : Bool :=
    let t : Tally := tally (commands_of "<div>x</div>" "div { overflow: hidden }" vp) in
    Bool.and (I64.beq (Tally.pushes t) 1i64) (I64.beq (Tally.pops t) 1i64)

#[test]
def test_a_visible_box_pushes_nothing : Bool :=
    let t : Tally := tally (commands_of "<div>x</div>" "div { overflow: visible }" vp) in
    Bool.and (I64.beq (Tally.pushes t) 0i64) (I64.beq (Tally.pops t) 0i64)

#[test]
def test_clips_are_balanced : Bool :=
    clips_balanced (commands_of "<div><div><p>x</p></div></div>" "div { overflow: hidden }" vp) 0i64

#[test]
def test_scroll_maps_to_a_clip : Bool :=
    // `scroll` is "clip and show scrollbars"; with no scrollbars in v1 that is `hidden`.
    let t : Tally := tally (commands_of "<div>x</div>" "div { overflow: scroll }" vp) in
    I64.beq (Tally.pushes t) 1i64

#[test]
def test_a_clip_surrounds_the_box_s_own_decoration : Bool :=
    // The push comes before the background, and the pop after everything the box holds --
    // including the text runs, which paint emits inside the innermost open clip. So a fill
    // appears after the push, and a pop after that fill.
    match commands_of "<div>x</div>" "div { overflow: hidden; background: red }" vp {
        List.empty => false,
        List.cons first rest =>
            match first {
                Command.cmd_push_clip _ => has_fill_then_pop rest false,
                Command.cmd_fill _ _ => false,
                Command.cmd_text _ => false,
                Command.cmd_pop_clip => false,
            },
    }

/// Whether a fill is followed, after any text, by a pop.
///
/// A text run may appear between them: paint emits the runs after every box's decoration but
/// still INSIDE the clip, which is the whole point of clipping the box's content.
#[terminating]
def has_fill_then_pop (cmds : List Command) (seen_fill : Bool) : Bool :=
    match cmds {
        List.empty => false,
        List.cons c rest =>
            match c {
                Command.cmd_pop_clip => seen_fill,
                Command.cmd_fill _ _ => has_fill_then_pop rest true,
                Command.cmd_text _ => has_fill_then_pop rest seen_fill,
                Command.cmd_push_clip _ => false,
            },
    }

// ═══ S4.2: paint invents no geometry ═══

#[test]
def test_every_fill_uses_a_box_rect : Bool :=
    // Every fill's rectangle is one of the rects layout produced -- the observable form of
    // "paint reads only what layout decided".
    let placed : Placed := placed_of "<div><p>x</p></div>" "div { background: red }" vp in
    let boxes : Shared (List Box) := Shared.of placed.boxes in
    every_fill_in (commands_of "<div><p>x</p></div>" "div { background: red }" vp) boxes

/// Every fill's rect is one of `boxes`.
///
/// The box list is wrapped in a `Shared` handle rather than threaded: it is affine and this walk
/// reads it once PER FILL, which is many times. A handle is `Copy` unconditionally, and it costs
/// one indirection -- the restructure `style.mo`'s `style_cascade` documents for the same shape.
#[terminating]
def every_fill_in (cmds : List Command) (boxes : Shared (List Box)) : Bool :=
    match cmds {
        List.empty => true,
        List.cons c rest =>
            match c {
                Command.cmd_fill rect _ =>
                    Shared.read_with (fn bs => Bool.and (rect_is_a_box rect bs) (every_fill_in rest boxes)) boxes,
                Command.cmd_text _ => every_fill_in rest boxes,
                Command.cmd_push_clip _ => every_fill_in rest boxes,
                Command.cmd_pop_clip => every_fill_in rest boxes,
            },
    }

#[terminating]
def rect_is_a_box (r : Rect) (boxes : List Box) : Bool :=
    match boxes {
        List.empty => false,
        List.cons b rest => if rect_eq (Box.rect b) r then true else rect_is_a_box r rest,
    }

// ═══ The reference stage survives M5 ═══

#[test]
def test_the_reference_paint_draws_nothing : Bool :=
    // S4.3's differential shape: an engine with all reference stages still runs, and its
    // display list is empty.
    I64.beq
        (EngineFrame.command_count
            (Stage.frame Reference.stage (Document.empty) List.empty vp))
        0i64

// ═══ The pipeline, end to end ═══

#[test]
def test_frame_source_runs_the_whole_pipeline : Bool :=
    match frame_source "<!DOCTYPE html><html><body><h1>Hi</h1></body></html>"
        List.empty (Viewport.of 400.0 300.0) {
        Result.err _ => false,
        Result.ok frame => I64.beq (EngineFrame.command_count frame) 1i64
    }

#[test]
def test_frame_source_lays_out_boxes : Bool :=
    // A separate test because an `EngineFrame` is affine: one `match` arm cannot read two of its
    // fields (`box_count` and `command_count` are two uses of one binder).
    match frame_source "<!DOCTYPE html><html><body><h1>Hi</h1></body></html>"
        List.empty (Viewport.of 400.0 300.0) {
        Result.err _ => false,
        Result.ok frame => I64.gt (EngineFrame.box_count frame) 0i64
    }

#[test]
def test_frame_source_reports_a_parse_error : Bool :=
    match frame_source "<div>x" List.empty vp {
        Result.err _ => true,
        Result.ok _ => false
    }

#[test]
def test_a_two_paragraph_page_draws_two_runs : Bool :=
    I64.beq (Tally.texts (tally (commands_of "<p>a</p><p>b</p>" "" vp))) 2i64

#[test]
def test_a_nested_page_paints_the_parent_background_first : Bool :=
    // The outer div's background is the first fill (pre-order == painting order for boxes).
    let source : String := "<div><p>x</p></div>" in
    let css : String := "div { background: red } p { background: blue }" in
    Bool.and
        (I64.beq (first_fill (commands_of source css vp)) (color_of_rgb 255i64 0i64 0i64))
        (I64.beq (Tally.fills (tally (commands_of source css vp))) 2i64)

#[test]
def test_a_styled_page_produces_a_balanced_display_list : Bool :=
    clips_balanced
        (commands_of
            "<div cls=\"a\"><div cls=\"b\"><p>x</p></div></div>"
            "div { overflow: hidden; background: #eee } p { color: #333; background: #fff }"
            vp)
        0i64

// ═══ §12 group A: the three fidelity bugs, through the WHOLE pipeline ═══
//
// The unit gates live with their stages (`cascade_tests.mo` for A1, `layout_tests.mo` for A2,
// `markup_tests.mo` for the tree half). What is only visible from here -- where a real document
// goes through parse, style, layout and paint -- is that the three compose: a pretty-printed page
// with a `print`-only rule has to come out looking like the minified page with no such rule.

#[test]
def test_a_pretty_printed_page_lays_out_like_the_minified_one : Bool :=
    // A2 end to end. The two documents differ only in the whitespace an author would indent with,
    // so they must produce the SAME box count and the SAME command count. This is the assertion
    // the old pipeline could not pass: each inter-element run was a text node charged a full line.
    let pretty : EngineFrame :=
        render "<html>\n  <body>\n    <h1>Hi</h1>\n    <p>There</p>\n  </body>\n</html>" ""
            (Viewport.of 400.0 300.0) in
    let minified : EngineFrame :=
        render "<html><body><h1>Hi</h1><p>There</p></body></html>" "" (Viewport.of 400.0 300.0) in
    // Two `EngineFrame`s are affine, so each count is read through one `Shared.read` and only the
    // `I64` leaves.
    let pair : Shared (Pair EngineFrame EngineFrame) := Shared.of (Pair.pair pretty minified) in
    Shared.read_with (fn ps =>
        match ps {
            Pair.pair a b => same_shape a b,
        }) pair

/// Whether two frames agree on both counts.
///
/// `Shape` is `Copy`, so each side is read twice (once per count) with no ownership question --
/// which is why the counts go through `Shape` rather than through the frames themselves.
def same_shape (f : EngineFrame) (g : EngineFrame) : Bool :=
    let sf : Shape := shape_of f in
    let sg : Shape := shape_of g in
    Bool.and (I64.beq (shape_boxes sf) (shape_boxes sg))
        (I64.beq (shape_commands sf) (shape_commands sg))

/// A shape's box count.
def shape_boxes (s : Shape) : I64 :=
    match s { { boxes, .. } => boxes }

/// A shape's command count.
def shape_commands (s : Shape) : I64 :=
    match s { { commands, .. } => commands }

/// What a frame is compared by: two counts.
///
/// `Copy`, because the comparison reads each side twice (once against the other side's box
/// count, once against its command count), and a pair of `I64`s has no ownership to duplicate.
struct Shape {
    boxes : I64,
    commands : I64
}

pub instance Copy Shape {
    def copy (s : Shape) : Pair Shape Shape := Pair.pair s s
}

/// A frame's shape, taken in ONE record pattern.
///
/// `EngineFrame` is affine, so `EngineFrame.layout f` followed by `EngineFrame.command_count f`
/// is two uses of one binder and is rejected. Destructuring yields both fields from one use.
def shape_of (f : EngineFrame) : Shape :=
    match f {
        { layout, display_list } =>
            let b : I64 := List.length layout in
            let c : I64 := List.length display_list in
            { boxes := b, commands := c }
    }

#[test]
def test_a_print_only_rule_does_not_hide_the_page : Bool :=
    // A1 end to end. acorn.css's shape: the header is a block, and a `print`-only rule hides it.
    // On screen the rule must contribute nothing, so the page still paints the header's fill.
    let source : String := "<html><body><div class=\"site-header\">t</div></body></html>" in
    let css : String := ".site-header { background: #ff0000; }\n@media print { .site-header { display: none; } }\n" in
    let shown : EngineFrame := render source css (Viewport.of 400.0 300.0) in
    let hidden_would_be : EngineFrame :=
        render source ".site-header { display: none; }" (Viewport.of 400.0 300.0) in
    // If the at-rule had been applied, the frame would match the `display: none` one: no box for
    // the header at all. It must not.
    let pair : Shared (Pair EngineFrame EngineFrame) := Shared.of (Pair.pair shown hidden_would_be) in
    Shared.read_with (fn ps =>
        match ps {
            Pair.pair a b => Bool.not (I64.beq (shape_boxes (shape_of a)) (shape_boxes (shape_of b))),
        }) pair
