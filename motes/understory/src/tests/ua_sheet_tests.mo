// The user-agent stylesheet: the rules a page is unreadable without.
//
// `plans/products/understory-architecture.md` S12 group B's first item, and its gate. B1 is not
// "add some CSS" -- it is the difference between an engine that draws a page and one that draws
// a stack of blocks with the document title at the top of it. So what is pinned here is the four
// things a reader would notice, through the REAL pipeline (`frame_real`, i.e. `Stage.real` =
// parse + `style_document` + layout + paint):
//
//   1. `head`/`title`/`style`/`script` draw NOTHING. Before B1 the `<title>` text was the first
//      run on the page.
//   2. `span`, `a`, `code` are INLINE, so a sentence containing them stays one line. Before B1
//      each was a block box and split the sentence into three.
//   3. An AUTHOR rule of equal specificity beats the UA sheet, and a UA rule the author does not
//      mention still applies. That is the origin half (`Origin.origin_user_agent` vs
//      `origin_author`), and it is what makes this a STYLESHEET rather than a hardcoded default
//      inside `ComputedStyle.initial`.
//   4. `style_cascade` -- the author-only entry point every differential and P6 test drives --
//      is UNCHANGED. A UA sheet that leaked into it would silently move every existing gate.
//
// The last item is why this file tests both entry points rather than only the composed one.
// B1's risk is not "the UA sheet's rules are wrong", it is "the UA sheet reached a caller that
// did not ask for it".
use std::list {}
use css::lib {Css.parse, Sheet}
use css::lib {CssDecl, CssDecl.plain, Component, Component.ident}
use css::lib {Item, Rule, Rule.one, Sheet.of}
use lib::types {
    Box, Box.rect, Command, Document, Document.of_roots, EngineFrame, Node, NodeKey, NodeKey.of,
    TextRun, Viewport,
}
use lib::computed {ComputedStyle, CssLength}
use lib::style {
    StyledNode, StyledNode.decls, StyledTree, StyledTree.nodes, style_cascade, style_document,
}
use lib::ua_sheet {f64_text, ua_sheet, ua_sheets}
use lib::stage {Stage, Stage.style, frame_real}
use lib::layout {layout_block}
use lib::markup {Markup.parse}
use lib::reference {node_container, node_leaf}
use canopy_layout {Rect}

// ═══ Reading a rendered page ═══

/// The viewport every fixture frames against: wide enough that a short sentence fits one line,
/// which is the property items 1 and 2 are about, and short enough that nothing wraps for a
/// reason other than a block edge.
def vp : Viewport := Viewport.of 400.0 300.0

/// `css` as one parsed sheet, or none when it does not parse.
def sheets_of_css (css : String) : List Sheet :=
    match Css.parse css {
        Result.err _ => List.empty,
        Result.ok sheet => List.cons sheet List.empty,
    }

/// The display list for `source` under `css`, through the real stages.
def commands_of (source : String) (css : String) : List Command :=
    match Markup.parse source 0i64 {
        Result.err _ => List.empty,
        Result.ok doc => EngineFrame.display_list (frame_real doc (sheets_of_css css) vp),
    }

/// Every text run's content, concatenated: the page's visible text.
///
/// This is the assertion item 1 needs and a box count cannot make. `head` taking its subtree
/// with it is a different claim from "the title's characters are not drawn", and `<title>` is
/// where they used to appear.
def visible_text (cmds : List Command) : String :=
    visible_go cmds ""

#[terminating]
def visible_go (cmds : List Command) (acc : String) : String :=
    match cmds {
        List.empty => acc,
        List.cons c rest =>
            match c {
                Command.cmd_text run => visible_go rest (String.concat acc (TextRun.text run)),
                Command.cmd_fill _ _ => visible_go rest acc,
                Command.cmd_push_clip _ => visible_go rest acc,
                Command.cmd_pop_clip => visible_go rest acc,
            },
    }

/// The boxes `source` produces under `css`.
///
/// `layout_block`, not `layout_placed`: the box list is all these tests read, and a `Placed`
/// would force every one of them to destructure a record for a field it does not use.
def boxes_of (source : String) (css : String) : List Box :=
    match Markup.parse source 0i64 {
        Result.err _ => List.empty,
        Result.ok doc => layout_block (Stage.style Stage.real (sheets_of_css css) doc) vp,
    }

/// How many boxes `source` produces under `css`.
def box_count_of (source : String) (css : String) : I64 :=
    List.length (boxes_of source css)

/// The rect of the box for arena slot `i`, or a sentinel when the node generated none.
///
/// Selected by SLOT rather than by position in the box list, because a `display: none` subtree
/// drops boxes and a test that counted positions would silently read a neighbour's geometry.
/// Slot 2 is the `p` of every fixture in this file: the arena is the source's pre-order, so
/// `html`/`body`/`p` are slots 0/1/2 in each of them.
#[terminating]
def box_at (boxes : List Box) (i : I64) : Rect :=
    match boxes {
        List.empty => { x := -1.0, y := -1.0, width := -1.0, height := -1.0 },
        List.cons b rest =>
            if I64.beq (NodeKey.index (Box.key b)) i then Box.rect b else box_at rest i,
    }

/// The height of slot `i`'s box for `source` under `css`, or -1 when it generated none.
///
/// Takes the SOURCE rather than a box list so a test can read one number without binding a
/// `List Box` it would then be unable to touch twice (a list is affine).
def box_height_for (source : String) (css : String) (i : I64) : F64 :=
    let r : Rect := box_at (boxes_of source css) i in
    r.height

// ═══ 1. The document's metadata draws nothing ═══

#[test]
def test_the_title_is_not_visible_text : Bool :=
    // The single most visible consequence of having no UA sheet: `head`/`title` were ordinary
    // blocks, so `<title>T</title>` put "T" at the top of the page.
    String.beq
        (visible_text (commands_of "<html><head><title>T</title></head><body><p>hi</p></body></html>" ""))
        "hi"

#[test]
def test_an_embedded_stylesheet_draws_nothing : Bool :=
    // `markup.mo` drops a `style` element's BODY, so what is hidden here is the (empty) element
    // -- which still cost a block band before B1.
    String.beq
        (visible_text (commands_of "<html><head><style>p { color: red }</style></head><body><p>x</p></body></html>" ""))
        "x"

#[test]
def test_a_script_element_draws_nothing : Bool :=
    String.beq
        (visible_text (commands_of "<html><body><script>var a = 1</script><p>y</p></body></html>" ""))
        "y"

#[test]
def test_head_and_its_subtree_generate_no_boxes : Bool :=
    // `display: none` removes a SUBTREE, so hiding `head` hides `title` with it. Three boxes:
    // `html`, `body`, `p`. Without a UA sheet there were six (`html`, `head`, `title`, `body`,
    // `p`, and the runs contribute none) plus two text runs -- the title's and the
    // paragraph's.
    I64.beq
        (box_count_of "<html><head><title>T</title></head><body><p>x</p></body></html>" "")
        3i64

#[test]
def test_only_the_paragraph_s_text_is_drawn : Bool :=
    // Three slots' worth of text (`title`, `head`'s nothing, the paragraph) collapse to one run,
    // which is the run-count half of the test above.
    I64.beq
        (List.length
            (EngineFrame.display_list
                (frame_real
                    (document_of "<html><head><title>T</title></head><body><p>x</p></body></html>")
                    List.empty vp)))
        1i64

// ═══ 2. Inline elements are inline ═══

#[test]
def test_a_span_does_not_break_the_line : Bool :=
    // One sentence, one line: the `p` is 16 px tall -- one line of body text at the default
    // metrics (`LayoutMetrics.default` is 0.8 em per line, 16 px). Before B1 the span was a
    // BLOCK, so the `p` was three bands (32 px: the span's band between two text bands).
    //
    // Slot 2 is the `p`: the fixture is written two lines above and its arena numbering is the
    // pre-order of the source (`html`, `body`, `p`, the "one " run, the span, ...), which
    // `cascade_tests.mo` already relies on when it says "slot 2 is the button".
    F64.beq
        (box_height_for "<html><body><p>one <span>two</span> three</p></body></html>" "" 2i64)
        16.0

#[test]
def test_an_anchor_and_code_are_inline : Bool :=
    // Two of the elements a real page uses most, both on the paragraph's one line. An inline
    // element DOES get a box of its own in this solver (`layout.mo`'s `inline_box`, sized to its
    // content), so the count is not the signal -- the paragraph's height is: 16 px means
    // everything sat on one line, 48 would mean `a` and `code` each started a band of their own.
    F64.beq
        (box_height_for
            "<html><body><p>see <a href=\"#\">this</a> and <code>that</code></p></body></html>" "" 2i64)
        16.0

#[test]
def test_an_author_rule_can_still_make_a_span_a_block : Bool :=
    // The UA sheet is a DEFAULT, not a floor: `span { display: block }` is the author's and wins
    // on origin, so the paragraph becomes two bands (32 px) instead of one line (16 px). The box
    // COUNT is the same either way -- an inline element is still boxed -- which is why the
    // height is the assertion.
    F64.beq
        (box_height_for "<html><body><p>one <span>two</span></p></body></html>"
            "span { display: block }" 2i64)
        32.0

#[test]
def test_an_inline_element_does_not_add_a_line : Bool :=
    // The same sentence with and without the span has the same paragraph height -- the property a
    // page of prose depends on, stated as a comparison rather than as a number.
    let with_span : Rect :=
        box_at (boxes_of "<html><body><p>one <span>two</span> three</p></body></html>" "") 2i64 in
    let without : Rect :=
        box_at (boxes_of "<html><body><p>one two three</p></body></html>" "") 2i64 in
    F64.beq with_span.height without.height

// ═══ 3. The cascade ranks the UA sheet below the author ═══

#[test]
def test_an_author_display_beats_the_ua_sheet : Bool :=
    // One type selector on each side, so only ORIGIN can separate them.
    String.beq
        (visible_text (commands_of "<html><body><p>x</p></body></html>" "p { display: none }"))
        ""

#[test]
def test_a_ua_rule_survives_an_author_sheet_that_says_nothing_about_it : Bool :=
    // The other direction, and the one a "hardcode the defaults in `ComputedStyle.initial`"
    // implementation would get wrong: the author sheet exists and mentions `p`, and the UA's
    // `span { display: inline }` still applies to the span.
    F64.beq
        (box_height_for "<html><body><p>one <span>two</span></p></body></html>" "p { color: red }" 2i64)
        16.0

#[test]
def test_an_important_author_rule_beats_the_ua_sheet_too : Bool :=
    // `motes/css`'s ranking flips the origin direction only BETWEEN important declarations; an
    // important author rule still beats a normal UA one. Pinned because the UA sheet is the
    // first caller that can get this wrong in the engine's own terms.
    //
    // The trailing `;` is not cosmetic: without it this fixture used to fail to PARSE (the
    // `!important`-at-a-block-edge bug `motes/css`'s `decl_tests.mo` now pins), and a parse
    // failure answers `List.empty` here -- which would have made this test pass for the wrong
    // reason. With the semicolon, an empty display list means the cascade decided.
    String.beq
        (visible_text
            (commands_of "<html><body><p>x</p></body></html>" "p { display: none !important; }"))
        ""

#[test]
def test_the_ua_sheet_has_the_rules_a_page_needs : Bool :=
    // A structural check on the sheet itself: every element this module exists to fix is named
    // by one of its rules. `ua_sheet` is a `Sheet` of `Item`s, so the selectors are readable
    // without a cascade.
    // ONE walk of the selector list, because a `List String` is affine: three `List.any` calls
    // over one binder is three uses. `selectors_named` asks all three questions at once.
    let found : Found := selectors_named (sheet_selectors ua_sheet List.empty)
        { span := Bool.false, title := Bool.false, anchor := Bool.false } in
    Bool.and found.span (Bool.and found.title found.anchor)

/// Which of the three elements a UA sheet must name were found.
struct Found {
    span : Bool,
    title : Bool,
    anchor : Bool,
}

pub instance Copy Found {
    def copy (f : Found) : Pair Found Found := Pair.pair f f
}

#[terminating]
def selectors_named (sels : List String) (acc : Found) : Found :=
    match sels {
        List.empty => acc,
        List.cons s rest =>
            let next : Found :=
                { span := Bool.or acc.span (String.beq s "span"),
                    title := Bool.or acc.title (String.beq s "title"),
                    anchor := Bool.or acc.anchor (String.beq s "a") } in
            selectors_named rest next,
    }

/// Every selector spelling in `sheet`, accumulated onto `acc`.
#[terminating]
def sheet_selectors (sheet : Sheet) (acc : List String) : List String :=
    item_selectors (Sheet.items sheet) acc

#[terminating]
def item_selectors (items : List Item) (acc : List String) : List String :=
    match items {
        List.empty => List.reverse acc,
        List.cons it rest =>
            match it {
                Item.item_rule rule => item_selectors rest (rule_selectors (Rule.selectors rule) acc),
                Item.item_at_rule _ _ _ => item_selectors rest acc,
            },
    }

#[terminating]
def rule_selectors (sels : List String) (acc : List String) : List String :=
    match sels {
        List.empty => acc,
        List.cons s rest => rule_selectors rest (List.cons s acc),
    }

// ═══ 3b. The UA sheet's line-height, and the helper that writes it ═══

#[test]
def test_an_h1_line_box_is_tighter_than_its_font_size_would_suggest : Bool :=
    // HTML's UA sheet gives the headings their own line-height ratio (1.2 for `h1`), and without
    // it a 32 px `h1` would sit in a line box of the measurer's 2.0 ratio (`LayoutMetrics.default`
    // is 16 px per line at 16 px, i.e. 32 px at a 32 px font) -- whereas the UA sheet asks for
    // 1.2 * 32 = 38.4 px per line. The page below wraps to two lines at 400 px, so the box is 76.8
    // and the ONE-LINE value is the thing asserted here: 38.4, not 32.
    //
    // A separate test pins line-height arithmetic at the value level
    // (`layout_tests.mo`'s `test_a_unitless_line_height_multiplies_the_font_size`); this one is
    // the page-level statement that the UA sheet's heading ratio reached the solver.
    // The expected value is built with the SAME arithmetic the engine does (1.2 * 32 per line,
    // two lines) rather than written as a decimal literal: `F64.beq` is exact (`types.mo`'s
    // header), and `76.8` and `2.0 * 1.2 * 32.0` need not be the same double.
    let per_line : F64 := 1.2 * 32.0 in
    F64.beq (box_height_for "<html><body><h1>Hi</h1></body></html>" "" 2i64) (2.0 * per_line)

#[test]
def test_f64_text_writes_no_trailing_zero : Bool :=
    // `1.5` must print `"1.5"`, not `"1.50"`: a UA rule that wrote `1.50em` is a different source
    // spelling, and the sheet's own printer would then disagree with the hand-written corpus.
    Bool.and
        (String.beq (f64_text 1.5) "1.5")
        (Bool.and (String.beq (f64_text 2.0) "2")
            (Bool.and (String.beq (f64_text 1.17) "1.17") (String.beq (f64_text 0.83) "0.83")))

#[test]
def test_f64_text_keeps_a_leading_zero_fraction_digit : Bool :=
    // `1.05` needs BOTH fraction digits, and the one-digit branch must not turn it into `1.5`.
    Bool.and
        (String.beq (f64_text 1.05) "1.05")
        (Bool.and (String.beq (f64_text 1.4) "1.4") (String.beq (f64_text 0.5) "0.5"))

// ═══ 4. The author-only entry point is unchanged ═══

#[test]
def test_style_cascade_does_not_see_the_ua_sheet : Bool :=
    // An unstyled `span` through `style_cascade` resolves NOTHING: that function is the
    // author sheets and only them, which is what every existing gate was written against.
    I64.beq
        (List.length
            (StyledNode.decls (node_at (StyledTree.nodes (style_cascade List.empty span_doc)) 1i64)))
        0i64

#[test]
def test_style_document_applies_the_ua_sheet : Bool :=
    // ...and the composed entry point gives the same node its one UA declaration.
    I64.beq
        (List.length
            (StyledNode.decls (node_at (StyledTree.nodes (style_document List.empty span_doc)) 1i64)))
        1i64

#[test]
def test_the_two_entry_points_agree_on_an_author_only_sheet : Bool :=
    // The UA sheet is ADDITIVE: a node with no UA rule of its own resolves the same
    // declarations through both entry points. `div` is in the UA block list, so the fixture is
    // an element that is a block under both (the initial value and the UA sheet agree).
    I64.beq
        (List.length
            (StyledNode.decls
                (node_at
                    (StyledTree.nodes
                        (style_document (sheets_of_css "div { color: red }") div_doc))
                    1i64)))
        2i64

/// A root with one `span` child: the smallest document with an element a UA rule selects.
def span_doc : Document :=
    let kids : List NodeKey := List.cons (NodeKey.of 0i64 1i64) List.empty in
    let nodes : List Node :=
        List.cons (node_container kids) (List.cons (node_leaf "span" List.empty) List.empty) in
    Document.of_roots nodes (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

/// A root with one `div` child.
def div_doc : Document :=
    let kids : List NodeKey := List.cons (NodeKey.of 0i64 1i64) List.empty in
    let nodes : List Node :=
        List.cons (node_container kids) (List.cons (node_leaf "div" List.empty) List.empty) in
    Document.of_roots nodes (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

/// The styled node for arena slot `i`, or a sentinel with no declarations.
///
/// Slot 0 is the document ROOT, which is not an element and so matches no selector at all --
/// which is why every fixture below asks for slot 1.
#[terminating]
def node_at (nodes : List StyledNode) (i : I64) : StyledNode :=
    match nodes {
        List.empty => { index := 0i64, decls := List.empty },
        List.cons n rest => if I64.beq (StyledNode.index n) i then n else node_at rest i,
    }

/// `source` parsed, or the empty document when it does not parse.
///
/// The empty document rather than a `Result`: every fixture here is known-good markup, and a
/// parse failure should make the assertion fail rather than be absorbed by a helper.
def document_of (source : String) : Document :=
    match Markup.parse source 0i64 {
        Result.err _ => Document.empty,
        Result.ok doc => doc,
    }
