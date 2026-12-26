/// The real paint stage: `StyledTree -> Placed -> List Command`.
///
/// `plans/products/understory-architecture.md` S8 M5. S4.2's rule is what shapes this module:
/// **paint reads only what layout already decided.** It does not measure, does not re-resolve a
/// length, and does not walk the document for geometry -- every rectangle and every glyph
/// position it emits came from `layout_placed`. What it adds is exactly the two things layout
/// deliberately does not know about:
///
///   * ORDER. Layout emits boxes in pre-order (so a tree can be rebuilt from `depth`), while
///     paint emits commands in CSS's painting order: a box's own background and border first,
///     then its children, so a child paints over its parent. For a pre-order list the two
///     happen to coincide for boxes, which is why this stage can walk the placed list directly
///     instead of rebuilding a tree.
///   * DECORATION. A background fill, four border edges, a clip push/pop around a clipping
///     box, and the text runs in their declared colour. Layout knows the geometry of all of
///     these (it emitted the rect) but not that they exist.
///
/// ## Why `Placed` rather than the document
///
/// A paint stage that took the `Document` could invent geometry, and then P5 (containment) and
/// P8 (balanced clips) would be statements about paint rather than about layout. Taking
/// `Placed` makes both properties structural: every `cmd_fill` this module emits uses a
/// rectangle layout produced, and the clip pairs are pushed from a box that layout sized.
///
/// ## The clip rule
///
/// A box whose computed `overflow` clips gets `cmd_push_clip` before its decoration and
/// `cmd_pop_clip` after its children -- so the clip is in force for exactly the content it is
/// supposed to constrain (its own background, and everything below it). P8's "every push has
/// exactly one matching pop" is therefore true by construction: the two commands are emitted
/// from one function body, one per clipping box, in a list this module builds.
use std::list {}
use init::shared {Shared, Shared.read_with}
use init::string {}
use canopy_layout {Edges, Rect}
use lib::types {
    Box, Box.rect, Box.key, Command, NodeKey, NodeKey.index, TextRun,
}
use lib::style {StyledNode, StyledTree, StyledNode.decls, StyledNode.parent}
use lib::computed {
    ComputedStyle, ComputedStyle.of_decls_inheriting, ComputedStyle.background,
    ComputedStyle.border, ComputedStyle.color, ComputedStyle.overflow, CssOverflow,
    CssOverflow.clips, color_is_set, color_of_rgb, default_font_size,
}
use lib::layout {Placed, f_add, f_sub, f_max, own_font_size}

/// The colour a border is drawn in when the sheet declares no colour: a mid grey.
///
/// A border with `border-width` set and no colour is a visible border in CSS (the initial
/// `border-color` is `currentColor`, i.e. the text colour). v1 has no `currentColor` cascade,
/// so the fallback is an explicit grey rather than the text colour -- and it is stated here
/// because a magic number inside a fill is exactly the sort of thing that later looks like a
/// bug.
pub def default_border_color : I64 := color_of_rgb 136i64 136i64 136i64

/// The M5 paint stage: the placed boxes and runs as a display list.
///
/// Takes no `Document`, and that is the seam's shape rather than an omission: a stage is a pure
/// function of the PREVIOUS stage's output, and everything paint asks (a box's key, that key's
/// cascaded declarations) is in the `StyledTree`. A `Document` parameter would be a second input
/// paint could disagree with -- two things to keep in step, one of them redundant.
///
/// A box whose key names no styled node paints nothing (`paint_box`'s `none` arm), which is the
/// honest answer for a frame assembled from two different parses and is what
/// `test_a_box_with_no_node_paints_nothing` pins.
pub def paint_placed (tree : StyledTree) (placed : Placed) : List Command :=
    let env : PaintEnv := { styles := tree.nodes } in
    paint_all env placed.boxes placed.runs List.empty

/// What paint needs to look a box's decoration up. A record rather than a parameter because every
/// recursion below carries it unchanged, and a record because the styled tree is the only thing
/// it holds today -- a second lookup table would arrive here rather than as a new parameter on
/// six defs.
pub struct PaintEnv {
    styles : List StyledNode
}

pub instance Copy PaintEnv {
    def copy (e : PaintEnv) : Pair PaintEnv PaintEnv := Pair.pair e e
}

// ═══ Walking ═══

/// Every command for `boxes` (in pre-order), then the runs.
///
/// ## Why the pop cannot be emitted per box
///
/// A pre-order list does not say where a subtree ENDS, so "push at the box, pop after its
/// children" cannot be read off it directly. `paint_all` therefore carries the OPEN CLIPS: each
/// time it moves to a box at depth `d`, every clip pushed for a box at depth >= `d` closes first
/// (its subtree is over), and a clipping box opens a new one. That is exactly the nesting a
/// depth-annotated pre-order list describes, and it is what makes P8 structural rather than
/// something a rasteriser has to repair.
///
/// The runs are appended last, inside whatever clip is innermost at the end -- which is the
/// outermost box's, since no box remains open. A run is positioned absolutely, so the clip it is
/// drawn under is the page's.
#[terminating]
def paint_all (env : PaintEnv) (boxes : List Box) (runs : List TextRun) (acc : List Command)
    : List Command :=
    // The open-clip depth list is an ACCUMULATOR threaded forward: each step
    // closes pops, then rebuilds it with `open_after`. It is never shared between
    // two holders, so it needs no handle -- it travels as a plain parameter.
    paint_walk env boxes runs acc List.empty

/// The walk, with the depths of the clips currently open.
///
/// `open_at` is those depths, innermost first -- a list rather than a counter because closing
/// pops must know HOW MANY and the answer is "every clip deeper than here".
///
/// ## Why each box is destructured before it is used
///
/// `Box` is deliberately NOT `Copy` (`types.mo`'s header, and the plan's `S1.1`: a box is
/// produced once and consumed once, which is what makes the fan-out in `S3` sound without a
/// lock). Reading `b.rect` and then `b.key` is two uses of one affine binding, so this loop
/// binds the three fields in a single record pattern instead -- one use of `b`, three
/// independent field values afterwards. It would be shorter to give `Box` a `Copy` instance;
/// that instance is exactly the accident `S1.1` says must stay a type error.
#[terminating]
def paint_walk (env : PaintEnv) (boxes : List Box) (runs : List TextRun) (acc : List Command)
    (open_at : List I64) : List Command :=
    match boxes {
        // Runs FIRST, then the remaining pops: a run must be drawn INSIDE the innermost open
        // clip (that is what clipping a box's content means), and the accumulator is in reverse
        // order, so consing the pops after the runs puts them last.
        List.empty =>
            // `open_at` is read ONCE for the final close, so the value itself does:
            // an unannotated alias keeps the parameter's one use explicit.
            let depths := open_at in
            List.reverse (close_all depths (cons_runs runs acc)),
        List.cons b rest =>
            match b {
                { key, rect, depth, .. } =>
                    // Two reads of `open_at` (close deeper, then keep at most), so a
                    // bare alias carries both (`view-migration-state.md` rule 3).
                    let depths := open_at in
                    let closed : List Command := close_deeper_than depth depths acc in
                    let still_open : List I64 := keep_at_most depth depths in
                    paint_walk env rest runs (paint_box env key rect closed)
                        (open_after env key depth still_open),
            },
    }

/// The depths of the clips still open after a box at `depth` has been decorated.
///
/// A clipping box opens one; a box that does not clip leaves the list alone.
def open_after (env : PaintEnv) (key : NodeKey) (depth : I64) (still_open : List I64) : List I64 :=
    match box_style env key {
        Option.none => still_open,
        Option.some cs =>
            if CssOverflow.clips (ComputedStyle.overflow cs)
            then List.cons depth still_open
            else still_open,
    }

/// Pop every open clip whose box is at depth `depth` or deeper, consing the pops onto `acc`.
#[terminating]
def close_deeper_than (depth : I64) (open_at : List I64) (acc : List Command) : List Command :=
    match open_at {
        List.empty => acc,
        List.cons d rest =>
            if I64.lt d depth
            then acc
            else close_deeper_than depth rest (List.cons Command.pop_clip acc),
    }

/// The open clips shallower than `depth`: what survives a move to a box at `depth`.
#[terminating]
def keep_at_most (depth : I64) (open_at : List I64) : List I64 :=
    match open_at {
        List.empty => List.empty,
        List.cons d rest =>
            if I64.lt d depth then List.cons d (keep_at_most depth rest) else keep_at_most depth rest,
    }

/// Close every remaining clip: the end of the list.
#[terminating]
def close_all (open_at : List I64) (acc : List Command) : List Command :=
    match open_at {
        List.empty => acc,
        List.cons _ rest => close_all rest (List.cons Command.pop_clip acc),
    }

/// The runs, consed onto `acc`.
///
/// Text paints on top of every background and border, which is what CSS's painting order says
/// (inline content belongs to the inline phase, after all block backgrounds). It is also the
/// order that makes a page readable: a background that painted after its text would erase it.
///
/// No reversal here: `paint_walk` reverses once, after the remaining clips are popped.
#[terminating]
def cons_runs (runs : List TextRun) (acc : List Command) : List Command :=
    match runs {
        List.empty => acc,
        List.cons r rest => cons_runs rest (List.cons (Command.cmd_text r) acc),
    }

/// One box's decoration: a clip push if it clips, its background, its borders, and its pop.
///
/// The commands are consed in REVERSE (a reverse accumulator), so the order within this def
/// reads bottom-up: the pop is consed first because it is emitted last.
def paint_box (env : PaintEnv) (key : NodeKey) (rect : Rect) (acc : List Command) : List Command :=
    match box_style env key {
        Option.none => acc,
        Option.some cs => paint_styled rect cs acc,
    }

/// A box's computed style, or `none` when its key names no styled node.
///
/// The styled tree is indexed by KEY, and `StyledNode.index` is that key's arena slot: the tree
/// `style_cascade` builds is one slot per document node, in document order, so this is an array
/// read rather than a search. A key past the end answers `none`.
def box_style (env : PaintEnv) (key : NodeKey) : Option ComputedStyle :=
    match styled_at env.styles (NodeKey.index key) {
        Option.none => Option.none,
        Option.some sn => Option.some (style_from env sn)
    }

/// A styled node's computed style, resolved against its own inherited font size.
///
/// Extracted so `box_style`'s arm names `sn` once: a `match` binder is typed by the payload
/// VARIABLE, so reading `StyledNode.decls sn` and `sn` in one arm is two uses of one affine
/// binding -- the trap `computed.mo`'s `numeric_part` records for `String`.
def style_from (env : PaintEnv) (sn : StyledNode) : ComputedStyle :=
    ComputedStyle.of_decls_inheriting (StyledNode.decls sn) (font_size_of env sn)

/// The styled node at slot `index`, if there is one.
#[terminating]
def styled_at (styles : List StyledNode) (index : I64) : Option StyledNode :=
    if I64.lt index 0i64
    then Option.none
    else
        match styles {
            List.empty => Option.none,
            List.cons head rest =>
                if I64.beq index 0i64 then Option.some head else styled_at rest (I64.sub index 1i64),
        }

/// `node`'s inherited font size, read from its ancestors' DECLARATIONS.
///
/// `layout.mo` has the same walk (`inherited_font_size_at`) over its own `Array`; paint cannot
/// reuse it because a `LayoutEnv` is not part of `Placed` and rebuilding one would be geometry
/// paint is not allowed to consult. The walk is over `StyledNode.parent` links, so it costs a
/// node's depth.
#[partial]
def font_size_of (env : PaintEnv) (node : StyledNode) : F64 :=
    match StyledNode.parent node {
        Option.none => own_font_size node default_font_size,
        Option.some parent_key => inherited_through env node parent_key,
    }

/// `node`'s own font size, resolved against its parent's.
///
/// The walk is over `StyledNode.parent` links and costs a node's depth, the same trade
/// `layout.mo` records for its own. It cannot REUSE that one: `inherited_font_size_at` reads a
/// `LayoutEnv`'s `Array`, and a `LayoutEnv` is not part of `Placed` -- rebuilding one would be
/// exactly the geometry paint is not allowed to consult. `own_font_size` IS shared, so the two
/// stages cannot disagree about what a declaration block says.
#[partial]
def inherited_through (env : PaintEnv) (node : StyledNode) (parent_key : NodeKey) : F64 :=
    match styled_at env.styles (NodeKey.index parent_key) {
        Option.none => own_font_size node default_font_size,
        Option.some parent => own_font_size node (font_size_of env parent),
    }

/// The decoration itself: borders then the background, or a clip push before them.
///
/// The POP is not here: it is emitted by `paint_walk` once the box's subtree is over, because a
/// pre-order list does not say where a subtree ends and only the depth can tell. This def only
/// opens (`paint_walk`'s `open_after` records that it did).
///
/// The accumulator is REVERSED once by `paint_walk`, so the FIRST command wanted is consed
/// FIRST and every later one goes on top of it: push, then borders, then the background.
def paint_styled (rect : Rect) (cs : ComputedStyle) (acc : List Command) : List Command :=
    if CssOverflow.clips (ComputedStyle.overflow cs)
    then
        let opened : List Command := List.cons (Command.cmd_push_clip rect) acc in
        let bordered : List Command := paint_borders cs rect opened in
        paint_background cs rect bordered
    else
        paint_borders cs rect (paint_background cs rect acc)

/// The background fill, or nothing when the sheet declared none.
///
/// "Nothing" rather than white: a page whose stylesheet says nothing about backgrounds must not
/// paint over whatever the rasteriser cleared to, and a `color_none` background is how a v1
/// sheet says exactly that.
def paint_background (cs : ComputedStyle) (rect : Rect) (acc : List Command) : List Command :=
    let bg : I64 := ComputedStyle.background cs in
    if color_is_set bg
    then List.cons (Command.cmd_fill rect bg) acc
    else acc

/// Four border edges, as four fills, in the order top, right, bottom, left.
///
/// Drawn as edge RECTANGLES rather than as a stroked path: a rasteriser that only knows how to
/// fill a rectangle (which is exactly Canopy's `Primitive.fill_rect`) can draw a CSS border this
/// way, and a border with four different widths is then exact rather than approximated. Zero
/// width on an edge emits nothing, which is what makes `border-top: 1px` a single line.
def paint_borders (cs : ComputedStyle) (rect : Rect) (acc : List Command) : List Command :=
    let w : Edges := ComputedStyle.border cs in
    let color : I64 := border_color cs in
    let after_top : List Command := border_edge rect w.top 2i64 color acc in
    let after_right : List Command := border_edge rect w.right 1i64 color after_top in
    let after_bottom : List Command := border_edge rect w.bottom 0i64 color after_right in
    border_edge rect w.left 3i64 color after_bottom

/// The colour a border is drawn in: the element's own text colour, else the grey default.
///
/// CSS's initial `border-color` is `currentColor`, so an element that declares a text colour
/// gets a border in it -- which is the whole of v1's border-colour support, and why
/// `computed.mo` records a declared `border-color` in the `color` field.
def border_color (cs : ComputedStyle) : I64 :=
    let own : I64 := ComputedStyle.color cs in
    if color_is_set own then own else default_border_color

/// One border edge as a fill, or nothing when its width is zero.
///
/// `edge` is 0 bottom, 1 right, 2 top, 3 left -- an index rather than an `Edges` field because
/// the four edges need the same four-corner arithmetic and a record field cannot be selected by
/// a value.
def border_edge (rect : Rect) (width : F64) (edge : I64) (color : I64) (acc : List Command)
    : List Command :=
    if Bool.not (I64.gt (F64.to_i64 width) 0i64)
    then acc
    else
        let band : Rect := edge_rect rect width edge in
        List.cons (Command.cmd_fill band color) acc

/// The rectangle of one border edge of `rect`.
///
/// Top and bottom span the FULL width (so the corners are covered once), while left and right
/// are inset by the top/bottom widths -- otherwise a left edge would paint over the top edge's
/// corner and the join would depend on emission order. With this shape the four rects tile the
/// border ring exactly, whatever the four widths are.
def edge_rect (rect : Rect) (width : F64) (edge : I64) : Rect :=
    if I64.beq edge 2i64 then
        // top: full width, at the top
        { x := rect.x, y := rect.y, width := rect.width, height := width }
    else if I64.beq edge 0i64 then
        // bottom: full width, at the bottom
        { x := rect.x, y := f_sub (f_add rect.y rect.height) width, width := rect.width, height := width }
    else if I64.beq edge 3i64 then
        // left: inset by the top inset, so a corner is not painted twice
        { x := rect.x, y := f_add rect.y (top_inset rect width edge), width := width, height := side_height rect width }
    else
        // right
        { x := f_sub (f_add rect.x rect.width) width,
            y := f_add rect.y (top_inset rect width edge),
            width := width,
            height := side_height rect width }

/// How far a SIDE edge's band is inset from the box's top: the edge's own width.
///
/// Using the edge width rather than the box's other widths keeps this def free of an `Edges`
/// value: the four bands then overlap at the corners by the smaller of the two widths, and both
/// are the same colour, so the overlap is invisible -- where painting a corner twice with two
/// DIFFERENT colours (which v1 does not support) would not be.
def top_inset (rect : Rect) (width : F64) (edge : I64) : F64 := width

/// A SIDE edge's height: the box's height less twice the edge width.
def side_height (rect : Rect) (width : F64) : F64 :=
    f_max 0.0 (f_sub rect.height (f_add width width))
