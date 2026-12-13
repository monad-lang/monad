/// The block/inline layout solver: a styled tree plus a viewport, to boxes.
///
/// `plans/products/understory-architecture.md` S6's layout column and S8's M3 row. This
/// replaces `Reference.layout`'s "one box per styled node at (0,0)" with CSS's own box
/// model reduced to what v1 supports: block flow with margins, padding and borders; inline
/// flow with greedy line breaking; and `display: none` removing a subtree.
///
/// ## Two passes, because S3.1's parallelism needs them
///
/// Layout is a **measure** pass (a subtree plus an available width, to a size) followed by
/// an **arrange** pass (a size plus an origin, to absolute rects). M3 runs them in
/// sequence; M4 replaces the per-child loop with fibers and changes nothing else. Writing
/// it as one pass would be shorter and would make M4 a redesign rather than a swap -- the
/// split IS the thing S3.1 claims, so it is worth the extra traversal.
///
/// ## Affine-safety: an `Array` of styled nodes, not a document walk
///
/// Every context is either a `Shared` handle or a `Copy` value:
///
///   * `Array StyledNode` is `Copy` (a pointer duplicate; `std/src/array.mo` grants the
///     instance), so it can be carried AND indexed. This is the load-bearing choice.
///     `List.get` walks from the head, and layout looks up each child by key -- the exact
///     quadratic `style.mo` already had to fix once (`element_slot`, `bench/src/
///     style_bench.mo`). An `Array` makes the child lookup one access instead of a list
///     traversal per child, which for a 900-node document is the difference between one
///     pass and a million cons cells.
///   * A `NodeKey` is `Copy` (`types.mo`), as is `Viewport` and every geometry value, so
///     the recursion hands them down freely.
///   * `ComputedStyle` has a hand-written `Copy`, so one node's style is readable by the
///     measure pass, the arrange pass and its own box construction.
///
/// Nothing here reads an owned `List` twice, and no borrowed view escapes a `match`.
///
/// ## What v1 does not do, stated rather than implied
///
/// No margin collapsing, no floats, no `position`, no flexbox/grid, no `overflow`, no
/// `min`/`max` sizes, no `line-height` other than the metrics' own, and no bidirectional
/// text. Each is a real feature and each is a later milestone or out of scope (S0's
/// non-goals). The consequence a caller notices first: **two adjacent block margins add**
/// rather than collapse, so a stack of paragraphs is spaced by the sum of their margins.
/// That is wrong CSS and it is the honest v1 behaviour; S7's acceptance list does not claim
/// collapsing.
///
/// ## The one inherited property
///
/// `font-size` inherits, and it has to: `em` is relative to it, so a length cannot be
/// resolved without knowing the chain. `inherited_font_size_at` walks parent links to
/// collect it, costing the node's depth rather than the document's size -- the same trade
/// `motes/css`'s right-to-left selector match makes. Only `font-size` inherits in v1;
/// `color` and friends are paint's problem and paint does not read them yet.
use std::list {}
use std::array {Array}
use init::string {}
use canopy_layout {Edges, Rect, Size}
use lib::types {Box, Box.of, Command, NodeKey, NodeKey.index, NodeKey.of, Viewport}
use lib::style {
    StyledNode, StyledTree, StyledNode.decls, StyledNode.index, StyledNode.children,
    StyledNode.parent, StyledNode.text, roots_of,
}
use lib::computed {
    ComputedStyle, ComputedStyle.of_decls, ComputedStyle.of_decls_inheriting,
    ComputedStyle.display, ComputedStyle.width, ComputedStyle.height, ComputedStyle.margin,
    ComputedStyle.padding, ComputedStyle.border, ComputedStyle.font_size, CssDisplay,
    CssDisplay.is_none, CssLength, CssLength.is_auto, CssLength.px_or, default_font_size,
}
use css::lib {CssDecl}

// ═══ Arithmetic ═══
//
// `F64`'s natives split across two modules with different visibility: `init/number.mo`
// exports `sub`/`beq`/`gt` but declares `add`/`mul`/`div` WITHOUT `pub`, and `init/math.mo`
// exports `min`/`max`. So `+`, `*` and `/` reach the privates through their class bridges
// while the qualified spelling does not.
//
// These four wrappers are why the solver below reads as arithmetic rather than as operator
// soup, and they are the only place the visibility question is answered. `std/src/parse.mo`
// keeps its own `f64_plus` for exactly this reason (and spells it through subtraction,
// because when it was written `+` on two `F64`s did not resolve); here `+` does resolve, so
// the wrapper is one line. They are `pub` because measure and arrange are separate folds
// that must agree, and a test asserting on geometry wants the same functions.

/// `a + b`.
pub def f_add (a : F64) (b : F64) : F64 :=
    a + b

/// `a - b`.
pub def f_sub (a : F64) (b : F64) : F64 :=
    F64.sub a b

/// `a * b`.
pub def f_mul (a : F64) (b : F64) : F64 :=
    a * b

/// The larger of `a` and `b`.
pub def f_max (a : F64) (b : F64) : F64 :=
    F64.max a b

/// Whether `a` is strictly below `b`.
///
/// `F64.lt` is private, but `BOrd F64`'s `lt` IS exported (`init/number.mo`), and `>`/`<`
/// resolve through it. This is also the one place the comparison is pinned: `f_lt` is
/// strict, matching CSS's "does not fit".
pub def f_lt (a : F64) (b : F64) : Bool :=
    F64.gt b a

/// Whether `a` is strictly above `b`.
pub def f_gt (a : F64) (b : F64) : Bool :=
    F64.gt a b

/// `a`, but never below zero. CSS's own clamping for a box extent.
pub def f_at_least_zero (a : F64) : F64 :=
    F64.max a 0.0

// ═══ The measurement seam ═══

/// How wide text is, as two closures.
///
/// A narrower seam than `canopy_layout`'s `TextMetrics`, deliberately: layout asks a
/// measurer exactly two questions, and `TextMetrics` has no `Copy` instance, so carrying it
/// through a recursion would need a `Shared` handle for no gain. `Copy` here is load-bearing
/// for the same reason `Stage`'s is: the measure pass reads `m.advance` and `m.line_height`
/// while building a size, which is plumbing rather than a semantic duplicate.
///
/// The v1 implementation is fixed-advance (`LayoutMetrics.monospace`), which S6 calls a
/// choice rather than a limitation -- `motes/canopy_text` has a real TrueType measurer when
/// a caller wants one, and it can supply these two functions.
pub struct LayoutMetrics {
    /// The width of one line of `s`, in px.
    advance : String -> F64 -> F64,
    /// The height of one line at the given font size.
    line_height : F64 -> F64,
}

pub instance Copy LayoutMetrics {
    def copy (m : LayoutMetrics) : Pair LayoutMetrics LayoutMetrics := Pair.pair m m
}

/// A fixed-advance measurer: `char_width` px per byte at 1 em, and `line_height` px per
/// line.
///
/// Per BYTE, not per character, and that is precise rather than sloppy: `String.length` is a
/// byte count and `String.get` is the O(1) byte reader (`init/string.mo`), so a
/// character-accurate measurer would have to decode UTF-8 on a path layout runs per node.
/// S9 gap 4 records the same constraint for scanning. For the ASCII documents v1 targets the
/// two agree exactly; for a multi-byte run this over-estimates the width, which wraps early
/// rather than overflowing -- the safe direction.
pub def LayoutMetrics.monospace (char_width : F64) (line_height : F64) : LayoutMetrics :=
    let advance : String -> F64 -> F64 :=
        fn (s : String) (px : F64) => char_width * I64.to_f64 (String.length s) * (px / 16.0) in
    let height : F64 -> F64 := fn (px : F64) => line_height * (px / 16.0) in
    { advance := advance, line_height := height }

/// The default measurer: 8 px per character at 16 px, 16 px per line. A monospace face at
/// the conventional 0.5 em advance.
pub def LayoutMetrics.default : LayoutMetrics :=
    LayoutMetrics.monospace 8.0 16.0

/// `s`'s width at `px`.
pub def LayoutMetrics.width_of (m : LayoutMetrics) (s : String) (px : F64) : F64 :=
    m.advance s px

/// One line's height at `px`.
pub def LayoutMetrics.height_at (m : LayoutMetrics) (px : F64) : F64 :=
    m.line_height px

// ═══ The layout environment ═══

/// Everything a subtree's layout reads that is the same for every node.
///
/// `Copy`, and that is what makes M4's fan-out a one-line change: `env` is handed to each
/// forked child, and without the instance the fork fails with "`env` is used 2 times but is
/// affine" -- the exact error S3.2 records as the design working.
pub struct LayoutEnv {
    /// The styled nodes, indexed by arena position.
    nodes : Array StyledNode,
    /// The viewport's width, which is the available width at the root.
    available : F64,
    /// The viewport's height, which the root box fills.
    available_height : F64,
    /// The text measurer.
    metrics : LayoutMetrics,
}

pub instance Copy LayoutEnv {
    def copy (e : LayoutEnv) : Pair LayoutEnv LayoutEnv := Pair.pair e e
}

// ═══ The entry point ═══

/// The real layout stage: `StyledTree -> Viewport -> List Box`, S4.1's signature.
///
/// The boxes are in PRE-ORDER, which is what makes them a tree a caller can rebuild from
/// `depth` alone and what makes the output order-independent of how it was computed -- the
/// property P6 needs. `display: none` contributes no box and its subtree contributes none,
/// which is the one place boxes are not one-per-styled-node.
pub def layout_block (t : StyledTree) (vp : Viewport) : List Box :=
    // Read through ONE record pattern: a `StyledTree` is affine, and
    // `StyledTree.nodes t` for the array plus `StyledTree.roots t` for the roots is two
    // uses of one binder ("`t` is used 2 times but is affine"). Destructuring is one use
    // and yields both fields, which is probe-confirmed rather than assumed.
    match t {
        { nodes, .. } =>
            let metrics : LayoutMetrics := LayoutMetrics.default in
            let env : LayoutEnv :=
                { nodes := Array.from_list nodes,
                    available := Viewport.width vp,
                    available_height := Viewport.height vp,
                    metrics := metrics } in
            // The roots are laid out one after another, each getting the viewport's width. A
            // document normally has one root; a fragment may have several, and stacking them
            // is what the reference stage does too. `roots_of` takes the node LIST, because
            // asking the tree again would be a second read of an affine binder.
            arrange_roots env (roots_of nodes) 0.0 0.0 List.empty,
    }

/// Lay out each root in turn, stacking downwards from `y`.
///
/// `acc` is a reverse accumulator so the recursion is a loop and the list is built in one
/// pass; `List.reverse` at the end restores document order.
#[terminating]
def arrange_roots (env : LayoutEnv) (roots : List NodeKey) (x : F64) (y : F64)
    (acc : List Box) : List Box :=
    match roots {
        List.empty => List.reverse acc,
        List.cons k rest =>
            let height : F64 := measured_height env k env.available in
            let boxes : List Box := arrange_at env k x y 0i64 in
            arrange_roots env rest x (f_add y height) (append_rev boxes acc),
    }

/// `boxes` consed onto `acc`, reversed, so `arrange_roots` keeps source order in one pass.
#[terminating]
def append_rev (boxes : List Box) (acc : List Box) : List Box :=
    match boxes {
        List.empty => acc,
        List.cons b rest => append_rev rest (List.cons b acc),
    }

// ═══ Measure ═══

/// The height of the box `key` generates at `available` width, margin included.
///
/// A node that generates no box (text, a root, `display: none`) measures zero here; the
/// caller that needs a text run's height reads it through the inline path instead.
#[terminating]
def measured_height (env : LayoutEnv) (key : NodeKey) (available : F64) : F64 :=
    match node_at env key {
        Option.none => 0.0,
        Option.some node => box_height_of env node available,
    }

/// The height one styled node occupies at `available`, margins included.
///
/// `display: none` is checked HERE first, so it costs no height in the fold above; the box
/// pass checks it again in `arrange_node`, because a node can be skipped from either side
/// and the two must agree (`flow_height` drives height, `arrange_flow` drives geometry).
def box_height_of (env : LayoutEnv) (node : StyledNode) (available : F64) : F64 :=
    if generates_no_box env node
    then 0.0
    else
        match StyledNode.text node {
            // A text run's height is one line of its inherited font size.
            Option.some _ =>
                LayoutMetrics.height_at env.metrics (inherited_font_size_at env node),
            Option.none => element_height env node available,
        }

/// An element's outer height: its content, plus padding, border and margin.
#[terminating]
def element_height (env : LayoutEnv) (node : StyledNode) (available : F64) : F64 :=
    let cs : ComputedStyle := style_of_node env node in
    let outer_edges : F64 := vertical_edges (ComputedStyle.padding cs) (ComputedStyle.border cs) in
    let margins : Edges := ComputedStyle.margin cs in
    let content_available : F64 :=
        f_max 0.0 (f_sub available (horizontal_edges (ComputedStyle.padding cs) (ComputedStyle.border cs))) in
    // A declared height wins over the content's own; `auto` means "as tall as the
    // content", which is the interesting case.
    let content : F64 :=
        if CssLength.is_auto (ComputedStyle.height cs)
        then children_height env (StyledNode.children node) content_available
        else CssLength.px_or (ComputedStyle.height cs) 0.0 in
    f_add (f_add content outer_edges) (f_add margins.top margins.bottom)

/// The stacked height of `children` at `available`.
///
/// Block children stack with their own heights; consecutive INLINE children share a line
/// and are measured by the inline path. A mixed run is handled by the same fold the arrange
/// pass uses, so measure and arrange cannot disagree about where a line breaks -- which is
/// the one invariant that keeps the two passes honest.
#[terminating]
def children_height (env : LayoutEnv) (children : List NodeKey) (available : F64) : F64 :=
    flow_height env children available 0.0 0.0

/// Walk `children`, accumulating the stacked height.
///
/// `line_used`/`line_tallest` are the CURRENT inline line's width and height, exactly as
/// `Arranger`'s are: the two folds are the same machine over the same input, which is why
/// `arrange` can reuse a measure `children_height` already validated.
#[terminating]
def flow_height (env : LayoutEnv) (children : List NodeKey) (available : F64) (line_used : F64)
    (line_tallest : F64) : F64 :=
    match children {
        List.empty => line_tallest,
        List.cons k rest =>
            match node_at env k {
                Option.none => flow_height env rest available line_used line_tallest,
                Option.some node => item_height env rest node available line_used line_tallest,
            },
    }

/// One child's contribution to the stack.
///
/// The measure fold must CLOSE lines exactly as `arrange_flow` does, or the height it
/// reports is not the height arrange will occupy. That is why a wrap here ADDS the closed
/// line's height (`line_tallest`) to the new line's: the first version returned the new
/// line alone, which measured a two-line paragraph as one line -- a bug the gate caught
/// (`test_a_run_that_does_not_fit_starts_a_new_line`).
#[terminating]
def item_height (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (available : F64)
    (line_used : F64) (line_tallest : F64) : F64 :=
    // `display: none` costs no height and does not disturb the open line, so it is checked
    // before the text/element split. (`box_height_of` also returns 0 for it; this arm is
    // what keeps it out of the FOLD, which is a different question from its own height.)
    if generates_no_box env node
    then flow_height env rest available line_used line_tallest
    else item_height_of env rest node available line_used line_tallest

/// The text/element split of the measure fold.
#[terminating]
def item_height_of (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (available : F64)
    (line_used : F64) (line_tallest : F64) : F64 :=
    match StyledNode.text node {
        // A text run joins the current line: it wraps when it does not fit, and a wrap banks
        // the line it leaves.
        Option.some text =>
            let font : F64 := inherited_font_size_at env node in
            let width : F64 := LayoutMetrics.width_of env.metrics text font in
            let line : F64 := LayoutMetrics.height_at env.metrics font in
            if fits env.metrics width available line_used
            then flow_height env rest available (f_add line_used width) (f_max line_tallest line)
            else
                // Every remaining item sits BELOW the line just closed, so its height is
                // banked here. A run wider than the box still gets its own line rather than
                // vanishing, so the two branches differ only in what the open line holds.
                f_add line_tallest
                    (if fits env.metrics width available 0.0
                        then flow_height env rest available width line
                        else f_add line (flow_height env rest available 0.0 0.0)),
        Option.none =>
            if is_inline env node
            then
                // An inline ELEMENT occupies its own inline box; v1 treats it as an atomic
                // run of the width its content wants, which the header states.
                let width : F64 := inline_width env node available in
                let height : F64 := element_height env node available in
                if fits env.metrics width available line_used
                then flow_height env rest available (f_add line_used width) (f_max line_tallest height)
                else f_add line_tallest (flow_height env rest available width height)
            else
                // A block child closes the open line and starts its own band.
                f_add line_tallest
                    (f_add (element_height env node available)
                        (flow_height env rest available 0.0 0.0)),
    }

/// Whether a run of `width` fits after `used` in `available`.
///
/// CSS's rule, and the one place it is stated: the run fits when the LINE it would end,
/// measured from the box's content edge, does not EXCEED the box. `<=`, not `<`, because a
/// run that ends exactly at the edge fits -- and the exactness matters, since the default
/// measurer is 8 px per byte and a 25-byte run in a 200 px box must not wrap.
def fits (_m : LayoutMetrics) (width : F64) (available : F64) (used : F64) : Bool :=
    Bool.not (f_lt available (f_add used width))

/// An inline element's content width: its children's wanted width, or its declared one.
#[terminating]
def inline_width (env : LayoutEnv) (node : StyledNode) (available : F64) : F64 :=
    let cs : ComputedStyle := style_of_node env node in
    if CssLength.is_auto (ComputedStyle.width cs)
    then
        let inner : F64 := f_max 0.0
            (f_sub available (horizontal_edges (ComputedStyle.padding cs) (ComputedStyle.border cs))) in
        f_add (children_width env (StyledNode.children node) inner) 0.0
    else CssLength.px_or (ComputedStyle.width cs) 0.0

/// The wanted width of `children`: the sum of their inline widths on one line.
#[terminating]
def children_width (env : LayoutEnv) (children : List NodeKey) (available : F64) : F64 :=
    match children {
        List.empty => 0.0,
        List.cons k rest =>
            match node_at env k {
                Option.none => children_width env rest available,
                Option.some node =>
                    f_add (item_width env node available) (children_width env rest available),
            },
    }

/// One node's wanted width.
#[terminating]
def item_width (env : LayoutEnv) (node : StyledNode) (available : F64) : F64 :=
    match StyledNode.text node {
        Option.some text =>
            LayoutMetrics.width_of env.metrics text (inherited_font_size_at env node),
        Option.none => inline_width env node available,
    }

// ═══ Arrange ═══

/// The boxes for `key` and its subtree, rooted at `(x, y)` at `depth`.
///
/// Pre-order: this node's box first, then its children's. A node that generates no box
/// (a root, `display: none`) contributes nothing and neither does its subtree.
#[terminating]
def arrange_at (env : LayoutEnv) (key : NodeKey) (x : F64) (y : F64) (depth : I64) : List Box :=
    match node_at env key {
        Option.none => List.empty,
        Option.some node => arrange_node env node x y depth env.available,
    }

/// One node's box and its children's.
///
/// `display: none` comes first: such a node generates NO box, and neither does its subtree
/// (CSS's own rule -- a hidden element's descendants have no boxes either). That is the one
/// place the box count is not one-per-element, which `layout.mo`'s header states.
#[terminating]
def arrange_node (env : LayoutEnv) (node : StyledNode) (x : F64) (y : F64) (depth : I64)
    (available : F64) : List Box :=
    if generates_no_box env node
    then List.empty
    else
        match StyledNode.text node {
            // A text run generates no BOX of its own: it is drawn by paint from its parent's
            // inline line, and a box per run would make `EngineFrame`'s box count depend on
            // where line breaks fell. The reference stage's "one box per element" is
            // therefore deliberately not preserved for text -- a documented divergence.
            Option.some _ => List.empty,
            Option.none =>
                if is_inline env node
                then inline_box env node x y depth available
                else block_box env node x y depth available,
        }

/// An element box: its border box at `(x, y)`, then its children arranged inside it.
#[terminating]
def block_box (env : LayoutEnv) (node : StyledNode) (x : F64) (y : F64) (depth : I64)
    (available : F64) : List Box :=
    let cs : ComputedStyle := style_of_node env node in
    let margins : Edges := ComputedStyle.margin cs in
    let padding : Edges := ComputedStyle.padding cs in
    let border : Edges := ComputedStyle.border cs in
    // `available` is the CONTAINING BLOCK's content width, threaded from the caller -- not
    // `env.available`, which is only the viewport. Using the viewport here made a nested
    // box ignore its parent's padding, so measure and arrange disagreed below depth 1
    // (`test_a_child_uses_its_parent_s_content_width`).
    let width : F64 := block_width cs available in
    let height : F64 := element_height env node available in
    // The BORDER box starts one margin down/right of the flow position. `Rect` describes
    // the border box, so P5's containment relates two of these directly.
    let bx : F64 := f_add x margins.left in
    let by : F64 := f_add y margins.top in
    let outer_height : F64 := f_sub height (f_add margins.top margins.bottom) in
    let rect : Rect := { x := bx, y := by, width := width, height := outer_height } in
    // Children sit inside the PADDING box, which is the border box inset by the border and
    // then by the padding -- the two `Edges` composed once so the recursion carries numbers.
    let content_x : F64 := f_add bx (f_add border.left padding.left) in
    let content_y : F64 := f_add by (f_add border.top padding.top) in
    let inset : F64 := f_add (f_add border.left border.right) (f_add padding.left padding.right) in
    let content_width : F64 := f_max 0.0 (f_sub width inset) in
    let own : List Box := List.cons (Box.of (node_key_of env node) rect depth) List.empty in
    let kids : List NodeKey := StyledNode.children node in
    let next : I64 := I64.add depth 1i64 in
    List.append own (arrange_children env kids content_x content_y content_width next)

/// An INLINE element's box. It gets a box for its own border/padding box, sized to what its
/// content wants, and its children are arranged inside it the same way a block's are.
///
/// The simplification is that an inline element does not split across lines: v1 puts it on
/// one line or pushes it to the next. S6's inline flow is about TEXT runs, which do wrap.
#[terminating]
def inline_box (env : LayoutEnv) (node : StyledNode) (x : F64) (y : F64) (depth : I64)
    (available : F64) : List Box :=
    let cs : ComputedStyle := style_of_node env node in
    let padding : Edges := ComputedStyle.padding cs in
    let border : Edges := ComputedStyle.border cs in
    let width : F64 := inline_width env node available in
    let height : F64 := element_height env node available in
    let content_x : F64 := f_add x (f_add border.left padding.left) in
    let content_y : F64 := f_add y (f_add border.top padding.top) in
    let inset : F64 := f_add (f_add border.left border.right) (f_add padding.left padding.right) in
    let content_width : F64 := f_max 0.0 (f_sub width inset) in
    let own : List Box :=
        List.cons (Box.of (node_key_of env node) { x := x, y := y, width := width, height := height } depth)
            List.empty in
    let kids : List NodeKey := StyledNode.children node in
    let next : I64 := I64.add depth 1i64 in
    List.append own (arrange_children env kids content_x content_y content_width next)

/// A block's border-box width: its declared width, or the available width minus its
/// horizontal margins.
def block_width (cs : ComputedStyle) (available : F64) : F64 :=
    let declared : CssLength := ComputedStyle.width cs in
    if CssLength.is_auto declared
    then
        let margins : Edges := ComputedStyle.margin cs in
        f_at_least_zero (f_sub (f_sub available margins.left) margins.right)
    else CssLength.px_or declared 0.0

/// The boxes for `children`, stacked from `(x, y)` inside `available` width.
///
/// This is `flow_height`'s fold with the positions materialised instead of summed, and the
/// two must agree on where a line breaks -- they call the same `fits` and the same
/// `LayoutMetrics` questions, which is what keeps measure and arrange one machine.
#[terminating]
def arrange_children (env : LayoutEnv) (children : List NodeKey) (x : F64) (y : F64)
    (available : F64) (depth : I64) : List Box :=
    arrange_flow env children x y available depth List.empty 0.0 0.0

/// The fold, with an accumulator for the boxes built so far (in reverse).
#[terminating]
def arrange_flow (env : LayoutEnv) (children : List NodeKey) (x : F64) (y : F64) (available : F64)
    (depth : I64) (acc : List Box) (line_used : F64) (line_tallest : F64) : List Box :=
    match children {
        List.empty => List.reverse acc,
        List.cons k rest =>
            match node_at env k {
                Option.none => arrange_flow env rest x y available depth acc line_used line_tallest,
                Option.some node =>
                    arrange_item env rest node x y available depth acc line_used line_tallest,
            },
    }

/// One child's boxes, and the accumulated state after it.
///
/// `display: none` is checked FIRST, before the text/element split, and before any position
/// is advanced: a hidden node generates no box and neither does its subtree, and it must not
/// push the inline line either. Skipping it here (rather than only in `arrange_node`) is what
/// makes the CHILD path honour it -- `arrange_flow` reaches this def directly, never through
/// `arrange_node`, which is the bug `test_a_none_child_produces_no_box` caught.
#[terminating]
def arrange_item (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (x : F64) (y : F64)
    (available : F64) (depth : I64) (acc : List Box) (line_used : F64) (line_tallest : F64)
    : List Box :=
    if generates_no_box env node
    then arrange_flow env rest x y available depth acc line_used line_tallest
    else arrange_item_of env rest node x y available depth acc line_used line_tallest

/// The text/element split of the arrange fold.
#[terminating]
def arrange_item_of (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (x : F64) (y : F64)
    (available : F64) (depth : I64) (acc : List Box) (line_used : F64) (line_tallest : F64)
    : List Box :=
    match StyledNode.text node {
        // Text contributes no box; it advances the inline line, which is what positions the
        // NEXT inline item. Paint reads the line from the parent's box.
        Option.some text =>
            let font : F64 := inherited_font_size_at env node in
            let width : F64 := LayoutMetrics.width_of env.metrics text font in
            let line : F64 := LayoutMetrics.height_at env.metrics font in
            if fits env.metrics width available line_used
            then arrange_flow env rest x y available depth acc (f_add line_used width) (f_max line_tallest line)
            else arrange_flow env rest x (f_add y line_tallest) available depth acc width line,
        Option.none =>
            if is_inline env node
            then
                let width : F64 := inline_width env node available in
                let height : F64 := element_height env node available in
                let here : List Box := inline_box env node (f_add x line_used) y depth available in
                if fits env.metrics width available line_used
                then
                    arrange_flow env rest x y available depth (append_rev here acc)
                        (f_add line_used width) (f_max line_tallest height)
                else
                    let wrapped : List Box := inline_box env node x (f_add y line_tallest) depth available in
                    arrange_flow env rest x (f_add y line_tallest) available depth
                        (append_rev wrapped acc) width height
            else
                // A block child starts at the current flow y (any open inline line has
                // already been banked into `y` by the caller of this fold).
                let band_y : F64 := f_add y line_tallest in
                let height : F64 := element_height env node available in
                let here : List Box := block_box env node x band_y depth available in
                arrange_flow env rest x (f_add band_y height) available depth
                    (append_rev here acc) 0.0 0.0,
    }

// ═══ Lookups the solver needs ═══

/// The styled node at arena position `key`, if there is one.
///
/// `Array.get` is one access (O(1) compiled), which is the whole reason `LayoutEnv` holds an
/// `Array` rather than the `List` the styled tree produces.
def node_at (env : LayoutEnv) (key : NodeKey) : Option StyledNode :=
    Array.get env.nodes (NodeKey.index key)

/// A node's computed style, resolved against its inherited font size.
#[terminating]
def style_of_node (env : LayoutEnv) (node : StyledNode) : ComputedStyle :=
    ComputedStyle.of_decls_inheriting (StyledNode.decls node) (inherited_font_size_at env node)

/// The font size `node` resolves to: its own declaration, else its parent's, else the
/// default.
///
/// Recursive over PARENT links, which costs the node's depth rather than the document's
/// size. `option_chain` cannot be used (it would need the parent's `StyledNode`, and this
/// walk only needs a number), and a memo would be a cache in a pure stage.
#[terminating]
def inherited_font_size_at (env : LayoutEnv) (node : StyledNode) : F64 :=
    match StyledNode.parent node {
        Option.none => own_font_size node default_font_size,
        Option.some parent_key =>
            match node_at env parent_key {
                Option.none => own_font_size node default_font_size,
                Option.some parent =>
                    own_font_size node (inherited_font_size_at env parent),
            },
    }

/// `node`'s own font size, resolved against `inherited`.
///
/// `of_decls` rather than `of_decls_inheriting` here would be wrong for an `em`: the whole
/// point is that the base comes from the ancestor chain.
def own_font_size (node : StyledNode) (inherited : F64) : F64 :=
    ComputedStyle.font_size
        (ComputedStyle.of_decls_inheriting (StyledNode.decls node) inherited)

/// Whether `node` is laid out on an inline line.
def is_inline (env : LayoutEnv) (node : StyledNode) : Bool :=
    match ComputedStyle.display (style_of_node env node) {
        CssDisplay.display_inline => Bool.true,
        CssDisplay.display_block => Bool.false,
        CssDisplay.display_none => Bool.false,
    }

/// Whether `node` generates no box at all.
pub def generates_no_box (env : LayoutEnv) (node : StyledNode) : Bool :=
    CssDisplay.is_none (ComputedStyle.display (style_of_node env node))

/// The key `node` is boxed under: its own arena slot.
///
/// `NodeKey.of 0 i` -- arena 0, because the styled tree carries one document's arena and
/// `Box.key` is only ever compared against another box from the same frame (`types.mo`'s
/// `NodeKey` records that a second field for the arena is what makes a mismatch visible, and
/// this stage is single-document).
def node_key_of (env : LayoutEnv) (node : StyledNode) : NodeKey :=
    NodeKey.of 0i64 (StyledNode.index node)

/// Horizontal padding plus border.
def horizontal_edges (padding : Edges) (border : Edges) : F64 :=
    f_add (f_add padding.left padding.right) (f_add border.left border.right)

/// Vertical padding plus border.
def vertical_edges (padding : Edges) (border : Edges) : F64 :=
    f_add (f_add padding.top padding.bottom) (f_add border.top border.bottom)

/// The stages as `Stage.paint` wants them: M3 lays out, nothing paints yet.
pub def paint_nothing (_t : StyledTree) (_boxes : List Box) : List Command :=
    List.empty
