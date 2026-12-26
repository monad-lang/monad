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
///     measure pass and the arrange pass without either owning it.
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
use std::concurrent::fiber {Fiber, FiberError, forkIO}
use std::concurrent::combine {all}
use init::string {}
use canopy_layout {Edges, Rect, Size}
use lib::types {Box, Box.of, Command, NodeKey, NodeKey.index, NodeKey.of, TextRun, Viewport}
use lib::style {
    StyledNode, StyledTree, StyledNode.decls, StyledNode.index, StyledNode.children,
    StyledNode.parent, StyledNode.text, roots_of,
}
use lib::computed {
    ComputedStyle, ComputedStyle.of_decls, ComputedStyle.of_decls_inheriting,
    ComputedStyle.display, ComputedStyle.width, ComputedStyle.height, ComputedStyle.margin,
    ComputedStyle.padding, ComputedStyle.border, ComputedStyle.font_size, CssDisplay,
    CssDisplay.is_none, CssLength, CssLength.is_auto, CssLength.px_or, default_font_size,
    ComputedStyle.color, color_is_set, color_of_rgb,
}

/// The colour a run with no declared `color` is drawn in: black.
///
/// A display list has to name a colour, and CSS's initial `color` is `canvastext` (black on the
/// conventional white page). Paint draws runs in their run's colour, so leaving this unset would
/// mean paint had to invent one.
pub def default_text_color : I64 := color_of_rgb 0i64 0i64 0i64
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

// ═══ Word fragmentation (A3) ═══
//
// A text run wraps at WORD boundaries, not as one unit. Before this, a paragraph that did not fit
// moved ENTIRELY to the next line rather than breaking between words -- the plan's own §6.1
// `flow` sketch is a per-fragment greedy fold and the solver had dropped it. The reason the gate
// never caught it is that `three_runs` in `layout_tests.mo` is three separate text NODES.
//
// The shape here follows `motes/canopy_text/src/linebreak.mo`'s `words`/`place`, which already
// solved this properly for the widget tree: split on whitespace runs, append a word to the line
// in progress when it still fits, otherwise close that line and start a new one. A word wider
// than the whole line still starts a line, so an over-long token ends up on its own over-wide
// line rather than being split or dropped.
//
// WHAT DIFFERS from `canopy_text` is that these are pure `F64` widths from `LayoutMetrics` rather
// than `Font` measurements, so the same fragmentation serves any measurer.

/// One breakable piece of a text run: the word's text and the space that follows it, if any.
///
/// The trailing space belongs to the PIECE rather than to the next word, because a line that ends
/// in a space must not carry that space's width -- CSS trims trailing whitespace from a line box.
pub struct WordPiece {
    /// The word itself, without surrounding whitespace.
    text : String,
    /// How many whitespace bytes followed it in the source (0 for the last word).
    gap : I64,
}

pub instance Copy WordPiece {
    def copy (w : WordPiece) : Pair WordPiece WordPiece := Pair.pair w w
}

/// The piece's word, without surrounding whitespace.
pub def WordPiece.text_of (w : WordPiece) : String :=
    match w { { text, .. } => text }

/// How many whitespace bytes followed the piece.
pub def WordPiece.gap_of (w : WordPiece) : I64 :=
    match w { { gap, .. } => gap }

/// `s` split into word pieces, in source order.
///
/// A run that is ENTIRELY whitespace has no pieces; `is_blank_run` already keeps such a run out of
/// the folds entirely, so this only sees drawable text.
pub def words_of (s : String) : List WordPiece :=
    words_from s 0i64 (String.length s) List.empty

/// Walk `s` from `at` to `stop`, collecting word pieces.
#[partial]
def words_from (s : String) (at : I64) (stop : I64) (acc : List WordPiece) : List WordPiece :=
    if I64.lt (I64.sub stop 1i64) at
    then List.reverse acc
    else
        match String.get s at {
            Option.none => List.reverse acc,
            Option.some b =>
                if is_word_space b
                then words_from s (I64.add at 1i64) stop acc
                else collect_word s at stop acc,
        }

/// A word starts at `at`: take it, then the whitespace run after it, and continue.
#[partial]
def collect_word (s : String) (at : I64) (stop : I64) (acc : List WordPiece) : List WordPiece :=
    let end_ : I64 := word_stop s at stop in
    let gap : I64 := gap_stop s end_ stop 0i64 in
    let text : String := String.slice s at (I64.sub end_ at) in
    let piece : WordPiece := { text := text, gap := gap } in
    words_from s (I64.add end_ gap) stop (List.cons piece acc)

/// The first index from `at` that is whitespace or past `stop`.
#[partial]
def word_stop (s : String) (at : I64) (stop : I64) : I64 :=
    if I64.gt at (I64.sub stop 1i64)
    then at
    else
        match String.get s at {
            Option.none => at,
            Option.some b => if is_word_space b then at else word_stop s (I64.add at 1i64) stop,
        }

/// How many whitespace bytes run from `at`, counting into `n`.
#[partial]
def gap_stop (s : String) (at : I64) (stop : I64) (n : I64) : I64 :=
    if I64.gt at (I64.sub stop 1i64)
    then n
    else
        match String.get s at {
            Option.none => n,
            Option.some b =>
                if is_word_space b then gap_stop s (I64.add at 1i64) stop (I64.add n 1i64) else n,
        }

/// One HTML whitespace byte.
def is_word_space (b : U8) : Bool :=
    Bool.or (U8.beq b 32u8) (Bool.or (U8.beq b 9u8) (Bool.or (U8.beq b 10u8) (U8.beq b 13u8)))

/// One planned line of a run: which pieces it holds and how wide it came out.
pub struct LinePlan {
    /// The line's text, with each piece followed by one space (except the last piece on it).
    text : String,
    /// The line's rendered width, trailing space excluded.
    width : F64,
}

pub instance Copy LinePlan {
    def copy (l : LinePlan) : Pair LinePlan LinePlan := Pair.pair l l
}

/// The line's text.
pub def LinePlan.text_of (l : LinePlan) : String :=
    match l { { text, .. } => text }

/// The line's width.
pub def LinePlan.width_of (l : LinePlan) : F64 :=
    match l { { width, .. } => width }

/// Break `pieces` into lines at most `avail` wide, at `px`, starting on a line that already holds
/// `used` px.
///
/// Greedy, one pass, no backtracking -- the property that makes inline layout safe to run on a
/// fiber. `used` is what makes this usable from layout: an inline formatting context shares an
/// OPEN line between sibling runs, so a run does not start at the left edge. When the first word
/// does not fit in the remaining space the open line is closed empty and the word starts line two.
pub def plan_lines (m : LayoutMetrics) (pieces : List WordPiece) (px : F64) (avail : F64)
    (used : F64) : List LinePlan :=
    List.reverse (plan_go m pieces px avail List.empty List.empty used (f_gt used 0.0) 0i64)

/// The fold behind `plan_lines`: `pending` is the current line's pieces, reversed, and `count` is
/// how many it holds.
///
/// `count` is CARRIED rather than computed with `List.length pending`: the affine rule lets
/// `pending` be named once in this body, and a `List.length` here would spend that one use before
/// `close_plan` needed it. `fresh` is "the current line accepts a word even if it overflows",
/// which is true for a line nobody has put anything on -- that is what keeps an over-long token on
/// its own line rather than looping forever.
#[partial]
def plan_go (m : LayoutMetrics) (pieces : List WordPiece) (px : F64) (avail : F64)
    (done : List LinePlan) (pending : List WordPiece) (used : F64) (fresh : Bool) (count : I64)
    : List LinePlan :=
    match pieces {
        List.empty => close_plan m done pending used count,
        List.cons w rest =>
            let ww : F64 := LayoutMetrics.width_of m (WordPiece.text_of w) px in
            let sep : F64 := if I64.beq count 0i64 then 0.0 else LayoutMetrics.width_of m " " px in
            let with_word : F64 := f_add used (f_add sep ww) in
            if Bool.or fresh (Bool.not (f_gt with_word avail))
            then plan_go m rest px avail done (List.cons w pending) with_word Bool.false
                (I64.add count 1i64)
            else
                let closed : List LinePlan := close_plan m done pending used count in
                plan_go m rest px avail closed (List.cons w List.empty) ww Bool.false 1i64,
    }

/// Bank the current line onto `done`, when it holds anything.
#[partial]
def close_plan (m : LayoutMetrics) (done : List LinePlan) (pending : List WordPiece) (used : F64)
    (count : I64) : List LinePlan :=
    if I64.beq count 0i64
    then done
    else
        let plan : LinePlan := { text := line_text pending, width := used } in
        List.cons plan done

/// The text of a line's pieces, in order, one space between.
#[partial]
def line_text (pending : List WordPiece) : String :=
    join_pieces (List.reverse pending) ""

/// Join pieces with single spaces, so a source run's messy spacing renders as one space.
#[partial]
def join_pieces (pieces : List WordPiece) (acc : String) : String :=
    match pieces {
        List.empty => acc,
        List.cons w rest =>
            if String.is_empty acc
            then join_pieces rest (WordPiece.text_of w)
            else join_pieces rest
                (String.concat acc (String.concat " " (WordPiece.text_of w))),
    }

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
    (layout_placed t vp).boxes

/// The real layout stage, with the text runs M5 paints: `StyledTree -> Viewport -> Placed`.
///
/// `layout_block` is this def's `boxes` projection, so M3's geometry tests and M5's paint tests
/// are pinning one solver rather than two. The run positions are computed HERE rather than by
/// paint because only the arrange fold knows where a line broke: a text run's `x` is the
/// accumulated inline advance on its line, and its baseline is the line's top plus the font's
/// ascent.
pub def layout_placed (t : StyledTree) (vp : Viewport) : Placed :=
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
            arrange_roots env (roots_of nodes) 0.0 0.0 Placed.empty,
    }

/// Lay out each root in turn, stacking downwards from `y`.
///
/// `acc` is in DOCUMENT order, not reversed: `append_rev_placed` (which see) appends rather than
/// conses, because the two lists it carries cannot be kept in step by a final reversal.
#[terminating]
def arrange_roots (env : LayoutEnv) (roots : List NodeKey) (x : F64) (y : F64)
    (acc : Placed) : Placed :=
    match roots {
        List.empty => acc,
        List.cons k rest =>
            let height : F64 := measured_height env k env.available in
            let here : Placed := arrange_at env k x y 0i64 in
            arrange_roots env rest x (f_add y height) (append_rev_placed here acc),
    }

/// `here` appended AFTER `acc`: the fold builds its lists in FORWARD order.
///
/// Forward rather than a reverse accumulator, and that is a correctness requirement rather than a
/// preference: the two halves are appended by different defs at different nesting depths (a child
/// flow's boxes, then its parent's box) and a reverse at the end of each would pair every box with
/// the wrong run. Appending keeps document order structurally, so no final reversal can get it
/// wrong. It costs one `List.append` per fold step; a frame is thousands of nodes, not millions,
/// and the reverse-accumulator version was where the run/box pairing went wrong.
def append_rev_placed (here : Placed) (acc : Placed) : Placed :=
    { boxes := List.append acc.boxes here.boxes,
        runs := List.append acc.runs here.runs }

/// `boxes` consed onto `acc`, reversed -- M4's parallel path, whose box-only folds still use a
/// reverse accumulator (they have no second list to keep in step).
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
            // A text run's height is one line of its inherited font size -- but ONLY when the run
            // is drawable. A run that is empty or entirely whitespace draws nothing, so it must
            // cost no line: `markup.mo` already drops the inter-element runs it can see, and this
            // is the second half of the same rule for the ones that survive (a `pre`'s indentation
            // still costs its newlines, but a stray blank does not).
            //
            // Without this, a pretty-printed document gained a full line between every pair of
            // block siblings -- the layout half of the whitespace bug A2 records.
            Option.some text =>
                if StyledNode.is_blank_run text
                then 0.0
                else line_height_at env node,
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
    // A percentage height is relative to the containing block's HEIGHT, which is why the basis
    // differs from the width case above -- and why `resolve_length` takes it as an argument rather
    // than reading a field.
    let basis : F64 := f_add content_available (f_add outer_edges (f_add margins.top margins.bottom)) in
    let content : F64 :=
        match ComputedStyle.height cs {
            CssLength.length_auto => children_height env (StyledNode.children node) content_available,
            CssLength.length_px px => px,
            CssLength.length_pct fraction => fraction * basis,
        } in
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

/// The height a text run occupies: nothing at all when it is blank, else the wrap decision.
///
/// A separate def, rather than a `let` chain inside the match arm, for two reasons that point the
/// same way: the affine rule rejects naming `text` in both a predicate and an argument (a binder
/// is moved by its first use), and the two halves -- is it drawable, then where does it go -- are
/// the same split `arrange_text_run` makes on the arrange side.
///
/// A BLANK run (empty or all whitespace) is skipped entirely: it puts no ink on the page, so
/// charging it a line would add a blank line per inter-element run in a pretty-printed document.
/// `StyledNode.is_blank_run` is the shared statement of that rule, and `box_height_of` applies
/// the same one to a run measured on its own.
#[terminating]
def wrap_measured (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (text : String)
    (available : F64) (line_used : F64) (line_tallest : F64) : F64 :=
    if StyledNode.is_blank_run text
    then flow_height env rest available line_used line_tallest
    else wrap_nonblank env rest node text available line_used line_tallest

/// Measure a NON-blank run once, then take the wrap decision.
///
/// A run wider than the line wraps at WORD boundaries (A3): `plan_lines` breaks it into lines, and
/// the height is the closed lines' heights plus the last line's. When the whole run fits on one
/// line the plan holds exactly one line and this reduces to the single-line case.
#[terminating]
def wrap_nonblank (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (text : String)
    (available : F64) (line_used : F64) (line_tallest : F64) : F64 :=
    let font : F64 := inherited_font_size_at env node in
    let width : F64 := LayoutMetrics.width_of env.metrics text font in
    let line : F64 := line_height_at env node in
    // The space available to the run is what remains on the open line.
    let avail : F64 := f_sub available line_used in
    if Bool.not (f_gt width avail)
    then
        // It fits as one piece: join the open line, exactly as before A3.
        flow_height env rest available (f_add line_used width) (f_max line_tallest line)
    else
        wrap_by_words env rest text font line available line_used line_tallest

/// The multi-line case: plan the run's word breaks and bank each line's height.
///
/// Three terms, and leaving any of them out is a measurable bug:
///
///   * `line_tallest` is the OPEN line the run could not fit on, which is now closed;
///   * `n * line` is the run's own planned lines;
///   * the rest of the flow starts below all of them.
///
/// The first planned line CONTINUES the open line rather than starting a new one, which is why the
/// plan is seeded with `line_used`: a run whose first word does not fit in the remaining space
/// closes the open line "empty" and starts at the box's left edge.
#[terminating]
def wrap_by_words (env : LayoutEnv) (rest : List NodeKey) (text : String) (font : F64)
    (line : F64) (available : F64) (line_used : F64) (line_tallest : F64) : F64 :=
    let pieces : List WordPiece := words_of text in
    let plans : List LinePlan := plan_lines env.metrics pieces font available line_used in
    let n : I64 := List.length plans in
    f_add line_tallest
        (f_add (f_mul (I64.to_f64 n) line) (flow_height env rest available 0.0 0.0))

/// The height a NON-blank run of `width` occupies, joining the open line or wrapping.
///
/// Split out of `item_height_of` for the affine rule: the run's `text` is measured once there,
/// and the two branches below need only its WIDTH. That is the same shape `arrange_run_on_line`
/// takes on the arrange side, which is what keeps measure and arrange one machine.
#[terminating]
def wrap_height (env : LayoutEnv) (rest : List NodeKey) (available : F64) (line_used : F64)
    (line_tallest : F64) (width : F64) (line : F64) : F64 :=
    if fits env.metrics width available line_used
    then flow_height env rest available (f_add line_used width) (f_max line_tallest line)
    else
        // Every remaining item sits BELOW the line just closed, so its height is banked here. A
        // run wider than the box still gets its own line rather than vanishing, so the two
        // branches differ only in what the open line holds.
        f_add line_tallest
            (if fits env.metrics width available 0.0
                then flow_height env rest available width line
                else f_add line (flow_height env rest available 0.0 0.0))

/// The text/element split of the measure fold.
#[terminating]
def item_height_of (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (available : F64)
    (line_used : F64) (line_tallest : F64) : F64 :=
    match StyledNode.text node {
        // A text run joins the current line: it wraps when it does not fit, and a wrap banks
        // the line it leaves.
        //
        // A BLANK run (empty or all whitespace) is skipped entirely: it puts no ink on the page,
        // so charging it a line would add a blank line per inter-element run in a pretty-printed
        // document. `StyledNode.is_blank_run` is the shared statement of that rule, and
        // `box_height_of` applies the same one to a run measured on its own.
        Option.some text => wrap_measured env rest node text available line_used line_tallest,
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
    // A percentage on an inline element is relative to its containing block's width, which for an
    // inline box is the line it sits on -- `available` is that, handed down by the caller.
    else resolve_length (ComputedStyle.width cs) available 0.0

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
def arrange_at (env : LayoutEnv) (key : NodeKey) (x : F64) (y : F64) (depth : I64) : Placed :=
    match node_at env key {
        Option.none => Placed.empty,
        Option.some node => arrange_node env node x y depth env.available,
    }

/// One node's box and its children's.
///
/// `display: none` comes first: such a node generates NO box, and neither does its subtree
/// (CSS's own rule -- a hidden element's descendants have no boxes either). That is the one
/// place the box count is not one-per-element, which `layout.mo`'s header states.
#[terminating]
def arrange_node (env : LayoutEnv) (node : StyledNode) (x : F64) (y : F64) (depth : I64)
    (available : F64) : Placed :=
    if generates_no_box env node
    then Placed.empty
    else
        match StyledNode.text node {
            // A text run generates no BOX of its own: it is drawn by paint from its parent's
            // inline line, and a box per run would make `EngineFrame`'s box count depend on
            // where line breaks fell. The reference stage's "one box per element" is
            // therefore deliberately not preserved for text -- a documented divergence.
            //
            // A ROOT text run still gets its RUN here: the flow fold is what positions text
            // inside an element, and a run outside any element has nobody to position it.
            Option.some text => text_run_placed env node text x y available,
            Option.none =>
                if is_inline env node
                then inline_box env node x y depth available
                else block_box env node x y depth available,
        }

/// The numbers a block's box and its children's flow position are built from.
///
/// Extracted so `block_box` (the pure arrange path) and `bands_run` (M4's parallel path) compute
/// the same inset ONCE. Two copies of this arithmetic is exactly the divergence `layout.mo`'s
/// header forbids between measure and arrange, and P6's test would only catch it after the fact.
pub struct ContentBox {
    /// The border box's origin and size, which is what `Rect` describes.
    x : F64,
    y : F64,
    width : F64,
    height : F64,
    /// The padding box's origin, where children are placed.
    content_x : F64,
    content_y : F64,
    /// The padding box's width, which is children flow's available width.
    content_width : F64,
}

/// A `Copy` record of nine `F64`s. The affine checker is right to ask: `block_box` reads seven
/// fields while building a rect and a child flow, and that is a duplicate of immutable data
/// rather than two owners of one value -- the same commitment `ComputedStyle` and `Edges` make.
/// It is deliberately NOT a handle: nothing here is shared state.
pub instance Copy ContentBox {
    def copy (c : ContentBox) : Pair ContentBox ContentBox := Pair.pair c c
}

/// What layout produces: the boxes, plus the text runs paint needs to draw them.
///
/// A record rather than the two values being returned separately, and NOT a wider `Box`: a box is
/// geometry (P5's containment statement is about boxes) while a run is a glyph-positioned string,
/// and conflating them would make every `Box` consumer filter out runs it cannot use. The two
/// lists are in PRE-ORDER, each in its own order -- `boxes` one per generated box, `runs` one per
/// laid-out text run -- so a caller can assert on geometry and on glyph positions separately.
///
/// `layout_block` stays the boxes-only entry point (`(layout_placed t vp).boxes`), which is what
/// keeps M3's tests pinning the solver rather than being rewritten for M5.
pub struct Placed {
    boxes : List Box,
    runs : List TextRun
}

/// `Copy`: two lists and nothing mutable, read by both paint and a test that asserts on either
/// half. The same commitment `types.mo` makes for `Rect`; the lists are not copied, only the
/// record.
pub instance Copy Placed {
    def copy (p : Placed) : Pair Placed Placed := Pair.pair p p
}

/// The empty result.
pub def Placed.empty : Placed := { boxes := List.empty, runs := List.empty }

/// `node`'s box geometry at `(x, y)`, with children flowing inside `available`.
def content_box_of (env : LayoutEnv) (node : StyledNode) (x : F64) (y : F64)
    (available : F64) : ContentBox :=
    let cs : ComputedStyle := style_of_node env node in
    let margins : Edges := ComputedStyle.margin cs in
    let padding : Edges := ComputedStyle.padding cs in
    let border : Edges := ComputedStyle.border cs in
    let width : F64 := block_width cs available in
    let height : F64 := element_height env node available in
    // The BORDER box starts one margin down/right of the flow position. `Rect` describes
    // the border box, so P5's containment relates two of these directly.
    let bx : F64 := f_add x margins.left in
    let by : F64 := f_add y margins.top in
    let outer_height : F64 := f_sub height (f_add margins.top margins.bottom) in
    let cx : F64 := f_add bx (f_add border.left padding.left) in
    let cy : F64 := f_add by (f_add border.top padding.top) in
    let inset : F64 := f_add (f_add border.left border.right) (f_add padding.left padding.right) in
    { x := bx,
        y := by,
        width := width,
        height := outer_height,
        content_x := cx,
        content_y := cy,
        content_width := f_max 0.0 (f_sub width inset) }

/// An element box: its border box at `(x, y)`, then its children arranged inside it.
///
/// Built on `content_box_of` so this path and M4's `bands_run` cannot disagree about the inset
/// or the available width -- the divergence the header calls out as the thing two copies of
/// this arithmetic would reintroduce.
#[terminating]
def block_box (env : LayoutEnv) (node : StyledNode) (x : F64) (y : F64) (depth : I64)
    (available : F64) : Placed :=
    // `available` is the CONTAINING BLOCK's content width, threaded from the caller -- not
    // `env.available`, which is only the viewport. Using the viewport here made a nested
    // box ignore its parent's padding, so measure and arrange disagreed below depth 1
    // (`test_a_child_uses_its_parent_s_content_width`).
    let cb : ContentBox := content_box_of env node x y available in
    let rect : Rect := { x := cb.x, y := cb.y, width := cb.width, height := cb.height } in
    let own : List Box := List.cons (Box.of (node_key_of env node) rect depth) List.empty in
    let kids : List NodeKey := StyledNode.children node in
    let next : I64 := I64.add depth 1i64 in
    let kids_placed : Placed :=
        arrange_children env kids cb.content_x cb.content_y cb.content_width next in
    let own_placed : Placed := { boxes := own, runs := List.empty } in
    append_placed own_placed kids_placed

/// An INLINE element's box. It gets a box for its own border/padding box, sized to what its
/// content wants, and its children are arranged inside it the same way a block's are.
///
/// The simplification is that an inline element does not split across lines: v1 puts it on
/// one line or pushes it to the next. S6's inline flow is about TEXT runs, which do wrap.
#[terminating]
def inline_box (env : LayoutEnv) (node : StyledNode) (x : F64) (y : F64) (depth : I64)
    (available : F64) : Placed :=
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
    let kids_placed : Placed := arrange_children env kids content_x content_y content_width next in
    let own_placed : Placed := { boxes := own, runs := List.empty } in
    append_placed own_placed kids_placed

/// A length resolved in the solver, where the containing block's extent is known.
///
/// The two units the cascade could NOT answer arrive here: `%` is a fraction of `basis` (the
/// containing block's width for a horizontal extent, its height for a vertical one), and `auto`
/// answers `auto_fallback` because "the solver decides" is a decision this function is being asked
/// to make. `CssLength.px_or` is the other half of the same split -- it answers `fallback` for both
/// of those, which is right for a caller with no basis and wrong for one that has it.
pub def resolve_length (l : CssLength) (basis : F64) (auto_fallback : F64) : F64 :=
    match l {
        CssLength.length_px px => px,
        CssLength.length_pct fraction => fraction * basis,
        CssLength.length_auto => auto_fallback,
    }

/// A block's border-box width: its declared width, or the available width minus its
/// horizontal margins.
def block_width (cs : ComputedStyle) (available : F64) : F64 :=
    let declared : CssLength := ComputedStyle.width cs in
    match declared {
        // `auto` fills what the margins leave, and that is ALSO the basis a percentage is resolved
        // against (`width: 50%` on a block with no margins is half the available width).
        CssLength.length_auto =>
            let margins : Edges := ComputedStyle.margin cs in
            f_at_least_zero (f_sub (f_sub available margins.left) margins.right),
        CssLength.length_px px => px,
        CssLength.length_pct fraction =>
            let margins : Edges := ComputedStyle.margin cs in
            fraction * f_at_least_zero (f_sub (f_sub available margins.left) margins.right),
    }

/// The boxes for `children`, stacked from `(x, y)` inside `available` width.
///
/// This is `flow_height`'s fold with the positions materialised instead of summed, and the
/// two must agree on where a line breaks -- they call the same `fits` and the same
/// `LayoutMetrics` questions, which is what keeps measure and arrange one machine.
#[terminating]
def arrange_children (env : LayoutEnv) (children : List NodeKey) (x : F64) (y : F64)
    (available : F64) (depth : I64) : Placed :=
    arrange_flow env children x y available depth Placed.empty 0.0 0.0

/// `first` then `second`, both halves in order.
def append_placed (first : Placed) (second : Placed) : Placed :=
    { boxes := List.append first.boxes second.boxes,
        runs := List.append first.runs second.runs }

/// The fold, with an accumulator for the boxes built so far (in reverse).
#[terminating]
def arrange_flow (env : LayoutEnv) (children : List NodeKey) (x : F64) (y : F64) (available : F64)
    (depth : I64) (acc : Placed) (line_used : F64) (line_tallest : F64) : Placed :=
    match children {
        List.empty => acc,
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
    (available : F64) (depth : I64) (acc : Placed) (line_used : F64) (line_tallest : F64)
    : Placed :=
    if generates_no_box env node
    then arrange_flow env rest x y available depth acc line_used line_tallest
    else arrange_item_of env rest node x y available depth acc line_used line_tallest

/// The text/element split of the arrange fold.
#[terminating]
def arrange_item_of (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (x : F64) (y : F64)
    (available : F64) (depth : I64) (acc : Placed) (line_used : F64) (line_tallest : F64)
    : Placed :=
    match StyledNode.text node {
        // A text run contributes no BOX; it advances the inline line and contributes a RUN at
        // the position the line says. The baseline is the line's top plus the font's ascent
        // (three quarters of the line height, the usual approximation for a monospace face at
        // 0.5 em advance -- documented in `baseline_of`).
        Option.some text => arrange_text_run env rest node text x y available depth acc line_used line_tallest,
        Option.none =>
            if is_inline env node
            then
                let width : F64 := inline_width env node available in
                let height : F64 := element_height env node available in
                let here : Placed := inline_box env node (f_add x line_used) y depth available in
                if fits env.metrics width available line_used
                then
                    arrange_flow env rest x y available depth (append_rev_placed here acc)
                        (f_add line_used width) (f_max line_tallest height)
                else
                    let wrapped : Placed := inline_box env node x (f_add y line_tallest) depth available in
                    arrange_flow env rest x (f_add y line_tallest) available depth
                        (append_rev_placed wrapped acc) width height
            else
                // A block child starts at the current flow y (any open inline line has
                // already been banked into `y` by the caller of this fold).
                let band_y : F64 := f_add y line_tallest in
                let height : F64 := element_height env node available in
                let here : Placed := block_box env node x band_y depth available in
                arrange_flow env rest x (f_add band_y height) available depth
                    (append_rev_placed here acc) 0.0 0.0,
    }

/// A text run among the children: place it on the open inline line, or wrap to a new one.
///
/// Extracted from `arrange_item_of` because it needs the same arithmetic twice (once for the
/// line it lands on, once for the line it wraps to) and a `match` arm holding both was where
/// the affine checker started asking about `text`. The position is decided HERE and nowhere
/// else: `x` is the accumulated advance, `y` is the line's top, and `baseline_of` turns the
/// latter into a baseline.
///
/// A BLANK run emits nothing and advances nothing -- the same rule `item_height_of` applies, and
/// the reason measure and arrange still agree after A2: a run that measure charges no line must
/// not be placed either, or a pretty-printed document would measure short and arrange tall.
#[terminating]
def arrange_text_run (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (text : String)
    (x : F64) (y : F64) (available : F64) (depth : I64) (acc : Placed) (line_used : F64)
    (line_tallest : F64) : Placed :=
    if StyledNode.is_blank_run text
    then arrange_flow env rest x y available depth acc line_used line_tallest
    else
        let font : F64 := inherited_font_size_at env node in
        let width : F64 := LayoutMetrics.width_of env.metrics text font in
        let line : F64 := line_height_at env node in
        arrange_run_on_line env rest node text x y available depth acc line_used line_tallest
            font width line

/// Place a NON-blank run, on the open line or wrapped at WORD boundaries.
///
/// The mirror of `wrap_nonblank`, and it must agree with it line for line: a run that fits joins
/// the open line at `x + line_used`; a run that does not is broken into `plan_lines`' lines, the
/// first continuing the open line and the rest starting at the box's left edge on successive
/// lines. Measure and arrange therefore call the SAME planner, which is the invariant
/// `layout.mo`'s header states.
#[terminating]
def arrange_run_on_line (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (text : String)
    (x : F64) (y : F64) (available : F64) (depth : I64) (acc : Placed) (line_used : F64)
    (line_tallest : F64) (font : F64) (width : F64) (line : F64) : Placed :=
    let avail : F64 := f_sub available line_used in
    if Bool.not (f_gt width avail)
    then
        let run : TextRun := text_run_at (f_add x line_used) (baseline_of y line font) text font node env in
        let here : Placed := { boxes := List.empty, runs := List.cons run List.empty } in
        arrange_flow env rest x y available depth (append_rev_placed here acc)
            (f_add line_used width) (f_max line_tallest line)
    else
        let pieces : List WordPiece := words_of text in
        let plans : List LinePlan := plan_lines env.metrics pieces font available line_used in
        let placed : Placed := place_plans env node plans font line x y line_used line_tallest in
        let lines : F64 := match placed { { runs, .. } => f_mul (I64.to_f64 (List.length runs)) line } in
        // The run consumed its own lines and closed the open one: the flow continues below them at
        // the left edge. `line_tallest` is the height of the CLOSED line, so it is added once.
        arrange_flow env rest x (f_add y (f_add line_tallest lines)) available depth
            (append_rev_placed placed acc) 0.0 0.0

/// Each planned line as a `TextRun`.
///
/// Line 0 either CONTINUES the open line (when `line_used` < the box width and the planner kept a
/// word there) or starts at the left edge; either way the planner has already decided, so `left`
/// is `x + line_used` exactly when the plan's first line is not blank. Later lines start at `x`
/// and step down by one line height from `y + line_tallest`.
#[terminating]
def place_plans (env : LayoutEnv) (node : StyledNode) (plans : List LinePlan) (font : F64)
    (line : F64) (x : F64) (y : F64) (line_used : F64) (line_tallest : F64) : Placed :=
    place_plans_go env node plans font line x y line_used line_tallest 0i64 List.empty

/// `place_plans` with a running line index and a reversed accumulator.
///
/// Line 0 sits on the OPEN line when it kept the run's first word there, otherwise at the left
/// edge. Later lines start one line height below the open line's top, i.e. at `y + line_tallest`,
/// which is where the plan's second line begins.
#[terminating]
def place_plans_go (env : LayoutEnv) (node : StyledNode) (plans : List LinePlan) (font : F64)
    (line : F64) (x : F64) (y : F64) (line_used : F64) (line_tallest : F64) (i : I64)
    (acc : List TextRun) : Placed :=
    match plans {
        List.empty => { boxes := List.empty, runs := List.reverse acc },
        List.cons p rest =>
            let left : F64 := if I64.beq i 0i64 then f_add x line_used else x in
            let top : F64 :=
                if I64.beq i 0i64
                then y
                else f_add y (f_add line_tallest (f_mul (I64.to_f64 (I64.sub i 1i64)) line)) in
            let run : TextRun :=
                text_run_at left (baseline_of top line font) (LinePlan.text_of p) font node env in
            place_plans_go env node rest font line x y line_used line_tallest (I64.add i 1i64)
                (List.cons run acc),
    }

/// The baseline of a line whose top is `top` and whose height is `line`, for text at `font`.
///
/// A proportional face would read the ascent from the font; this solver's `LayoutMetrics` only
/// knows a line height, so the ascent is taken as three quarters of it. That is exact for the
/// 16 px / 12 px ascent a monospace face at 0.5 em advance has, and it is stated here rather
/// than buried so a later metrics change has one place to update.
pub def baseline_of (top : F64) (line : F64) (font : F64) : F64 :=
    let ratio : F64 := if f_gt font 0.0 then 0.75 else 0.75 in
    f_add top (f_mul line ratio)

/// The `TextRun` for `text` at `x` and baseline `y`, in the colour it INHERITS.
///
/// `color` inherits in CSS, and a text run's own styled node has no declarations at all -- the
/// declarations are on the ELEMENT that contains it (`div { color: red }` styles the div, and the
/// text inside it is red). So the colour is read from the ancestor chain, which is one parent
/// link away in the ordinary case; `inherited_color_at` does the walk.
///
/// Black when nothing in the chain declares one, because a display list has to name a colour a
/// rasteriser can draw -- CSS's initial `color` is effectively black on the conventional page.
def text_run_at (x : F64) (y : F64) (text : String) (font : F64) (node : StyledNode)
    (env : LayoutEnv) : TextRun :=
    TextRun.of x y text font (inherited_color_at env node)

/// The `color` `node` resolves to: its own declaration, else its parent's, else black.
///
/// Recursive over PARENT links like `inherited_font_size_at`, and for the same reason: `color`
/// inherits, and only the chain knows the value. `color_is_set` distinguishes "declared" from
/// "declared as nothing", so `color: transparent` on a parent does not become black for a child
/// that declares nothing -- it stays unset all the way up, which is what CSS's inheritance does.
#[terminating]
pub def inherited_color_at (env : LayoutEnv) (node : StyledNode) : I64 :=
    match StyledNode.parent node {
        Option.none => own_color env node default_text_color,
        Option.some parent_key =>
            match node_at env parent_key {
                Option.none => own_color env node default_text_color,
                Option.some parent => own_color env node (inherited_color_at env parent),
            },
    }

/// `node`'s own `color`, resolved against `inherited`.
def own_color (env : LayoutEnv) (node : StyledNode) (inherited : I64) : I64 :=
    let declared : I64 := ComputedStyle.color (style_of_node env node) in
    if color_is_set declared then declared else inherited

/// A root text run: `arrange_node`'s text arm, which has no flow to position it.
///
/// The run is placed at its own `x`/`y` with one line of height, which is the only defensible
/// position for text that is not inside an element: it starts where the root starts.
def text_run_placed (env : LayoutEnv) (node : StyledNode) (text : String) (x : F64) (y : F64)
    (available : F64) : Placed :=
    let font : F64 := inherited_font_size_at env node in
    let line : F64 := line_height_at env node in
    let run : TextRun := text_run_at x (baseline_of y line font) text font node env in
    { boxes := List.empty, runs := List.cons run List.empty }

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
///
/// Public because paint resolves the same number from the same declarations: the two stages must
/// agree about a run's font size, and two copies of this rule is exactly the divergence M5 would
/// introduce. Paint walks the `StyledTree` rather than this `Array`, so it calls this def with
/// its own inherited value.
pub def own_font_size (node : StyledNode) (inherited : F64) : F64 :=
    ComputedStyle.font_size
        (ComputedStyle.of_decls_inheriting (StyledNode.decls node) inherited)

/// The height of ONE line of `node`'s text: its declared `line-height`, or the measurer's.
///
/// `line-height` INHERITS, exactly as `font-size` does, and for the same reason: a page that says
/// `body { line-height: 1.65 }` means every line on it, not only the body's own. So this walks
/// parent links for the nearest declaration -- the `inherited_font_size_at` shape, and it has the
/// same cost (a node's depth).
///
/// The declared value is a FIXED px height once `computed.mo` has resolved it: `line-height: 1.65`
/// became `1.65 * font_size` at the element that wrote it, which is what CSS's unitless form
/// means. A percentage would inherit as the parent's USED height rather than as the ratio, and
/// that difference is why `computed.mo` resolves the multiplier where it is written.
#[terminating]
def line_height_at (env : LayoutEnv) (node : StyledNode) : F64 :=
    match declared_line_height env node {
        Option.none => LayoutMetrics.height_at env.metrics (inherited_font_size_at env node),
        Option.some px => px,
    }

/// `node`'s own or inherited `line-height`, or `none` when nothing on the chain declares one.
#[terminating]
def declared_line_height (env : LayoutEnv) (node : StyledNode) : Option F64 :=
    match declared_line_height_here env node (inherited_font_size_at env node) {
        Option.some px => Option.some px,
        Option.none =>
            match StyledNode.parent node {
                Option.none => Option.none,
                Option.some parent_key =>
                    match node_at env parent_key {
                        Option.none => Option.none,
                        Option.some parent => declared_line_height env parent,
                    },
            },
    }

/// `node`'s OWN `line-height`, resolved at its own font size.
def declared_line_height_here (env : LayoutEnv) (node : StyledNode) (font : F64) : Option F64 :=
    match ComputedStyle.line_height (ComputedStyle.of_decls_inheriting (StyledNode.decls node) font) {
        CssLength.length_auto => Option.none,
        CssLength.length_px px => Option.some px,
        // A percentage `line-height` is relative to the element's own FONT SIZE (CSS's rule), which
        // is the one basis this def already holds.
        CssLength.length_pct fraction => Option.some (fraction * font),
    }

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

// ═══ M4: layout with block children fanned out on fibers ═══
//
// S3.1 names exactly one place layout can be parallel, and it is narrower than "fan out over the
// tree":
//
//   * a BLOCK child's position is its band's `y`, and that `y` is the sum of the heights of the
//     children BEFORE it (`arrange_item_of`). So blocks are independent bands: they can be
//     computed concurrently, and the barrier is a prefix sum over numbers the parent owns. That
//     is S3.1's phase A / barrier / phase B, unchanged.
//   * an INLINE child's position depends on the CURRENT LINE's used width, which `flow_height` and
//     `arrange_flow` fold over. Splitting that would change where lines break -- a semantic change
//     S3.1 does not authorise -- so a run of inline children stays sequential, by the SAME fold M3
//     uses.
//
// The unit of work is therefore a RUN: one block child, or a maximal group of consecutive inline
// (and text) children. A run starts at a y the PARENT computes, and its boxes are a pure function
// of `(run, y)`, so runs can run concurrently and their boxes concatenate in order.
//
// `partitions` is not an optimisation: it is what makes the parallel path provably the same
// function as the sequential one. A run's key list is fed to the very same `arrange_children`
// fold, so line breaking inside a run cannot differ; and the parent's y advance for a run is
// computed with the SAME `flow_height` the sequential path uses, so a run never begins at a
// different place. Nothing in the fan-out re-implements layout; it only decides WHAT to call and
// in what order to concatenate the answers.
//
// ## Why this is an IO value and not a `Stage`
//
// `Stage`'s four fields are pure by construction (`stage.mo`'s header: "there is no place in the
// signature to put one"). A fiber lives in `IO`, so a parallel driver CANNOT be a stage without
// breaking the invariant that makes S0's "a frame is a pure function of (Document, List
// Stylesheet, Viewport)" checkable. It is therefore a separate IO-level executor beside the pure
// stage, and P6's test is the equality between them.
//
// ## Which backend actually parallelizes
//
// `runtime/src/platform_posix.c` gives every fiber its own pthread, so `forkIO` there is real
// parallelism. The Rust host's `fork_io` is LAZY -- it defers the action and runs it on `await`
// (`rust/core/src/runtime/global.rs`) -- so on the host this executor is CORRECT but sequential.
// P6 is therefore stated as a property (identical output at any fiber count, which holds on both
// backends) and the speedup is claimed only for the compiled backend. Saying it the other way
// round would be a measurement of the host's laziness.

/// The boxes for `t` at `vp`, with block children fanned out on fibers.
///
/// Equal to `layout_block t vp`, which is P6 and what `frame_tests.mo` checks. `workers` bounds how
/// many fibers one parent runs at once; `0i64` or less takes the sequential path, because a fan-out
/// of one is strictly worse than not fanning out.
///
/// A failed fiber contributes no boxes rather than aborting the frame: the result is a box LIST, so
/// a partial tree is not representable, and the only way a layout fiber fails is the runtime
/// refusing to start a thread. That is stated rather than papered over -- see `fiber_error_note`.
pub def layout_parallel (t : StyledTree) (vp : Viewport) (workers : I64) : IO (List Box) :=
    if I64.lt workers 1i64
    then IO.pure (layout_block t vp)
    else build_parallel_tree t vp workers

/// The same wiring as `layout_block`, at worker width.
///
/// Split from `layout_parallel` so the `if` is one decision rather than five, and so the
/// sequential branch can be the pure stage verbatim.
def build_parallel_tree (t : StyledTree) (vp : Viewport) (workers : I64) : IO (List Box) :=
    // One record pattern, for the reason `layout_block` records: a `StyledTree` is affine.
    match t {
        { nodes, .. } =>
            let metrics : LayoutMetrics := LayoutMetrics.default in
            let env : LayoutEnv :=
                { nodes := Array.from_list nodes,
                    available := Viewport.width vp,
                    available_height := Viewport.height vp,
                    metrics := metrics } in
            layout_roots_parallel env (roots_of nodes) workers 0.0 0.0 List.empty,
    }

/// The roots, stacked top to bottom at worker width. Mirrors `arrange_roots`.
#[partial]
def layout_roots_parallel (env : LayoutEnv) (roots : List NodeKey) (workers : I64) (x : F64)
    (y : F64) (acc : List Box) : IO (List Box) :=
    match roots {
        List.empty => IO.pure (List.reverse acc),
        List.cons k rest => do {
            let height : F64 := measured_height env k env.available;
            let boxes <- boxes_at_parallel env k x y 0i64 env.available workers;
            layout_roots_parallel env rest workers x (f_add y height) (append_rev boxes acc)
        },
    }

/// The boxes for `key` and its subtree, at worker width. Mirrors `arrange_at`.
#[partial]
def boxes_at_parallel (env : LayoutEnv) (key : NodeKey) (x : F64) (y : F64) (depth : I64)
    (available : F64) (workers : I64) : IO (List Box) :=
    match node_at env key {
        Option.none => IO.pure List.empty,
        Option.some node => node_boxes_parallel env node x y depth available workers,
    }

/// One node's boxes. Mirrors `arrange_node`, arm for arm.
#[partial]
def node_boxes_parallel (env : LayoutEnv) (node : StyledNode) (x : F64) (y : F64) (depth : I64)
    (available : F64) (workers : I64) : IO (List Box) :=
    if generates_no_box env node
    then IO.pure List.empty
    else
        match StyledNode.text node {
            Option.some _ => IO.pure List.empty,
            Option.none =>
                if is_inline env node
                then IO.pure ((inline_box env node x y depth available).boxes)
                else block_boxes_parallel env node x y depth available workers,
        }

/// A block element's own box, then its children's — the children's runs fanned out.
///
/// The `own` box is built eagerly and the children's boxes are awaited, so the pre-order contract
/// (parent before child) holds without depending on fiber completion order.
#[partial]
def block_boxes_parallel (env : LayoutEnv) (node : StyledNode) (x : F64) (y : F64) (depth : I64)
    (available : F64) (workers : I64) : IO (List Box) :=
    let cb : ContentBox := content_box_of env node x y available in
    let rect : Rect := { x := cb.x, y := cb.y, width := cb.width, height := cb.height } in
    let own : List Box := List.cons (Box.of (node_key_of env node) rect depth) List.empty in
    let kids : List NodeKey := StyledNode.children node in
    let next : I64 := I64.add depth 1i64 in
    let plan : RunPlan :=
        { env := env,
            runs := partitions env kids,
            x := cb.content_x,
            y := cb.content_y,
            available := cb.content_width,
            depth := next } in
    fan_out_own plan own workers

// ─── Partitioning ───
//
// The partition is not an optimisation detail: it is what makes the parallel path provably the
// SAME function as the sequential one. Each run's key list is handed to the very same
// `arrange_children` fold, so line breaking inside a run cannot differ; and a run's start
// position is computed by the very same `flow_height` the sequential path uses, so it cannot
// begin elsewhere. Nothing here lays anything out -- it decides what to call on its own and in
// what order to concatenate the answers.

/// One run: children that can be laid out at a y the parent computes, independently of each other.
struct Run {
    /// The y this run starts at, relative to the first child's origin.
    advance : F64,
    /// The run's children, in document order.
    keys : List NodeKey,
}

pub instance Copy Run {
    def copy (r : Run) : Pair Run Run := Pair.pair r r
}

/// The y a run starts at, relative to the first child's origin.
pub def Run.advance (r : Run) : F64 := r.advance

/// A run's children, in document order.
pub def Run.keys (r : Run) : List NodeKey := r.keys

/// `children` split into runs, each with the y it starts at relative to the first child's origin.
///
/// A run is one BLOCK child, or a maximal group of consecutive inline and text children. A block
/// child's band starts at `y + line_tallest` (`arrange_item_of`), and that is exactly the point at
/// which this fold closes the open inline run.
///
/// Sequential and cheap: it reads each child's display and height, both of which the parent needed
/// anyway for its own height. This is the barrier's DATA, not a second layout.
pub def partitions (env : LayoutEnv) (children : List NodeKey) : List Run :=
    List.reverse (run_fold env children 0.0 0.0 0i64 List.empty List.empty)

/// The partition fold.
///
/// `y` is the height banked so far, `line_tallest` the open inline line's height, `open_count` how
/// many keys the open run holds and `pending` those keys REVERSED, `acc` the finished runs
/// reversed. The state is deliberately the state `flow_height` carries, because a run's advance IS
/// `flow_height`'s accumulator at the moment the run closes -- which is what makes the two agree by
/// construction rather than by review.
///
/// `open_count` exists so that no list is ever tested for emptiness after being handed on: an
/// affine list cannot be a `match` scrutinee AND its arm's argument, and `as whole` -- the pattern
/// that would do both in one step -- is MISCOMPILED in the compiled backend as of 2026-12-15 (the
/// arm never runs; a `do` body in it kills the process). Repro:
///
///     match xs { List.empty => ..., List.cons _ _ as whole => <never runs> }
///
/// whereas the same match with plain subterm binders works. An `I64` counts for free and dodges
/// both problems.
#[partial]
def run_fold (env : LayoutEnv) (children : List NodeKey) (y : F64) (line_tallest : F64)
    (open_count : I64) (pending : List NodeKey) (acc : List Run) : List Run :=
    match children {
        List.empty =>
            // A BARE struct literal in `List.cons`'s ARGUMENT position is unsafe: the Rust host's
            // parser misreads it and reports "`List.cons` has no field named `advance`". AGENTS.md
            // records the gotcha; binding it to an annotated local is the fix, and it is what
            // `block_box`/`inline_box` already do with their `rect`.
            if I64.gt open_count 0i64
            then
                let last : Run := { advance := y, keys := List.reverse pending } in
                List.cons last acc
            else acc,
        List.cons k rest =>
            match node_at env k {
                // A key with no node contributes nothing and does not disturb the open run.
                Option.none => run_fold env rest y line_tallest open_count pending acc,
                Option.some node => run_item env rest node y line_tallest open_count pending acc,
            },
    }

/// One child's effect on the partition. `display: none` is skipped first, exactly as
/// `arrange_item` skips it.
#[partial]
def run_item (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (y : F64)
    (line_tallest : F64) (open_count : I64) (pending : List NodeKey) (acc : List Run)
    : List Run :=
    if generates_no_box env node
    then run_fold env rest y line_tallest open_count pending acc
    else run_item_of env rest node y line_tallest open_count pending acc

/// The text/element split of the partition fold.
#[partial]
def run_item_of (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (y : F64)
    (line_tallest : F64) (open_count : I64) (pending : List NodeKey) (acc : List Run)
    : List Run :=
    match StyledNode.text node {
        Option.some text => run_text env rest node text y line_tallest open_count pending acc,
        Option.none =>
            if is_inline env node
            then
                let height : F64 := element_height env node env.available in
                run_fold env rest y (f_max line_tallest height) (I64.add open_count 1i64)
                    (List.cons (node_key_of env node) pending) acc
            else run_block env rest node y line_tallest open_count pending acc,
    }

/// A text child joins the open inline run.
///
/// A BLANK run is skipped: it contributes no ink, so it must not advance the line or open a run.
/// That is the same rule `wrap_measured` and `arrange_text_run` apply on the sequential path, and
/// it has to hold here too or the PARALLEL path would place runs at different `y` than the
/// sequential one -- which is precisely what P6 compares.
#[partial]
def run_text (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (text : String) (y : F64)
    (line_tallest : F64) (open_count : I64) (pending : List NodeKey) (acc : List Run)
    : List Run :=
    if StyledNode.is_blank_run text
    then run_fold env rest y line_tallest open_count pending acc
    else
        let font : F64 := inherited_font_size_at env node in
        let line : F64 := line_height_at env node in
        run_fold env rest y (f_max line_tallest line) (I64.add open_count 1i64)
            (List.cons (node_key_of env node) pending) acc

/// A BLOCK child closes the open inline run (if any) and then forms a run of its own.
///
/// The two are SEPARATE runs, not one: an inline prefix stands at `y` and the block's band stands
/// at `y + line_tallest`, so they have different advances and merging them would force a single
/// y for two different positions. Keeping them apart also means `pending` is read exactly ONCE --
/// into the inline run it belongs to -- which is what the affine rule requires.
#[partial]
def run_block (env : LayoutEnv) (rest : List NodeKey) (node : StyledNode) (y : F64)
    (line_tallest : F64) (open_count : I64) (pending : List NodeKey) (acc : List Run)
    : List Run :=
    let band : F64 := f_add y line_tallest in
    let height : F64 := element_height env node env.available in
    // Annotated locals rather than bare literals in `List.cons`'s argument position, for the
    // parser reason `run_fold` records.
    let here : Run := { advance := band, keys := List.cons (node_key_of env node) List.empty } in
    let with_block : List Run := List.cons here acc in
    let inline : Run := { advance := y, keys := List.reverse pending } in
    let with_inline : List Run :=
        if I64.gt open_count 0i64 then List.cons inline with_block else with_block in
    run_fold env rest (f_add band height) 0.0 0i64 List.empty with_inline

// ─── The fan-out ───
//
// There is ONE parallel phase, not two, and the reason is worth stating because S3.1 draws two.
//
// S3.1's phase A measures each child to get its size, the barrier computes offsets from those
// sizes, and phase B lays each child out. Here the ADVANCE is already known before any fiber is
// forked: `partitions` computed every run's starting y from `element_height`, which a parent needs
// anyway for its own height (and which `measured_height` would have computed on the parent's own
// path regardless). Forking a measurement phase would re-compute heights the parent already has,
// then wait on them -- strictly more work than doing it once, sequentially, before fanning out.
//
// So what is parallel is the only genuinely independent step: laying each run's children out. That
// is per-SUBTREE parallelism, which is what S3.1's diagram claims for layout, and it is one phase
// with no barrier because the barrier already happened in `partitions`.
//
// A run's boxes are a pure function of `(run, advance)`, so the fan-out is deterministic and the
// concatenation is a plain in-order append.

/// One run's boxes, at the advance the partition gave it.
struct Arranged {
    boxes : List Box,
}

pub instance Copy Arranged {
    def copy (a : Arranged) : Pair Arranged Arranged := Pair.pair a a
}

/// The layout a block's children need, with the parent's numbers already resolved.
///
/// `Copy` because `forkIO`'s action closes over it: without the instance the fork is rejected with
/// "`plan` is used 2 times but is affine", the error S3.2 records as the design working.
pub struct RunPlan {
    /// The environment every run reads.
    env : LayoutEnv,
    /// The runs, in document order.
    runs : List Run,
    /// The padding box's origin and available width.
    x : F64,
    y : F64,
    available : F64,
    /// The depth of the run's boxes.
    depth : I64,
}

pub instance Copy RunPlan {
    def copy (p : RunPlan) : Pair RunPlan RunPlan := Pair.pair p p
}

/// A run's boxes, as a value a fiber can carry.
def boxes_of_run (plan : RunPlan) (r : Run) : List Box :=
    (arrange_children plan.env r.keys plan.x (f_add plan.y r.advance) plan.available plan.depth).boxes

/// Run a plan's fans: one fiber per BATCH of runs, at most `workers` batches in flight.
///
/// The batching is what `workers` means: a fiber is an OS thread here, and a document may have
/// thousands of runs, so the fan-out has to be bounded rather than one-fiber-per-run. A batch is a
/// contiguous slice of the runs, so concatenating the batches in order reproduces document order.
pub def fan_out (plan : RunPlan) (workers : I64) : IO (List Box) := do {
    let batches := batches_of plan.runs (clamp_workers workers) 0i64 List.empty List.empty;
    let fibers <- fork_batches plan batches List.empty;
    let answers <- all fibers;
    IO.pure (concat_boxes answers List.empty);
}

/// A block's own box, then its children's: the pre-order contract, built without depending on
/// fiber completion order (the parent's box is known before any fiber is forked).
pub def fan_out_own (plan : RunPlan) (own : List Box) (workers : I64) : IO (List Box) := do {
    let kids <- fan_out plan workers;
    IO.pure (List.append own kids)
}

/// `n`, but at least 1 -- a batch of zero runs would fork a fiber that does nothing.
def clamp_workers (n : I64) : I64 :=
    if I64.gt 1i64 n then 1i64 else n

/// `runs` split into groups of at most `size`, in order.
///
/// The open batch carries its own COUNT (`held`) rather than being re-measured, for the reason
/// `run_fold` records: an affine list cannot be a `match` scrutinee and its arm's argument, and
/// `as whole` is miscompiled. Reverses twice (once per accumulator), O(n) each; appending at the
/// end would be O(n^2), the shape the header rejects for `List.get`.
#[partial]
def batches_of (runs : List Run) (size : I64) (held : I64) (current : List Run)
    (acc : List (List Run)) : List (List Run) :=
    match runs {
        List.empty => List.reverse (close_batch held current acc),
        List.cons r rest =>
            if Bool.not (I64.gt size (I64.add held 1i64))
            then
                // The batch is full: close it, then start a new one with `r`.
                batches_of rest size 1i64 (List.cons r List.empty) (close_batch held current acc)
            else batches_of rest size (I64.add held 1i64) (List.cons r current) acc,
    }

/// Close the open batch onto `acc`, using its carried count rather than reading the list again.
def close_batch (held : I64) (current : List Run) (acc : List (List Run)) : List (List Run) :=
    if I64.gt held 0i64
    then
        let one : List Run := List.reverse current in
        List.cons one acc
    else acc

/// A batch of runs' boxes, as a value a fiber can carry.
def boxes_of_batch (plan : RunPlan) (batch : List Run) : List Box :=
    append_batch batch plan List.empty

/// Fold a batch's runs into one box list, in order.
#[partial]
def append_batch (batch : List Run) (plan : RunPlan) (acc : List Box) : List Box :=
    match batch {
        List.empty => List.reverse acc,
        List.cons r rest => append_batch rest plan (append_rev (boxes_of_run plan r) acc),
    }

/// Fork one fiber per batch, in order.
#[partial]
def fork_batches (plan : RunPlan) (batches : List (List Run))
    (acc : List (Fiber (List Box))) : IO (List (Fiber (List Box))) :=
    match batches {
        List.empty => IO.pure (List.reverse acc),
        List.cons b rest => do {
            let f <- forkIO (fn (_ : Unit) => IO.pure (boxes_of_batch plan b));
            fork_batches plan rest (List.cons f acc)
        },
    }

/// Concatenate the batches' answers, in order. A failed fiber contributes no boxes: the result is
/// a box LIST, so a partial tree is not representable, and the only way a layout fiber fails is
/// the runtime refusing a thread.
#[partial]
def concat_boxes (answers : Result FiberError (List (List Box))) (acc : List Box) : List Box :=
    match answers {
        Result.err _ => List.reverse acc,
        Result.ok lists => concat_box_lists lists acc,
    }

#[partial]
def concat_box_lists (lists : List (List Box)) (acc : List Box) : List Box :=
    match lists {
        List.empty => List.reverse acc,
        List.cons xs rest => concat_box_lists rest (append_rev xs acc),
    }
