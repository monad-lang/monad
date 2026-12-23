/// The reference stages: each one as trivial as it can be while staying total.
///
/// `plans/products/understory-architecture.md` S6's right-hand column, and the
/// reason S4.3 says the plugin structure is not speculative: every stage has a
/// deliberately trivial counterpart, so differential testing works from M2 rather
/// than after the real implementation is finished.
///
/// | Concern | Reference behaviour (S6) |
/// |---|---|
/// | HTML  | identity |
/// | CSS   | last-declaration-wins, no cascade |
/// | Layout| one box per element at (0,0) |
/// | Paint | empty list |
///
/// The HTML and CSS reference stages are, in M0, the identity function and a
/// constant: there is no parser to be trivial about yet. The stages that already do
/// something real are `layout` -- which walks the document and emits one box per
/// node, the "one box per element at (0,0)" row -- and `paint`, which stays empty
/// because an empty display list is exactly the reference behaviour the plan
/// specifies, and S4.3's "identity paint stage" is what lets layout be tested with
/// no display list at all.
///
/// These are not scaffolding to be deleted. A reference stage survives every
/// milestone: it is the oracle the real stage is diffed against, and S7 requires
/// "an engine assembled with all four reference stages passes the same test
/// suite".
use lib::types {
    Attr, Box, Command, Document, Node, NodeKey, Viewport,
}
use lib::layout {Placed}
use lib::stage {Stage}
use lib::style {StyledNode, StyledTree, StyledTree.of, styled_from_node}
use css::lib {Sheet}
use canopy_layout {Rect}

// ═══ parse: identity ═══

/// The reference parse: the empty document, for any input.
///
/// Not `fn source => source` -- the stage goes from `String` to `Document`, and M0
/// has no parser to be an identity over. A document with no nodes is the identity
/// element of the layout walk below, which is what makes the M0 round-trip gate
/// (S8) meaningful rather than vacuous: it checks that the pipeline COMPOSES, and
/// M1 replaces this with a parser that produces nodes.
pub def Reference.parse (_source : String) : Document :=
    Document.empty

// ═══ style: no cascade ═══

/// The reference style stage: no cascade at all. Every node is styled with an EMPTY
/// declaration set, which is the "no cascade" row reduced to its limit -- not even
/// last-declaration-wins is attempted.
///
/// Deliberately not `style_reference`: that one is the DIFFERENTIAL oracle (it applies
/// every declaration to every node, so it is what a real cascade is diffed against),
/// while this one is the identity element. Keeping both is what lets S7's "an engine
/// assembled with all four reference stages passes the same suite" stay a statement
/// about plumbing rather than about CSS.
///
/// The tree LINKS are real, not empty: this stage's job is to be trivially right about
/// styling, and a tree with no links would make M3's solver produce no children and the
/// assembled reference engine produce one box. `styled_from_node` reads each node once.
pub def Reference.style (_sheets : List Sheet) (d : Document) : StyledTree :=
    StyledTree.of (empty_nodes (Document.nodes d) 0i64)

/// `n` styled nodes from slot `i`, each with no declarations but real tree links.
#[terminating]
def empty_nodes (n : List Node) (i : I64) : List StyledNode :=
    match n {
        List.empty => List.empty,
        List.cons head rest =>
            List.cons (styled_from_node i head) (empty_nodes rest (I64.add i 1i64)),
    }

// ═══ layout: one box per element at (0,0) ═══

/// One box per STYLED node, each at the origin covering the viewport, at depth 0. The
/// reference layout. Styled, not arena: the style stage is the one that decides how many
/// nodes there are to lay out, and a tree with no styled nodes has nothing to box.
///
/// Depth is 0 for every box rather than a computed tree depth, because computing
/// depth means walking parent links and the reference stage's job is to be trivially
/// right, not to be useful. M3's block/inline solver replaces this.
pub def Reference.layout (t : StyledTree) (vp : Viewport) : Placed :=
    let area : Rect :=
        { x := 0.0, y := 0.0, width := Viewport.width vp, height := Viewport.height vp } in
    let boxes : List Box := boxes_for (StyledTree.nodes t) 0i64 area in
    // No runs: the reference stage has no reason to place glyphs (S4.3's "identity"), and
    // emitting them would make it an oracle for something paint does not read.
    { boxes := boxes, runs := List.empty }

/// `nodes` numbered from `i`, each boxed at `area`.
///
/// A numbered walk rather than an indexed map because `std` has no indexed map, and
/// the counter IS the `NodeKey`'s index -- which is what makes the keys line up with
/// the arena's own positions.
#[terminating]
def boxes_for (nodes : List StyledNode) (i : I64) (area : Rect) : List Box :=
    match nodes {
        List.empty => List.empty,
        List.cons _ rest =>
            List.cons (box_at i area) (boxes_for rest (I64.add i 1i64) area),
    }

/// A box for arena slot `index`, at `area`.
///
/// A named builder with a declared return type rather than a bare struct literal in
/// argument position: that is the shape the self-hosted compiler lowers wrongly, and
/// `canopy_layout`'s `mk_item` records the same workaround for the same reason.
def box_at (index : I64) (area : Rect) : Box :=
    Box.of (NodeKey.of 0i64 index) area 0i64

// ═══ paint: the empty display list ═══

/// The reference paint: nothing to draw. S4.3's "identity paint stage", which is
/// what lets layout be tested with no display list at all.
///
/// It takes `Placed` even though it reads neither half, because the seam is one shape: a
/// reference stage that took a narrower input would not be substitutable for the real one, which
/// is the whole point of having it.
pub def Reference.paint (_t : StyledTree) (_placed : Placed) : List Command :=
    List.empty

// ═══ the assembled stage ═══

/// The reference stage set: identity parse, no cascade, one box per node, no paint.
pub def Reference.stage : Stage :=
    Stage.of Reference.parse Reference.style Reference.layout Reference.paint

// ═══ attribute constructors ═══
//
// Here rather than in `types.mo` because an `Attr` is markup, and the thing that
// builds one is markup-adjacent: M1's parser will produce these, and until then the
// reference document builders above are the only producer.

/// An attribute with no value: the boolean-attribute form.
pub def Attr.flag (name : String) : Attr :=
    { name := name, value := Option.none }

/// An attribute with a value.
pub def Attr.of (name : String) (value : String) : Attr :=
    { name := name, value := Option.some value }

/// An attribute's name.
pub def Attr.name (a : Attr) : String := a.name

/// An attribute's value, if it has one.
pub def Attr.value (a : Attr) : Option String := a.value

/// Whether this is a boolean attribute (present, but not `name="value"`).
pub def Attr.is_flag (a : Attr) : Bool :=
    match a.value {
        Option.some _ => Bool.false,
        Option.none => Bool.true,
    }

/// An element node with no children and no parent.
pub def node_leaf (tag : String) (attrs : List Attr) : Node :=
    Node.node_is_element tag attrs List.empty Option.none

/// A text node with no parent.
pub def node_literal (text : String) : Node :=
    Node.node_is_text text Option.none

/// A document root over `children`.
pub def node_container (children : List NodeKey) : Node :=
    Node.node_is_root children
