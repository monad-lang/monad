// The M0 gate: the types, the stage seam, and the identity pipeline round-trip.
//
// `plans/products/understory-architecture.md` S8's M0 row -- "Types check; identity
// pipeline round-trips" -- spelled as tests rather than as a claim, plus the two
// structural properties M0 is the only cheap place to pin:
//
//   * `frame` is a function of its three arguments ALONE. S0's invariant, tested by
//     running the same pipeline twice and comparing (`EngineFrame` has a `BEq` instance
//     precisely so this is `==` and not a hand-written field walk).
//   * A stage can be replaced without touching the others, and the driver threads
//     each stage's output into the next. S4.3's composition claim; S7's "replacing
//     `paint` with the identity stage type-checks and passes the layout tests".
//
// TWO THINGS THIS FILE MEASURES ABOUT THE LANGUAGE, both worth knowing before M4:
//
//   1. **A `EngineFrame` and a `Document` are affine, so a test cannot reuse one binding.**
//      `let f := frame ... in Bool.and (box_count f) (command_count f)` is rejected
//      ("`f` : EngineFrame is used 2 times but is affine"), and so is feeding one `Document`
//      to two `frame` calls. That is S1.1's design working exactly as described -- a
//      frame is produced once and consumed once -- but it has a consequence the plan
//      should record: **P6 ("run `frame` at 1/2/4/8 fibers and compare with `==`")
//      cannot be written as one `Document` fed to two runs.** Each run needs its own
//      document (as below: `doc_of n` is pure, so calling it twice yields two equal
//      values), or the document must be rebuilt through `Shared` per run. Recorded
//      in the plan's gap log rather than worked around silently.
//   2. **One assertion per test** is therefore not a style choice but a consequence:
//      a test that asks two questions about one value needs two values.
//
// Float comparisons are exact (`F64.beq`, which is what `BEq Rect` uses). The values
// below are exactly representable, so an exact answer exists and a tolerance would
// only hide a bug -- the same reasoning `canopy_layout`'s golden tests record.
use lib::types {
    Attr, Box, Command, Document, EngineFrame, Node, NodeKey, Stylesheet, Viewport,
}
use lib::style {StyledTree}
use lib::layout {Placed}
use lib::stage {
    Stage, Stage.identity, Stage.frame, Stage.with_layout, Stage.with_paint,
}
use lib::reference {
    Reference.layout, Reference.parse, Reference.paint, Reference.stage, Reference.style,
    Attr.flag, Attr.of, Attr.is_flag, node_container, node_leaf, node_literal,
}
use css::lib {CssDecl, CssDecl.plain, Component, Component.ident, Item, Item.rule, Rule, Rule.one, Sheet, Sheet.of}
use canopy_layout {Rect}
use std::list {}

// ═══ Helpers ═══

def vp : Viewport := Viewport.of 800.0 600.0

def no_sheets : List Sheet := List.empty

/// `p { color: red }`, built with the value model rather than parsed.
///
/// The style stage takes PARSED sheets (`stage.mo` says why), but this file must not pull
/// `Css.parse` into `understory`'s test program: doing so surfaces an existing whole-program
/// elaboration failure inside `css`'s own at-rule reader (`at_rule_shape` cannot resolve its
/// `{ .. }` patterns when the module is loaded from another mote). Building the `Sheet` by hand
/// keeps this file about the STAGE, and `motes/css`'s own suite is where the parser is tested.
def one_sheet : List Sheet :=
    List.cons color_sheet List.empty

/// The hand-built form of `p { color: red }`.
def color_sheet : Sheet :=
    Sheet.of (List.cons (Item.rule color_rule) List.empty)

/// `p { color: red }`.
def color_rule : Rule :=
    Rule.one "p" (List.cons (CssDecl.plain "color" (List.cons (Component.ident "red") List.empty))
        List.empty)

/// A document with `n` nodes: a root, then `n - 1` leaves under it.
///
/// Pure and cheap, which matters: the affine rule means a test that wants two equal
/// documents calls this twice rather than sharing one binding (see the header).
def doc_of (n : I64) : Document :=
    if I64.beq n 0i64 then Document.empty
    else
        let kids : List NodeKey := key_list 1i64 (I64.sub n 1i64) in
        let leaves : List Node := leaf_nodes 1i64 (I64.sub n 1i64) in
        let nodes : List Node := List.cons (node_container kids) leaves in
        let roots : List NodeKey := List.cons (NodeKey.of 0i64 0i64) List.empty in
        Document.of_roots nodes roots 1i64

/// Keys `[from, from + count)`. `count < 1` is empty: `I64` has `lt`/`gt` and no `le`.
#[terminating]
def key_list (from : I64) (count : I64) : List NodeKey :=
    if I64.lt count 1i64 then List.empty
    else List.cons (NodeKey.of 0i64 from) (key_list (I64.add from 1i64) (I64.sub count 1i64))

/// `count` leaf nodes. The index is not carried in the node, so the whole list is the
/// same value repeated -- which is all the reference layout reads.
#[terminating]
def leaf_nodes (from : I64) (count : I64) : List Node :=
    if I64.lt count 1i64 then List.empty
    else List.cons (node_leaf "div" List.empty) (leaf_nodes (I64.add from 1i64) (I64.sub count 1i64))

/// A box's geometry equals `x, y, w, h`, field by field.
def rect_is (b : Box) (x : F64) (y : F64) (w : F64) (h : F64) : Bool :=
    let r : Rect := Box.rect b in
    Bool.and (F64.beq r.x x)
        (Bool.and (F64.beq r.y y) (Bool.and (F64.beq r.width w) (F64.beq r.height h)))

/// Every box in `boxes` is at `x, y, w, h`.
#[terminating]
def all_boxes_at (boxes : List Box) (x : F64) (y : F64) (w : F64) (h : F64) : Bool :=
    match boxes {
        List.empty => Bool.true,
        List.cons b rest =>
            if rect_is b x y w h then all_boxes_at rest x y w h else Bool.false,
    }

// ═══ 1. The pipeline round-trips (S8 M0 gate) ═══

#[test]
def test_the_identity_pipeline_produces_an_empty_frame : Bool :=
    // Nothing in, nothing out -- and specifically a `EngineFrame`, not a crash. The
    // identity parse returns `Document.empty`, so layout has no nodes to box and
    // paint has no boxes to draw. One comparison rather than two counts, because a
    // `EngineFrame` is affine (see the header).
    Stage.frame Stage.identity Document.empty no_sheets vp == EngineFrame.empty

#[test]
def test_the_reference_pipeline_boxes_every_node : Bool :=
    // The "one box per element at (0,0)" row: `n` nodes in, `n` boxes out.
    I64.beq (EngineFrame.box_count (Stage.frame Reference.stage (doc_of 5i64) no_sheets vp)) 5i64

#[test]
def test_the_reference_layout_puts_every_box_at_the_origin_sized_to_the_viewport : Bool :=
    // Layout takes a styled tree (that is S0's pipeline), so the document is styled first.
    // `Reference.style` boxes one node per arena slot with no declarations, which is exactly
    // what the reference layout then walks.
    // `.boxes` on a local rather than on the call: a def result read for a FIELD is the shape
    // this checker lowers wrongly (S9 gap 16), so the record is bound first.
    let placed : Placed := Reference.layout (Reference.style no_sheets (doc_of 3i64)) vp in
    all_boxes_at placed.boxes 0.0 0.0 800.0 600.0

#[test]
def test_the_reference_paint_draws_nothing : Bool :=
    // S4.3's "identity paint stage": an empty display list is what lets layout be
    // tested with no display list at all.
    I64.beq (EngineFrame.command_count (Stage.frame Reference.stage (doc_of 3i64) no_sheets vp)) 0i64

#[test]
def test_an_empty_document_has_no_boxes_and_no_commands : Bool :=
    Stage.frame Reference.stage Document.empty no_sheets vp == EngineFrame.empty

// ═══ 2. `frame` is pure: same in, same out (S0) ═══

#[test]
def test_framing_equal_documents_gives_equal_frames : Bool :=
    // The test `EngineFrame`'s `BEq` instance exists for. If this ever fails, a stage
    // acquired hidden state, which is S0's invariant broken rather than a typo.
    //
    // The two documents are built by two `doc_of` calls, not by one shared binding:
    // a `Document` is affine, so the P6 shape ("same input, two runs") is spelled as
    // two EQUAL inputs. This is the honest form of the test given the affine rule,
    // and the plan's gap log records that P6's literal wording is not writable.
    Stage.frame Reference.stage (doc_of 4i64) no_sheets vp
        == Stage.frame Reference.stage (doc_of 4i64) no_sheets vp

#[test]
def test_the_stylesheets_do_not_change_the_reference_frame : Bool :=
    // `Reference.style` ignores its sheet list BY DESIGN (no cascade until M2), so
    // the frame must be identical with and without a sheet. This pins the reference
    // behaviour rather than an accident: M2's differential test compares against
    // exactly this.
    Stage.frame Reference.stage (doc_of 3i64) no_sheets vp
        == Stage.frame Reference.stage (doc_of 3i64) one_sheet vp

#[test]
def test_the_viewport_sizes_the_reference_boxes : Bool :=
    // A bigger viewport must move the boxes, or `layout` is not reading its second
    // argument at all.
    Bool.not
        (Stage.frame Reference.stage (doc_of 2i64) no_sheets (Viewport.of 100.0 50.0)
            == Stage.frame Reference.stage (doc_of 2i64) no_sheets (Viewport.of 800.0 600.0))

// ═══ 3. Composition: a stage is replaceable (S4.3, S7) ═══

#[test]
def test_replacing_paint_keeps_the_layout : Bool :=
    // S7's composition gate, literally: "replacing `paint` with the identity stage
    // type-checks and passes the layout tests". The layout half of the frame is
    // untouched; the display-list half changes (the next test pins that).
    EngineFrame.layout (Stage.frame Reference.stage (doc_of 4i64) no_sheets vp)
        == EngineFrame.layout (Stage.frame (paint_one_clip) (doc_of 4i64) no_sheets vp)

#[test]
def test_replacing_paint_changes_the_display_list : Bool :=
    I64.beq (EngineFrame.command_count (Stage.frame (paint_one_clip) (doc_of 4i64) no_sheets vp)) 1i64

/// The reference stage with its `paint` replaced by one that emits a single command.
/// A named def with a declared return type rather than an inline lambda so both
/// composition tests share one replacement.
def paint_one_clip : Stage :=
    Stage.with_paint Reference.stage
        (fn (_t : StyledTree) (_placed : Placed) =>
            List.cons Command.cmd_pop_clip List.empty)

#[test]
def test_replacing_layout_keeps_the_paint_stage : Bool :=
    // A layout stage that boxes nothing, so the paint stage sees an empty list. The
    // frame is empty, which is what says the replacement took effect.
    let swapped : Stage := Stage.with_layout Reference.stage
        (fn (_t : StyledTree) (_vp : Viewport) => Placed.empty) in
    Stage.frame swapped (doc_of 4i64) no_sheets vp == EngineFrame.empty

// ═══ 4. The driver threads each stage's output into the next ═══

#[test]
def test_the_driver_threads_parse_s_output_into_layout : Bool :=
    // Order is observed rather than asserted about: `parse` hands back a document
    // that `layout` must see, so a layout stage that boxes one box per node only
    // produces boxes if it received what parse returned. If the driver wired style
    // *after* layout, or dropped a result, the count would be 0.
    let staged : Stage := Stage.of
        (fn (_source : String) => doc_of 3i64)
        Reference.style
        Reference.layout
        Reference.paint in
    I64.beq (EngineFrame.box_count (Stage.frame staged (Stage.parse staged "ignored") no_sheets vp)) 3i64

#[test]
def test_a_document_reports_the_nodes_it_was_built_with : Bool :=
    // The arena is the identity M0 hands between stages, so its accessors are worth
    // pinning: a `Document` built by hand must report what was put in it.
    I64.beq (List.length (Document.nodes (doc_of 3i64))) 3i64

#[test]
def test_a_document_reports_the_roots_it_was_given : Bool :=
    I64.beq (List.length (Document.roots (doc_of 3i64))) 1i64

// ═══ 5. The value types' own contract ═══

#[test]
def test_a_node_key_compares_by_both_fields : Bool :=
    Bool.and (NodeKey.same (NodeKey.of 0i64 1i64) (NodeKey.of 0i64 1i64))
        (Bool.and (Bool.not (NodeKey.same (NodeKey.of 0i64 1i64) (NodeKey.of 1i64 1i64)))
            (Bool.not (NodeKey.same (NodeKey.of 0i64 1i64) (NodeKey.of 0i64 2i64))))

#[test]
def test_the_viewport_defaults_to_a_device_ratio_of_one : Bool :=
    F64.beq (Viewport.dpr (Viewport.of 100.0 100.0)) 1.0

#[test]
def test_a_boolean_attribute_is_not_a_key_value_pair : Bool :=
    // The `List`-of-attrs representation only earns its keep if the distinction
    // survives, which is the reason `Html.Attr` splits them too.
    let disabled : Attr := Attr.flag "disabled" in
    let labelled : Attr := Attr.of "id" "main" in
    Bool.and (Attr.is_flag disabled) (Bool.not (Attr.is_flag labelled))

#[test]
def test_a_box_compares_by_depth_as_well_as_geometry : Bool :=
    // `EngineFrame`'s equality dispatches through this, so a difference in any field must
    // be visible. Depth in particular is the field a reordering bug would change.
    Bool.not
        (Box.of (NodeKey.of 0i64 0i64) (unit_rect) 0i64
            == Box.of (NodeKey.of 0i64 0i64) (unit_rect) 1i64)

/// An arbitrary rect the two boxes above share, so the only difference between them
/// is the depth.
def unit_rect : Rect := { x := 1.0, y := 2.0, width := 3.0, height := 4.0 }

#[test]
def test_a_box_with_equal_fields_compares_equal : Bool :=
    // The other half of the pair above: without this, an instance that always
    // returned `false` would pass the inequality test.
    Box.of (NodeKey.of 0i64 0i64) (unit_rect) 0i64
        == Box.of (NodeKey.of 0i64 0i64) (unit_rect) 0i64

#[test]
def test_a_text_node_is_a_node : Bool :=
    // The markup vocabulary M1 will produce has three shapes; M0 only needs them to
    // be constructible. Field patterns rather than four positional wildcards, which
    // the style ratchet counts (AGENTS.md rule 2).
    match node_literal "hello" {
        Node.node_is_text { .. } => Bool.true,
        Node.node_is_element { .. } => Bool.false,
        Node.node_is_root { .. } => Bool.false,
    }
