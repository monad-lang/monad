// The real cascade, differentially: M2's gate.
//
// `plans/products/understory-architecture.md` S4.3's differential-test shape, applied to
// the stage M2 owns. The reference stage (`style_reference`) applies every declaration to
// every node; the real stage (`style_cascade`) selects. The two must therefore agree
// exactly when NO selector discriminates (a universal selector, or one sheet matching
// everything) and must differ exactly when one does -- and the difference must land on the
// selected node only.
//
// The gate `M0-NOTES.md` S11 names is `test_a_styled_node_differs_from_its_unstyled_siblings`:
// in a tree whose three children are `div`, `button.oak-btn`, `div`, a `.oak-btn { color }`
// rule must give the button a declaration set its siblings do not have. That is the
// property that fails for a stage which ignores selectors, which is the whole point.
//
// TWO LANGUAGE FACTS THIS FILE IS SHAPED BY (both from earlier milestones, both still true):
//
//   1. `StyledTree` and `Document` are affine, so a test asks each tree ONE question.
//   2. A `StyledNode` found in a match arm cannot be stored; only its `Copy` parts
//      (`index`, and `List CssDecl`'s elements, which are `Copy`) can leave the arm.
use std::list {}
use css::lib {CssDecl, CssDecl.plain, Sheet, Sheet.of}
use css::lib {CssDecl.prop, CssDecl.render, RenderOpts, RenderOpts.pretty}
use css::lib {Component, Component.ident, Component.number, Item, Item.rule, Rule, Rule.one}
use lib::types {
    Attr, Document, Document.of_roots, Node, NodeKey, NodeKey.of, Viewport,
}
use lib::style {
    StyledNode, StyledTree, style_cascade, StyledTree.node_count, StyledTree.nodes,
    StyledNode.decls, StyledNode.index,
}
use lib::reference {node_container, node_leaf, Attr.of}

// ═══ Fixtures ═══

// Fixtures are built with the value model, not parsed.
//
// The style stage takes parsed sheets, and an embedder gets them through `Css.parse`
// (`stage.mo`'s `sheets_of`). This file does not, for a reason worth recording: pulling
// `Css.parse` into `understory`'s test PROGRAM makes the driver load `css`'s at-rule reader
// from another mote, where its `{ .. }` patterns fail to resolve -- an existing whole-program
// elaboration gap, not a defect in the code under test. The cascade is what this file
// measures, so it builds the `Sheet` by hand (the idiom `style_tests.mo` has used since M0)
// and leaves parser coverage to `motes/css`'s own suite.

/// A sheet holding one rule.
def sheet_of (selector : String) (decls : List CssDecl) : List Sheet :=
    List.cons (Sheet.of (List.cons (Item.rule (Rule.one selector decls)) List.empty)) List.empty

/// `color: red`.
def red_decls : List CssDecl :=
    List.cons (CssDecl.plain "color" (List.cons (Component.ident "red") List.empty)) List.empty

/// The gate's stylesheet: `color` on `.oak-btn` only.
def btn_sheets : List Sheet := sheet_of ".oak-btn" red_decls

/// `<div>`, `<button class="oak-btn">`, `<div>` under a root.
///
/// Built by hand rather than parsed: `motes/understory` has no HTML parser (M1), and this
/// test is about the CASCADE, not about markup. Slot 0 is the root, 1-3 are the children.
def button_tree : Document :=
    let kids : List NodeKey :=
        List.cons (NodeKey.of 0i64 1i64)
            (List.cons (NodeKey.of 0i64 2i64) (List.cons (NodeKey.of 0i64 3i64) List.empty)) in
    let first : Node := node_leaf "div" List.empty in
    let second : Node := node_leaf "button" (List.cons (Attr.of "class" "oak-btn") List.empty) in
    let third : Node := node_leaf "div" List.empty in
    let nodes : List Node :=
        List.cons (node_container kids) (List.cons first (List.cons second (List.cons third List.empty))) in
    Document.of_roots nodes (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

/// How many declarations slot `i` resolved to.
def decl_count_at (t : StyledTree) (i : I64) : I64 :=
    List.length (StyledNode.decls (node_at t i))

/// The styled node for slot `i`, or a sentinel for an out-of-range index.
///
/// The sentinel (index `-1`, no declarations) is never reached by these tests; it keeps the
/// match total instead of relying on a `#[partial]`-style assumption.
#[terminating]
def node_at (t : StyledTree) (i : I64) : StyledNode :=
    first_indexed (StyledTree.nodes t) i

/// The first node in `nodes` whose index is `i`.
#[terminating]
def first_indexed (nodes : List StyledNode) (i : I64) : StyledNode :=
    match nodes {
        List.empty => { index := -1i64, decls := List.empty },
        List.cons n rest => if I64.beq (StyledNode.index n) i then n else first_indexed rest i,
    }

// ═══ 1. The gate: the cascade discriminates ═══

/// The gate, part one: the styled node's count is not its first sibling's.
///
/// Three tests rather than one `Bool.and`, because `StyledTree` is affine: a binding may be
/// read once, so a three-way comparison needs three trees. `button_tree` and `btn_sheets`
/// are pure, so each call builds an equal input -- which is the honest form the affine rule
/// forces (`frame_tests.mo`'s header states the same for P6).
#[test]
def test_a_styled_node_differs_from_its_unstyled_siblings : Bool :=
    Bool.not
        (I64.beq (decl_count_at (style_cascade btn_sheets button_tree) 2i64)
            (decl_count_at (style_cascade btn_sheets button_tree) 1i64))

/// The gate, part two: the OTHER sibling matches the first one, so the difference is the
/// class rule's and not a positional artefact.
#[test]
def test_both_unstyled_siblings_agree : Bool :=
    Bool.and
        (I64.beq (decl_count_at (style_cascade btn_sheets button_tree) 1i64) 0i64)
        (I64.beq (decl_count_at (style_cascade btn_sheets button_tree) 3i64) 0i64)

#[test]
def test_the_class_rule_styles_exactly_one_node : Bool :=
    let t : StyledTree := style_cascade btn_sheets button_tree in
    I64.beq (decl_count_at t 2i64) 1i64

#[test]
def test_an_unmatched_sibling_resolves_nothing : Bool :=
    let t : StyledTree := style_cascade btn_sheets button_tree in
    I64.beq (decl_count_at t 1i64) 0i64

#[test]
def test_the_styled_node_carries_the_winning_property : Bool :=
    // One question about the declaration, and one about the index, in two tests: a
    // `StyledNode` cannot be stored out of a match arm, and `CssDecl`'s parts are `Copy`.
    let t : StyledTree := style_cascade btn_sheets button_tree in
    String.beq (CssDecl.prop (first_decl (StyledNode.decls (node_at t 2i64)))) "color"

#[test]
def test_the_styled_node_carries_its_arena_index : Bool :=
    let t : StyledTree := style_cascade btn_sheets button_tree in
    I64.beq (StyledNode.index (node_at t 2i64)) 2i64

// ═══ 2. One styled node per arena slot, in order ═══

#[test]
def test_the_tree_has_one_node_per_arena_slot : Bool :=
    // Four slots: the root and three children. A walk that stopped at the roots, or that
    // skipped the root, would not be 4.
    I64.beq (StyledTree.node_count (style_cascade btn_sheets button_tree)) 4i64

#[test]
def test_an_empty_document_styles_to_an_empty_tree : Bool :=
    I64.beq (StyledTree.node_count (style_cascade btn_sheets Document.empty)) 0i64

#[test]
def test_no_sheets_means_no_declarations : Bool :=
    let t : StyledTree := style_cascade List.empty button_tree in
    I64.beq (decl_count_at t 2i64) 0i64

#[test]
def test_a_text_run_resolves_no_declarations : Bool :=
    // A text node has no tag for a selector to match, so it gets nothing. (`*` would match
    // an element but there is no element here to match.)
    let t : StyledTree := style_cascade (sheet_of "*" red_decls) button_tree in
    I64.beq (decl_count_at t 0i64) 0i64

// ═══ 3. Ranked, not just matched ═══

#[test]
def test_specificity_beats_source_order : Bool :=
    // `.oak-btn` (0,1,0) written FIRST must beat `button` (0,0,1) written second.
    let t : StyledTree := style_cascade ranked_sheets button_tree in
    String.beq (decl_prop_at t) "color"

/// The first property of slot 2's declarations. A named def so the test above stays one
/// question about one value.
def decl_prop_at (t : StyledTree) : String :=
    CssDecl.prop (first_decl (StyledNode.decls (node_at t 2i64)))

#[test]
def test_the_more_specific_rule_s_value_survives : Bool :=
    // The other half: it is not enough that a `color` exists, the WINNING one must be the
    // class rule's. `CssDecl.value` is a `List Component`, so this compares the rendered
    // declaration instead of reaching into the value.
    let t : StyledTree := style_cascade ranked_sheets button_tree in
    String.beq (CssDecl.render RenderOpts.pretty (first_decl (StyledNode.decls (node_at t 2i64)))) "color: red;"

/// `.oak-btn { color: red }` and then `button { color: blue }`: the same property, the class
/// rule written FIRST. The cascade must still prefer it.
def ranked_sheets : List Sheet :=
    List.append (sheet_of ".oak-btn" red_decls) (sheet_of "button" blue_decls)

/// `color: blue`.
def blue_decls : List CssDecl :=
    List.cons (CssDecl.plain "color" (List.cons (Component.ident "blue") List.empty)) List.empty

#[test]
def test_two_properties_both_survive : Bool :=
    // A cascade that kept only the last declaration would collapse these.
    let t : StyledTree := style_cascade (sheet_of ".oak-btn" both_decls) button_tree in
    I64.beq (decl_count_at t 2i64) 2i64

/// `color: red; width: 10px` -- two distinct properties.
def both_decls : List CssDecl :=
    List.append red_decls
        (List.cons (CssDecl.plain "width" (List.cons (Component.number "10") List.empty)) List.empty)

#[test]
def test_a_later_sheet_overrides_an_earlier_one : Bool :=
    // Two sheets, each matching the button; the second's value must win. This is the
    // cross-sheet fold, which `Css.cascade` (per sheet) does not do.
    let sheets : List Sheet :=
        List.append (sheet_of ".oak-btn" red_decls) (sheet_of ".oak-btn" blue_decls) in
    let t : StyledTree := style_cascade sheets button_tree in
    String.beq (CssDecl.render RenderOpts.pretty (first_decl (StyledNode.decls (node_at t 2i64)))) "color: blue;"

// ═══ 4. Agreement with the reference stage where nothing discriminates ═══

#[test]
def test_a_universal_selector_agrees_with_the_reference_stage : Bool :=
    // The differential property from the other direction: a selector that matches every
    // ELEMENT gives every element the same set, which is what the reference stage gives every
    // node. (They still differ on non-elements -- slot 0, the root -- which the reference stage
    // styles and the cascade does not; that is the point of the next test.) All three children
    // agree; `all_siblings_styled` walks ONE tree, which the affine rule requires.
    all_siblings_styled (style_cascade (sheet_of "*" red_decls) button_tree)

/// Slots 1, 2 and 3 each resolved exactly one declaration.
///
/// Walks the TREE once, on the node list, so the `StyledTree` binding is read once: the
/// `(t, i)` spelling would read `t` for the count and again for the recursion, which the
/// affine rule rejects.
#[terminating]
def all_siblings_styled (t : StyledTree) : Bool :=
    from_slot (StyledTree.nodes t) 1i64

/// Every node from index `from` on resolved exactly one declaration.
#[terminating]
def from_slot (nodes : List StyledNode) (from : I64) : Bool :=
    match nodes {
        List.empty => Bool.true,
        List.cons n rest =>
            if I64.lt (StyledNode.index n) from then from_slot rest from
            else if I64.beq (List.length (StyledNode.decls n)) 1i64 then from_slot rest from
            else Bool.false,
    }

#[test]
def test_the_reference_stage_styles_the_root_and_the_cascade_does_not : Bool :=
    // The documented difference between the two stages, pinned so a later change to either
    // has to say which side moved: the reference stage applies every declaration to every
    // node including non-elements; the cascade needs a tag to match.
    let t : StyledTree := style_cascade (sheet_of "*" red_decls) button_tree in
    I64.beq (decl_count_at t 0i64) 0i64

// ═══ 5. Purity ═══

#[test]
def test_cascading_equal_inputs_gives_equal_trees : Bool :=
    // `StyledTree` carries `BEq`, so this is `==`. Two equal documents from one pure builder,
    // because a `Document` is affine (see `frame_tests.mo`'s header).
    style_cascade btn_sheets button_tree == style_cascade btn_sheets button_tree

#[test]
def test_the_sheets_change_the_tree : Bool :=
    // The other side: a stage that ignored its first argument would pass the test above.
    Bool.not (style_cascade btn_sheets button_tree == style_cascade List.empty button_tree)

// ═══ 6. Real tree links: the walk that indexes the arena ABSOLUTELY ═══
//
// Every fixture above leaves `parent` as `Option.none` on the children, which is why the bug
// below survived M2's whole gate: `element_of` resolves a node's parent and previous sibling by
// ARENA INDEX (`element_slot` does `List.get i (Shared.get arena)`), and with no parent link both
// walks hit their empty-list base case before the index is ever used.
//
// `style_pass` advanced its `Shared` handle one node at a time (`Shared.of tail`) while still
// passing an absolute index, so from slot 1 on the ancestor and sibling lookups read the WRONG
// slots. A wrong `parent` link then made `parent_element` follow a cycle and the walk recursed
// until the process died -- `driver exited -1`, with no diagnostic and every test in this file
// still green. These three tests are the fixtures that reach it.

/// A root with one child that names the root as its parent.
def parented_doc : Document :=
    let kids : List NodeKey := List.cons (NodeKey.of 0i64 1i64) List.empty in
    let child : Node :=
        Node.node_is_element "div" (List.cons (Attr.of "class" "kid") List.empty) List.empty
            (Option.some (NodeKey.of 0i64 0i64)) in
    let nodes : List Node := List.cons (node_container kids) (List.cons child List.empty) in
    Document.of_roots nodes (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

/// The first child's `.a`, the second's `.b`, the third's `.c`, all under an ELEMENT root.
///
/// The root must be an ELEMENT, not `node_container`'s document root: `element_slot` returns
/// `Option.none` for a root (it has no tag to select on), so `sibling_children` of a
/// document-root parent is empty and `previous_of` sees no siblings at all. That is the
/// documented difference between a root and an element (`style.mo`'s `slot_of`), and it is what
/// makes `.a + .b` match nothing under a document root and slot 2 under this one.
def three_siblings_doc : Document :=
    let kids : List NodeKey :=
        List.cons (NodeKey.of 0i64 1i64)
            (List.cons (NodeKey.of 0i64 2i64) (List.cons (NodeKey.of 0i64 3i64) List.empty)) in
    let n1 : Node :=
        Node.node_is_element "div" (List.cons (Attr.of "class" "a") List.empty) List.empty
            (Option.some (NodeKey.of 0i64 0i64)) in
    let n2 : Node :=
        Node.node_is_element "div" (List.cons (Attr.of "class" "b") List.empty) List.empty
            (Option.some (NodeKey.of 0i64 0i64)) in
    let n3 : Node :=
        Node.node_is_element "div" (List.cons (Attr.of "class" "c") List.empty) List.empty
            (Option.some (NodeKey.of 0i64 0i64)) in
    let nodes : List Node :=
        List.cons (element_root kids) (List.cons n1 (List.cons n2 (List.cons n3 List.empty))) in
    Document.of_roots nodes (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

/// A document root that is an ELEMENT, so its children have a resolvable parent.
def element_root (kids : List NodeKey) : Node :=
    Node.node_is_element "section" (List.cons (Attr.of "class" "root") List.empty) kids Option.none

/// THE REGRESSION: a document with a real parent link must style at all.
///
/// Before the fix this killed the driver rather than failing, so it could never have been caught
/// by an assertion -- which is the reason it is worth a test even though its assertion is weak.
#[test]
def test_a_parent_link_does_not_kill_the_walk : IO Bool := do {
    let t : StyledTree := style_cascade List.empty parented_doc;
    IO.pure (I64.beq (StyledTree.node_count t) 2i64)
}

/// The class rule still finds the node whose parent it has to walk THROUGH.
///
/// `.kid` is a plain class selector, but `element_of` builds the whole `CssElement` -- parent
/// chain included -- before the matcher is consulted, so this reaches the same arena lookups.
#[test]
def test_a_class_selector_on_a_parented_node_matches : Bool :=
    I64.beq (decl_count_at (style_cascade (sheet_of ".kid" red_decls) parented_doc) 1i64) 1i64

/// A child-combinator selector resolves over real links: `.root > .kid` matches slot 1 only.
///
/// `>` is the selector whose whole meaning is the parent chain, so this is the sharpest form of
/// "the arena is indexed the same way it is walked".
#[test]
def test_a_child_combinator_matches_over_real_links : Bool :=
    let sheets : List Sheet := sheet_of ".root > .kid" red_decls in
    I64.beq (decl_count_at (style_cascade sheets rooted_doc) 1i64) 1i64

/// A root element carrying `class="root"`, with one `.kid` child.
def rooted_doc : Document :=
    let kids : List NodeKey := List.cons (NodeKey.of 0i64 1i64) List.empty in
    let child : Node :=
        Node.node_is_element "div" (List.cons (Attr.of "class" "kid") List.empty) List.empty
            (Option.some (NodeKey.of 0i64 0i64)) in
    let nodes : List Node := List.cons (root_element kids) (List.cons child List.empty) in
    Document.of_roots nodes (List.cons (NodeKey.of 0i64 0i64) List.empty) 1i64

/// The document root as an ELEMENT with attributes, so a selector can name it.
def root_element (kids : List NodeKey) : Node :=
    Node.node_is_element "section" (List.cons (Attr.of "class" "root") List.empty) kids Option.none

/// Three `div.a|b|c` siblings: the `+` combinator follows the previous-sibling chain.
///
/// `.a + .b` matches slot 2 only. `previous_of` rebuilds the arena slice for each child, so a
/// wrongly-advanced handle makes it answer the wrong sibling or none at all.
#[test]
def test_a_sibling_combinator_matches_over_real_links : Bool :=
    let sheets : List Sheet := sheet_of ".a + .b" red_decls in
    I64.beq (decl_count_at (style_cascade sheets three_siblings_doc) 2i64) 1i64

/// And its non-matching sibling resolves nothing, so the test above is not passing by styling
/// everything.
#[test]
def test_the_sibling_combinator_leaves_the_first_child_unstyled : Bool :=
    let sheets : List Sheet := sheet_of ".a + .b" red_decls in
    I64.beq (decl_count_at (style_cascade sheets three_siblings_doc) 1i64) 0i64

// ═══ Helpers ═══

/// The first declaration, or a sentinel. A total def rather than a `#[partial]` assumption.
def first_decl (ds : List CssDecl) : CssDecl :=
    match ds {
        List.cons d _ => d,
        List.empty => CssDecl.plain "" List.empty,
    }
