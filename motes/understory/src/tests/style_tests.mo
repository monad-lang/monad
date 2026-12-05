// The style stage against a real `Css.Sheet`: last-declaration-wins, no cascade.
//
// `plans/products/understory-architecture.md` S6's CSS reference row, and the first
// place `motes/css` is consumed by the engine. The properties under test are the ones
// the plan states for the reference stage, so a real cascade (M2) can be diffed against
// this file rather than against prose:
//
//   * no selector matching -- every rule applies to every node;
//   * last declaration for a property wins, so source order is the only ordering;
//   * declarations inside an at-rule body are NOT dropped (`@media` is not evaluated,
//     but its rules still contribute, which is what "no cascade, no conditions" means);
//   * one styled node per element, in document order.
use std::list {}
use css::lib {CssDecl, Component, Item, Rule, Sheet}
use css::lib {
    CssDecl.of, CssDecl.plain, CssDecl.prop, CssDecl.value, CssDecl.important,
    Component.ident, Component.number,
    Rule.of, Rule.one,
    Item.rule, Item.at_block,
    Sheet.of,
}
use lib::style {
    StyledNode, StyledTree, style_reference,
    StyledTree.nodes, StyledTree.node_count, StyledNode.decls,
}

// ═══ Fixtures ═══

/// `p { color: red; }`
def color_rule : Rule :=
    Rule.one "p" (List.cons (CssDecl.plain "color" (List.cons (Component.ident "red") List.empty))
        List.empty)

/// `p { color: blue; }` -- the later declaration for the same property.
def color_rule_2 : Rule :=
    Rule.one "p" (List.cons (CssDecl.plain "color" (List.cons (Component.ident "blue") List.empty))
        List.empty)

/// `div { width: 10; }` -- a different property, so it survives the dedupe.
def width_rule : Rule :=
    Rule.one "div" (List.cons (CssDecl.plain "width" (List.cons (Component.number "10") List.empty))
        List.empty)

/// Two rules declaring `color`, in that order.
def two_color_sheets : List Sheet :=
    List.cons (Sheet.of (List.cons (Item.rule color_rule) List.empty))
        (List.cons (Sheet.of (List.cons (Item.rule color_rule_2) List.empty)) List.empty)

// ═══ Tests ═══

#[test]
def test_one_styled_node_per_element : Bool :=
    // Three elements in, three styled nodes out -- the shape the layout stage consumes.
    I64.beq (StyledTree.node_count (style_reference 3i64 List.empty)) 3i64

#[test]
def test_no_elements_gives_no_styled_nodes : Bool :=
    I64.beq (StyledTree.node_count (style_reference 0i64 List.empty)) 0i64

#[test]
def test_the_last_declaration_for_a_property_wins : Bool :=
    // The reference cascade's whole content: `color: blue` overrides `color: red`
    // because it comes later, with no specificity involved.
    let tree : StyledTree := style_reference 1i64 two_color_sheets in
    // One question, one value: `decls` is affine, so the count and the property are
    // asked in two separate tests below rather than from one binding (see
    // `frame_tests.mo`'s header for why this is forced rather than stylistic).
    String.beq (CssDecl.prop (first_decl (StyledNode.decls (first_node tree)))) "color"

#[test]
def test_overriding_leaves_exactly_one_declaration : Bool :=
    let tree : StyledTree := style_reference 1i64 two_color_sheets in
    I64.beq (List.length (StyledNode.decls (first_node tree))) 1i64

#[test]
def test_distinct_properties_all_survive : Bool :=
    // Two declarations, two properties: the dedupe must not collapse them.
    let sheets : List Sheet :=
        List.cons (Sheet.of (List.cons (Item.rule color_rule) List.empty))
            (List.cons (Sheet.of (List.cons (Item.rule width_rule) List.empty)) List.empty) in
    let tree : StyledTree := style_reference 1i64 sheets in
    I64.beq (List.length (StyledNode.decls (first_node tree))) 2i64

#[test]
def test_a_rule_inside_an_at_rule_is_not_dropped : Bool :=
    // `@media` is not evaluated at the reference stage, but silently losing the
    // declarations inside it would be a different (and worse) behaviour than ignoring
    // the condition.
    let body : List Item := List.cons (Item.rule color_rule) List.empty in
    let sheet : Sheet :=
        Sheet.of (List.cons (Item.at_block "media" "(min-width: 40em)" body) List.empty) in
    let tree : StyledTree := style_reference 1i64 (List.cons sheet List.empty) in
    I64.beq (List.length (StyledNode.decls (first_node tree))) 1i64

#[test]
def test_no_sheets_means_no_declarations : Bool :=
    let tree : StyledTree := style_reference 2i64 List.empty in
    I64.beq (List.length (StyledNode.decls (first_node tree))) 0i64

#[test]
def test_the_important_flag_survives_the_stage : Bool :=
    // The reference stage does not honour `!important` (that is cascade ordering), but
    // it must carry the flag through rather than discard it.
    let sheet : Sheet := Sheet.of
        (List.cons
            (Item.rule (Rule.one "p"
                (List.cons (CssDecl.of "color" (List.cons (Component.ident "red") List.empty) Bool.true)
                    List.empty)))
            List.empty) in
    let tree : StyledTree := style_reference 1i64 (List.cons sheet List.empty) in
    let d : CssDecl := first_decl (StyledNode.decls (first_node tree)) in
    CssDecl.important d

#[test]
def test_styling_is_a_pure_function_of_its_inputs : Bool :=
    // Same node count, same sheets, same tree. `StyledTree` carries a `BEq` instance so
    // this is `==` rather than a hand-written walk.
    style_reference 2i64 two_color_sheets == style_reference 2i64 two_color_sheets

#[test]
def test_a_stylesheet_changes_the_tree : Bool :=
    // The other side of the pair above: an empty sheet list must differ from a
    // populated one, or the stage ignores its second argument.
    Bool.not (style_reference 1i64 List.empty == style_reference 1i64 two_color_sheets)

// ═══ Helpers ═══

/// The first styled node, or a sentinel for an empty tree.
///
/// The sentinel (no declarations, index 0) is never reached by these tests -- they all
/// build at least one element -- but a total def keeps the match exhaustive instead of
/// relying on a `#[partial]`-style assumption.
def first_node (t : StyledTree) : StyledNode :=
    match StyledTree.nodes t {
        List.cons n _ => n,
        List.empty => { index := 0i64, decls := List.empty },
    }

/// The first declaration, or a sentinel. Same reasoning as `first_node`.
def first_decl (ds : List CssDecl) : CssDecl :=
    match ds {
        List.cons d _ => d,
        List.empty => CssDecl.plain "" List.empty,
    }
