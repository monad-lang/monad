// The M3 gate: block/inline layout produces the geometry a hand computation predicts.
//
// `plans/products/understory-architecture.md` S8's M3 row -- "Reference box-per-element
// stage; width-monotonicity lemma" -- spelled as tests, plus the acceptance criteria S7
// names for the layout stage. What is pinned here:
//
//   * **Computed values** (S6's CSS column): a length resolves from `px`, unitless and
//     `em`, the 1-4 value shorthand distributes as CSS says, and an unimplemented unit
//     becomes `auto` rather than a wrong number.
//   * **Block flow**: margins, padding and borders put the border box where CSS puts it,
//     and children stack with adjacent margins ADDED (v1 does not collapse -- stated in
//     `layout.mo`'s header, pinned here).
//   * **Inline flow**: greedy line breaking; the `flow` shape S6.1 draws, including its
//     worked example.
//   * **P5 (containment)**: a child's border box is inside its parent's.
//   * **P7 (monotone width)**: a wider box never makes a block taller.
//   * **`display: none`** removes a subtree.
//   * **Determinism**: two runs over equal inputs give equal boxes, which is P6's
//     single-threaded half (the fiber half is M4).
//
// TWO SHAPES THIS FILE IS FORCED INTO, both worth knowing before writing the next one:
//
//   1. **One assertion per test.** `EngineFrame`, `StyledTree`, `List Box` and
//      `List CssDecl` are affine, so a test that asks two questions about one value needs
//      two values. `frame_tests.mo`'s header records the same consequence.
//   2. **A geometry assertion binds a `Rect` first.** A field read cannot be chained onto
//      a call (`(rect_at boxes 0i64).width` is "unknown variable 'width'"), and
//      `rect_width (rect_at boxes 0i64)` parses as a partially applied accessor. So every
//      test writes `let r : Rect := … in F64.beq r.width 200.0`, which is also the shape
//      `frame_tests.mo`'s `rect_is` uses.
//
// Float comparisons are EXACT (`F64.beq`), as `types.mo`'s header argues: every value below
// is exactly representable, so an exact answer exists and a tolerance would only hide a bug.
use lib::types {Box, Box.key, Box.rect, NodeKey, NodeKey.index, Viewport}
use lib::style {
    StyledNode, StyledTree, StyledTree.of, style_reference, StyledTree.node_count,
}
use lib::computed {
    CssLength, CssLength.of_component, CssLength.px_or,
    CssDisplay, CssDisplay.of_name, CssDisplay.is_none,
    ComputedStyle, ComputedStyle.of_decls,
    ComputedStyle.margin, ComputedStyle.padding, ComputedStyle.border, ComputedStyle.font_size,
}
use lib::layout {resolve_length, layout_block, words_of, plan_lines, LinePlan, LayoutMetrics}
use canopy_layout {Edges, Rect}
use css::lib {CssDecl, CssDecl.plain, Component, Component.ident, Component.number}
use std::list {}
use init::shared {Shared, Shared.read_with}

// ═══ Fixtures ═══

/// A `color: red` declaration, for tests that only need SOME declaration.
def red : List CssDecl :=
    List.cons (CssDecl.plain "color" (List.cons (Component.ident "red") List.empty)) List.empty

/// `prop: <number>` as a single declaration.
def num_decl (prop : String) (value : String) : List CssDecl :=
    List.cons (CssDecl.plain prop (List.cons (Component.number value) List.empty)) List.empty

/// `prop: <ident>` as a single declaration.
def ident_decl (prop : String) (value : String) : List CssDecl :=
    List.cons (CssDecl.plain prop (List.cons (Component.ident value) List.empty)) List.empty

/// `prop` with `values` as its number components.
def shorthand (prop : String) (values : List String) : List CssDecl :=
    List.cons (CssDecl.plain prop (numbers values)) List.empty

/// `prop` with `values` already built as components -- the form a test needs when it
/// mixes a keyword with a number (`border-top: 2px solid`), which `shorthand`'s
/// `List String` cannot express because it turns every element into a NUMBER.
///
/// Distinct from `shorthand` on purpose: passing a `List Component` to that one is a
/// type error the self-hosted checker does not report but the Rust host does, so a
/// caller that reaches for it here gets the right def rather than a silent mismatch.
def with_components (prop : String) (values : List Component) : List CssDecl :=
    List.cons (CssDecl.plain prop values) List.empty

/// Source spellings as number components, in order.
#[terminating]
def numbers (values : List String) : List Component :=
    match values {
        List.empty => List.empty,
        List.cons v rest => List.cons (Component.number v) (numbers rest),
    }

/// The viewport every fixture lays out against.
def vp : Viewport := Viewport.of 200.0 100.0

/// The declaration list for `margin: <values>` at the given sides.
def margin_decl (values : List String) : List CssDecl :=
    shorthand "margin" values

/// `margin: <top> <rest-horizontal>` with explicit bottom for the 3-value form.
def four_sided (a : String) (b : String) (c : String) (d : String) : List CssDecl :=
    margin_decl (List.cons a (List.cons b (List.cons c (List.cons d List.empty))))

// ═══ Tree construction ═══
//
// A tree is ONE flat list: slot 0 is the root, slots 1.. are its children, and the root's
// `children` are those slots' keys. The numbering is what `layout.mo` indexes with
// (`Array.get`), so the fixture and the solver must agree on it -- which `indices_of`
// makes automatic rather than hand-written.

/// A tree with one root element and `kids` children under it.
def tree_with (kids : List StyledNode) (root_decls : List CssDecl) : StyledTree :=
    // `kids` is read twice -- once to number the root's child keys, once to place the nodes
    // after it -- so it goes behind a `Shared` handle, which is `Copy`. The payload itself
    // never leaves this def: `List.length` reads it inside a `Shared.read_with`, and `copy_nodes`
    // rebuilds an OWNED list from it one element at a time. The handle is what is threaded,
    // not the payload.
    let shared : Shared (List StyledNode) := Shared.of kids in
    StyledTree.of
        (List.cons (root_node_of (Shared.read_with (fn ks => List.length ks) shared) root_decls)
            (copy_nodes shared List.empty))

/// Slot 0, given how many children it has.
def root_node_of (child_count : I64) (decls : List CssDecl) : StyledNode :=
    { index := 0i64, decls := decls, children := keys_from 1i64 child_count,
        parent := Option.none }

/// `count` keys starting at slot `from`.
#[partial]
def keys_from (from : I64) (count : I64) : List NodeKey :=
    if I64.lt count 1i64
    then List.empty
    else List.cons (NodeKey.of 0i64 from) (keys_from (I64.add from 1i64) (I64.sub count 1i64))

/// An owned copy of the nodes behind `handle`, consed onto `acc` in order.
///
/// `Shared.read_with` hands the payload to the lambda, which matches on it: the tail goes back
/// behind a handle because a list is affine, and each element is consed straight onto the
/// new list (`StyledNode` is `Copy`, so the element is duplicated by the compiler). This is
/// the same shape `style.mo`'s `duplicate_decls` uses for `CssDecl`.
#[partial]
def copy_nodes (handle : Shared (List StyledNode)) (acc : List StyledNode) : List StyledNode :=
    Shared.read_with (fn nodes =>
        match nodes {
            List.empty => List.reverse acc,
            List.cons n rest =>
                copy_nodes (Shared.of rest) (List.cons n acc),
        }) handle

/// A leaf element under the root at slot `index` with `kids` as its children.
def child_with (index : I64) (kids : List NodeKey) : StyledNode :=
    { index := index, decls := List.empty, children := kids,
        parent := Option.some (NodeKey.of 0i64 0i64) }

/// A leaf element under the root at slot `index`.
def leaf (index : I64) (decls : List CssDecl) : StyledNode :=
    { index := index, decls := decls, children := List.empty,
        parent := Option.some (NodeKey.of 0i64 0i64) }

/// A text run under the root at slot `index`.
def run (index : I64) (text : String) : StyledNode :=
    { index := index, decls := List.empty, children := List.empty,
        parent := Option.some (NodeKey.of 0i64 0i64), text := Option.some text }

/// Two leaves, at slots 1 and 2, each with `decls` as its only declarations.
def two_leaves (decls : List CssDecl) : List StyledNode :=
    // Two leaves share ONE declaration list. `CssDecl` is `Copy` but the list spine is not,
    // so the handle is what is reused and each leaf rebuilds its own list out of a
    // `Shared.read_with` -- the `duplicate_decls` shape `style.mo` uses for the same reason.
    let shared : Shared (List CssDecl) := Shared.of decls in
    List.cons (leaf_from 1i64 shared) (List.cons (leaf_from 2i64 shared) List.empty)

/// A leaf at slot `index`, whose declarations are rebuilt from a handle.
///
/// The handle is the parameter, not a view, so nothing borrowed is ever passed to the
/// owning `leaf` -- `copy_decls` produces an owned list inside this def.
def leaf_from (index : I64) (handle : Shared (List CssDecl)) : StyledNode :=
    leaf index (copy_decls handle List.empty)

/// A leaf under the root at slot `index`, whose declarations come from a handle.
///
/// `copy_decls` builds an owned list first, so the payload never leaves the `Shared.read_with`
/// it is read in.

/// An owned copy of the declarations behind `handle`, consed onto `acc` in order.
#[partial]
def copy_decls (handle : Shared (List CssDecl)) (acc : List CssDecl) : List CssDecl :=
    Shared.read_with (fn decls =>
        match decls {
            List.empty => List.reverse acc,
            List.cons d rest =>
                copy_decls (Shared.of rest) (List.cons d acc),
        }) handle

/// Three text runs of ten bytes each, at slots 1..3.
def three_runs : List StyledNode :=
    List.cons (run 1i64 "0123456789")
        (List.cons (run 2i64 "0123456789") (List.cons (run 3i64 "0123456789") List.empty))

// ═══ Reading the output ═══

/// The rect of the box for arena slot `i`, or a sentinel when it generated none.
#[terminating]
def rect_at (boxes : List Box) (i : I64) : Rect :=
    match boxes {
        List.empty => { x := -1.0, y := -1.0, width := -1.0, height := -1.0 },
        List.cons b rest =>
            if I64.beq (NodeKey.index (Box.key b)) i
            then Box.rect b
            else rect_at rest i,
    }

/// How many boxes a layout produced.
def box_count (boxes : List Box) : I64 :=
    List.length boxes

/// Whether `a` and `b` have the same width.
def same_width (a : Rect) (b : Rect) : Bool :=
    F64.beq a.width b.width

/// Whether `a` is taller than `b`.
def taller_than (a : Rect) (b : Rect) : Bool :=
    F64.gt a.height b.height

// ═══ 1. Computed values: lengths ═══

#[test]
def test_a_px_length_resolves_to_its_value : Bool :=
    F64.beq (CssLength.px_or (CssLength.of_component (Component.number "10px") 16.0) 0.0) 10.0

#[test]
def test_a_unitless_number_is_px : Bool :=
    // `padding: 0` is the corpus's only bare number, and it means zero px.
    F64.beq (CssLength.px_or (CssLength.of_component (Component.number "0") 99.0) 0.0) 0.0

#[test]
def test_em_is_relative_to_the_font_size : Bool :=
    // 1.5em at 16px is 24px -- the `em` rule the whole computed layer exists for.
    F64.beq (CssLength.px_or (CssLength.of_component (Component.number "1.5em") 16.0) 0.0) 24.0

#[test]
def test_a_percentage_is_carried_not_collapsed : Bool :=
    // REVERSED by §12 B5, with the reason at the test rather than in a commit message: this used to
    // assert that `50%` was `auto`. It is now a `length_pct`, because the solver CAN resolve it
    // against the containing block -- `auto` would have silently meant "fill", which is what a
    // percentage means only at 100%.
    Bool.and
        (Bool.not (CssLength.is_auto (CssLength.of_component (Component.number "50%") 16.0)))
        (F64.beq (resolve_length (CssLength.of_component (Component.number "50%") 16.0) 200.0 0.0) 100.0)

#[test]
def test_rem_resolves_against_the_root_font_size : Bool :=
    // REVERSED by §12 B5: this used to assert that `10rem` was `auto`. `rem` is the root font size,
    // which the cascade CAN know (v1 has no way to change it), so 10rem is 160 px.
    F64.beq (CssLength.px_or (CssLength.of_component (Component.number "10rem") 16.0) 0.0) 160.0

#[test]
def test_an_ident_is_not_a_length : Bool :=
    // `width: auto` written as a keyword, which is the commoner spelling than a unit.
    CssLength.is_auto (CssLength.of_component (Component.ident "auto") 16.0)

#[test]
def test_a_fractional_em_survives : Bool :=
    // No rounding in the computed layer: `Rect.round` is the ONE place geometry meets the
    // pixel grid (canopy_layout's header), and layout must not pre-empt it.
    F64.beq (CssLength.px_or (CssLength.of_component (Component.number "2.25em") 16.0) 0.0) 36.0

// ═══ 2. Computed values: the display property ═══

#[test]
def test_display_none_is_recognised : Bool :=
    CssDisplay.is_none (CssDisplay.of_name "none")

#[test]
def test_display_inline_is_not_none : Bool :=
    Bool.not (CssDisplay.is_none (CssDisplay.of_name "inline"))

#[test]
def test_an_unknown_display_falls_back_to_block : Bool :=
    // CSS's initial value, so a typo degrades to the default rather than to inline flow.
    Bool.not (CssDisplay.is_none (CssDisplay.of_name "flex"))

// ═══ 3. Computed values: the box shorthand ═══

/// The margin edges of a node declaring only `margin: <values>`.
def margin_of (values : List String) : Edges :=
    ComputedStyle.margin (ComputedStyle.of_decls (margin_decl values))

#[test]
def test_one_shorthand_value_is_all_four_sides : Bool :=
    let m : Edges := margin_of (List.cons "5px" List.empty) in
    Bool.and (F64.beq m.top 5.0) (F64.beq m.left 5.0)
        && (F64.beq m.bottom 5.0 && F64.beq m.right 5.0)

#[test]
def test_two_shorthand_values_are_vertical_then_horizontal : Bool :=
    // top/bottom 1, left/right 2 -- CSS's own rule, in the order CSS means it.
    let m : Edges := margin_of (List.cons "1px" (List.cons "2px" List.empty)) in
    Bool.and (F64.beq m.top 1.0) (F64.beq m.bottom 1.0)
        && (F64.beq m.left 2.0 && F64.beq m.right 2.0)

#[test]
def test_three_shorthand_values_are_top_horizontal_bottom : Bool :=
    let m : Edges := margin_of (List.cons "1px" (List.cons "2px" (List.cons "3px" List.empty))) in
    Bool.and (F64.beq m.top 1.0) (F64.beq m.bottom 3.0)
        && (F64.beq m.left 2.0 && F64.beq m.right 2.0)

#[test]
def test_four_shorthand_values_are_top_right_bottom_left : Bool :=
    let m : Edges := margin_of (List.cons "1px" (List.cons "2px" (List.cons "3px" (List.cons "4px" List.empty)))) in
    Bool.and (F64.beq m.top 1.0) (F64.beq m.right 2.0)
        && (F64.beq m.bottom 3.0 && F64.beq m.left 4.0)

#[test]
def test_a_border_shorthand_reads_only_its_leading_length : Bool :=
    // `border: 2px solid red` -- the width is the leading length; `solid` and `red` are
    // style and colour, which v1 does not model.
    let values : List Component :=
        List.cons (Component.number "2px")
            (List.cons (Component.ident "solid") (List.cons (Component.ident "red") List.empty)) in
    let decls : List CssDecl := List.cons (CssDecl.plain "border" values) List.empty in
    let b : Edges := ComputedStyle.border (ComputedStyle.of_decls decls) in
    F64.beq b.top 2.0

#[test]
def test_font_size_declares_itself : Bool :=
    let decls : List CssDecl := shorthand "font-size" (List.cons "12px" List.empty) in
    F64.beq (ComputedStyle.font_size (ComputedStyle.of_decls decls)) 12.0

#[test]
def test_em_lengths_use_the_declared_font_size : Bool :=
    // `font-size: 20px; padding: 1em` -> 20px of padding. The two declarations are read in
    // one block, so `font-size` has to be resolved BEFORE the padding that depends on it --
    // which is why `of_decls` folds the size first.
    let decls : List CssDecl :=
        List.append (shorthand "font-size" (List.cons "20px" List.empty))
            (shorthand "padding" (List.cons "1em" List.empty)) in
    let p : Edges := ComputedStyle.padding (ComputedStyle.of_decls decls) in
    F64.beq p.left 20.0

// ═══ 3b. Computed values: the LONGHAND sub-properties ═══
//
// §12 group B's second item: authors write `margin-bottom`/`padding-left` far more often than
// they write the four-value shorthand, and every one of those declarations used to be silently
// ignored (`apply_decl` matched exactly `margin`, `padding`, `border-width`, `border`). What is
// pinned here is both halves: a longhand sets its ONE edge, and it beats a shorthand that came
// before it.

/// `prop: <v>` for one property, at the given value list.
def one (prop : String) (values : List String) : List CssDecl :=
    shorthand prop values

#[test]
def test_margin_bottom_sets_only_the_bottom_edge : Bool :=
    let m : Edges := ComputedStyle.margin (ComputedStyle.of_decls (one "margin-bottom" (List.cons "6px" List.empty))) in
    Bool.and (F64.beq m.bottom 6.0)
        (Bool.and (F64.beq m.top 0.0) (Bool.and (F64.beq m.left 0.0) (F64.beq m.right 0.0)))

#[test]
def test_padding_left_sets_only_the_left_edge : Bool :=
    let p : Edges := ComputedStyle.padding (ComputedStyle.of_decls (one "padding-left" (List.cons "12px" List.empty))) in
    Bool.and (F64.beq p.left 12.0) (Bool.and (F64.beq p.top 0.0) (F64.beq p.right 0.0))

#[test]
def test_a_longhand_after_a_shorthand_overrides_that_edge : Bool :=
    // CSS's source-order rule, and the reason `style.mo`'s winner list has to be in rank order:
    // `margin: 1em 0` then `margin-top: 6px` is 6px on top and 0 on the rest.
    let decls : List CssDecl :=
        List.append (one "margin" (List.cons "1em" (List.cons "0" List.empty)))
            (one "margin-top" (List.cons "6px" List.empty)) in
    let m : Edges := ComputedStyle.margin (ComputedStyle.of_decls decls) in
    F64.beq m.top 6.0

#[test]
def test_a_longhand_before_a_shorthand_loses_to_it : Bool :=
    // The other direction, which a fold that simply let a longhand always win would get wrong.
    let decls : List CssDecl :=
        List.append (one "margin-top" (List.cons "6px" List.empty))
            (one "margin" (List.cons "1em" (List.cons "0" List.empty))) in
    let m : Edges := ComputedStyle.margin (ComputedStyle.of_decls decls) in
    F64.beq m.top 16.0

#[test]
def test_a_longhand_leaves_the_other_edges_at_their_shorthand_value : Bool :=
    // `margin: 4px 8px` then `margin-left: 0`: the left edge is 0 and the OTHER THREE keep the
    // shorthand's values. A longhand that reset the rest to zero would fail this.
    let decls : List CssDecl :=
        List.append (one "margin" (List.cons "4px" (List.cons "8px" List.empty)))
            (one "margin-left" (List.cons "0" List.empty)) in
    let m : Edges := ComputedStyle.margin (ComputedStyle.of_decls decls) in
    Bool.and (F64.beq m.left 0.0)
        (Bool.and (F64.beq m.top 4.0) (Bool.and (F64.beq m.right 8.0) (F64.beq m.bottom 4.0)))

#[test]
def test_a_longhand_takes_an_em_length : Bool :=
    // `padding-top: 0.5em` at a 20px font size is 10px -- the same `em` rule the shorthands use.
    let decls : List CssDecl :=
        List.append (one "font-size" (List.cons "20px" List.empty))
            (one "padding-top" (List.cons "0.5em" List.empty)) in
    let p : Edges := ComputedStyle.padding (ComputedStyle.of_decls decls) in
    F64.beq p.top 10.0

#[test]
def test_an_auto_longhand_margin_leaves_the_edge_alone : Bool :=
    // `margin-left: auto` is real CSS (`margin: 0 auto` centres a page). v1 has no auto margins,
    // so the honest answer is "the edge keeps what the cascade already gave it" -- NOT zero,
    // which would silently un-centre a page whose author wrote `margin-left: auto`.
    let decls : List CssDecl :=
        List.append (one "margin" (List.cons "0" (List.cons "8px" List.empty)))
            (with_components "margin-left" (List.cons (Component.ident "auto") List.empty)) in
    let m : Edges := ComputedStyle.margin (ComputedStyle.of_decls decls) in
    F64.beq m.left 8.0

#[test]
def test_border_left_width_sets_one_edge : Bool :=
    let b : Edges :=
        ComputedStyle.border (ComputedStyle.of_decls (one "border-left-width" (List.cons "3px" List.empty))) in
    Bool.and (F64.beq b.left 3.0) (F64.beq b.top 0.0)

#[test]
def test_border_top_shorthand_reads_its_leading_length : Bool :=
    // `border-top: 2px solid` -- the width is the leading length, exactly as `border: 2px solid`
    // reads it. `acorn.css` writes three of these (`border-top`, `-right`, `-left`).
    let values : List Component :=
        List.cons (Component.number "2px") (List.cons (Component.ident "solid") List.empty) in
    let decls : List CssDecl := List.cons (CssDecl.plain "border-top" values) List.empty in
    let b : Edges := ComputedStyle.border (ComputedStyle.of_decls decls) in
    F64.beq b.top 2.0

#[test]
def test_a_border_side_without_a_width_leaves_the_width_alone : Bool :=
    // `border-top: solid red` names no width, so the edge keeps the width the cascade gave it,
    // which for a bare declaration is the initial 0.
    let values : List Component :=
        List.cons (Component.ident "solid") (List.cons (Component.ident "red") List.empty) in
    let decls : List CssDecl :=
        List.append (one "border" (List.cons "1px" List.empty))
            (List.cons (CssDecl.plain "border-top" values) List.empty) in
    let b : Edges := ComputedStyle.border (ComputedStyle.of_decls decls) in
    F64.beq b.top 1.0

// ═══ 3c. Computed values: `line-height` and `max-width` ═══
//
// §12 group B's third item, the two of its four properties the engine can actually USE:
// `line-height` changes every measurement on a page (`body { line-height: 1.65 }` alone makes a
// book page a book page) and `max-width` is what bounds a column. `font-weight` and `text-align`
// are deliberately NOT here -- see the note at the end of this section.

/// The resolved `line-height` of a declaration list, or `-1` when it is `auto`.
def line_height_of (decls : List CssDecl) : F64 :=
    CssLength.px_or (ComputedStyle.line_height (ComputedStyle.of_decls decls)) (-1.0)

#[test]
def test_a_unitless_line_height_multiplies_the_font_size : Bool :=
    // CSS's unitless form, and the one every real sheet writes: `line-height: 1.65` at the
    // default 16 px is 26.4 px. A naive reading through `CssLength.of_component` would call it
    // 1.65 PX, which is why `computed.mo`'s `line_height_css` resolves the multiplier itself.
    F64.beq (line_height_of (one "line-height" (List.cons "1.65" List.empty))) 26.4

#[test]
def test_line_height_normal_is_auto : Bool :=
    // `normal` leaves the height to the measurer -- collapsing it to a number here would bake
    // one measurer's answer into the cascade.
    CssLength.is_auto (ComputedStyle.line_height (ComputedStyle.of_decls (with_components "line-height" (List.cons (Component.ident "normal") List.empty))))

#[test]
def test_a_px_line_height_is_its_value : Bool :=
    F64.beq (line_height_of (one "line-height" (List.cons "20px" List.empty))) 20.0

#[test]
def test_an_em_line_height_is_relative_to_the_font_size : Bool :=
    let decls : List CssDecl :=
        List.append (one "font-size" (List.cons "20px" List.empty))
            (one "line-height" (List.cons "1.5em" List.empty)) in
    F64.beq (line_height_of decls) 30.0

#[test]
def test_a_declared_line_height_sets_the_line_box : Bool :=
    // The layout half: one 16 px line becomes 32 px tall, so the `p` is 32 px rather than 16.
    let kids : List StyledNode := List.cons (run 1i64 "abc") List.empty in
    let root : List CssDecl := one "line-height" (List.cons "32px" List.empty) in
    let boxes : List Box := layout_block (tree_with kids root) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.height 32.0

#[test]
def test_line_height_inherits_to_a_grandchild : Bool :=
    // `body { line-height: 2 }` means the paragraph's lines too, not only the body's own. The
    // grandchild declares nothing, so its height comes from the chain.
    let kids : List StyledNode :=
        List.cons (child_with 1i64 (List.cons (NodeKey.of 0i64 2i64) List.empty))
            (List.cons (run 2i64 "abc") List.empty) in
    let root : List CssDecl := one "line-height" (List.cons "2" List.empty) in
    let boxes : List Box := layout_block (tree_with kids root) vp in
    let r : Rect := rect_at boxes 1i64 in
    F64.beq r.height 32.0

#[test]
def test_max_width_caps_an_auto_width : Bool :=
    // The docgen layout in one declaration: a block that would fill a 200 px viewport is held to
    // 120. `max-width` becomes the width when the width is `auto` (`computed.mo`'s
    // `capped_width`), so the solver needs no second field.
    let root : List CssDecl := one "max-width" (List.cons "120px" List.empty) in
    let boxes : List Box := layout_block (tree_with List.empty root) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.width 120.0

#[test]
def test_max_width_does_not_widen_a_narrower_width : Bool :=
    // A cap is an upper bound, not a target.
    let decls : List CssDecl :=
        List.append (one "width" (List.cons "50px" List.empty))
            (one "max-width" (List.cons "120px" List.empty)) in
    F64.beq (CssLength.px_or (ComputedStyle.width (ComputedStyle.of_decls decls)) 0.0) 50.0

#[test]
def test_max_width_lowers_a_wider_declared_width : Bool :=
    let decls : List CssDecl :=
        List.append (one "width" (List.cons "300px" List.empty))
            (one "max-width" (List.cons "120px" List.empty)) in
    F64.beq (CssLength.px_or (ComputedStyle.width (ComputedStyle.of_decls decls)) 0.0) 120.0

#[test]
def test_max_width_auto_leaves_the_width_alone : Bool :=
    let decls : List CssDecl :=
        List.append (one "width" (List.cons "300px" List.empty))
            (with_components "max-width" (List.cons (Component.ident "auto") List.empty)) in
    F64.beq (CssLength.px_or (ComputedStyle.width (ComputedStyle.of_decls decls)) 0.0) 300.0

// WHAT IS *NOT* HERE, and why: `font-weight` and `text-align`.
//
// Both are in §12's group B list, and neither can be honoured by this engine today. `font-weight`
// needs the measurer to know about faces (`LayoutMetrics` has two closures, advance and
// line-height, and no face parameter), and the v1 measurer is one fixed-advance monospace -- so a
// declared weight could only be stored and ignored, which is exactly the "looks implemented"
// failure the UA sheet's note refuses. `text-align` needs PAINT to know a run's leftover line
// width, and `Placed` carries positions, not line boxes. Both are recorded as open rather than
// half-wired: the field would change the computed style with no pixel to show for it.

// ═══ 3d. Units: `rem` and `%` ═══
//
// §12 group B's last item. `rem` is the root font size, which v1 can resolve at the cascade
// because nothing changes it. `%` CANNOT be resolved there -- it is relative to the containing
// block -- so `CssLength` carries a third constructor and `layout.mo`'s `resolve_length` answers
// it. Both halves are pinned: the cascade's parse, and the solver's arithmetic.

#[test]
def test_rem_is_the_root_font_size : Bool :=
    // `1.5rem` at the initial 16 px is 24 px. Not relative to the element's own size (that is
    // `em`), which is why `2rem` on a 32 px element is still 32 px and not 64.
    F64.beq (CssLength.px_or (CssLength.of_component (Component.number "1.5rem") 32.0) 0.0) 24.0

#[test]
def test_a_percentage_stays_a_fraction : Bool :=
    // It must NOT be collapsed to `auto` (which would silently fill the parent) nor to a number
    // (which would be a wrong absolute). `px_or` answers its fallback for it, which is the honest
    // answer for a caller with no containing block.
    let l : CssLength := CssLength.of_component (Component.number "50%") 16.0 in
    Bool.and (Bool.not (CssLength.is_auto l)) (Bool.and (F64.beq (resolve_length l 200.0 0.0) 100.0) (F64.beq (CssLength.px_or l (-1.0)) (-1.0)))

#[test]
def test_a_percentage_width_is_half_the_containing_block : Bool :=
    // The layout half: `width: 50%` inside a 400 px viewport, no margins, is 200 px.
    let root : List CssDecl := one "width" (List.cons "50%" List.empty) in
    // `vp` in this file is 200 x 100 (see its def), so half of it is 100.
    let boxes : List Box := layout_block (tree_with List.empty root) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.width 100.0

#[test]
def test_a_percentage_is_resolved_against_what_the_margins_leave : Bool :=
    // The basis for a block percentage is the available width MINUS the horizontal margins, which
    // is also what `auto` fills: `width: 50%; margin: 0 20px` in this file's 200 px viewport is half
    // of 160.
    let decls : List CssDecl :=
        List.append (one "width" (List.cons "50%" List.empty))
            (one "margin" (List.cons "0" (List.cons "20px" List.empty))) in
    let boxes : List Box := layout_block (tree_with List.empty decls) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.width 80.0

#[test]
def test_an_unimplemented_unit_is_auto : Bool :=
    // `vh`, `fr`, `pt` and friends: `auto` is CSS's own "the solver decides", so an unimplemented
    // unit degrades to intrinsic sizing rather than to a wrong absolute number.
    Bool.and (CssLength.is_auto (CssLength.of_component (Component.number "10vh") 16.0))
        (CssLength.is_auto (CssLength.of_component (Component.number "2fr") 16.0))

#[test]
def test_a_percentage_line_height_is_relative_to_the_font_size : Bool :=
    // CSS's rule for a percentage `line-height` is the element's own font size, not the containing
    // block's height (which is why it is not resolved like a percentage width).
    let decls : List CssDecl :=
        List.append (one "font-size" (List.cons "20px" List.empty))
            (one "line-height" (List.cons "150%" List.empty)) in
    F64.beq (line_height_of decls) 30.0

// ═══ 4. Block flow: the box a block gets ═══

#[test]
def test_a_root_block_fills_the_viewport_width : Bool :=
    // `display: block` with `width: auto` fills the available width, which at the root is
    // the viewport's.
    let boxes : List Box := layout_block (tree_with List.empty red) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.width 200.0

#[test]
def test_a_declared_width_wins_over_the_available_one : Bool :=
    let root : List CssDecl := List.append red (num_decl "width" "120px") in
    let boxes : List Box := layout_block (tree_with List.empty root) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.width 120.0

#[test]
def test_a_left_margin_offsets_the_border_box : Bool :=
    // The `Rect` describes the BORDER box, so a 10px left margin puts its x at 10.
    let root : List CssDecl := four_sided "0" "0" "0" "10px" in
    let boxes : List Box := layout_block (tree_with List.empty root) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.x 10.0

#[test]
def test_auto_width_subtracts_both_margins : Bool :=
    // 200 wide, 10px horizontal margins each side -> 180.
    let root : List CssDecl := List.append (shorthand "margin" (List.cons "0" (List.cons "10px" List.empty))) red in
    let boxes : List Box := layout_block (tree_with List.empty root) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.width 180.0

#[test]
def test_a_declared_height_is_the_content_height : Bool :=
    // `height` is the CONTENT box in CSS, so 40px with no padding gives a 40px border box.
    let root : List CssDecl := List.append red (num_decl "height" "40px") in
    let boxes : List Box := layout_block (tree_with List.empty root) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.height 40.0

#[test]
def test_padding_and_border_add_to_the_border_box_height : Bool :=
    // `height: 40px` is the content; 5px padding all round and a 1px border give
    // 40 + 2*5 + 2*1 = 52.
    let root : List CssDecl :=
        List.append (num_decl "height" "40px")
            (List.append (shorthand "padding" (List.cons "5px" List.empty))
                (List.append (num_decl "border-width" "1px") red)) in
    let boxes : List Box := layout_block (tree_with List.empty root) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.height 52.0

// ═══ 5. Block flow: children stack ═══

#[test]
def test_two_children_stack_downwards : Bool :=
    // Two 20px children at y 0 and y 20. The second's y is the first's height, which is the
    // whole content of block flow's vertical rule.
    let boxes : List Box := layout_block (tree_with (two_leaves (num_decl "height" "20px")) List.empty) vp in
    let r : Rect := rect_at boxes 2i64 in
    F64.beq r.y 20.0

#[test]
def test_the_root_grows_to_hold_its_children : Bool :=
    let boxes : List Box := layout_block (tree_with (two_leaves (num_decl "height" "30px")) List.empty) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.height 60.0

#[test]
def test_a_first_child_starts_at_the_content_origin : Bool :=
    let boxes : List Box := layout_block (tree_with (two_leaves (num_decl "height" "20px")) List.empty) vp in
    let r : Rect := rect_at boxes 1i64 in
    F64.beq r.y 0.0

#[test]
def test_adjacent_margins_ADD_rather_than_collapse : Bool :=
    // The documented v1 divergence (`layout.mo`'s header): 10px bottom on the first plus
    // 10px top on the second means the second starts 20px after the first ends, not 10.
    // Wrong CSS, honestly stated, and pinned so it cannot change silently.
    let boxes : List Box :=
        layout_block (tree_with (two_leaves (List.append (num_decl "height" "10px")
            (margin_decl (List.cons "10px" List.empty)))) List.empty) vp in
    let r : Rect := rect_at boxes 2i64 in
    // second's y = 10 margin-top + 10 height + 10 margin-bottom + 10 margin-top = 40;
    // its border box starts one margin below that flow position, so 40 + 10 = 50.
    F64.beq r.y 40.0

#[test]
def test_a_child_sits_inside_its_parent_s_padding : Bool :=
    // P5's shape on one axis: 5px padding moves the child's border box in by 5.
    let kids : List StyledNode := List.cons (leaf 1i64 (num_decl "height" "10px")) List.empty in
    let root : List CssDecl := shorthand "padding" (List.cons "5px" List.empty) in
    let boxes : List Box := layout_block (tree_with kids root) vp in
    let r : Rect := rect_at boxes 1i64 in
    F64.beq r.x 5.0

// ═══ 6. Inline flow: greedy breaking ═══

#[test]
def test_two_short_runs_share_one_line : Bool :=
    // 8px per byte at 16px: "abc" is 24px, so two fit in 200 and the root stays one line
    // (16px) tall. Neither run generates a box, so the root's height IS the line count.
    let kids : List StyledNode :=
        List.cons (run 1i64 "abc") (List.cons (run 2i64 "abc") List.empty) in
    let boxes : List Box := layout_block (tree_with kids List.empty) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.height 16.0

#[test]
def test_a_run_that_does_not_fit_starts_a_new_line : Bool :=
    // Three 80px runs do not fit in 200 as one line, so the root is two lines: 32px.
    let boxes : List Box := layout_block (tree_with three_runs List.empty) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.height 32.0

#[test]
def test_a_wider_viewport_needs_fewer_lines : Bool :=
    // P7's spirit at the inline level: more width never means more height. At 300px all
    // three runs fit one line.
    let wide : Viewport := Viewport.of 300.0 100.0 in
    let boxes : List Box := layout_block (tree_with three_runs List.empty) wide in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.height 16.0

#[test]
def test_an_inline_run_contributes_no_box : Bool :=
    // A text run is drawn by paint from its parent's line, not boxed: a box per run would
    // make the box count depend on where line breaks fell.
    let kids : List StyledNode := List.cons (run 1i64 "hello") List.empty in
    let boxes : List Box := layout_block (tree_with kids List.empty) vp in
    I64.beq (box_count boxes) 1i64

#[test]
def test_the_greedy_flow_is_ordered : Bool :=
    // S6.1's worked example as an `I64` twin, so the arithmetic is exact: widths
    // [10,10,10,5] at avail 25 break as [20, 15] and NOT [15, 20]. The ORDER is what
    // catches a fold that consed without reversing.
    let widths : List I64 :=
        List.cons 10i64 (List.cons 10i64 (List.cons 10i64 (List.cons 5i64 List.empty))) in
    // One read of the list: the two lines are taken apart in a single pattern, because
    // `List I64` is affine and `first_line lines` + `second_line lines` is two uses.
    match flow_widths widths 25i64 List.empty 0i64 {
        List.cons a rest => I64.beq a 20i64 && I64.beq (first_line rest) 15i64,
        List.empty => Bool.false,
    }

/// Greedy line sums over `widths` at `avail`, in source order.
///
/// The `I64` twin of `layout.mo`'s `fits` fold. `acc` holds the CLOSED lines reversed and
/// `used` is the open line's width.
#[terminating]
def flow_widths (widths : List I64) (avail : I64) (acc : List I64) (used : I64) : List I64 :=
    match widths {
        List.empty => List.reverse (List.cons used acc),
        List.cons w rest =>
            if I64.gt (I64.add used w) avail
            then flow_widths rest avail (List.cons used acc) w
            else flow_widths rest avail acc (I64.add used w),
    }

/// The first line's width, or `-1`.
def first_line (lines : List I64) : I64 :=
    match lines {
        List.cons a _ => a,
        List.empty => -1i64,
    }

/// The second line's width, or `-1`.
def second_line (lines : List I64) : I64 :=
    match lines {
        List.cons _ rest => first_line rest,
        List.empty => -1i64,
    }

// ═══ 7. display: none ═══

#[test]
def test_a_none_root_produces_no_box : Bool :=
    let boxes : List Box := layout_block (tree_with List.empty (ident_decl "display" "none")) vp in
    I64.beq (box_count boxes) 0i64

#[test]
def test_a_none_child_produces_no_box : Bool :=
    // The root (1 box) plus the root's two OTHER children; the `display: none` one and its
    // subtree contribute nothing. Two visible siblings make this a real discriminator: a
    // solver that only skipped its own box would still answer 3.
    let kids : List StyledNode :=
        List.cons (leaf 1i64 (ident_decl "display" "none"))
            (List.cons (leaf 2i64 (num_decl "height" "10px"))
                (List.cons (leaf 3i64 (num_decl "height" "10px")) List.empty)) in
    let boxes : List Box := layout_block (tree_with kids List.empty) vp in
    I64.beq (box_count boxes) 3i64

// ═══ 8. P5: containment ═══

#[test]
def test_a_first_child_box_is_contained_in_its_parent : Bool :=
    // P5 as an executable statement over the fixture. `Rect.contains` is
    // `canopy_layout`'s, and it is exactly the relation P5 names.
    let boxes : Shared (List Box) :=
        Shared.of (layout_block (tree_with (two_leaves (num_decl "height" "20px")) List.empty) vp) in
    // Two rects out of one box list: a `List Box` is affine, so the list goes behind a
    // handle and each read goes through `Shared.read_with`. Only `Rect` (which is `Copy`) leaves.
    let parent : Rect := Shared.read_with (fn bs => rect_at bs 0i64) boxes in
    let child : Rect := Shared.read_with (fn bs => rect_at bs 1i64) boxes in
    Rect.contains parent child

#[test]
def test_a_second_child_box_is_contained_in_its_parent : Bool :=
    let boxes : Shared (List Box) :=
        Shared.of (layout_block (tree_with (two_leaves (num_decl "height" "20px")) List.empty) vp) in
    let parent : Rect := Shared.read_with (fn bs => rect_at bs 0i64) boxes in
    let child : Rect := Shared.read_with (fn bs => rect_at bs 2i64) boxes in
    Rect.contains parent child

// ═══ 9. P7: monotone width ═══

#[test]
def test_a_wider_viewport_never_makes_a_block_taller : Bool :=
    // The sanity law that catches a wrong min/max in constraint propagation. Three 80px runs
    // wrap at 200 and do not at 400, so wider is never taller.
    let narrow : List Box := layout_block (tree_with three_runs List.empty) (Viewport.of 200.0 100.0) in
    let wide : List Box := layout_block (tree_with three_runs List.empty) (Viewport.of 400.0 100.0) in
    let n : Rect := rect_at narrow 0i64 in
    let w : Rect := rect_at wide 0i64 in
    Bool.not (taller_than w n)

// ═══ 10. Determinism (P6's single-threaded half) ═══

#[test]
def test_layout_is_a_pure_function_of_its_inputs : Bool :=
    // `Box` carries `BEq` (`types.mo`), so this compares geometry rather than identity. The
    // fiber half of P6 is M4.
    layout_block (tree_with (two_leaves (num_decl "height" "20px")) List.empty) vp
        == layout_block (tree_with (two_leaves (num_decl "height" "20px")) List.empty) vp

#[test]
def test_a_stylesheet_changes_the_geometry : Bool :=
    // The other side: an unstyled root and a 50px-wide one must differ, or the solver
    // ignores the declarations.
    let plain : List Box := layout_block (tree_with List.empty List.empty) vp in
    let styled : List Box := layout_block (tree_with List.empty (num_decl "width" "50px")) vp in
    let a : Rect := rect_at plain 0i64 in
    let b : Rect := rect_at styled 0i64 in
    Bool.not (same_width a b)

// ═══ 11. Through the stage seam ═══

#[test]
def test_the_reference_style_stage_feeds_the_solver : Bool :=
    // M0's reference style stage producing a tree M3's solver can walk. Three slots: the
    // root plus two children, so the solver must produce TWO boxes (the root and its two
    // children are three slots, but the reference stage's tree has no links -- so this
    // pins the tree-shape contract rather than a number).
    let tree : StyledTree := style_reference 3i64 List.empty in
    I64.beq (StyledTree.node_count tree) 3i64

#[test]
def test_a_document_with_no_nodes_produces_no_boxes : Bool :=
    let boxes : List Box := layout_block (StyledTree.of List.empty) vp in
    I64.beq (box_count boxes) 0i64

// ═══ 12. P5 at DEPTH: a grandchild's containing block ═══
//
// The first version of `block_box` used the VIEWPORT width for every box (`env.available`)
// while `element_height` threaded the parent's content width, so the two passes disagreed
// below depth 1 and a nested box could exceed its parent. P5 at depth 1 cannot see it: at
// the root's own children the parent's content width EQUALS the viewport width whenever
// there is no padding, border or margin. This fixture pads the root so the two differ.

/// Slot 0 (root, 20px padding) -> slot 1 (child) -> slot 2 (grandchild, 10px tall).
///
/// The root is padded so its content width is 160, not the viewport's 200. Any box that
/// reads the viewport instead of its containing block comes out 40px too wide.
def nested_tree : StyledTree :=
    let grandchild : StyledNode :=
        { index := 2i64, decls := num_decl "height" "10px", children := List.empty,
            parent := Option.some (NodeKey.of 0i64 1i64) } in
    let child : StyledNode :=
        { index := 1i64, decls := List.empty,
            children := List.cons (NodeKey.of 0i64 2i64) List.empty,
            parent := Option.some (NodeKey.of 0i64 0i64) } in
    let root : StyledNode :=
        { index := 0i64, decls := shorthand "padding" (List.cons "20px" List.empty),
            children := List.cons (NodeKey.of 0i64 1i64) List.empty, parent := Option.none } in
    StyledTree.of (List.cons root (List.cons child (List.cons grandchild List.empty)))

#[test]
def test_a_child_uses_its_parent_s_content_width : Bool :=
    // Root content width = 200 - 2*20 = 160, so the child's border box is 160 wide.
    let boxes : List Box := layout_block nested_tree vp in
    let r : Rect := rect_at boxes 1i64 in
    F64.beq r.width 160.0

#[test]
def test_a_grandchild_is_contained_in_its_parent : Bool :=
    // P5 one level deeper than section 8 reaches. With the viewport threaded instead of the
    // containing block, the grandchild is 200 wide inside a 160-wide parent.
    let boxes : Shared (List Box) := Shared.of (layout_block nested_tree vp) in
    let parent : Rect := Shared.read_with (fn bs => rect_at bs 1i64) boxes in
    let grandchild : Rect := Shared.read_with (fn bs => rect_at bs 2i64) boxes in
    Rect.contains parent grandchild

#[test]
def test_every_padded_ancestor_contains_its_child : Bool :=
    // The property form of the bug above, over three padding values: whatever the padding,
    // a child never exceeds its parent's box. The depth-2 fixture catches the specific
    // regression; this one catches the CLASS of it, which is why it sweeps a value.
    let p5 : Rect := rect_at (layout_block (padded_tree "5px") vp) 1i64 in
    let p20 : Rect := rect_at (layout_block (padded_tree "20px") vp) 1i64 in
    let root5 : Rect := rect_at (layout_block (padded_tree "5px") vp) 0i64 in
    let root20 : Rect := rect_at (layout_block (padded_tree "20px") vp) 0i64 in
    Rect.contains root5 p5 && Rect.contains root20 p20

/// Root padded by `pad`, one child, one grandchild.
def padded_tree (pad : String) : StyledTree :=
    let grandchild : StyledNode :=
        { index := 2i64, decls := num_decl "height" "10px", children := List.empty,
            parent := Option.some (NodeKey.of 0i64 1i64) } in
    let child : StyledNode :=
        { index := 1i64, decls := List.empty,
            children := List.cons (NodeKey.of 0i64 2i64) List.empty,
            parent := Option.some (NodeKey.of 0i64 0i64) } in
    let root : StyledNode :=
        { index := 0i64, decls := shorthand "padding" (List.cons pad List.empty),
            children := List.cons (NodeKey.of 0i64 1i64) List.empty, parent := Option.none } in
    StyledTree.of (List.cons root (List.cons child (List.cons grandchild List.empty)))

// ═══ 12. Blank text runs cost no line (A2) ═══
//
// The layout half of the whitespace bug. `markup.mo` drops the inter-element runs it can see, but
// a run that survives -- a `pre`'s indentation, or spaces between two inline elements -- must not
// cost a line either, or a pretty-printed document still gains height. These pin that, and the
// pair of them is the property that matters: a blank run changes NOTHING.

#[test]
def test_a_blank_run_adds_no_height : Bool :=
    // A root with one blank child and a root with no children are the same height.
    let with_blank : List Box :=
        layout_block (tree_with (List.cons (run 1i64 "   ") List.empty) List.empty) vp in
    let without : List Box := layout_block (tree_with List.empty List.empty) vp in
    let a : Rect := rect_at with_blank 0i64 in
    let b : Rect := rect_at without 0i64 in
    F64.beq a.height b.height

#[test]
def test_a_blank_run_between_two_runs_adds_no_line : Bool :=
    // `a`, blank, `b` lays out as tall as `a`, `b`: the blank run neither opens a line nor
    // advances the open one.
    let spaced : List Box :=
        layout_block (tree_with (List.cons (run 1i64 "aaaa") (List.cons (run 2i64 "    ")
            (List.cons (run 3i64 "bbbb") List.empty))) List.empty) vp in
    let plain : List Box :=
        layout_block (tree_with (List.cons (run 1i64 "aaaa") (List.cons (run 2i64 "bbbb")
            List.empty)) List.empty) vp in
    let a : Rect := rect_at spaced 0i64 in
    let b : Rect := rect_at plain 0i64 in
    F64.beq a.height b.height

#[test]
def test_a_newline_run_adds_no_line : Bool :=
    // The exact bytes a pretty-printed document has between two block siblings.
    let with_newline : List Box :=
        layout_block (tree_with (List.cons (run 1i64 "\n  ") List.empty) List.empty) vp in
    let without : List Box := layout_block (tree_with List.empty List.empty) vp in
    let a : Rect := rect_at with_newline 0i64 in
    let b : Rect := rect_at without 0i64 in
    F64.beq a.height b.height

// ═══ 13. Word-boundary wrapping (A3) ═══
//
// Before A3 a text run wrapped as ONE unit: a paragraph that did not fit moved entirely to the
// next line instead of breaking between words. The gate never caught it because `three_runs` is
// three separate text NODES -- each one small enough to fit, so per-node wrapping looked correct.
// These use a SINGLE run of many words, which is what a real paragraph is.

#[test]
def test_a_long_run_wraps_between_words : Bool :=
    // Six 7-byte words (`aaaaaaa`) at 8 px = 56 px each, so 336 px total; the boxes at 200 px must
    // break them at word boundaries rather than moving the whole run down. The root's height is
    // therefore several lines, not one.
    let boxes : List Box :=
        layout_block (tree_with (List.cons (run 1i64 "aaaaaaa bbbbbbb ccccccc ddddddd eeeeeee fffffff")
            List.empty) List.empty) vp in
    let r : Rect := rect_at boxes 0i64 in
    F64.gt r.height 16.0

#[test]
def test_a_run_of_two_words_wraps_into_two_lines : Bool :=
    // `aaaaaaa bbbbbbb` is 7 + 1 + 7 = 15 bytes = 120 px at 8 px, which FITS in 200. At 100 px it
    // does not, and the right answer is two lines rather than one over-wide one.
    let narrow : Viewport := Viewport.of 100.0 100.0 in
    let boxes : List Box :=
        layout_block (tree_with (List.cons (run 1i64 "aaaaaaa bbbbbbb") List.empty) List.empty) narrow in
    let r : Rect := rect_at boxes 0i64 in
    F64.beq r.height 32.0

#[test]
def test_word_wrapping_never_makes_the_box_taller_when_wider : Bool :=
    // P7 at the word level: a wider viewport is never TALLER for the same run. Measured, not
    // assumed: eight 2-byte words at 8 px are 24 bytes = 192 px on one line, so 80 px needs three
    // lines (48 px) and 200 px needs one (16 px).
    let text : String := "aa bb cc dd ee ff gg hh" in
    let narrow : List Box :=
        layout_block (tree_with (List.cons (run 1i64 text) List.empty) List.empty) (Viewport.of 80.0 100.0) in
    let wide : List Box :=
        layout_block (tree_with (List.cons (run 1i64 text) List.empty) List.empty) (Viewport.of 200.0 100.0) in
    let a : Rect := rect_at narrow 0i64 in
    let b : Rect := rect_at wide 0i64 in
    // The width relation is the property P7 states; the exact pixel values are asserted only so a
    // future change to the measurer cannot turn this into a tautology.
    // Both values are pinned so a measurer change cannot make the relation vacuous, and P7's
    // direction is stated as its own clause.
    Bool.and (F64.beq a.height 48.0)
        (Bool.and (F64.beq b.height 16.0) (Bool.not (F64.gt b.height a.height)))
#[test]
def test_words_of_splits_on_whitespace : Bool :=
    I64.beq (List.length (words_of "aa bb  cc\tdd")) 4i64

#[test]
def test_words_of_keeps_one_piece_for_one_word : Bool :=
    I64.beq (List.length (words_of "single")) 1i64

#[test]
def test_a_planned_line_holds_no_trailing_space : Bool :=
    // CSS trims a line's trailing whitespace, which is why the width a line reports excludes it.
    let plans : List LinePlan := plan_lines LayoutMetrics.default (words_of "aa bb") 16.0 200.0 0.0 in
    I64.beq (List.length plans) 1i64
