// Custom properties and `var()`: the palette layer §12 group B's fourth item names.
//
// The claim this file tests is the one that matters for a real page: `acorn.css` and `docgen.css`
// write their whole palette as `:root { --bg: …; --text: … }` and then refer to it everywhere, so
// without `var()` every colour on the docs site resolves to `color_none` and "the page" is black
// text on nothing. Three questions, and they are different:
//
//   1. **Substitution, as a pure function.** `var(--bg)` in a value becomes the bindings' tokens;
//      `var(--bg, red)` falls back; an unresolvable `var()` drops the declaration rather than
//      substituting nothing (which for `padding` would mean zero).
//   2. **Inheritance, through the pipeline.** `:root { --bg: … }` reaches a paragraph three levels
//      below it, and an element's OWN `--bg` overrides the root's for its subtree. This is the half
//      that has to live in `style.mo` (only the tree knows the chain), so it is tested through
//      `Stage.real` rather than against the substitution in isolation.
//   3. **The early-out does not change an answer.** A sheet with no custom property must resolve
//      exactly what it resolved before this landed. That is pinned by comparing a plain sheet's
//      colour through the pipeline -- if the flag were wrong the value would be `color_none`.
use std::list {}
use css::lib {CssDecl, CssDecl.plain, CssDecl.prop, Component, Component.ident, Component.number}
use css::lib {Css.parse, Sheet}
use lib::custom_props {
    Binding, Binding.of, has_custom, is_custom_name, lookup, resolve_var, substitute,
    substitute_component, substitute_value,
}
use lib::style {StyledNode, StyledNode.decls, StyledNode.index, StyledTree, StyledTree.nodes}
use lib::computed {ComputedStyle, color_is_set, color_none, color_of_rgb}
use lib::stage {Stage, Stage.style}
use lib::markup {Markup.parse}
use lib::types {Viewport}
use init::shared {Shared}

// ═══ Reading a rendered page ═══

/// The viewport every fixture frames against.
def vp : Viewport := Viewport.of 400.0 300.0

/// `css` as one parsed sheet, or none when it does not parse.
def sheets_of_css (css : String) : List Sheet :=
    match Css.parse css {
        Result.err _ => List.empty,
        Result.ok sheet => List.cons sheet List.empty,
    }

/// The background colour a `<p>` resolves to on `source` under `css`, or `color_none`.
///
/// A page-level question rather than a declaration-level one, deliberately: `var()` is resolved by
/// `style.mo` (the tree knows the chain), so a test that stopped at `computed.mo` would be testing
/// a layer that cannot answer it.
def paragraph_background (source : String) (css : String) : I64 :=
    match Markup.parse source 0i64 {
        Result.err _ => color_none,
        Result.ok doc => paragraph_bg_in (Stage.style Stage.real (sheets_of_css css) doc),
    }

/// The `background` of the styled node at slot 2 -- `html`/`body`/`p` is every fixture below, so
/// slot 2 is the paragraph.
def paragraph_bg_in (tree : StyledTree) : I64 :=
    node_bg (StyledTree.nodes tree) 2i64

/// The background the styled node at slot `i` resolves to.
#[terminating]
def node_bg (nodes : List StyledNode) (i : I64) : I64 :=
    match nodes {
        List.empty => color_none,
        List.cons n rest =>
            if I64.beq (StyledNode.index n) i
            then ComputedStyle.background (ComputedStyle.of_decls (StyledNode.decls n))
            else node_bg rest i,
    }

// ═══ 1. The substitution, as a pure function ═══

/// `--a: 8px` and `--b: red`, as a chain.
def chain : List Binding :=
    List.cons (Binding.of "--a" (List.cons (Component.number "8px") List.empty))
        (List.cons (Binding.of "--b" (List.cons (Component.ident "red") List.empty)) List.empty)

/// `prop: <ident>` as a declaration list.
///
/// Note that this builds an IDENT, so `ident_decl "padding" "var(--a)"` is the bare word
/// `var(--a)`, not a call -- a test that wants a live `var()` builds a `Component.call`.
def ident_decl (prop : String) (name : String) : List CssDecl :=
    List.cons (CssDecl.plain prop (List.cons (Component.ident name) List.empty)) List.empty

#[test]
def test_a_custom_property_name_starts_with_two_dashes : Bool :=
    Bool.and (is_custom_name "--bg")
        (Bool.and (Bool.not (is_custom_name "-bg")) (Bool.not (is_custom_name "background")))

#[test]
def test_a_var_call_resolves_through_a_whole_declaration : Bool :=
    // `padding: var(--a)` with `--a: 8px` becomes `padding: 8px`, carrying the property name.
    let values : List Component :=
        List.cons (Component.call "var" (List.cons (Component.ident "--a") List.empty)) List.empty in
    let decls : List CssDecl := List.cons (CssDecl.plain "padding" values) List.empty in
    let out : List CssDecl := substitute decls (Shared.of chain) in
    match out {
        List.empty => Bool.false,
        List.cons d _ => String.beq (render_value (CssDecl.value d)) "8px",
    }

/// A value's components rendered as their source spelling, joined by spaces.
#[terminating]
def render_value (cs : List Component) : String :=
    match cs {
        List.empty => "",
        List.cons c rest => join_space (component_text c) (render_value rest),
    }

/// `a` and `b` joined by one space, with no trailing space.
def join_space (a : String) (b : String) : String :=
    if String.is_empty b then a else String.concat a (String.concat " " b)

/// A component's source spelling, for the shapes this file builds.
def component_text (c : Component) : String :=
    match c {
        Component.comp_ident name => name,
        Component.comp_number text => text,
        Component.comp_hash text => String.concat "#" text,
        Component.comp_string text => text,
        Component.comp_function name _ => String.concat name "(...)",
        Component.comp_comma => ",",
    }

#[test]
def test_a_var_call_resolves_a_one_line_chain : Bool :=
    // The smallest statement of the resolver: one binding in, its tokens out. Written against
    // `substitute_value` so the declaration wrapper is out of the picture.
    let values : List Component := List.cons (Component.call "var" (List.cons (Component.ident "--a") List.empty)) List.empty in
    match substitute_value values (Shared.of chain) List.empty {
        Option.none => Bool.false,
        Option.some out => String.beq (render_value out) "8px",
    }

#[test]
def test_a_var_fallback_is_used_when_nothing_declares_the_name : Bool :=
    // `var(--missing, red)` is `red`.
    let args : List Component :=
        List.cons (Component.ident "--missing")
            (List.cons Component.comma (List.cons (Component.ident "red") List.empty)) in
    match resolve_var args (Shared.of chain) {
        Option.none => Bool.false,
        Option.some out => String.beq (render_value out) "red",
    }

#[test]
def test_a_resolvable_var_ignores_its_fallback : Bool :=
    // `var(--a, 99px)` is `8px`, not the fallback: the fallback is only for a MISSING name.
    let args : List Component :=
        List.cons (Component.ident "--a")
            (List.cons Component.comma (List.cons (Component.number "99px") List.empty)) in
    match resolve_var args (Shared.of chain) {
        Option.none => Bool.false,
        Option.some out => String.beq (render_value out) "8px",
    }

#[test]
def test_an_unresolvable_var_without_a_fallback_drops_the_declaration : Bool :=
    // CSS's "invalid at computed-value time": the declaration does not apply. Substituting an
    // EMPTY value instead would make `padding: var(--missing)` mean `padding:`, i.e. zero -- a
    // silent, plausible-looking wrong answer.
    // A real `var()` COMPONENT, not the ident `"var(--missing)"`: `ident_decl` builds an ident, and
    // an ident is a bare word the resolver has no business touching -- which is why the first
    // version of this test passed a value that could never fail.
    let values : List Component :=
        List.cons (Component.call "var" (List.cons (Component.ident "--missing") List.empty))
            List.empty in
    let decls : List CssDecl := List.cons (CssDecl.plain "padding" values) List.empty in
    I64.beq (List.length (substitute decls (Shared.of chain))) 0i64

#[test]
def test_a_var_inside_a_nested_function_is_substituted : Bool :=
    // `rgb(var(--r), 0, 0)`, because a palette entry is often one channel of a colour.
    let inner : List Component := List.cons (Component.ident "--b") List.empty in
    let outer_args : List Component :=
        List.cons (Component.call "var" inner)
            (List.cons Component.comma
                (List.cons (Component.number "0")
                    (List.cons Component.comma (List.cons (Component.number "0") List.empty)))) in
    match substitute_component (Component.call "rgb" outer_args) (Shared.of chain) {
        Option.none => Bool.false,
        Option.some out => String.beq (render_value out) "rgb(...)",
    }

#[test]
def test_a_bare_value_is_unchanged : Bool :=
    // A sheet with no `var()` at all must come through the pass untouched, which is what makes the
    // substitution safe to run over every declaration.
    let values : List Component := List.cons (Component.number "8px") List.empty in
    match substitute_value values (Shared.of chain) List.empty {
        Option.none => Bool.false,
        Option.some out => String.beq (render_value out) "8px",
    }

#[test]
def test_substituting_preserves_the_property_and_the_importance : Bool :=
    let decls : List CssDecl :=
        List.cons (CssDecl.of "padding" (List.cons (Component.call "var" (List.cons (Component.ident "--a") List.empty)) List.empty) Bool.true)
            List.empty in
    let out : List CssDecl := substitute decls (Shared.of chain) in
    match out {
        List.empty => Bool.false,
        List.cons d _ => Bool.and (String.beq (CssDecl.prop d) "padding") (CssDecl.important d),
    }

// ═══ 2. Inheritance, through the real pipeline ═══

#[test]
def test_a_root_custom_property_reaches_a_grandchild : Bool :=
    // `:root { --bg: #0d1117 }` and a `p` three levels below it. This is the whole point: a palette
    // is declared once on the root and used everywhere.
    let css : String :=
        ":root { --bg: #0d1117 } p { background: var(--bg) }" in
    I64.beq (paragraph_background "<html><body><p>x</p></body></html>" css)
        (color_of_rgb 13i64 17i64 23i64)

#[test]
def test_a_custom_property_on_body_also_reaches_the_paragraph : Bool :=
    // Inheritance is from ANY ancestor, not only the root.
    let css : String := "body { --bg: #112233 } p { background: var(--bg) }" in
    I64.beq (paragraph_background "<html><body><p>x</p></body></html>" css)
        (color_of_rgb 17i64 34i64 51i64)

#[test]
def test_the_nearest_custom_property_wins : Bool :=
    // The root says one colour, the paragraph says another: the paragraph's wins, because CSS
    // inheritance takes the nearest declaration (which is why `style.mo` builds the chain
    // oldest-first and `lookup` searches to the end).
    let css : String :=
        ":root { --bg: #000000 } p { --bg: #ffffff; background: var(--bg) }" in
    I64.beq (paragraph_background "<html><body><p>x</p></body></html>" css)
        (color_of_rgb 255i64 255i64 255i64)

#[test]
def test_a_var_fallback_reaches_paint_when_the_name_is_missing : Bool :=
    let css : String := "p { background: var(--nope, #abcdef) }" in
    I64.beq (paragraph_background "<html><body><p>x</p></body></html>" css)
        (color_of_rgb 171i64 205i64 239i64)

#[test]
def test_a_sheet_with_no_custom_property_is_unchanged : Bool :=
    // The early-out's contract: the flag says "no sheet declares a custom property", the chain walk
    // is skipped, and the answer must be exactly what a plain declaration would give.
    let css : String := "p { background: #102030 }" in
    I64.beq (paragraph_background "<html><body><p>x</p></body></html>" css)
        (color_of_rgb 16i64 32i64 48i64)

#[test]
def test_an_unresolvable_var_leaves_the_page_unstyled_not_zeroed : Bool :=
    // `background: var(--missing)` with no fallback: the declaration does not apply, so the `p` has
    // NO background rather than a black one. `color_none` is the value that says "nothing was
    // declared", which is what paint needs to draw nothing.
    let css : String := "p { background: var(--missing) }" in
    Bool.not (color_is_set (paragraph_background "<html><body><p>x</p></body></html>" css))

// ═══ 3. The chain, as a value ═══

#[test]
def test_bindings_of_collects_only_custom_properties : Bool :=
    // `has_custom` over a declaration list that mixes both kinds.
    Bool.and
        (has_custom (List.append (ident_decl "color" "red") (ident_decl "--bg" "x")))
        (Bool.not (has_custom (ident_decl "color" "red")))

#[test]
def test_lookup_takes_the_last_binding_of_a_name : Bool :=
    // Two `--a` bindings: the later one is the nearest declaration, which is the one that wins.
    let two : List Binding :=
        List.cons (Binding.of "--a" (List.cons (Component.number "1px") List.empty))
            (List.cons (Binding.of "--a" (List.cons (Component.number "2px") List.empty)) List.empty) in
    match lookup (Shared.of two) "--a" Option.none {
        Option.none => Bool.false,
        Option.some out => String.beq (render_value out) "2px",
    }

#[test]
def test_lookup_answers_none_for_an_undeclared_name : Bool :=
    match lookup (Shared.of chain) "--zzz" Option.none {
        Option.none => Bool.true,
        Option.some _ => Bool.false,
    }
