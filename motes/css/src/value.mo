/// The stylesheet value model: components, declarations, rules, items, sheets.
///
/// `plans/library-ideas/css.md` §Value model. Three layers, because the printer has
/// to work at every level -- `oak_ui` renders a declaration, a component renders one
/// rule, a page renders a sheet:
///
///     Component  ->  CssDecl / Rule  ->  Sheet
///
/// Two decisions in the shape are load-bearing rather than stylistic:
///
///   * **`comp_number` keeps the SOURCE spelling** (`"0"`, `"0.0"`, `"+0e0"`), so a
///     round-trip reproduces the input instead of normalising through `F64`. The TOML
///     reader made the same choice for date-times, for the same reason: a printer that
///     silently rewrites a value has broken the round-trip property the mote is
///     founded on.
///   * **`Rule.selectors` stays a `List String`.** The selector grammar is Phase 3 and
///     a renderer never pays for it; `Css.parse_selectors` parses on demand. A
///     selector this mote cannot model is still reproduced verbatim, which is what
///     keeps the printer total before the grammar exists.
use std::list {}
use std::derive {derive_copy}
use std::derive {derive_beq}

/// A value component: one of the atoms a declaration's value is made of.
///
/// `comp_function` nests, so a value is a tree (`calc(var(--x) * 2)` is a function
/// whose args are an ident and a number). Everything else is a leaf carrying the
/// exact source text.
#[derive BEq]
pub type Component {
    /// A bare word: a property value keyword (`solid`, `inherit`), a unit-bearing
    /// ident, or a `--custom-property` reference.
    comp_ident (name : String),
    /// A quoted string, WITHOUT its quotes: the printer re-adds them and re-escapes.
    comp_string (value : String),
    /// A number, in its source spelling -- see the header.
    comp_number (value : String),
    /// A `#`-prefixed token: a colour (`#fff`) or an id-ish atom.
    comp_hash (value : String),
    /// `name(args)`: a function call, with its arguments already split.
    comp_function (name : String) (args : List Component),
    /// A `,` separator, as a component rather than as list structure.
    ///
    /// Phase 1's finding, and a deliberate addition to the plan's five constructors.
    /// CSS comma lists appear at TWO levels -- inside a function (`minmax(8rem,
    /// max-content)`) and at the top of a value (`transition: filter 1s, background
    /// 2s`) -- and the two nest, so a `List (List Component)` split would have to
    /// encode which level a comma belongs to. Keeping it as a leaf means ONE reader
    /// (`lex.mo`'s `read_components`) serves both, `render.mo` decides the spacing
    /// (a comma attaches to the component before it, one space after), and the printer
    /// is a fixpoint on the first print for both shapes.
    comp_comma,
}

/// One `prop: value` declaration.
#[derive BEq]
pub struct CssDecl {
    prop : String,
    value : List Component,
    important : Bool,
}

/// One rule: a `,`-separated selector list and its declarations.
///
/// `selectors` are the source spellings, in order, with surrounding trivia already
/// trimmed -- not a parsed selector list. Phase 3 replaces the field's *reader*, not
/// its type, so nothing downstream changes when it lands.
#[derive BEq]
pub struct Rule {
    selectors : List String,
    decls : List CssDecl,
}

/// A sheet item: a rule, or an at-rule with a prelude and a nested body.
///
/// Both at-rule forms fit one constructor: `@import url(x)` is `item_at_rule` with an empty
/// `body` (block-less), and `@media (min-width: 40em) { ... }` carries its nested items. A
/// constructor per form would be a second thing to keep in step with the grammar.
///
/// `prelude` is a `String`, not a `List Component`, and that is the plan's own wording ("prelude
/// kept verbatim") taken literally. It has to be: `@media (max-width: 640px)` does not survive a
/// component list. `(` is an atom stop in `lex.mo` (`calc(...)` is recognised as a FUNCTION, by
/// scanning an ident and looking for `(`), so a prelude that BEGINS with a parenthesis has no
/// component to read -- the list would be empty and the printer would emit a bare `@media {`.
/// Phase 1's `:`-is-a-value-stop rule makes it worse rather than better. A verbatim `String` is
/// both what the plan says and the only shape that round-trips the at-rules the tree ships.
#[derive BEq]
pub type Item {
    item_rule (rule : Rule),
    item_at_rule (name : String) (prelude : String) (body : List Item),
}

/// A whole stylesheet, in source order.
#[derive BEq]
pub struct Sheet {
    items : List Item,
}

// ═══ Copy instances ═══
//
// Every value type here is immutable data whose duplicate IS the right duplicate, the
// shape `motes/oak_ui/src/theme.mo` uses: a renderer reads a `CssDecl`'s `prop` and
// `value` and `important` while building one string, which is ordinary code, not a
// semantic duplicate. Written by hand rather than `#[derive Copy]`: the derive is
// registered by `std::derive` and a mote with an `init`-only dependency cannot reach
// it, but more to the point these are four two-line instances and a comment.

pub instance Copy Component {
    def copy (c : Component) : Pair Component Component := Pair.pair c c
}

pub instance Copy CssDecl {
    def copy (d : CssDecl) : Pair CssDecl CssDecl := Pair.pair d d
}

pub instance Copy Rule {
    def copy (r : Rule) : Pair Rule Rule := Pair.pair r r
}

pub instance Copy Item {
    def copy (i : Item) : Pair Item Item := Pair.pair i i
}

pub instance Copy Sheet {
    def copy (s : Sheet) : Pair Sheet Sheet := Pair.pair s s
}

// ═══ Constructors ═══
//
// Named builders rather than bare literals at call sites: a partial struct literal is
// filled POSITIONALLY on the Rust host (the `Html.RenderOpts` trap,
// `motes/xml_html/src/html.mo`), and a named builder is the documented workaround. The
// same reason `canopy_layout`'s `mk_item` exists.

/// A keyword/id component.
pub def Component.ident (name : String) : Component :=
    Component.comp_ident name

/// A number in its source spelling.
pub def Component.number (value : String) : Component :=
    Component.comp_number value

/// A `#`-token, with the `#` already stripped.
pub def Component.hash (value : String) : Component :=
    Component.comp_hash value

/// A quoted string, with the quotes already stripped.
pub def Component.string (value : String) : Component :=
    Component.comp_string value

/// A function call over already-split arguments.
pub def Component.call (name : String) (args : List Component) : Component :=
    Component.comp_function name args

/// The `,` separator, as a component.
pub def Component.comma : Component := Component.comp_comma

/// A declaration.
pub def CssDecl.of (prop : String) (value : List Component) (important : Bool) : CssDecl :=
    { prop := prop, value := value, important := important }

/// An ordinary (non-`!important`) declaration.
pub def CssDecl.plain (prop : String) (value : List Component) : CssDecl :=
    { prop := prop, value := value, important := false }

/// A rule from a selector list and a declaration list.
pub def Rule.of (selectors : List String) (decls : List CssDecl) : Rule :=
    { selectors := selectors, decls := decls }

/// A rule with one selector.
pub def Rule.one (selector : String) (decls : List CssDecl) : Rule :=
    { selectors := List.cons selector List.empty, decls := decls }

/// A sheet item wrapping a rule.
pub def Item.rule (rule : Rule) : Item :=
    Item.item_rule rule

/// A block-less at-rule (`@import x;`).
pub def Item.at_rule (name : String) (prelude : String) : Item :=
    Item.item_at_rule name prelude List.empty

/// A nested at-rule (`@media (...) { ... }`).
pub def Item.at_block (name : String) (prelude : String) (body : List Item) : Item :=
    Item.item_at_rule name prelude body

/// An at-rule's prelude (`(max-width: 640px)`, `oak-spin`), verbatim. `""` for a rule.
pub def Item.prelude (i : Item) : String :=
    match i {
        Item.item_rule _ => "",
        Item.item_at_rule _ prelude _ => prelude,
    }

/// An at-rule's name (`media`, `keyframes`), or `""` for a rule.
pub def Item.at_name (i : Item) : String :=
    match i {
        Item.item_rule _ => "",
        Item.item_at_rule name _ _ => name,
    }

/// An at-rule's nested items; empty for a rule and for a block-less at-rule.
pub def Item.body (i : Item) : List Item :=
    match i {
        Item.item_rule _ => List.empty,
        Item.item_at_rule _ _ body => body,
    }

/// A sheet over `items`.
pub def Sheet.of (items : List Item) : Sheet :=
    { items := items }

/// The empty sheet.
pub def Sheet.empty : Sheet :=
    { items := List.empty }

// ═══ Accessors ═══

/// A declaration's property name.
pub def CssDecl.prop (d : CssDecl) : String := d.prop

/// A declaration's value components.
pub def CssDecl.value (d : CssDecl) : List Component := d.value

/// Whether the declaration was marked `!important`.
pub def CssDecl.important (d : CssDecl) : Bool := d.important

/// A rule's selector spellings, in source order.
pub def Rule.selectors (r : Rule) : List String := r.selectors

/// A rule's declarations, in source order.
pub def Rule.decls (r : Rule) : List CssDecl := r.decls

/// A sheet's items, in source order.
pub def Sheet.items (s : Sheet) : List Item := s.items

/// How many items a sheet holds (rules and at-rules together).
pub def Sheet.item_count (s : Sheet) : I64 :=
    List.length s.items

/// How many declarations a rule holds.
pub def Rule.decl_count (r : Rule) : I64 :=
    List.length r.decls

/// A rule's specificity placeholder: Phase 3 computes the real rank. Here it is the
/// number of simple components in the selector, which is monotone but not the CSS
/// rule -- deliberately, so that nothing can mistake it for the cascade's ordering.
pub def Rule.selector_count (r : Rule) : I64 :=
    List.length r.selectors
