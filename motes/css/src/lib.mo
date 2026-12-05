// The CSS mote's library root -- bare `use css` resolves here.
//
// Explicit re-exports, no `{*}` globs (`parsec`'s `lib.mo` doctrine). Phase 0 ships
// the value model, the printer and the error type; the parser (`Css.parse`) arrives at
// Phase 2 and the selector/matching/cascade surface at Phases 3-4. A caller writing
// against this hub today builds a `Sheet` by hand and renders it, which is exactly the
// Phase 0 gate.
//
// The three layers, in the order a printer walks them:
//
//     Component  ->  CssDecl / Rule  ->  Sheet

pub use lib::error {
    CssError, CssError.offset, CssError.message, CssError.position,
    CssError.render, CssError.is_unsupported,
}

pub use lib::value {
    Component, Component.ident, Component.number, Component.hash,
    Component.string, Component.call,
    CssDecl, CssDecl.of, CssDecl.plain, CssDecl.prop, CssDecl.value, CssDecl.important,
    Rule, Rule.of, Rule.one, Rule.selectors, Rule.decls,
    Rule.decl_count, Rule.selector_count,
    Item, Item.rule, Item.at_rule, Item.at_block,
    Sheet, Sheet.of, Sheet.empty, Sheet.items, Sheet.item_count,
}

pub use lib::render {
    RenderOpts, RenderOpts.of, RenderOpts.pretty, RenderOpts.compact,
    Sheet.render, Sheet.to_string, Sheet.to_string_min,
    Rule.render, CssDecl.render, Item.render,
}
