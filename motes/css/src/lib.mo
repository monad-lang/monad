// The CSS mote's library root -- bare `use css` resolves here.
//
// Explicit re-exports, no `{*}` globs (`parsec`'s `lib.mo` doctrine). Phase 0 shipped the
// value model, the printer and the error type; Phase 1 added the lexer (cursor, trivia,
// token and component scanners) and the declaration grammar (`parse/decl.mo`); Phase 2 adds
// the sheet walk (`parse/rule.mo`: selector text, rule bodies, at-rule bodies); Phase 3 adds the
// selector grammar and specificity (`selector.mo`, `parse/selection.mo`); Phase 4 adds the element view,
// matching and the cascade (`cascade.mo`, `match.mo`). All four phases of
// `plans/library-ideas/css.md` are in.
//
// The three layers, in the order a printer walks them:
//
//     Component  ->  CssDecl / Rule  ->  Sheet
//
// and the reader that builds a `Component` list from bytes sits in `lib::lex`, which is
// deliberately NOT re-exported wholesale: its twenty scanners are implementation vocabulary,
// and a caller wants the two entry points in `lib::parse` rather than the scanners under them.
// `Cursor` is the exception -- a caller that parses a declaration against a position of its
// own (Phase 2's sheet walk) has to be able to name it.

pub use lib::error {
    CssError, CssError.offset, CssError.message, CssError.position,
    CssError.render, CssError.is_unsupported,
}

pub use lib::value {
    Component, Component.ident, Component.number, Component.hash,
    Component.string, Component.call, Component.comma,
    CssDecl, CssDecl.of, CssDecl.plain, CssDecl.prop, CssDecl.value, CssDecl.important,
    Rule, Rule.of, Rule.one, Rule.selectors, Rule.decls,
    Rule.decl_count, Rule.selector_count,
    Item, Item.rule, Item.at_rule, Item.at_block, Item.prelude,
    Sheet, Sheet.of, Sheet.empty, Sheet.items, Sheet.item_count,
}

pub use lib::render {
    RenderOpts, RenderOpts.of, RenderOpts.pretty, RenderOpts.compact,
    Sheet.render, Sheet.to_string, Sheet.to_string_min,
    Rule.render, CssDecl.render, Item.render,
}

// Phase 1: the cursor, so a caller can hold a position across declarations.
pub use lib::lex {Cursor, Cursor.of, Cursor.at, Cursor.offset, Cursor.remaining, Cursor.at_end}

// Phase 3: the selector grammar and specificity.
pub use lib::selector {
    Selector, Selector.of, Selector.single, Selector.parts, Selector.combs, Selector.text,
    Selector.part_count, Selector.specificity,
    Simple, Simple.type_sel, Simple.cls, Simple.id, Simple.attr, Simple.attr_op,
    Simple.pseudo, Simple.pseudo_arg,
    Combinator, Specificity,
    Specificity.of, Specificity.none, Specificity.add, Specificity.lt, Specificity.eq,
    Specificity.max, Specificity.ids, Specificity.classes, Specificity.types,
    Specificity.to_string, specificity_of_text,
}
pub use lib::parse::selection {parse_selector}

// Phase 4: the element view, matching, and the cascade.
pub use lib::cascade {
    CssElement, CssElement.of, CssElement.with_attr, CssElement.with_parent, CssElement.with_prev,
    CssElement.tag, CssElement.attr, CssElement.has_attr, CssElement.has_class, CssElement.parent,
    CssElement.prev, CssElement.attrs,
    Origin, Origin.origin_author, Origin.origin_user, Origin.origin_user_agent,
    Matched, Matched.of, Matched.decl, Matched.specificity, Matched.order, Matched.lt,
    origin_rank, le_i64, ge_i64, word_member, is_sep_at,
}
pub use lib::matching {
    matches, match_simple, match_attr, match_pseudo, supports_pseudo,
    matched_declarations, matched_declarations_parsed, parse_sheet_selectors, ParsedItem,
    best_selector_specificity, cascade, cascade_property,
    append_matched, prefix_of, suffix_of, contains,
}

// Phase 1: the declaration grammar. Phase 2: the sheet walk.
pub use lib::parse {
    Css.parse, Css.parse_with, Css.parse_declaration, Css.parse_declaration_text,
}
