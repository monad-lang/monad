/// Monad's reserved words, and the membership test over them.
///
/// Re-exported from `syntax::keywords` — the single source of truth for the
/// keyword list. This file exists so existing `use lib::parser::keywords`
/// imports in `lang/` continue to work without changes.

pub use syntax::keywords {kw_list, is_keyword}
