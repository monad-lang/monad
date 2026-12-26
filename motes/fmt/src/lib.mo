/// The fmt mote's library root -- bare `use fmt` resolves here.
///
/// Small on purpose (`lang/src/lib.mo`'s doctrine): types and the entry
/// points a consumer needs, not a mirror of every module. The tokenizer
/// lives in the `syntax` mote; a tool that wants only the tokenizer names
/// `syntax::` for it.

pub use lib::config {FmtConfig, LineEnding}

pub use syntax::lib {
    Gap, LexError, TokKind, Token,
    Lex.gap_tight, Lex.kind_tag, Lex.lex, Lex.lines, Lex.same_token,
}

pub use lib::highlight {
    HlClass, Span, Highlight.css_class, Highlight.is_keyword, Highlight.spans,
}

pub use lib::fmt {
    Fmt.default_config, Fmt.format_source, Fmt.is_formatted, FmtError,
}

pub use lib::diff {Diff.unified}
