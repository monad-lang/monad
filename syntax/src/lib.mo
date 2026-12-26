/// The syntax mote: Monad's lexical grammar as a single source of truth.
///
/// Re-exports the tokenizer, token types, keywords, operator characters, and
/// character predicates. Consumers (`lang/`, `fmt/`, LSP, linters) import from
/// here.

pub use lib::token {
    TokKind, Token, Gap, LexError, Scan,
    TokenStream, strip_comments,
    Lex.kind_tag, Lex.same_token, Lex.gap_tight,
}
pub use lib::token_parse {
    TokParseResult, TokParseError,
    tok_err, tok_tag_kind, tok_tag_text, tok_satisfy,
    tok_identifier, tok_number, tok_string, tok_eof,
    tok_map, tok_bind, tok_alt, tok_opt, tok_many,
}
pub use lib::lexer {Lex.lex, Lex.lines}
pub use lib::keywords {kw_list, is_keyword}
pub use lib::op_chars {op_chars, is_op_char}
pub use lib::char_preds {
    is_hex_byte, is_ident_start_byte, is_op_byte, utf8_width,
    is_digit_byte, is_digit_or_underscore_byte,
    is_ident_char_byte, is_space_byte,
}
