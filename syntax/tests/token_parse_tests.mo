/// Tests for the token-level parser combinators.
///
/// These verify that the combinators correctly consume TokenStream input
/// and that the lexer + token parser pipeline works end to end.

use syntax::lib {
    Lex.lex, TokenStream, strip_comments,
    TokParseResult, tok_tag_text, tok_identifier,
    tok_number, tok_string, tok_eof, tok_alt, tok_opt, tok_many,
}

open TokParseResult {tok_success, tok_fail}

/// Helper: lex a source string and return a TokenStream (comments stripped).
def lex_stream (src : String) : TokenStream :=
    match Lex.lex src {
        Result.ok tokens => TokenStream.of_list (strip_comments tokens),
        Result.err _ => TokenStream.of_list List.empty,
    }

/// Helper: extract the output from a successful parse, or a default.
def get_output (r : TokParseResult A) (default : A) : A :=
    match r {
        tok_success _ out => out,
        tok_fail _ => default,
    }

#[test]
def test_tok_identifier : Bool :=
    let ts := lex_stream "hello" in
    match tok_identifier ts {
        tok_success _ name => String.beq name "hello",
        tok_fail _ => false,
    }

#[test]
def test_tok_number : Bool :=
    let ts := lex_stream "42" in
    match tok_number ts {
        tok_success _ text => String.beq text "42",
        tok_fail _ => false,
    }

#[test]
def test_tok_string : Bool :=
    let ts := lex_stream "\"hello\"" in
    match tok_string ts {
        tok_success _ text => String.beq text "\"hello\"",
        tok_fail _ => false,
    }

#[test]
def test_tok_tag_text : Bool :=
    let ts := lex_stream "def" in
    match tok_tag_text ts "def" {
        tok_success _ _ => true,
        tok_fail _ => false,
    }

#[test]
def test_tok_tag_text_wrong : Bool :=
    let ts := lex_stream "let" in
    match tok_tag_text ts "def" {
        tok_success _ _ => false,
        tok_fail _ => true,
    }

#[test]
def test_tok_eof_empty : Bool :=
    let ts := lex_stream "" in
    match tok_eof ts {
        tok_success _ _ => true,
        tok_fail _ => false,
    }

#[test]
def test_tok_eof_not_empty : Bool :=
    let ts := lex_stream "x" in
    match tok_eof ts {
        tok_success _ _ => false,
        tok_fail _ => true,
    }

#[test]
def test_tok_alt_first : Bool :=
    let ts := lex_stream "42" in
    match tok_alt tok_number tok_identifier ts {
        tok_success _ text => String.beq text "42",
        tok_fail _ => false,
    }

#[test]
def test_tok_alt_second : Bool :=
    let ts := lex_stream "hello" in
    match tok_alt tok_number tok_identifier ts {
        tok_success _ text => String.beq text "hello",
        tok_fail _ => false,
    }

#[test]
def test_tok_opt_present : Bool :=
    let ts := lex_stream "42" in
    match tok_opt tok_number ts {
        tok_success _ opt =>
            match opt {
                Option.some text => String.beq text "42",
                Option.none => false,
            },
        tok_fail _ => false,
    }

#[test]
def test_tok_opt_absent : Bool :=
    let ts := lex_stream "hello" in
    match tok_opt tok_number ts {
        tok_success _ opt =>
            match opt {
                Option.none => true,
                Option.some _ => false,
            },
        tok_fail _ => false,
    }

#[test]
def test_tok_many_identifiers : Bool :=
    let ts := lex_stream "a b c" in
    match tok_many tok_identifier ts List.empty {
        tok_success _ ids => I64.beq (List.length ids) 3,
        tok_fail _ => false,
    }

#[test]
def test_strip_comments : Bool :=
    let ts := lex_stream "// comment\nhello" in
    match tok_identifier ts {
        tok_success _ name => String.beq name "hello",
        tok_fail _ => false,
    }

#[test]
def test_lex_then_parse_sequence : Bool :=
    let ts := lex_stream "def foo" in
    match tok_tag_text ts "def" {
        tok_fail _ => false,
        tok_success rest _ =>
            match tok_identifier rest {
                tok_success _ name => String.beq name "foo",
                tok_fail _ => false,
            },
    }
