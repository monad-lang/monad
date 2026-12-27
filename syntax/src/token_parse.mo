/// Token-level parser combinators.
///
/// These operate on `TokenStream` (a cursor over `List Token`) rather than
/// on raw text. The byte-oriented `Input` class in `parsec` does not fit
/// token streams — tokens are the unit of consumption, not bytes.
///
/// ## Affine discipline
///
/// The self-hosted affine checker cannot always resolve the concrete type
/// of a pattern-bound variable through generic types. Match scrutinees
/// carry explicit type annotations (`match (expr : Option Token)`) so the
/// checker sees concrete types, and each pattern-bound variable is used at
/// most once — fields needed more than once are extracted via annotated
/// `let` bindings (their types are `Copy`).

use lib::token {Token, TokKind, TokenStream, Gap, Lex.kind_tag}

/// The result of a token-level parse.
pub type TokParseResult O {
    tok_success (remaining : TokenStream) (output : O),
    tok_fail (error : TokParseError),
}

/// A token-level parse error: absolute byte offset and a message.
pub struct TokParseError {
    offset : I64,
    message : String,
}

pub instance Copy TokParseError {
    def copy (e : TokParseError) : Pair TokParseError TokParseError := Pair.pair e e
}

/// Build a failure at the current stream position.
pub def tok_err (ts : TokenStream) (msg : String) : TokParseResult A :=
    let e : TokParseError := { offset := ts.offset, message := msg } in
    TokParseResult.tok_fail e

/// Match a token of a specific kind. Returns the token's text.
pub def tok_tag_kind (ts : TokenStream) (kind : TokKind) : TokParseResult String :=
    match (TokenStream.head ts : Option Token) {
        Option.some t =>
            let tkind : TokKind := t.kind in
            let ttext : String := t.text in
            if I64.beq (Lex.kind_tag tkind) (Lex.kind_tag kind)
            then TokParseResult.tok_success (TokenStream.advance ts) ttext
            else tok_err ts ("expected " ++ kind_name kind ++ ", got " ++ kind_name tkind),
        Option.none => tok_err ts "unexpected end of input",
    }

/// Match a token with specific verbatim text. Returns the token.
pub def tok_tag_text (ts : TokenStream) (text : String) : TokParseResult Token :=
    match (TokenStream.head ts : Option Token) {
        Option.some t =>
            let ttext : String := t.text in
            if String.beq ttext text
            then TokParseResult.tok_success (TokenStream.advance ts) t
            else tok_err ts ("expected '" ++ text ++ "', got '" ++ ttext ++ "'"),
        Option.none => tok_err ts ("expected '" ++ text ++ "', got end of input"),
    }

/// Match a token satisfying a predicate. Returns the token.
pub def tok_satisfy (ts : TokenStream) (pred : Token -> Bool) (msg : String) : TokParseResult Token :=
    match (TokenStream.head ts : Option Token) {
        Option.some t =>
            if pred t
            then TokParseResult.tok_success (TokenStream.advance ts) t
            else tok_err ts msg,
        Option.none => tok_err ts msg,
    }

/// Match an identifier (word token that is not a keyword).
pub def tok_identifier (ts : TokenStream) : TokParseResult String :=
    match tok_satisfy ts
        (fn t =>
            I64.beq (Lex.kind_tag t.kind) (Lex.kind_tag TokKind.word))
        "expected identifier" {
        TokParseResult.tok_success rem t => TokParseResult.tok_success rem t.text,
        TokParseResult.tok_fail e => TokParseResult.tok_fail e,
    }

/// Match a number literal. Returns the token text.
pub def tok_number (ts : TokenStream) : TokParseResult String :=
    tok_tag_kind ts TokKind.number

/// Match a string literal. Returns the token text.
pub def tok_string (ts : TokenStream) : TokParseResult String :=
    tok_tag_kind ts TokKind.str_lit

/// Check for end of stream.
pub def tok_eof (ts : TokenStream) : TokParseResult Unit :=
    match (TokenStream.head ts : Option Token) {
        Option.none => TokParseResult.tok_success ts Unit.unit,
        Option.some t =>
            let ttext : String := t.text in
            tok_err ts ("expected end of input, got '" ++ ttext ++ "'"),
    }

/// Map a function over a parse result's output.
pub def tok_map (f : A -> B) (r : TokParseResult A) : TokParseResult B :=
    match r {
        TokParseResult.tok_success rem out => TokParseResult.tok_success rem (f out),
        TokParseResult.tok_fail e => TokParseResult.tok_fail e,
    }

/// Sequence two parsers: run the first, then the second on the remainder.
pub def tok_bind (r : TokParseResult A) (f : A -> TokenStream -> TokParseResult B) : TokParseResult B :=
    match r {
        TokParseResult.tok_success rem out => f out rem,
        TokParseResult.tok_fail e => TokParseResult.tok_fail e,
    }

/// Try the first parser; if it fails, try the second on the original input.
pub def tok_alt (r1 : TokenStream -> TokParseResult A) (r2 : TokenStream -> TokParseResult A) (ts : TokenStream) : TokParseResult A :=
    match r1 ts {
        TokParseResult.tok_success rem out => TokParseResult.tok_success rem out,
        TokParseResult.tok_fail _ => r2 ts,
    }

/// Optional parser: returns `some` on success, `none` on failure (without
/// consuming input on failure).
pub def tok_opt (p : TokenStream -> TokParseResult A) (ts : TokenStream) : TokParseResult (Option A) :=
    match p ts {
        TokParseResult.tok_success rem out => TokParseResult.tok_success rem (Option.some out),
        TokParseResult.tok_fail _ => TokParseResult.tok_success ts Option.none,
    }

/// Zero or more repetitions of a parser.
#[partial]
pub def tok_many (p : TokenStream -> TokParseResult A) (ts : TokenStream) (acc : List A) : TokParseResult (List A) :=
    match p ts {
        TokParseResult.tok_success rem out =>
            if I64.beq rem.pos ts.pos
            then TokParseResult.tok_success rem (List.reverse acc)
            else tok_many p rem (List.cons out acc),
        TokParseResult.tok_fail _ => TokParseResult.tok_success ts (List.reverse acc),
    }

/// Helper: human-readable name for a TokKind.
def kind_name (k : TokKind) : String :=
    match k {
        TokKind.word => "identifier",
        TokKind.number => "number",
        TokKind.str_lit => "string",
        TokKind.comment => "comment",
        TokKind.opener => "opener",
        TokKind.closer => "closer",
        TokKind.sep => "separator",
        TokKind.op => "operator",
        TokKind.punct => "punctuation",
    }
