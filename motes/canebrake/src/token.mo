/// Tokens: the kind, the span, and the two facts the PARSER needs and the
/// lexer must therefore report.
///
/// ## The kind is a sum type, and that is the right shape here
///
/// A token's identity is a KIND plus a payload (`ident "x"` vs `punct "="` vs
/// `number 1.0`), so a sum type is what the data is. It is NOT the unboxed
/// `I64`-tagged shape §5.2 uses for opcodes, and the difference is measured
/// rather than stylistic: a token list is walked once by the parser and thrown
/// away, while a `Chunk` is walked by every instruction of every run. Paying a
/// constructor per token once is cheap; paying one per opcode per execution is
/// not.
///
/// ## The two flags are not decoration
///
/// 1. **`newline_before`** is Automatic Semicolon Insertion's trigger. The
///    lexer is the ONLY component that can see whether a line terminator came
///    between two tokens -- by the time the parser sees `return` and a
///    following `(`, the newline is gone. ASI's three rules are therefore
///    surfaced as a flag here and DECIDED in the parser, which is the split
///    the spec implies and Phase 1's gate requires.
/// 2. **`escaped`** marks an identifier that contained a `\u` escape. The
///    spec says such a token is never a keyword and never a punctuator (a
///    `\u0069f` is an identifier spelled `if`, not the `if` keyword), so the
///    parser and the early-error pass need to know.
///
/// ## A span is bytes, not characters
///
/// `start`/`end` are absolute BYTE offsets into the source, so a diagnostic
/// can point at the exact byte. A JavaScript string's LENGTH is code units
/// (§4.1) but a token's SPAN is bytes, and conflating the two is how caret
/// placement goes wrong on non-ASCII input.
///
/// ## A literal's payload is `CbStr`, not `String`
///
/// A string or template literal's VALUE is a sequence of UTF-16 code units
/// (§4.1), and a Monad `String` is UTF-8, which cannot hold a lone surrogate.
/// `"\uD800"` is a legal one-unit JavaScript string, so decoding the literal
/// into a `String` at the lexer would either lose it (U+FFFD) or need a second
/// pass to recover. The lexer decodes straight into `CbStr`, and the payload is
/// what the AST will carry.
use lib::error {CbSpan}
use lib::string {CbStr, cb_text_of_units, CbStr.to_units}

/// What sort of token this is.
pub type CbTokKind {
    /// End of input. Always the last token in a lex, and never absent: a
    /// parser that runs off the end sees this rather than an empty list.
    cb_tk_eof,
    /// A name that is not a keyword, with the identifier's text.
    cb_tk_ident (name : String),
    /// A reserved word: the identifier's text, which a parser matches.
    cb_tk_keyword (word : String),
    /// A numeric literal: its `F64` value, and whether the source said
    /// integer (no `.`, no exponent) so `1` and `1.0` stay distinguishable.
    cb_tk_number (value : F64) (is_int : Bool),
    /// A string literal: its decoded value as UTF-16 code units.
    cb_tk_string (text : CbStr),
    /// A template literal WITHOUT substitutions (`` `abc` ``), kept distinct
    /// from a quoted string so the PARSER can tell a tagged template
    /// (`` tag`abc` ``, which is one expression) from two adjacent expressions
    /// (`a "b"`, which is a syntax error). A backtick string is not a quoted
    /// string, and conflating the two would parse `a "b"` as a call.
    cb_tk_template_plain (text : CbStr),
    /// A punctuator: its byte string (`"==="`, `">>="`), longest match first.
    cb_tk_punct (text : String),
    /// A regular-expression literal: pattern and flags, undecoded (the
    /// grammar belongs to `motes/regex`, not here).
    cb_tk_regex (pattern : String) (flags : String),
    /// A template literal's head (`` `abc${ ``), as decoded code units.
    cb_tk_template_head (text : CbStr),
    /// A template literal's middle: the text after a `}` and up to the next
    /// `${`, which is lexed by RESUMING the lexer.
    cb_tk_template_middle (text : CbStr),
    /// A template literal's tail (`` }` ``), as decoded code units.
    cb_tk_template_tail (text : CbStr),
}

/// A token: what, where, and the two parser-facing flags.
pub struct CbTok {
    kind : CbTokKind,
    span : CbSpan,
    /// A line terminator appears between this token and the previous one.
    /// ASI's trigger, and the reason the lexer runs over whitespace itself.
    newline_before : Bool,
    /// The token contained a `\u` escape, so it is never a keyword or a
    /// punctuator, whatever it spells.
    escaped : Bool,
}

pub def cb_tok (kind : CbTokKind) (span : CbSpan) (newline_before : Bool) (escaped : Bool)
    : CbTok :=
    let t : CbTok := { kind := kind, span := span, newline_before := newline_before,
        escaped := escaped } in
    t

/// A copied token shares its span and its text; every payload is `Copy`.
pub instance Copy CbTok {
    def copy (t : CbTok) : Pair CbTok CbTok := Pair.pair t t
}

pub def CbTok.kind (t : CbTok) : CbTokKind := t.kind

pub def CbTok.span (t : CbTok) : CbSpan := t.span

pub def CbTok.newline_before (t : CbTok) : Bool := t.newline_before

pub def CbTok.escaped (t : CbTok) : Bool := t.escaped

/// Whether this is the end-of-input marker.
pub def CbTok.is_eof (t : CbTok) : Bool :=
    match t {
        { kind, .. } => CbTokKind.is_eof kind
    }

pub def CbTokKind.is_eof (k : CbTokKind) : Bool :=
    match k {
        CbTokKind.cb_tk_eof => true,
        _ => false,
    }

/// The kind's name, for a diagnostic. Deliberately terse: a token dump is
/// what a lexer test prints, and `punct "=>"` reads better than a paragraph.
///
/// A string payload renders through `cb_text_of_units`, which replaces a lone
/// surrogate with U+FFFD: a diagnostic is text for a reader, and a token dump
/// whose payload cannot be spelled is not worth a second spelling for.
pub def CbTokKind.name (k : CbTokKind) : String :=
    match k {
        CbTokKind.cb_tk_eof => "eof",
        CbTokKind.cb_tk_ident name => String.concat "ident " name,
        CbTokKind.cb_tk_keyword word => String.concat "keyword " word,
        CbTokKind.cb_tk_number value is_int =>
            String.concat "number " (F64.to_string value),
        CbTokKind.cb_tk_string text =>
            String.concat "string \"" (String.concat (cb_text_of_units (CbStr.to_units text)) "\""),
        CbTokKind.cb_tk_template_plain text =>
            String.concat "template-plain \""
                (String.concat (cb_text_of_units (CbStr.to_units text)) "\""),
        CbTokKind.cb_tk_punct text => String.concat "punct " text,
        CbTokKind.cb_tk_regex pattern flags =>
            String.concat "regex /" (String.concat pattern (String.concat "/" flags)),
        CbTokKind.cb_tk_template_head text =>
            String.concat "template-head \""
                (String.concat (cb_text_of_units (CbStr.to_units text)) "\""),
        CbTokKind.cb_tk_template_middle text =>
            String.concat "template-middle \""
                (String.concat (cb_text_of_units (CbStr.to_units text)) "\""),
        CbTokKind.cb_tk_template_tail text =>
            String.concat "template-tail \""
                (String.concat (cb_text_of_units (CbStr.to_units text)) "\""),
    }

/// Whether this token can END an expression, which is what decides a `/`'s
/// meaning: after an expression `a / b` is division, after anything else
/// `/re/` is a regex literal. The list is the spec's `Punctuator`-vs-division
/// rule expressed as data rather than as a scan of the previous token's text.
///
/// The four identifiers that end an expression (`this`, `super`, `true`,
/// `false`, `null`) and the two keywords (`return`/`typeof` do NOT, but
/// `yield` and `await` are context-dependent) are the case a naive
/// "previous token was a name or `)`" test gets wrong.
pub def CbTokKind.ends_expression (k : CbTokKind) : Bool :=
    match k {
        CbTokKind.cb_tk_eof => false,
        CbTokKind.cb_tk_ident _ => true,
        CbTokKind.cb_tk_keyword word => cb_keyword_ends_expression word,
        CbTokKind.cb_tk_number _ _ => true,
        CbTokKind.cb_tk_string _ => true,
        CbTokKind.cb_tk_template_plain _ => true,
        CbTokKind.cb_tk_regex _ _ => true,
        CbTokKind.cb_tk_template_tail _ => true,
        CbTokKind.cb_tk_punct text => cb_punct_ends_expression text,
        // An OPENED template has not finished; the `}` that closes a
        // substitution is followed by a middle or a tail, never by a regex.
        CbTokKind.cb_tk_template_head _ => false,
        CbTokKind.cb_tk_template_middle _ => false,
    }

/// The keywords that are VALUES and therefore end an expression.
def cb_keyword_ends_expression (word : String) : Bool :=
    Bool.or (String.beq word "this")
        (Bool.or (String.beq word "super")
            (Bool.or (String.beq word "true")
                (Bool.or (String.beq word "false") (String.beq word "null"))))

/// The punctuators that end an expression: a closing bracket, and the two
/// postfix operators.
def cb_punct_ends_expression (text : String) : Bool :=
    Bool.or (String.beq text ")")
        (Bool.or (String.beq text "]")
            (Bool.or (String.beq text "}")
                (Bool.or (String.beq text "++") (String.beq text "--"))))
