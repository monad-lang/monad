/// Token types for the Monad lexical grammar.
///
/// A `Token` carries its `TokKind` (lexical category), `text` (the source
/// slice verbatim), and `gap` (trivia before the token). The lexer in
/// `lib::lexer` produces these; the parser in `lang/` consumes them.
///
/// `TokKind` is a nullary tag and `Gap` is three `I64`s, so a `Token` is
/// `Copy` exactly when all three parts are: a copied `String` duplicates the
/// POINTER to immutable bytes, never the bytes.

/// Lexical category of a token.
pub type TokKind {
    /// Identifiers and keywords. The lexer does not know the keyword list.
    word,
    /// Decimal/hex digits, optional fraction, optional suffix.
    number,
    /// Ordinary strings, raw strings, and char literals (the text says which).
    ///
    /// Not named `string`: a bare constructor name is resolved by the
    /// compiled backend across the whole program, and `Toml.Value.string`
    /// (arity 1) then makes every `TokKind.str_lit` match or construction
    /// take `Toml.Value.string`'s tag.
    str_lit,
    /// `// ...` or `/* ... */`.
    comment,
    /// `(` `[` `{`
    opener,
    /// `)` `]` `}`
    closer,
    /// `,` `;`
    sep,
    /// A maximal operator run: `+ - * / = < > | & ! . @`, including `->`,
    /// `=>`, `<-`, `..`, `!=` and friends.
    op,
    /// `:`, `::`, `:=`, `#`, `#[`, `#![`, `%`, `?`, `\`, and `ꟛ`.
    punct,
}

/// The trivia before a token. `newlines` counts line breaks; `spaces` counts
/// every whitespace byte in the run (so it is nonzero exactly when there was
/// whitespace), and `indent` is the whitespace width after the last newline
/// (a tab counts as one unit here). Only the *presence* of whitespace is
/// semantically significant to the parser; the counts exist so the renderer
/// can preserve line breaks and re-indent.
pub struct Gap {
    newlines : I64,
    spaces : I64,
    indent : I64,
}

pub struct Token {
    kind : TokKind,
    text : String,
    gap : Gap,
}

pub instance Copy TokKind {
    def copy (k : TokKind) : Pair TokKind TokKind :=
        match k {
            word => Pair.pair TokKind.word TokKind.word,
            number => Pair.pair TokKind.number TokKind.number,
            str_lit => Pair.pair TokKind.str_lit TokKind.str_lit,
            comment => Pair.pair TokKind.comment TokKind.comment,
            opener => Pair.pair TokKind.opener TokKind.opener,
            closer => Pair.pair TokKind.closer TokKind.closer,
            sep => Pair.pair TokKind.sep TokKind.sep,
            op => Pair.pair TokKind.op TokKind.op,
            punct => Pair.pair TokKind.punct TokKind.punct,
        }
}

pub instance Copy Gap {
    def copy (g : Gap) : Pair Gap Gap :=
        let a : Gap := { newlines := g.newlines, spaces := g.spaces, indent := g.indent } in
        let b : Gap := { newlines := g.newlines, spaces := g.spaces, indent := g.indent } in
        Pair.pair a b
}

pub instance Copy Token {
    def copy (t : Token) : Pair Token Token :=
        match t {
            { kind, text, gap } =>
                let a : Token := { kind := kind, text := text, gap := gap } in
                let b : Token := { kind := kind, text := text, gap := gap } in
                Pair.pair a b,
        }
}

pub struct LexError {
    offset : I64,
    message : String,
}

pub instance Copy LexError {
    def copy (e : LexError) : Pair LexError LexError :=
        let a : LexError := { offset := e.offset, message := e.message } in
        let b : LexError := { offset := e.offset, message := e.message } in
        Pair.pair a b
}

/// A token's kind and length in bytes. Text is `String.slice s 0 len`.
pub struct Scan {
    kind : TokKind,
    len : I64,
}

/// Numeric tag for a `TokKind`, for fast comparison without a match.
pub def Lex.kind_tag (k : TokKind) : I64 :=
    match k {
        TokKind.word => 0,
        TokKind.number => 1,
        TokKind.str_lit => 2,
        TokKind.comment => 3,
        TokKind.opener => 4,
        TokKind.closer => 5,
        TokKind.sep => 6,
        TokKind.op => 7,
        TokKind.punct => 8,
    }

/// Same lexical unit: same category and same verbatim text. Line-comment text
/// is already right-trimmed by the lexer, so this is an exact comparison.
pub def Lex.same_token (a : Token) (b : Token) : Bool :=
    match a {
        { kind := kind_a, text := text_a, .. } =>
            match b {
                { kind := kind_b, text := text_b, .. } =>
                    I64.beq (Lex.kind_tag kind_a) (Lex.kind_tag kind_b) &&
                    String.beq text_a text_b,
            },
    }

/// Was there no whitespace before this token?
pub def Lex.gap_tight (g : Gap) : Bool :=
    match g {
        { newlines, spaces, .. } =>
            I64.beq newlines 0 && I64.beq spaces 0,
    }

// ---------------------------------------------------------------------------
// TokenStream cursor — parser input over a token list
// ---------------------------------------------------------------------------

/// A cursor over a token list, for use as parser input via the `Input` class.
///
/// `tokens` is the full token list (shared, never modified), `pos` is the
/// current index, and `offset` is the absolute byte offset of the current
/// token in the source (for error reporting).
///
/// The cursor is `Copy`: the list is shared (cons cells are immutable) and
/// both integers are `Copy`.
pub struct TokenStream {
    tokens : List Token,
    pos : I64,
    offset : I64,
}

pub instance Copy TokenStream {
    def copy (ts : TokenStream) : Pair TokenStream TokenStream := Pair.pair ts ts
}

/// Create a TokenStream from a token list. The initial offset is the byte
/// offset of the first token, or 0 for an empty list.
pub def TokenStream.of_list (tokens : List Token) : TokenStream :=
    match tokens {
        List.cons t rest =>
            let off : I64 := t.gap.newlines + t.gap.spaces in
            let ts : TokenStream := { tokens := List.cons t rest, pos := 0, offset := off } in ts,
        List.empty =>
            let ts : TokenStream := { tokens := List.empty, pos := 0, offset := 0 } in ts,
    }

/// Number of tokens remaining.
pub def TokenStream.remaining (ts : TokenStream) : I64 :=
    I64.sub (List.length ts.tokens) ts.pos

/// The current token, or `none` at end of stream.
pub def TokenStream.head (ts : TokenStream) : Option Token :=
    List.get ts.pos ts.tokens

/// Advance the cursor by one token.
pub def TokenStream.advance (ts : TokenStream) : TokenStream :=
    let next_pos : I64 := I64.add ts.pos 1 in
    let next_offset : I64 := match (List.get next_pos ts.tokens : Option Token) {
        Option.some t =>
            let tlen : I64 := String.length t.text in
            let tgap : I64 := t.gap.spaces in
            ts.offset + tlen + tgap,
        Option.none => ts.offset,
    } in
    let r : TokenStream := { tokens := ts.tokens, pos := next_pos, offset := next_offset } in r

/// Filter out comment tokens from a token list, producing a clean stream
/// for parsing. Whitespace is already recorded in `gap` and not emitted as
/// tokens, so only comments need filtering.
///
/// Termination: structural recursion on the list.
pub def strip_comments (tokens : List Token) : List Token :=
    match tokens {
        List.empty => List.empty,
        List.cons t rest =>
            if I64.beq (Lex.kind_tag t.kind) (Lex.kind_tag TokKind.comment)
            then strip_comments rest
            else List.cons t (strip_comments rest),
    }
