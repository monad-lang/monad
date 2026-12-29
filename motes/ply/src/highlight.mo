// Ply's lexical highlighter (code-editor.md Phase 3, Decision 5).
//
// TREE-SITTER IS PHASE 9 AND GATED: `#[extern "c"]` binds at link time on
// the self-hosted compiler only, and no native loads a library at run
// time, so "load grammars as shared libraries on first use" is
// impossible. v1 highlighting is THIS: a small table-driven lexer per
// language -- keywords, line-comment prefix, string quotes and a number
// rule, all held as DATA in a `LanguageConfig`. Monad's own table comes
// first.
//
// THE LEXER IS LINE-SCOPED: a highlight query takes one line's text and
// answers the runs of styles that cover it. That is not just a
// simplification -- it is the shape the view wants (one `spans` leaf per
// visible row), and the only construct it cannot express is a string
// literal spanning lines, which Monad source does not use (every `"`
// literal in this corpus closes on its own line) and which the plan's
// Known Limitations already scope out.
//
// NO `#[derive]` HERE: this file holds function bodies, and a
// derive-bearing file must hold none (motes/tui/src/types.mo's rule).
//
// NO LOCAL IS NAMED `insert`/`select`/`prefix`/`tick`: whole-program
// constructor names that shadow same-named locals are the plan's named
// risk.

use init::copy {Copy}
use init::shared {Shared}
use lib::languages {LanguageSpec}
use tui::types {TextStyle, TextSegment}
use tui::core {style_default, mk_text_segment}
use std::ansi {Color}

// ── The table ─────────────────────────────────────────────────────────────

/// One language's lexical facts: the keywords, the line-comment prefix,
/// the string quote characters and the number rule, all data. A
/// `LanguageConfig` is what a future grammar loader would produce; today
/// the tables below are the only producers.
pub struct LanguageConfig {
    /// The config's name, the same string `Document.language` carries.
    name : String,
    /// Words highlighted as keywords when a whole word matches. Case
    /// sensitivity is a fact about the language, so it is a field too.
    keywords : List String,
    keywords_case_sensitive : Bool,
    /// The prefix that runs a comment to the end of the line, e.g.
    /// `"//"`. Empty for languages without line comments.
    line_comment : String,
    /// The quote characters that open and close a string literal on one
    /// line, e.g. `['"']`. Backslash escapes are skipped inside.
    string_quotes : List String,
    /// Whether a digit where a word could start begins a number token.
    /// Every language in the table today answers true; the field keeps
    /// the rule out of the lexer's code.
    numbers : Bool
}

/// The token classes the lexer can name, and the styles they map to.
/// The palette lives HERE and not in the view: the view composes
/// (selection backgrounds merge onto these), but "what color is a
/// keyword" is a fact about the theme, and one place names it.
pub type TokenKind {
    plain,
    keyword,
    comment,
    string_lit,
    number
}

/// The style for a token kind (the palette).
pub def Highlight.style (k : TokenKind) : TextStyle :=
    match k {
        TokenKind.plain => style_default,
        TokenKind.keyword => { style_default with fg := Option.some Color.blue, bold := true },
        TokenKind.comment => { style_default with fg := Option.some Color.bright_black },
        TokenKind.string_lit => { style_default with fg := Option.some Color.green },
        TokenKind.number => { style_default with fg := Option.some Color.magenta }
    }

/// Monad's own table. The keyword list is `lang/src/parser/keywords.mo`'s
/// `kw_list` -- `def let in use open class struct instance type fn match
/// if then else infix do return for quote with defmacro pub priv` -- with
/// `pub`/`priv` INCLUDED here even though the parser's own membership
/// test leaves them out (that file's long comment explains why: their
/// omission is a parser workaround, not a fact about the language). A
/// highlighter marking `pub` as ordinary prose would be wrong.
pub def LanguageConfig.monad : LanguageConfig :=
    { name := "monad",
        keywords := ["def", "let", "in", "use", "open", "class", "struct",
            "instance", "type", "fn", "match", "if", "then", "else",
            "infix", "do", "return", "for", "quote", "with",
            "defmacro", "pub", "priv"],
        keywords_case_sensitive := true,
        line_comment := "//",
        string_quotes := ["\""],
        numbers := true }

/// The no-highlight default: `Document.language`'s `"text"` names it.
/// Every token is plain, so the view paints one unstyled span.
pub def LanguageConfig.text : LanguageConfig :=
    { name := "text",
        keywords := List.empty,
        keywords_case_sensitive := true,
        line_comment := "",
        string_quotes := List.empty,
        numbers := false }

/// `LanguageConfig` is small immutable data, read several times per
/// lexed run, so a duplicate of the VALUE is the correct duplicate --
/// the same reasoning `model.mo` states for `EditorState` and
/// `rope.mo` for `Rope`. The instance licenses the scanner's config
/// reads without a `Shared` share at every probe.
pub instance Copy LanguageConfig {
    def copy (cfg : LanguageConfig) : Pair LanguageConfig LanguageConfig :=
        match cfg {
            { name, keywords, keywords_case_sensitive, line_comment,
                string_quotes, numbers } =>
                    let one : LanguageConfig :=
                        { name := name, keywords := copy_strs keywords,
                            keywords_case_sensitive := keywords_case_sensitive,
                            line_comment := line_comment,
                            string_quotes := copy_strs string_quotes,
                            numbers := numbers } in
                    let two : LanguageConfig :=
                        { name := name, keywords := copy_strs keywords,
                            keywords_case_sensitive := keywords_case_sensitive,
                            line_comment := line_comment,
                            string_quotes := copy_strs string_quotes,
                            numbers := numbers } in
                    Pair.pair one two
        }
}

/// Field-wise list copy, so a duplicated config owns its own list cells
/// (the same shape `model.mo`'s `copy_list` has).
#[terminating]
def copy_strs (xs : List String) : List String :=
    match xs {
        List.empty => List.empty,
        List.cons one rest => List.cons one (copy_strs rest)
    }

/// The table the view consults, by `Document.language`. Unknown names
/// fall back to `"text"` -- an editor must open any file, not just the
/// ones it can color.
///
/// THE BUILT-IN TWO ARE STILL HERE and still the answer when no
/// `languages.toml` was loaded, so an editor with no config behaves exactly as it
/// did. `Highlight.config_from` is the configured path: it turns a
/// `languages.mo` `LanguageSpec` into one of these, and `main.mo` hands the view
/// the registry it loaded.
pub def Highlight.config_for (lang : String) : LanguageConfig :=
    if String.beq lang "monad"
    then LanguageConfig.monad
    else LanguageConfig.text

/// A `LanguageConfig` from a configured `LanguageSpec` -- the `languages.toml`
/// path. Every field maps straight across, which is why the two records have the
/// same five: the spec is the editor-wide shape and this is the lexer's view of it.
///
/// AN EMPTY `line_comment` AND AN EMPTY `string_quotes` MEAN WHAT THEY SAY (no
/// comments, no strings), so a hand-written row gets exactly the lexing it asked
/// for rather than a language's defaults.
pub def Highlight.config_from (spec : LanguageSpec) : LanguageConfig :=
    Highlight.config_of_spec spec

/// The field map, in its own def so `spec` is read once per field through the
/// `Copy` instance `languages.mo` defines (a `LanguageSpec` holds lists).
def Highlight.config_of_spec (spec : LanguageSpec) : LanguageConfig :=
    let spec2 := spec in
    { name := LanguageSpec.name_of spec2,
        keywords := LanguageSpec.keywords_of spec2,
        keywords_case_sensitive := LanguageSpec.case_sensitive_of spec2,
        line_comment := LanguageSpec.line_comment_of spec2,
        string_quotes := LanguageSpec.quotes_of spec2,
        numbers := LanguageSpec.numbers_of spec2 }

// ── The lexer ─────────────────────────────────────────────────────────────
//
// A hand-rolled scanner over the line's BYTES (UTF-8-aware the cheap
// way: any byte above 0x7f is part of a word, so multi-byte identifiers
// and prose highlight as plain text and never split). The output is the
// fewest runs that preserve the classes: adjacent same-class bytes
// share one token.
//
// BYTE INDICES, NOT A BYTE LIST, AND THAT IS THE WHOLE POINT OF THIS
// SECTION'S SHAPE. The scanner used to open with `String.to_list line` and
// end every run with `String.from_list`: one cons cell and one `String`
// allocation PER BYTE, per visible row, per frame -- `rope.mo`'s own
// measurement of the same shape reads "a `String.to_list` walk allocates a
// cons cell per byte -- 16 KiB of churn per row". A 200x50 terminal is
// ~10 000 bytes of text, so that was ~10 000 conses and ~10 000 tokens'
// worth of small strings on every repaint of an idle editor.
//
// `String.byte_at` is the primitive that makes the indexed walk possible: it
// is a bounds-free O(1) byte read (declared at `init/src/string.mo:76`, wired
// in `codegen/src/natives.mo` and `runtime/src/runtime_core.c`, and answered
// by the Rust host's `string_byte_at`), which the `String.get` bounds check is
// NOT -- that one is an O(i) `memchr`, so a per-byte `String.get` loop is
// quadratic (string.mo's own note measures 800 000 calls at 6 086 ms).
//
// WHAT A TOKEN IS NOW: an offset, a length and a class. `Token.text_of`
// renders the slice on demand, and the view's segment builder takes the slice
// it needs anyway -- so a token that is never painted costs three `I64`s and
// nothing else. The `(offset, len)` pair is also what a later tree-sitter
// highlighter produces, so the two engines can share the view's bridge.

/// One lexed run: where it starts, how long it is, and its class.
///
/// THE TEXT IS NOT STORED. A `Token` that carried `text : String` allocated a
/// fresh string per run (`String.from_list` over the run's bytes); carrying the
/// offsets instead makes a token three words and lets the one caller that needs
/// the text (`Highlight.segments`) slice the line it already has.
///
/// `Token.text_of` is the accessor that renders it, so the rest of the mote --
/// and the tests -- can go on asking a token for its text.
pub struct Token {
    /// The run's first byte, into the line it was lexed from.
    start : I64,
    /// The run's byte length. Always positive: a run of zero bytes would be an
    /// infinite loop, and every arm below advances by at least one.
    len : I64,
    kind : TokenKind
}

/// Lex one line into classed runs, fewest that preserve the classes, IN
/// LINE ORDER. The line must be the CONTENT of a row (no trailing `\n`).
///
/// Adjacent same-class runs merge, so `"ab cd"` is three tokens (word,
/// space, word) and `"ab// hi"` is two (`"ab"` plain, `"// hi"`
/// comment). Empty input answers the empty list -- the view paints the
/// row's background itself.
///
/// THE SCANNER IS FORWARD-ONLY, ACCUMULATING IN REVERSE and reversing once at
/// the end. The first compiled version of this file shipped arms that consed
/// onto the RECURSION RESULT under a header promising a reversed accumulator,
/// plus a final `List.reverse` that then reversed a FORWARD list -- and
/// `#[partial]` suspends the termination/shape checks, so only execution could
/// catch it. The accumulator shape here is the one that header describes: every
/// arm conses its token onto `acc` and the single `List.reverse` at the end puts
/// the list in line order.
#[partial]
pub def Highlight.lex (cfg : LanguageConfig) (line : String) : List Token :=
    lex_go cfg line 0 (String.length line) List.empty

/// The scanner: `at` is the next unread byte, `end` one past the line's last.
///
/// ONE PASS, no backtracking except the two-byte lookahead inside a comment
/// prefix and a string literal, and each arm advances `at` by at least one so the
/// walk terminates. `acc` is the reversed token list (`Highlight.lex` reverses it
/// once).
///
/// THE CONFIG'S READS ARE LICENSED BY ITS `Copy` INSTANCE (`init/src/copy.mo`,
/// and the instance in this file): a small pure data record read several
/// times per step is what the instance is for.
#[partial]
def lex_go (cfg : LanguageConfig) (line : String) (at : I64) (end : I64) (acc : List Token)
    : List Token :=
    if Bool.not (at < end)
    then List.reverse acc
    else lex_at cfg line at end acc

/// One position's arm. Split from `lex_go` so the "nothing left" test and the
/// "what is here" dispatch are separate defs -- the shape this file's other
/// scanners use to keep a `let` chain out of a `match` arm.
#[partial]
def lex_at (cfg : LanguageConfig) (line : String) (at : I64) (end : I64) (acc : List Token)
    : List Token :=
    let b : I64 := ply_byte line at in
    // The line-comment prefix outranks everything: it runs to the end of the
    // line, so nothing follows it and the token list ends here.
    if comment_at cfg line at end
    then List.reverse (List.cons (Token.mk at (end - at) TokenKind.comment) acc)
    else if quote_byte cfg b
    then lex_string cfg line at end acc
    else if Bool.and cfg.numbers (digit_b b)
    then lex_number cfg line at end acc
    else if word_b b
    then lex_word cfg line at end acc
    else lex_plain cfg line at end acc

/// The byte at `i` as an `I64` in `0..255`, or `-1` past the line's end.
///
/// `String.byte_at` answers exactly that, and it is the O(1) read the indexed
/// walk needs. Wrapped in a def so the whole file has one spelling of "read a
/// byte", and so a future move to `String.get` (should the nightly gate ever
/// close on `byte_at`) is one edit.
def ply_byte (line : String) (i : I64) : I64 := String.byte_at line i

/// Does `pre` start at `at`? A bounded byte walk, `pre`'s length long -- no
/// string is built per probe and no byte past `end` is read.
#[partial]
def comment_at (cfg : LanguageConfig) (line : String) (at : I64) (end : I64) : Bool :=
    ply_prefix_at cfg.line_comment line at end

/// `pre` starts at `at`, walking `pre` with an index that also bounds the line.
///
/// AN EMPTY PREFIX NEVER MATCHES: `line_comment = ""` is how a language says "no
/// comments", and matching everything would paint the whole line as one.
#[partial]
def ply_prefix_at (pre : String) (line : String) (at : I64) (end : I64) : Bool :=
    let n : I64 := String.length pre in
    if Bool.not (0 < n)
    then false
    else ply_prefix_go pre 0 line at end n

/// The walk: every byte of `pre` matches the line's byte `at + k`, and the line
/// has that many bytes left.
#[partial]
def ply_prefix_go (pre : String) (k : I64) (line : String) (at : I64) (end : I64) (n : I64)
    : Bool :=
    if Bool.not (k < n)
    then true
    else
        let pos : I64 := at + k in
        if Bool.not (pos < end)
        then false
        else if I64.beq (ply_byte pre k) (ply_byte line pos)
        then ply_prefix_go pre (k + 1) line at end n
        else false

/// Is `b` one of the config's quote characters? The EMPTY LIST IS THE BASE CASE
/// and it is load-bearing: a version recursing on the tail alone would call
/// itself with the same argument forever, and `#[partial]` suspends the
/// termination check, so only the first real test run caught it.
#[partial]
def quote_byte (cfg : LanguageConfig) (b : I64) : Bool :=
    ply_quote_list_has cfg.string_quotes b

#[partial]
def ply_quote_list_has (qs : List String) (b : I64) : Bool :=
    match qs {
        List.empty => false,
        List.cons one rest =>
            if I64.beq (ply_byte one 0) b
            then true
            else ply_quote_list_has rest b
    }

/// The string literal from the opening quote to the closing one, or to the end of
/// the line when it never closes (the line-scoped limitation: an unterminated
/// literal reads as one string token, the best a row can do). A backslash escapes
/// the next byte, so `\"` does not close.
#[partial]
def lex_string (cfg : LanguageConfig) (line : String) (at : I64) (end : I64) (acc : List Token)
    : List Token :=
    let stop : I64 := string_end_q (Shared.of cfg.string_quotes) line (at + 1) end false in
    // The tail after the closing quote still needs lexing -- `"a" b` is three
    // tokens (string, space, word) -- so the scan CONTINUES here exactly as the
    // number, word and plain arms do. The comment arm is the only one that may
    // stop early: it runs to the end of the line.
    lex_go cfg line stop end (List.cons (Token.mk at (stop - at) TokenKind.string_lit) acc)

/// One past the literal's closing quote, or `end` when it never closes.
///
/// `escaped` carries the backslash: an escaped quote is content, not a close. The
/// quote list is a parameter, not a closure over the config, because the config is
/// affine and a nested def would capture it -- the same threading `string_body`
/// used before this rewrite.
/// `escaped` carries the backslash: an escaped quote is content, not a close.
///
/// THE QUOTE LIST ARRIVES AS A `Shared` HANDLE because the recursion reads it once
/// per byte and a `List` is affine with no `Copy` (`init/copy.mo`'s absent list).
/// `lex_string` wraps it once; every step below reads through the same handle.
#[partial]
def string_end_q (qs : Shared (List String)) (line : String) (at : I64) (end : I64)
    (escaped : Bool) : I64 :=
    if Bool.not (at < end)
    then end
    else
        let b : I64 := ply_byte line at in
        if escaped
        then string_end_q qs line (at + 1) end false
        // A backslash is consumed as itself: 0x5c starts the escape the `escaped`
        // branch above will honour on the next byte.
        else if I64.beq b 92
        then string_end_q qs line (at + 1) end true
        else if Shared.read_with (fn q => ply_quote_list_has q b) qs
        then at + 1
        else string_end_q qs line (at + 1) end false

/// The number token: digits (and `.` inside the run) through the last one. A minus
/// is an operator, not a number start -- `x-1` must not mislex.
#[partial]
def lex_number (cfg : LanguageConfig) (line : String) (at : I64) (end : I64) (acc : List Token)
    : List Token :=
    let stop : I64 := number_end line at end in
    lex_go cfg line stop end (List.cons (Token.mk at (stop - at) TokenKind.number) acc)

/// Digits and `.` inside the run.
#[partial]
def number_end (line : String) (at : I64) (end : I64) : I64 :=
    if Bool.not (at < end)
    then at
    else
        let b : I64 := ply_byte line at in
        if Bool.or (digit_b b) (I64.beq b 46)
        then number_end line (at + 1) end
        else at

/// The word token: word bytes through the last one, then classified (a
/// `keywords` whole-word lookup).
#[partial]
def lex_word (cfg : LanguageConfig) (line : String) (at : I64) (end : I64) (acc : List Token)
    : List Token :=
    let stop : I64 := word_end line at end in
    // The keyword lookup needs the run's TEXT, so this is the one arm that slices
    // -- once per word, which is the granularity the config's `keywords` list
    // works at anyway. Everything else about the token stays an offset.
    let text : String := String.slice line at (stop - at) in
    let kind : TokenKind := if is_keyword cfg text then TokenKind.keyword else TokenKind.plain in
    lex_go cfg line stop end (List.cons (Token.mk at (stop - at) kind) acc)

/// Word bytes: letters, digits, underscore and everything above 0x7f (a UTF-8 lead
/// or continuation byte -- never split).
#[partial]
def word_end (line : String) (at : I64) (end : I64) : I64 :=
    if Bool.not (at < end)
    then at
    else if word_b (ply_byte line at)
    then word_end line (at + 1) end
    else at

/// The plain run: bytes that are not the start of any other class, through the last
/// consecutive byte of the SAME PLAIN KIND.
///
/// PLAIN KINDS: a space run and a punctuation run never merge, and punctuation
/// bytes merge only with themselves -- "//" is one token but ": " is two.
/// `plain_same_kind` names the rule and the run continues only while the next byte
/// obeys it.
#[partial]
def lex_plain (cfg : LanguageConfig) (line : String) (at : I64) (end : I64) (acc : List Token)
    : List Token :=
    let head : I64 := ply_byte line at in
    let stop : I64 := plain_end cfg line at end head in
    lex_go cfg line stop end (List.cons (Token.mk at (stop - at) TokenKind.plain) acc)

/// One past the plain run whose head byte is `head`.
#[partial]
def plain_end (cfg : LanguageConfig) (line : String) (at : I64) (end : I64) (head : I64) : I64 :=
    if Bool.not (at < end)
    then at
    else
        let b : I64 := ply_byte line at in
        if Bool.not (plain_same_kind head b)
        then at
        // A byte that STARTS another class ends the run even when it is the same
        // punctuation character: `//` must not be swallowed by the punctuation run
        // it starts, and neither must a quote or a digit.
        else if class_start cfg line at end b
        then at
        else plain_end cfg line (at + 1) end head

/// Does `b` at `at` begin some other class's token? The comment prefix, a quote, a
/// number start or a word byte -- exactly the tests `lex_at` dispatches on, so the
/// plain run can never eat a token boundary.
#[partial]
def class_start (cfg : LanguageConfig) (line : String) (at : I64) (end : I64) (b : I64) : Bool :=
    Bool.or
        (Bool.or (comment_at cfg line at end) (quote_byte cfg b))
        (Bool.or (Bool.and cfg.numbers (digit_b b)) (word_b b))

/// Two plain bytes are the same kind: both spaces, or the same byte. Spaces merge
/// into one run ("  " is one token); a punctuation character merges only with
/// itself ("//" is one token, ": " is two).
def plain_same_kind (a : I64) (b : I64) : Bool :=
    Bool.or (I64.beq a b) (Bool.and (space_b a) (space_b b))

/// A space byte (0x20). Tab and the other controls are plain bytes of their own
/// kind, like punctuation.
def space_b (b : I64) : Bool := I64.beq b 32

/// Classify a word: whole-word membership in the keyword list, honoring the
/// config's case sensitivity.
def is_keyword (cfg : LanguageConfig) (word : String) : Bool :=
    let probe : String :=
        if cfg.keywords_case_sensitive then word else String.to_lowercase word in
    keyword_member cfg.keywords probe

#[partial]
def keyword_member (kws : List String) (probe : String) : Bool :=
    match kws {
        List.empty => false,
        List.cons one rest =>
            if String.beq one probe then true else keyword_member rest probe
    }

/// A digit: `0x30..=0x39`.
def digit_b (b : I64) : Bool := Bool.and (I64.lt 47 b) (Bool.not (I64.lt 57 b))

/// A word byte: ASCII letters, digits, underscore, or any byte above 0x7f (a UTF-8
/// lead or continuation byte -- never split). DIGITS ARE WORD BYTES: `x2` is one
/// word, not a word followed by a number -- the word scanner takes a run first, so
/// a digit INSIDE a word never starts a number (`test_digit_inside_a_word_is_plain`).
/// A digit where a word could START still begins a number, because `lex_at` probes
/// `digit_b` before `word_b`.
def word_b (b : I64) : Bool :=
    Bool.or
        (Bool.or (Bool.or (letter_b b) (digit_b b)) (I64.beq b 95))
        (I64.lt 127 b)

/// ASCII letters, either case.
def letter_b (b : I64) : Bool :=
    Bool.or
        (Bool.and (I64.lt 64 b) (Bool.not (I64.lt 90 b)))
        (Bool.and (I64.lt 96 b) (Bool.not (I64.lt 122 b)))

// ── Tokens ────────────────────────────────────────────────────────────────

/// One token, built here (not a struct literal at the call site) so the
/// derive-free rule needs no exception and the two-host inference hazard stays
/// out of the hot path.
pub def Token.mk (start : I64) (len : I64) (kind : TokenKind) : Token :=
    { start := start, len := len, kind := kind }

/// The token's first byte, into the line it was lexed from.
pub def Token.start_of (t : Token) : I64 :=
    match t { { start, .. } => start }

/// The token's byte length.
pub def Token.len_of (t : Token) : I64 :=
    match t { { len, .. } => len }

/// The token's class.
pub def Token.kind_of (t : Token) : TokenKind :=
    match t { { kind, .. } => kind }

/// The token's TEXT, sliced out of the line it was lexed from.
///
/// THE SLICE IS THE ACCESSOR'S JOB NOW, not the scanner's: a `Token` carries
/// offsets, so rendering one costs one `String.slice` for the code that actually
/// needs the bytes (the span bridge, a test, a debug printer) and nothing at all
/// for a token nothing paints. Before this, the scanner paid it for every run of
/// every row of every frame.
pub def Token.text_of (t : Token) (line : String) : String :=
    let shared := t in
    String.slice line (Token.start_of shared) (Token.len_of shared)

// ── The span bridge ────────────────────────────────────────────────────────
//
// The view speaks `TextSegment`s (tui's `spans` leaf), the lexer speaks
// `Token`s. This is the one place the two vocabularies meet: a token list
// becomes the segment list the view paints, each token carrying the
// palette's style for its class. The view then composes ON TOP of these
// segments (a selection bg merges into a keyword's style, the primary
// head reverses one cell) -- `Highlight.style` is the base layer, never
// the final word.

/// The token list as the `TextSegment`s the `spans` leaf paints, in
/// token order: one segment per token, each styled by the palette.
///
/// The tokens' texts CONCATENATE to the lexed line, so the segments tile
/// the row with no gaps; the renderer clips whatever runs past the
/// area's width. An empty token list (the empty line) answers an empty
/// segment list -- the row paints its background and nothing else.
///
/// THE LINE IS A PARAMETER because a token carries offsets rather than text:
/// this is the one place the two are put back together, and it slices only the
/// runs it is asked to paint.
#[partial]
pub def Highlight.segments (toks : List Token) (line : String) : List TextSegment :=
    Highlight.segments_go toks line List.empty

#[partial]
def Highlight.segments_go (toks : List Token) (line : String) (acc : List TextSegment)
    : List TextSegment :=
    match toks {
        List.empty => List.reverse acc,
        List.cons one rest =>
            let seg : TextSegment :=
                mk_text_segment (Token.text_of one line) (Highlight.style (Token.kind_of one)) in
            Highlight.segments_go rest line (List.cons seg acc)
    }
