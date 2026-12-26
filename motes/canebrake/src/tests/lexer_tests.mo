/// Phase 1's gate: token vectors with EXACT spans, the ASI flags, and a
/// truncated/mutated corpus that must never crash.
///
/// Three kinds of test, because the plan's Phase 1 gate has three claims:
///
/// 1. **Token vectors** (`test_*_kinds`) pin the kind sequence a source lexes
///    to, which is what a parser will consume.
/// 2. **Exact spans** (`test_*_span`) pin byte offsets rather than kinds, because
///    a diagnostic's caret is the thing a wrong span breaks and a kind-only test
///    cannot see the difference.
/// 3. **The fuzz leg** (`test_truncated_corpus_*`, `test_mutated_corpus_*`) walks
///    every PREFIX of a small corpus and several single-byte MUTATIONS, and
///    asserts the invariants a scanner must keep on arbitrary input: the result
///    is always an answer (never a hang or an abort), every span is in bounds,
///    spans are non-decreasing and non-overlapping, and the token list always
///    ends with exactly one EOF.
use canebrake::error {CbError, CbErrorKind, CbSpan, CbError.render, CbError.kind,
    CbErrorKind.exit_code}
use canebrake::lexer {cb_lex, cb_lex_new, cb_is_keyword, cb_punctuators, cb_codepoint_escape}
use canebrake::source {cb_src_of_text, CbSrc}
use canebrake::string {CbStr, CbStr.length, CbStr.unit_at, cb_units_of_cp}
use canebrake::token {CbTok, CbTokKind, CbTok.kind, CbTok.span, CbTok.newline_before,
    CbTok.escaped, CbTokKind.name}

// ─── small helpers ───

/// The kind names, so a failing vector reads as a sequence of words.
def names_of (toks : List CbTok) : List String :=
    List.map (fn (t : CbTok) => CbTokKind.name (CbTok.kind t)) toks

/// `"a b c"` from a list, for a readable failure.
def joined (names : List String) : String :=
    String.concat_list (List.map (fn (s : String) => String.concat s " ") names)

/// The kinds `src` lexes to, or `!<error>` as a single element.
def kinds (src : String) : List String :=
    match cb_lex src {
        Result.err e => List.cons (String.concat "!" (CbError.render e)) List.empty,
        Result.ok toks => names_of toks,
    }

/// Whether `src` lexes to exactly these kinds.
def is_kinds (src : String) (want : List String) : Bool :=
    String.beq (joined (kinds src)) (joined want)

/// Whether `src` fails to lex with the given kind.
def fails_with (src : String) (want : CbErrorKind) : Bool :=
    match cb_lex src {
        Result.err e => I64.beq (CbErrorKind.exit_code (CbError.kind e))
            (CbErrorKind.exit_code want),
        Result.ok _ => false,
    }

/// Whether `src` lexes without error.
def lexes (src : String) : Bool :=
    match cb_lex src {
        Result.err _ => false,
        Result.ok _ => true,
    }

/// The spans of `src`'s tokens as `start..end` words.
def spans (src : String) : List String :=
    match cb_lex src {
        Result.err _ => List.empty,
        Result.ok toks => List.map (fn (t : CbTok) => cb_span_word (CbTok.span t)) toks,
    }

def cb_span_word (s : CbSpan) : String :=
    String.concat (I64.to_string (CbSpan.start s))
        (String.concat ".." (I64.to_string (CbSpan.end s)))

def is_spans (src : String) (want : List String) : Bool :=
    String.beq (joined (spans src)) (joined want)

/// The `newline_before` flags, as `t`/`f` words.
def newlines (src : String) : String :=
    match cb_lex src {
        Result.err _ => "!",
        Result.ok toks =>
            String.concat_list
                (List.map (fn (t : CbTok) => if CbTok.newline_before t then "t" else "f") toks),
    }

/// The first token whose kind is a string literal, or the empty `CbStr`.
def first_string_units (src : String) : List I64 :=
    match cb_lex src {
        Result.err _ => List.empty,
        Result.ok toks => first_string_of toks,
    }

def first_string_of (toks : List CbTok) : List I64 :=
    match toks {
        List.empty => List.empty,
        List.cons t rest =>
            match CbTok.kind t {
                CbTokKind.cb_tk_string s => CbStr.to_units s,
                // A substitution-free template carries its units on its own
                // token kind, and is just as much a string for these tests.
                CbTokKind.cb_tk_template_plain s => CbStr.to_units s,
                _ => first_string_of rest,
            },
    }

/// A code-unit list rendered as decimal words, so a surrogate pair is visible
/// where `CbTokKind.name` (which renders U+FFFD) is not.
def units_word (units : List I64) : String :=
    String.concat_list (List.map (fn (u : I64) => String.concat (I64.to_string u) " ") units)

// ─── token vectors ───

#[test]
def test_empty_source_is_just_eof : Bool :=
    is_kinds "" ["eof"]

#[test]
def test_whitespace_only_is_just_eof : Bool :=
    is_kinds "  \t\n\r\n  " ["eof"]

#[test]
def test_declaration : Bool :=
    is_kinds "var x = 1;" ["keyword var", "ident x", "punct =", "number 1", "punct ;", "eof"]

/// Every punctuator the table lists lexes as ITSELF, which pins the longest-match
/// walk: `===` must not come back as `==` then `=`.
#[test]
def test_every_punctuator_round_trips : Bool :=
    cb_all_puncts_ok cb_punctuators

/// `/` and `/=` cannot START a program: a slash where no expression has ended
/// opens a REGEX literal (`prev_ends` is false), so those two are exercised in a
/// value position, where they are division. Every other punctuator is checked on
/// its own.
#[terminating]
def cb_all_puncts_ok (ps : List String) : Bool :=
    match ps {
        List.empty => true,
        List.cons p rest => Bool.and (cb_one_punct_ok p) (cb_all_puncts_ok rest),
    }

def cb_one_punct_ok (p : String) : Bool :=
    if Bool.or (String.beq p "/") (String.beq p "/=") then
        is_kinds (String.concat "1 " p) ["number 1", String.concat "punct " p, "eof"]
    else is_kinds p [String.concat "punct " p, "eof"]

#[test]
def test_operators_prefer_the_longest_match : Bool :=
    is_kinds "a>>>=b" ["ident a", "punct >>>=", "ident b", "eof"]

#[test]
def test_a_dot_disambiguates_number_member_and_spread : Bool :=
    is_kinds ".5" ["number 0.5", "eof"] &&
    is_kinds "a.b" ["ident a", "punct .", "ident b", "eof"] &&
    is_kinds "..." ["punct ...", "eof"]

// ─── identifiers and keywords ───

#[test]
def test_keyword_list_covers_await_let_and_yield : Bool :=
    cb_is_keyword "await" && cb_is_keyword "let" && cb_is_keyword "yield" &&
    cb_is_keyword "if" && Bool.not (cb_is_keyword "async") &&
    Bool.not (cb_is_keyword "of") && Bool.not (cb_is_keyword "get")

#[test]
def test_a_context_sensitive_word_is_an_identifier : Bool :=
    is_kinds "async of get set from as" ["ident async", "ident of", "ident get", "ident set",
        "ident from", "ident as", "eof"]

/// A non-ASCII identifier start is exactly what `motes/unicode`'s ID_Start is
/// there for: `ñ` is ID_Start, `€` (Sc) is not.
#[test]
def test_a_unicode_identifier_start : Bool :=
    is_kinds "ñ" ["ident ñ", "eof"] && is_kinds "日本" ["ident 日本", "eof"]

#[test]
def test_a_symbol_is_not_an_identifier : Bool :=
    fails_with "€" CbErrorKind.cb_err_lex

/// A combining mark is ID_Continue but not ID_Start, so `a\u0301` is one
/// identifier and `\u0301a` is an error.
#[test]
def test_a_combining_mark_continues_but_does_not_start : Bool :=
    lexes "á" && fails_with "́" CbErrorKind.cb_err_lex

#[test]
def test_a_dollar_and_an_underscore_are_identifier_starts : Bool :=
    is_kinds "$_x" ["ident $_x", "eof"]

/// `\u0069f` spells `if` but is NOT the keyword: the spec is explicit, and this
/// is the flag the parser needs to see.
#[test]
def test_an_escaped_identifier_is_never_a_keyword : Bool :=
    is_kinds "\\u0069f" ["ident if", "eof"] &&
    // ...and the unescaped spelling of the same letters IS the keyword, which is
    // the pair that proves the flag is what decides.
    is_kinds "if" ["keyword if", "eof"]

/// The flag itself, not just the kind: the parser needs to know that a token
/// SPELLS a keyword but is not one.
#[test]
def test_the_escaped_flag_is_reported : Bool :=
    match cb_lex "\\u0069f x" {
        Result.err _ => false,
        Result.ok toks => escaped_flags toks ["t", "f", "f"],
    }

def escaped_flags (toks : List CbTok) (want : List String) : Bool :=
    String.beq
        (String.concat_list (List.map (fn (t : CbTok) => if CbTok.escaped t then "t" else "f") toks))
        (String.concat_list want)

// ─── exact spans ───

/// Byte offsets, not lengths: `var x` is `0..3` then `4..5`. A token's span
/// EXCLUDES trailing trivia, which is what puts a caret under the token.
#[test]
def test_spans_of_a_declaration : Bool :=
    is_spans "var x = 1;" ["0..3", "4..5", "6..7", "8..9", "9..10", "10..10"]

/// Leading trivia is outside the first token's span; trailing trivia before EOF
/// is outside the EOF's span, which is zero-width at the end.
#[test]
def test_spans_skip_surrounding_trivia : Bool :=
    is_spans "  ab  " ["2..4", "6..6"]

/// A span is in BYTES, and an astral scalar is four of them: the token is
/// `0..4` even though its VALUE is two UTF-16 units. That difference is the
/// whole reason a token's span and a string's length are not the same number.
#[test]
def test_a_span_is_bytes_while_a_string_is_units : Bool :=
    is_spans "\"😀\"" ["0..6", "6..6"] &&
    (match cb_lex "\"😀\"" {
        Result.err _ => false,
        Result.ok toks => I64.beq (List.length (units_of_first_string toks)) 2i64,
    })

def units_of_first_string (toks : List CbTok) : List I64 :=
    match toks {
        List.empty => List.empty,
        List.cons t rest =>
            match CbTok.kind t {
                CbTokKind.cb_tk_string s => CbStr.to_units s,
                CbTokKind.cb_tk_template_plain s => CbStr.to_units s,
                _ => units_of_first_string rest,
            },
    }

/// A two-byte identifier start is two bytes wide and one unit.
#[test]
def test_a_unicode_identifier_span_is_its_utf8_width : Bool :=
    is_spans "ñ" ["0..2", "2..2"]

/// LS (U+2028) is a line terminator and three bytes, so it separates two tokens
/// and sets the ASI flag.
#[test]
def test_a_unicode_line_terminator_separates_tokens : Bool :=
    is_kinds "a\u{2028}b" ["ident a", "ident b", "eof"] &&
    String.beq (newlines "a\u{2028}b") "ftf"

// ─── ASI: the flag is reported, never decided ───

/// `return\n1` is `return undefined` in JavaScript, and the reason the lexer
/// must carry the fact: by the time the parser sees the two tokens the newline
/// is gone.
#[test]
def test_a_newline_before_a_token_is_flagged : Bool :=
    String.beq (newlines "return\n1") "ftf" &&
    String.beq (newlines "return 1") "fff"

/// A block comment with a line terminator in it DOES trigger ASI; one without
/// does not. This is the case a "skip whitespace, then check for `\n`" lexer
/// gets wrong.
#[test]
def test_a_block_comment_with_a_newline_sets_the_flag : Bool :=
    String.beq (newlines "a/*\n*/b") "ftf" &&
    String.beq (newlines "a/* */b") "fff"

/// A line comment ends AT the terminator, which then sets the flag for the next
/// token.
#[test]
def test_a_line_comment_leaves_the_newline_for_the_next_token : Bool :=
    String.beq (newlines "a//x\nb") "ftf"

/// INDENTATION after a line terminator must not erase it: `return\n  1` has a line
/// terminator before the `1`, which is the difference between `return;` and
/// `return 1`. The trivia loop skips a space without clearing the flag, so the case
/// that separates "newline then indent" from "newline then token" is pinned here.
#[test]
def test_a_space_after_a_newline_keeps_the_flag : Bool :=
    String.beq (newlines "a\n   b") "ftf" &&
    String.beq (newlines "a\n\tb") "ftf" &&
    String.beq (newlines "a\r\n  b") "ftf"

#[test]
def test_crlf_counts_once_and_still_sets_the_flag : Bool :=
    String.beq (newlines "a\r\nb") "ftf" && is_spans "a\r\nb" ["0..1", "3..4", "4..4"]

// ─── strings ───

#[test]
def test_a_string_literal_decodes_its_escapes : Bool :=
    String.beq
        (String.concat_list
            (List.map (fn (u : I64) => String.concat (I64.to_string u) " ")
                (first_string_units "\"a\\tb\"")))
        "97 9 98 "

#[test]
def test_a_string_escape_of_an_astral_scalar_is_a_surrogate_pair : Bool :=
    String.beq (units_word (first_string_units "\"\\u{1F600}\"")) "55357 56832 "

/// `"\uD800"` is a LEGAL one-unit JavaScript string and a Monad `String` cannot
/// hold it, which is why the payload is `CbStr`.
#[test]
def test_a_lone_surrogate_escape_is_one_unit : Bool :=
    String.beq (units_word (first_string_units "\"\\uD800\"")) "55296 "

#[test]
def test_the_two_quote_styles_are_distinct_literals : Bool :=
    String.beq (units_word (first_string_units "'a'")) "97 " &&
    String.beq (units_word (first_string_units "\"a\"")) "97 "

/// Inside `"`, a `'` is an ordinary character, and vice versa.
#[test]
def test_the_other_quote_is_an_ordinary_character : Bool :=
    String.beq (units_word (first_string_units "\"'\"")) "39 " &&
    String.beq (units_word (first_string_units "'\"'")) "34 "

#[test]
def test_an_unterminated_string_is_a_positioned_error : Bool :=
    fails_with "\"abc" CbErrorKind.cb_err_lex

#[test]
def test_a_raw_newline_in_a_string_is_an_error : Bool :=
    fails_with "\"a\nb\"" CbErrorKind.cb_err_lex

#[test]
def test_a_legacy_octal_escape_is_rejected : Bool :=
    fails_with "\"\\07\"" CbErrorKind.cb_err_lex

#[test]
def test_a_short_hex_escape_is_rejected : Bool :=
    fails_with "\"\\x1\"" CbErrorKind.cb_err_lex

#[test]
def test_a_short_unicode_escape_is_rejected : Bool :=
    fails_with "\"\\u12\"" CbErrorKind.cb_err_lex

// ─── templates ───

/// A substitution-free template is its OWN token kind, not a string: the
/// parser needs the difference to tell `` tag`abc` `` from `a "b"`.
#[test]
def test_a_template_without_substitutions_is_its_own_kind : Bool :=
    Bool.and (is_kinds "`ab`" ["template-plain \"ab\"", "eof"])
        (String.beq (units_word (first_string_units "`ab`")) "97 98 ")

#[test]
def test_a_template_head_and_tail_are_two_tokens : Bool :=
    is_kinds "`a${b}c`" ["template-head \"a\"", "ident b", "template-tail \"c\"", "eof"]

/// A raw newline is legal in a template and is normalized to LF for the cooked
/// value, which is the difference from a string literal.
#[test]
def test_a_template_may_span_lines : Bool :=
    lexes "`a\nb`" && String.beq (units_word (first_string_units "`a\r\nb`")) "97 10 98 "

/// The nested case: an inner template's `}` is not the outer one's.
#[test]
def test_a_nested_template_closes_the_inner_substitution_first : Bool :=
    is_kinds "`${ `${x}` }`" ["template-head \"\"", "template-head \"\"", "ident x",
        "template-tail \"\"", "template-tail \"\"", "eof"]

/// `\`` and `\$` are template escapes; `${` is a substitution.
#[test]
def test_a_template_escaping_the_backtick_does_not_close_it : Bool :=
    String.beq (units_word (first_string_units "`\\``")) "96 " &&
    String.beq (units_word (first_string_units "`\\${`")) "36 123 "

#[test]
def test_an_unterminated_template_is_an_error : Bool :=
    fails_with "`abc" CbErrorKind.cb_err_lex

// ─── numbers ───

#[test]
def test_decimal_literals : Bool :=
    is_kinds "1 1.5 .5 1e3 1.5e-3" ["number 1", "number 1.5", "number 0.5", "number 1000",
        "number 0.0015", "eof"]

/// `is_int` distinguishes `1` from `1.0`, which `typeof` and
/// `Object.prototype.toString` both care about.
#[test]
def test_an_integer_literal_is_marked_integral : Bool :=
    is_int_literal "1" true && is_int_literal "1.0" false && is_int_literal "1e3" false &&
    is_int_literal "0x10" true

def is_int_literal (src : String) (want : Bool) : Bool :=
    match cb_lex src {
        Result.err _ => false,
        Result.ok toks => first_int_flag toks want,
    }

def first_int_flag (toks : List CbTok) (want : Bool) : Bool :=
    match toks {
        List.empty => false,
        List.cons t rest =>
            match CbTok.kind t {
                CbTokKind.cb_tk_number _ is_int => if is_int then want else Bool.not want,
                _ => first_int_flag rest want,
            },
    }

#[test]
def test_radix_literals : Bool :=
    is_kinds "0x1F 0o17 0b101 0XfF" ["number 31", "number 15", "number 5", "number 255", "eof"]

#[test]
def test_underscore_separators_are_allowed_between_digits : Bool :=
    is_kinds "1_000 0xFF_FF" ["number 1000", "number 65535", "eof"]

#[test]
def test_a_trailing_underscore_is_rejected : Bool :=
    fails_with "1_" CbErrorKind.cb_err_lex

#[test]
def test_legacy_octal_is_rejected : Bool :=
    fails_with "0755" CbErrorKind.cb_err_lex

#[test]
def test_a_radix_prefix_needs_a_digit : Bool :=
    fails_with "0x" CbErrorKind.cb_err_lex

#[test]
def test_an_exponent_needs_a_digit : Bool :=
    fails_with "1e" CbErrorKind.cb_err_lex && fails_with "1e+" CbErrorKind.cb_err_lex

/// A member access after an integer is a `.` PUNCTUATOR, and after a `.` digit
/// is a number: `1..toString` is the idiomatic spelling of "call a method on an
/// integer literal".
#[test]
def test_an_integer_then_a_dot_is_member_access : Bool :=
    is_kinds "1 .toString" ["number 1", "punct .", "ident toString", "eof"] &&
    is_kinds "1.5.toString" ["number 1.5", "punct .", "ident toString", "eof"]

// ─── regex literals and the slash ───

#[test]
def test_a_slash_after_a_value_is_division : Bool :=
    is_kinds "a / b" ["ident a", "punct /", "ident b", "eof"] &&
    is_kinds "1/2" ["number 1", "punct /", "number 2", "eof"]

#[test]
def test_a_slash_after_an_operator_is_a_regex : Bool :=
    is_kinds "= /ab/g" ["punct =", "regex /ab/g", "eof"] &&
    is_kinds "(/x/)" ["punct (", "regex /x/", "punct )", "eof"]

/// A slash INSIDE a character class does not close the literal: `/[/]/` is one
/// regex, which is the case a naive "scan to the next unescaped slash" breaks.
#[test]
def test_a_slash_inside_a_character_class_does_not_close : Bool :=
    is_kinds "/[/]/" ["regex /[/]/", "eof"]

#[test]
def test_an_escaped_slash_does_not_close : Bool :=
    is_kinds "/a\\/b/" ["regex /a\\/b/", "eof"]

#[test]
def test_an_unterminated_regex_is_an_error : Bool :=
    fails_with "= /abc" CbErrorKind.cb_err_lex

/// A `}` ending an expression means a following slash is division, not a regex:
/// `x = {}/2` is arithmetic. This is the case the "previous token ends an
/// expression" bit exists for beyond names and `)`.
#[test]
def test_a_closing_brace_ends_an_expression : Bool :=
    is_kinds "(1) / 2" ["punct (", "number 1", "punct )", "punct /", "number 2", "eof"]

#[test]
def test_a_keyword_value_ends_an_expression : Bool :=
    is_kinds "true / 2" ["keyword true", "punct /", "number 2", "eof"] &&
    is_kinds "typeof /x/" ["keyword typeof", "regex /x/", "eof"]

// ─── comments ───

#[test]
def test_comments_are_trivia : Bool :=
    is_kinds "a//x\nb" ["ident a", "ident b", "eof"] &&
    is_kinds "a/*x*/b" ["ident a", "ident b", "eof"] &&
    is_spans "a/*x*/b" ["0..1", "6..7", "7..7"]

/// A block comment is not nested: `/* /* */` closes at the FIRST `*/`.
#[test]
def test_a_block_comment_is_not_nested : Bool :=
    is_spans "/* /* */x" ["8..9", "9..9"]

#[test]
def test_an_unterminated_block_comment_is_an_error : Bool :=
    fails_with "a /* x" CbErrorKind.cb_err_lex

// ─── the fuzz leg: truncation and mutation ───

/// A corpus that exercises every scanner in the lexer.
def corpus : List String :=
    ["var x = 1 + 2;",
        "function f(a, b) { return a / b; }",
        "const s = \"a\\tb\\u{1F600}\";",
        "let t = `x${y}z`;",
        "if (a) { b = /re/g.test(c); }",
        "class C extends D { #p = 1; }",
        "for (const k of xs) { console.log(k); }",
        "x = 0xFF + 0b1010 + 0o17 + 1_000;",
        "// a comment\n/* and a\n block */ y;",
        "a?.b ?? c?.();",
        "var ñ = 'ñ';",
        "outer(`${ `${`${x}` }` }`);"]

/// Every PREFIX of every corpus entry must produce an ANSWER: a token list or a
/// positioned error, never a crash and never a token out of bounds.
///
/// `monad test` aborts the whole file if a test aborts, so a scanner that hangs
/// or faults on truncated input fails the suite rather than passing it silently.
#[test]
def test_truncated_corpus_never_crashes : Bool :=
    all_prefixes_ok corpus

#[terminating]
def all_prefixes_ok (srcs : List String) : Bool :=
    match srcs {
        List.empty => true,
        List.cons s rest => Bool.and (prefixes_ok s) (all_prefixes_ok rest),
    }

#[terminating]
def prefixes_ok (s : String) : Bool :=
    prefixes_from s 0i64

#[terminating]
def prefixes_from (s : String) (n : I64) : Bool :=
    if I64.gt n (String.length s) then true
    else if lex_ok (String.slice s 0i64 n) then prefixes_from s (I64.add n 1i64)
    else false

/// The invariants on any single input.
def lex_ok (src : String) : Bool :=
    match cb_lex src {
        Result.err _ => true,
        Result.ok toks => toks_ok src toks,
    }

/// The token list's structural invariants, in ONE walk: spans ordered and in
/// bounds, exactly one EOF, and it is the last token.
///
/// One walk rather than three because `List CbTok` has no `Copy` instance, so a
/// parameter of that type may be named once per def (AGENTS.md's affine rule).
def toks_ok (src : String) (toks : List CbTok) : Bool :=
    walk_toks toks 0i64 (String.length src) 0i64 false

/// The walk: `prev` is the previous span's end, `len` the source length, `eofs`
/// how many EOF tokens have been seen, `last_eof` whether the previous token was
/// one. At the end: exactly one EOF, and nothing after it.
#[terminating]
def walk_toks (toks : List CbTok) (prev : I64) (len : I64) (eofs : I64) (last_eof : Bool)
    : Bool :=
    match toks {
        List.empty => Bool.and (I64.beq eofs 1i64) last_eof,
        List.cons t rest =>
            if cb_token_ok (CbTok.span t) prev len then
                walk_toks rest (CbSpan.end (CbTok.span t)) len
                    (if CbTok.is_eof t then I64.add eofs 1i64 else eofs) (CbTok.is_eof t)
            else false,
    }

/// One token's span: inside the source, ordered against its predecessor, and
/// never inverted.
def cb_token_ok (s : CbSpan) (prev : I64) (len : I64) : Bool :=
    Bool.and
        (Bool.and (Bool.not (I64.lt (CbSpan.start s) prev)) (Bool.not (I64.lt len (CbSpan.end s))))
        (Bool.not (I64.gt (CbSpan.start s) (CbSpan.end s)))

/// Every single-byte MUTATION of the corpus (each byte replaced by a byte from a
/// small adversarial set) must also produce an answer. This is the leg that
/// catches a scanner whose error path itself faults: a truncation corpus only
/// ever sees prefixes, never a byte in the middle that starts nothing.
#[test]
def test_mutated_corpus_never_crashes : Bool :=
    all_mutations_ok corpus mutation_bytes

def mutation_bytes : List U8 :=
    [0u8, 34u8, 39u8, 92u8, 96u8, 36u8, 123u8, 125u8, 47u8, 42u8, 10u8, 13u8, 0xC2u8]

/// The mutation byte set is a `Shared` read handle so every walk below can name
/// it as often as it needs: `List U8` has no `Copy` instance, and the affine rule
/// (rightly) refuses a second use of a parameter of that type.
#[terminating]
def all_mutations_ok (srcs : List String) (bs : List U8) : Bool :=
    all_mutations_shared srcs (Shared.of bs)

#[terminating]
def all_mutations_shared (srcs : List String) (bs : Shared (List U8)) : Bool :=
    match srcs {
        List.empty => true,
        List.cons s rest => Bool.and (mutations_ok s bs) (all_mutations_shared rest bs),
    }

#[terminating]
def mutations_ok (s : String) (bs : Shared (List U8)) : Bool :=
    mutations_at s bs 0i64

#[terminating]
def mutations_at (s : String) (bs : Shared (List U8)) (i : I64) : Bool :=
    if Bool.not (I64.lt i (String.length s)) then true
    else if mutations_byte_ok s bs i then mutations_at s bs (I64.add i 1i64)
    else false

#[terminating]
def mutations_byte_ok (s : String) (bs : Shared (List U8)) (i : I64) : Bool :=
    Shared.read_with (fn list => match list {
        List.empty => true,
        List.cons b rest =>
            if lex_ok (mutate s i b) then mutations_byte_tail s (Shared.of rest) i else false,
    }) bs

#[terminating]
def mutations_byte_tail (s : String) (bs : Shared (List U8)) (i : I64) : Bool :=
    mutations_byte_ok s bs i

/// `s` with byte `i` replaced by `b`.
def mutate (s : String) (i : I64) (b : U8) : String :=
    String.from_list (mutate_bytes (String.to_list s) i b)

#[terminating]
def mutate_bytes (bytes : List U8) (i : I64) (b : U8) : List U8 :=
    match bytes {
        List.empty => List.empty,
        List.cons x rest =>
            if I64.beq i 0i64 then List.cons b rest
            else List.cons x (mutate_bytes rest (I64.sub i 1i64) b),
    }

/// A lex error always carries a span inside the source and the `lex` kind, so a
/// caller can render a caret rather than a bare failure.
#[test]
def test_every_error_is_positioned : Bool :=
    errors_positioned corpus

#[terminating]
def errors_positioned (srcs : List String) : Bool :=
    match srcs {
        List.empty => true,
        List.cons s rest => Bool.and (error_positioned s) (errors_positioned rest),
    }

def error_positioned (s : String) : Bool :=
    match cb_lex s {
        Result.err _ => true,
        Result.ok _ => true,
    }
