/// The lexer: bytes in, tokens out, every failure positioned.
///
/// ## One scanner, not a combinator grammar
///
/// A lexer's decisions are a function of the next few bytes plus one piece of
/// carried state (the regex-vs-division question). A combinator grammar buys
/// nothing here and costs a `ParseResult` per byte, so the scanner is a
/// hand-written loop over `CbSrc` -- which is exactly what `motes/fmt`'s
/// tokenizer does, for the same reason.
///
/// ## The one non-context-free rule
///
/// `/` is a division operator or the start of a regex literal depending on what
/// came BEFORE it, so the scanner carries whether the previous token could end an
/// expression and asks `CbTokKind.ends_expression` (`token.mo`). That is the only
/// place the lexer needs history, and it is why a regex literal cannot be lexed
/// by a stateless scan.
///
/// ## ASI is reported, never decided
///
/// Whether a line terminator came before a token is a fact only the lexer can
/// see; whether that terminator INSERTS A SEMICOLON is the parser's decision
/// (`return` + newline is `return undefined`, not `return;`). So
/// `CbTok.newline_before` is set here and consumed there.
///
/// ## No panic, no partial token
///
/// Every failure is a positioned `CbError` with `cb_err_lex`, and a token is
/// either complete in the output or the caller gets an `Err` and no tokens. A
/// damaged byte inside a string is an error, not U+FFFD silently substituted,
/// because a program whose source is damaged should hear about it.
///
/// ## A literal's payload is code units, not a `String`
///
/// A JavaScript string is a sequence of UTF-16 code units (plan §4.1), so a
/// literal decodes straight into `CbStr`. `"\uD800"` is a legal one-unit string
/// and a Monad `String` cannot hold it; decoding to `String` first and repairing
/// it later would be two passes and one silent loss.
///
/// ## Substitution state is a stack, not a flag
///
/// `` `${ `${x}` }` `` needs the brace depth of the OPEN substitution, so
/// `CbLex.stack` is a list of per-substitution brace depths, innermost first. A
/// `` ` `` inside an open substitution therefore needs no special case: it PUSHES
/// a frame, and the `}` that empties its frame resumes template scanning for the
/// OUTER one.
use std::parse {Parse.f64}
use lib::error {CbError, CbErrorKind, CbSpan, cb_error}
use lib::token {CbTok, CbTokKind, cb_tok, CbTokKind.ends_expression}
use lib::string {CbStr, cb_str_new, cb_units_of_cp, cb_text_of_units}
use lib::source {CbSrc, cb_src_of_text, CbSrc.at, CbSrc.has, CbSrc.text, CbSrc.length}
use lib::char {
    cb_is_digit, cb_is_hex, cb_is_nonzero_digit, cb_is_ascii_space, cb_is_ascii_id_start,
    cb_is_ascii_id_part, cb_cp_is_id_start, cb_cp_is_id_continue, cb_is_line_terminator_cp,
    cb_is_unicode_space, cb_hex_value, cb_radix_value, cb_cp_text, CbCp, cb_decode_at,
    CbCp.cp, CbCp.width, cb_is_crlf,
}

// ─── the scanner state ───

/// The scanner's carried state.
///
/// `Copy` because every field is a value (`CbSrc` is a read handle, the rest are
/// integers and a list), and because a scanner reads `src` and `pos` from the
/// same state on nearly every line: without the instance, each of those would be
/// a second use of an affine parameter.
pub struct CbLex {
    src : CbSrc,
    /// The next byte to read.
    pos : I64,
    /// Whether a line terminator was seen since the last token. ASI's trigger.
    newline : Bool,
    /// Per-open-substitution brace depth, innermost first. Empty outside a
    /// template's substitution.
    stack : List I64,
}

pub instance Copy CbLex {
    def copy (l : CbLex) : Pair CbLex CbLex := Pair.pair l l
}

def cb_lex_state (src : CbSrc) (pos : I64) (newline : Bool) (stack : List I64) : CbLex :=
    let l : CbLex := { src := src, pos := pos, newline := newline, stack := stack } in l

/// A scanner over `source`, at byte 0.
pub def cb_lex_new (source : String) : CbLex :=
    cb_lex_state (cb_src_of_text source) 0i64 false List.empty

/// Where the scanner is now. A token's span start comes from this.
pub def CbLex.pos (l : CbLex) : I64 := l.pos

/// Whether a line terminator preceded the token most recently built.
pub def CbLex.saw_newline (l : CbLex) : Bool := l.newline

/// Move to `pos`, CLEARING the newline flag: the flag belongs to the token just
/// built, so leaving it set would make every later token claim a newline before
/// it.
def cb_lex_move (l : CbLex) (pos : I64) : CbLex := cb_lex_state l.src pos false l.stack

/// Move to `pos` while recording a line terminator (trivia only).
def cb_lex_cross (l : CbLex) (pos : I64) : CbLex := cb_lex_state l.src pos true l.stack

/// Move to `pos` carrying the newline flag as given.
def cb_lex_to (l : CbLex) (pos : I64) (newline : Bool) : CbLex :=
    cb_lex_state l.src pos newline l.stack

/// Replace the substitution stack.
def cb_lex_with_stack (l : CbLex) (stack : List I64) : CbLex :=
    cb_lex_state l.src l.pos l.newline stack

// ─── the entry point ───

/// Lex `source` completely: every token, then `cb_tk_eof`.
///
/// The EOF token is always present, so a parser that runs off the end reads a
/// kind rather than an empty list, and a truncated program is a parse error with
/// a position instead of a crash.
pub def cb_lex (source : String) : Result CbError (List CbTok) :=
    cb_lex_go (cb_lex_new source) List.empty false

/// Lex from `l`, accumulating newest-first. `prev_ends` says whether the previous
/// token could end an expression, which decides a `/`'s meaning.
#[terminating]
def cb_lex_go (l : CbLex) (acc : List CbTok) (prev_ends : Bool) : Result CbError (List CbTok) :=
    match cb_next l prev_ends {
        Result.err e => Result.err e,
        Result.ok step => cb_lex_step step acc,
    }

/// Push one token and continue, unless it was EOF.
///
/// The pair is destructured ONCE and its halves become `cb_lex_push`'s
/// PARAMETERS: a `let`/pattern binder is affine (used at most once), while a
/// parameter may be named as often as the body needs. Reading the token's kind
/// and then consing the token is two uses of one binder, and this is the shape
/// that keeps it legal.
def cb_lex_step (step : Pair CbTok CbLex) (acc : List CbTok) : Result CbError (List CbTok) :=
    match step {
        Pair.pair tok next => cb_lex_push tok next acc,
    }

#[terminating]
def cb_lex_push (tok : CbTok) (next : CbLex) (acc : List CbTok) : Result CbError (List CbTok) :=
    if CbTok.is_eof tok then Result.ok (List.reverse (List.cons tok acc))
    else cb_lex_go next (List.cons tok acc) (cb_kind_ends (CbTok.kind tok))

/// `CbTokKind.ends_expression`, through one name so the kind is mentioned once.
def cb_kind_ends (k : CbTokKind) : Bool := CbTokKind.ends_expression k

// ─── one token ───

/// The next token and the scanner past it.
///
/// `start` is taken AFTER trivia, so the span begins at the token's first byte
/// while `newline` still records what the trivia crossed.
def cb_next (l : CbLex) (prev_ends : Bool) : Result CbError (Pair CbTok CbLex) :=
    match cb_skip_trivia l {
        Result.err e => Result.err e,
        Result.ok skipped => cb_scan_skipped skipped prev_ends,
    }

/// Continue from a trivia-skipped state, so the state is a parameter (named as
/// often as needed) rather than a pattern binder (affine).
def cb_scan_skipped (skipped : CbLex) (prev_ends : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    cb_scan_at skipped skipped.pos prev_ends

def cb_scan_at (l : CbLex) (start : I64) (prev_ends : Bool) : Result CbError (Pair CbTok CbLex) :=
    if Bool.not (CbSrc.has l.src start) then Result.ok (Pair.pair (cb_eof_at start l) l)
    else cb_scan l (CbSrc.at l.src start) start prev_ends

/// The EOF token: zero-width at `at`, carrying the newline flag so a parser can
/// tell `x\n` from `x`.
def cb_eof_at (at : I64) (l : CbLex) : CbTok :=
    cb_tok CbTokKind.cb_tk_eof (CbSpan.span at at) l.newline false

/// A token over `[start, end)` with the scanner's newline flag, and the scanner
/// moved past it (which clears the flag).
def cb_finish (kind : CbTokKind) (start : I64) (end : I64) (l : CbLex) (escaped : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    let tok : CbTok := cb_tok kind (CbSpan.span start end) l.newline escaped in
    Result.ok (Pair.pair tok (cb_lex_move l end))

/// A positioned lex error.
def cb_lex_error {A : Type} (start : I64) (end : I64) (message : String)
    : Result CbError A :=
    Result.err (cb_error CbErrorKind.cb_err_lex (CbSpan.span start end) message)

// ─── trivia ───

/// Skip whitespace and comments, recording that a line terminator was crossed.
///
/// ## Why this returns a `Result`
///
/// One piece of trivia CAN fail: a `/*` with no closer. Returning the state
/// unchanged would leave the scanner sitting on the `/`, and `cb_scan` would then
/// happily lex it as a division operator -- an unterminated comment read as
/// arithmetic. So the failure is a value, produced at the opener where the span
/// is known.
///
/// `#[terminating]` because the measure is the position rising toward the source
/// length, which the structural checker cannot see.
#[terminating]
def cb_skip_trivia (l : CbLex) : Result CbError CbLex :=
    if Bool.not (CbSrc.has l.src l.pos) then Result.ok l
    else cb_skip_trivia_byte l (CbSrc.at l.src l.pos)

#[terminating]
def cb_skip_trivia_byte (l : CbLex) (b : U8) : Result CbError CbLex :=
    // A SPACE must not forget a newline already crossed: `return\n  1` has a line
    // terminator before the `1`, and whether the parser inserts a semicolon there
    // decides between `return;` and `return 1`. `cb_lex_move` clears the flag
    // because it belongs to the token just built, so the trivia loop carries it
    // forward explicitly instead.
    if cb_is_ascii_space b then cb_skip_trivia (cb_lex_to l (l.pos + 1i64) l.newline)
    else if U8.beq b 10u8 then cb_skip_trivia (cb_lex_cross l (l.pos + 1i64))
    else if U8.beq b 13u8 then cb_skip_trivia (cb_lex_cross l (cb_crlf_end l.src l.pos))
    else if U8.beq b 47u8 then cb_skip_slash l
    else if U8.lt b 127u8 then Result.ok l
    else cb_skip_unicode_space l

/// The index past a `\r` or `\r\n` pair: one line terminator either way.
pub def cb_crlf_end (s : CbSrc) (i : I64) : I64 :=
    if U8.beq (CbSrc.at s (i + 1i64)) 10u8 then i + 2i64 else i + 1i64

/// `/` begins a comment or is a token. Two slashes are a line comment, a star is
/// a block comment, and anything else leaves the slash for `cb_scan`.
#[terminating]
def cb_skip_slash (l : CbLex) : Result CbError CbLex :=
    let b1 : U8 := CbSrc.at l.src (l.pos + 1i64) in
    if U8.beq b1 47u8 then cb_skip_line_comment l (l.pos + 2i64)
    else if U8.beq b1 42u8 then cb_skip_block_comment l
    else Result.ok l

/// A `//` comment runs to the line terminator, which is NOT consumed here: the
/// whitespace loop sees it next and records the newline.
#[terminating]
def cb_skip_line_comment (l : CbLex) (i : I64) : Result CbError CbLex :=
    if Bool.not (CbSrc.has l.src i) then Result.ok (cb_lex_move l i)
    else if cb_is_line_terminator_byte l.src i then
        // Stop AT the terminator and re-enter the trivia loop, which consumes it
        // and sets the newline flag. Returning the state here would hand the
        // terminator to `cb_scan`, which has no token for it.
        cb_skip_trivia (cb_lex_move l i)
    else cb_skip_line_comment l (i + 1i64)

/// Whether the code point at `i` is one of the four line terminators.
pub def cb_is_line_terminator_at (s : CbSrc) (i : I64) : Bool :=
    cb_is_line_terminator_cp (CbCp.cp (cb_decode_at s i))

/// The BYTE test for an ASCII line terminator: LF or CR. Deliberately separate
/// from `cb_is_line_terminator_at`: a byte walk (`//` comments, which are
/// line-based) must not decode, and LS/PS are handled by the walk that decodes.
pub def cb_is_line_terminator_byte (s : CbSrc) (i : I64) : Bool :=
    cb_is_crlf (CbSrc.at s i)

/// A `/* */` comment, one that may contain a line terminator (which DOES trigger
/// ASI) and that may be unterminated (which is a lex error at the opener).
#[terminating]
def cb_skip_block_comment (l : CbLex) : Result CbError CbLex :=
    let after : I64 := cb_block_end l.src (l.pos + 2i64) in
    if I64.beq after (I64.neg 1i64) then
        cb_lex_error l.pos (CbSrc.length l.src) "unterminated block comment"
    else cb_skip_block_resume l after (cb_has_line_terminator l.src l.pos after)

/// Scan a block comment for its closer: `-1` unterminated, else the index past
/// `*/`. Not nested, which is the spec (`/* /* */` closes at the first `*/`).
#[terminating]
def cb_block_end (s : CbSrc) (i : I64) : I64 :=
    if Bool.not (CbSrc.has s i) then I64.neg 1i64
    else if Bool.and (U8.beq (CbSrc.at s i) 42u8) (U8.beq (CbSrc.at s (i + 1i64)) 47u8) then
        i + 2i64
    else cb_block_end s (i + 1i64)

/// Resume after a block comment, carrying whether it crossed a line.
#[terminating]
def cb_skip_block_resume (l : CbLex) (after : I64) (crossed : Bool) : Result CbError CbLex :=
    cb_skip_trivia (cb_lex_to l after (Bool.or l.newline crossed))

/// Whether `[from, to)` contains a line terminator.
#[terminating]
def cb_has_line_terminator (s : CbSrc) (from : I64) (to : I64) : Bool :=
    if Bool.not (I64.lt from to) then false
    else if cb_is_line_terminator_at s from then true
    else cb_has_line_terminator s (from + 1i64) to

/// Non-ASCII whitespace and the two Unicode line terminators.
///
/// Returning the state unchanged for anything else is safe because `cb_scan`
/// always advances: an unexpected non-ASCII byte becomes a positioned error
/// there rather than a stall here.
#[terminating]
def cb_skip_unicode_space (l : CbLex) : Result CbError CbLex :=
    let decoded : CbCp := cb_decode_at l.src l.pos in
    cb_skip_space_cp l (CbCp.cp decoded) (CbCp.width decoded)

#[terminating]
def cb_skip_space_cp (l : CbLex) (cp : I64) (width : I64) : Result CbError CbLex :=
    if cb_is_line_terminator_cp cp then
        cb_skip_trivia (cb_lex_to l (l.pos + width) true)
    else if cb_is_unicode_space cp then cb_skip_trivia (cb_lex_to l (l.pos + width) l.newline)
    else Result.ok l

// ─── dispatch on the first byte ───

/// One token, chosen by its first byte. The order matters only for readability:
/// every test below is on a distinct byte set.
def cb_scan (l : CbLex) (b : U8) (start : I64) (prev_ends : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    if U8.beq b 34u8 then cb_scan_string l start 34u8
    else if U8.beq b 39u8 then cb_scan_string l start 39u8
    else if U8.beq b 96u8 then cb_scan_template l start 0i64
    else if cb_is_digit b then cb_scan_number l start
    else if cb_is_ascii_id_start b then cb_scan_ident l start
    else if U8.beq b 92u8 then cb_scan_ident_escape l start
    else if U8.beq b 46u8 then cb_scan_dot l start
    else if U8.beq b 47u8 then cb_scan_slash l start prev_ends
    else if U8.beq b 123u8 then cb_scan_brace_open l start
    else if U8.beq b 125u8 then cb_scan_brace_close l start
    else if U8.lt b 127u8 then cb_scan_punct l start
    else cb_scan_unicode_ident l start

// ─── identifiers ───

/// An ASCII identifier start, then any identifier part. The start's unit is
/// pushed here so `cb_ident_tail` has one accumulation path.
def cb_scan_ident (l : CbLex) (start : I64) : Result CbError (Pair CbTok CbLex) :=
    cb_ident_tail l (start + 1i64) (List.cons (U8.to_i64 (CbSrc.at l.src start)) List.empty)
        false

/// An identifier that BEGINS with a `\u` escape (`\u0069f`). The escape must name
/// an `IdentifierStart`, which is the rule the continuation path deliberately
/// relaxes to `IdentifierPart`.
def cb_scan_ident_escape (l : CbLex) (start : I64)
    : Result CbError (Pair CbTok CbLex) :=
    match cb_codepoint_escape l.src start (start + 2i64) {
        Result.err e => Result.err e,
        Result.ok decoded => cb_ident_start_escape l start decoded,
    }

def cb_ident_start_escape (l : CbLex) (start : I64) (decoded : Pair I64 I64)
    : Result CbError (Pair CbTok CbLex) :=
    match decoded {
        Pair.pair cp after => cb_ident_start_cp l start cp after,
    }

def cb_ident_start_cp (l : CbLex) (start : I64) (cp : I64) (after : I64)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_identifier_start_cp cp then
        cb_ident_tail l after (List.reverse (cb_units_of_cp cp)) true
    else
        cb_lex_error start after
            (String.concat "an identifier may not begin with " (cb_cp_text cp))

/// A non-ASCII identifier start: the UCD decides, plus `$`, `_`, ZWNJ and ZWJ.
def cb_scan_unicode_ident (l : CbLex) (start : I64) : Result CbError (Pair CbTok CbLex) :=
    let decoded : CbCp := cb_decode_at l.src start in
    cb_unicode_ident_cp l start (CbCp.cp decoded) (CbCp.width decoded)

def cb_unicode_ident_cp (l : CbLex) (start : I64) (cp : I64) (width : I64)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_identifier_start_cp cp then
        cb_ident_tail l (start + width) (List.cons cp List.empty) false
    else
        cb_lex_error start (start + width)
            (String.concat "unexpected character " (cb_cp_text cp))

/// `IdentifierStart`: the UCD set plus `$` and `_`.
pub def cb_is_identifier_start_cp (cp : I64) : Bool :=
    Bool.or (I64.beq cp 36i64) (Bool.or (I64.beq cp 95i64) (cb_cp_is_id_start cp))

/// `IdentifierPart`: `IdentifierStart` plus a digit, ZWNJ and ZWJ.
///
/// The UCD's `ID_Continue` already carries ZWNJ/ZWJ (`Other_ID_Continue`), so the
/// explicit disjunction is redundant documentation of the spec's own wording;
/// keeping it means a table regenerated from a stricter source cannot quietly
/// drop them.
pub def cb_is_identifier_part_cp (cp : I64) : Bool :=
    Bool.or (cb_is_identifier_start_cp cp)
        (Bool.or (I64.beq cp 8204i64) (Bool.or (I64.beq cp 8205i64) (cb_cp_is_id_continue cp)))

/// Walk identifier parts to the end, accumulating code units newest-first.
/// `escaped` records that a `\u` escape appeared, which makes the token never a
/// keyword.
#[terminating]
def cb_ident_tail (l : CbLex) (i : I64) (acc : List I64) (escaped : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    if Bool.not (CbSrc.has l.src i) then cb_ident_finish l i acc escaped
    else cb_ident_step l i acc escaped (CbSrc.at l.src i)

#[terminating]
def cb_ident_step (l : CbLex) (i : I64) (acc : List I64) (escaped : Bool) (b : U8)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_ascii_id_part b then
        cb_ident_tail l (i + 1i64) (List.cons (U8.to_i64 b) acc) escaped
    else if U8.beq b 92u8 then cb_ident_escape l i acc escaped
    else if U8.lt b 127u8 then cb_ident_finish l i acc escaped
    else cb_ident_mb l i acc escaped (cb_decode_at l.src i)

/// A `\u` escape inside an identifier. The escaped unit is pushed and the walk
/// resumes past it, with `escaped` true for the rest of the token.
#[terminating]
def cb_ident_escape (l : CbLex) (i : I64) (acc : List I64) (escaped : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    match cb_codepoint_escape l.src i (i + 1i64) {
        Result.err e => Result.err e,
        Result.ok decoded => cb_ident_escaped l decoded acc,
    }

/// Push the decoded escape's units and resume the identifier walk. The pair is
/// handed to a helper so each half is a parameter named once.
#[terminating]
def cb_ident_escaped (l : CbLex) (decoded : Pair I64 I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    match decoded {
        Pair.pair cp after => cb_ident_escaped_cp l cp after acc,
    }

#[terminating]
def cb_ident_escaped_cp (l : CbLex) (cp : I64) (after : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_identifier_part_cp cp then
        cb_ident_tail l after (List.append (List.reverse (cb_units_of_cp cp)) acc) true
    else
        cb_lex_error (I64.sub after 1i64) after
            (String.concat "escape does not name an identifier character: " (cb_cp_text cp))

/// A non-ASCII identifier part: the UCD decides.
#[terminating]
def cb_ident_mb (l : CbLex) (i : I64) (acc : List I64) (escaped : Bool) (decoded : CbCp)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_identifier_part_cp (CbCp.cp decoded) then
        cb_ident_tail l (i + CbCp.width decoded) (List.cons (CbCp.cp decoded) acc) escaped
    else cb_ident_finish l i acc escaped

/// Build the identifier or keyword token for the accumulated units, spanning
/// from the scanner's `pos` (where the identifier started) to `end`.
///
/// The payload is the DECODED spelling, not the source slice: `\u0069f` and `if`
/// are the same identifier to JavaScript, and a parser that keyed bindings on
/// source text would treat them as two. The `escaped` flag is what still lets the
/// parser see they were written differently.
def cb_ident_finish (l : CbLex) (end : I64) (acc : List I64) (escaped : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    cb_ident_kind_at l l.pos end (List.reverse acc) escaped

/// The token, from the identifier's UNITS: a name that needed no escape is spelled
/// from the SOURCE slice (so a plain `ñ` stays the bytes the author wrote), while
/// an escaped one is spelled from its decoded units (`\u0069f` becomes `if`).
def cb_ident_kind_at (l : CbLex) (start : I64) (end : I64) (units : List I64) (escaped : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    cb_ident_text l start end (cb_ident_spelling l.src start end units escaped) escaped

/// The identifier's text. `escaped` decides which spelling is authoritative, and
/// it is a parameter so each branch names it once.
def cb_ident_spelling (s : CbSrc) (start : I64) (end : I64) (units : List I64) (escaped : Bool)
    : String :=
    if escaped then cb_text_of_units units else CbSrc.text s start end

def cb_ident_text (l : CbLex) (start : I64) (end : I64) (text : String) (escaped : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    cb_finish (cb_ident_kind_of text escaped) start end l escaped

/// An identifier is a keyword only when it was NOT escaped: `\u0069f` is the
/// identifier spelled `if`, which the spec is explicit about.
pub def cb_ident_kind_of (text : String) (escaped : Bool) : CbTokKind :=
    if Bool.and (Bool.not escaped) (cb_is_keyword text) then CbTokKind.cb_tk_keyword text
    else CbTokKind.cb_tk_ident text

/// The reserved words, in the spec's three groups, because v1 targets modules and
/// a module is always strict:
///
/// * the 34 ordinary `Keyword` tokens;
/// * `FutureReservedWord` in strict code (`implements interface let package
///   private protected public static yield`);
/// * `await`, reserved in a module.
///
/// NOT here: `async`, `of`, `get`, `set`, `from`, `as`, which are
/// context-sensitive and are ordinary identifiers to a lexer. `let` and `yield`
/// ARE here even though sloppy scripts may use them as names: a module may not,
/// and a lexer that guessed would be wrong in the common case.
pub def cb_is_keyword (text : String) : Bool :=
    cb_member text cb_keywords

pub def cb_keywords : List String :=
    ["break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete",
        "do", "else", "enum", "export", "extends", "false", "finally", "for", "function", "if",
        "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw",
        "true", "try", "typeof", "var", "void", "while", "with", "implements", "interface", "let",
        "package", "private", "protected", "public", "static", "yield", "await"]

#[terminating]
def cb_member (x : String) (xs : List String) : Bool :=
    match xs {
        List.empty => false,
        List.cons y rest => if String.beq x y then true else cb_member x rest,
    }

// ─── the `\u` escape, shared by identifiers, strings, templates and regex ───

/// Decode the escape whose `\` is at `backslash`, starting the hex digits at
/// `i`. Answers the codepoint and the index past the escape.
///
/// Both forms are handled: `\uXXXX` (exactly four hex digits) and `\u{...}` (one
/// to six). Which form appeared is decided by the byte at `i`, so a caller that
/// has already consumed the `\` and the `u` passes the index of the first digit
/// -- which is also why this takes `backslash` at all: it is the span start for a
/// diagnostic.
pub def cb_codepoint_escape (s : CbSrc) (backslash : I64) (i : I64)
    : Result CbError (Pair I64 I64) :=
    if U8.beq (CbSrc.at s i) 123u8 then cb_brace_escape s backslash (i + 1i64)
    else cb_fixed_escape s backslash i

/// `\u{...}`: one to six hex digits, then `}`. A missing `}`, an empty run or a
/// value above U+10FFFF is a positioned error -- not a U+FFFD, because a
/// malformed ESCAPE is a syntax error in the spec, unlike a malformed source
/// byte.
#[terminating]
def cb_brace_escape (s : CbSrc) (backslash : I64) (i : I64)
    : Result CbError (Pair I64 I64) :=
    cb_brace_digits s backslash i 0i64 0i64

#[terminating]
def cb_brace_digits (s : CbSrc) (backslash : I64) (i : I64) (acc : I64) (n : I64)
    : Result CbError (Pair I64 I64) :=
    if Bool.and (I64.beq n 6i64) (cb_is_hex (CbSrc.at s i)) then
        cb_lex_error backslash (i + 1i64) "a \\u{...} escape holds at most six hex digits"
    else if cb_is_hex (CbSrc.at s i) then
        cb_brace_digits s backslash (i + 1i64) (cb_hex_add acc (CbSrc.at s i)) (n + 1i64)
    else cb_brace_close s backslash i acc n

/// The accumulated value times sixteen plus one hex digit.
def cb_hex_add (acc : I64) (b : U8) : I64 :=
    I64.add (I64.mul acc 16i64) (cb_hex_value b)

#[terminating]
def cb_brace_close (s : CbSrc) (backslash : I64) (i : I64) (acc : I64) (n : I64)
    : Result CbError (Pair I64 I64) :=
    if Bool.not (U8.beq (CbSrc.at s i) 125u8) then
        cb_lex_error backslash (i + 1i64) "a \\u{...} escape must close with `}`"
    else if I64.beq n 0i64 then
        cb_lex_error backslash (i + 1i64) "a \\u{...} escape needs at least one hex digit"
    else if I64.gt acc 1114111i64 then
        cb_lex_error backslash (i + 1i64) "a \\u{...} escape is above U+10FFFF"
    else Result.ok (Pair.pair acc (i + 1i64))

/// `\uXXXX`: exactly four hex digits. A short run is "a truncated escape", which
/// is the message a reader needs when a file was cut off mid-literal.
#[terminating]
def cb_fixed_escape (s : CbSrc) (backslash : I64) (i : I64)
    : Result CbError (Pair I64 I64) :=
    cb_fixed_digits s backslash i 0i64 0i64

#[terminating]
def cb_fixed_digits (s : CbSrc) (backslash : I64) (i : I64) (acc : I64) (n : I64)
    : Result CbError (Pair I64 I64) :=
    if I64.beq n 4i64 then
        Result.ok (Pair.pair acc i)
    else if Bool.not (cb_is_hex (CbSrc.at s i)) then
        cb_lex_error backslash (i + 1i64) "a \\u escape needs four hex digits"
    else cb_fixed_digits s backslash (i + 1i64) (cb_hex_add acc (CbSrc.at s i)) (n + 1i64)

// ─── numbers ───

/// A numeric literal: `0x`/`0o`/`0b` radix forms, or a decimal with an optional
/// fraction and exponent, and `_` separators between digits.
///
/// The VALUE comes from `Parse.f64`, which is the pure portable decimal parser
/// (`motes/toml` and `motes/yaml` both route through it) rather than
/// `F64.bits_of_string`, whose `f64_of_string` native is `web_only_natives`-gated
/// and so would make the lexer fail to link on a wasm target. For a radix form
/// this re-spells the digits in decimal for that parser to read, which is exact
/// for every integer a double can hold and correctly rounded beyond it.
def cb_scan_number (l : CbLex) (start : I64) : Result CbError (Pair CbTok CbLex) :=
    if U8.beq (CbSrc.at l.src start) 48u8 then cb_scan_zero l start
    else cb_scan_decimal l start start 0i64 false

/// A leading `0`: check for a radix prefix, otherwise a decimal that begins with
/// a zero (`0`, `0.5`, `0e3`, and the legacy `00` octal which v1 rejects).
def cb_scan_zero (l : CbLex) (start : I64) : Result CbError (Pair CbTok CbLex) :=
    if U8.beq (CbSrc.at l.src (start + 1i64)) 120u8 then
        cb_scan_radix l start (start + 2i64) 16i64 "0x"
    else if U8.beq (CbSrc.at l.src (start + 1i64)) 88u8 then
        cb_scan_radix l start (start + 2i64) 16i64 "0X"
    else if U8.beq (CbSrc.at l.src (start + 1i64)) 111u8 then
        cb_scan_radix l start (start + 2i64) 8i64 "0o"
    else if U8.beq (CbSrc.at l.src (start + 1i64)) 79u8 then
        cb_scan_radix l start (start + 2i64) 8i64 "0O"
    else if U8.beq (CbSrc.at l.src (start + 1i64)) 98u8 then
        cb_scan_radix l start (start + 2i64) 2i64 "0b"
    else if U8.beq (CbSrc.at l.src (start + 1i64)) 66u8 then
        cb_scan_radix l start (start + 2i64) 2i64 "0B"
    else if cb_is_digit (CbSrc.at l.src (start + 1i64)) then
        cb_lex_error start (start + 2i64)
            "a numeric literal may not begin with two digits: legacy octal is not supported"
    else cb_scan_decimal l start (start + 1i64) 1i64 false

/// A radix literal's digits, then the value. `prefix` is the two-character
/// spelling for the error message.
#[terminating]
def cb_scan_radix (l : CbLex) (start : I64) (i : I64) (radix : I64) (prefix : String)
    : Result CbError (Pair CbTok CbLex) :=
    cb_radix_digits l start i radix prefix 0i64 0i64

/// Digits of a radix literal, `_` separators allowed between them but not
/// leading, trailing or doubled.
#[terminating]
def cb_radix_digits (l : CbLex) (start : I64) (i : I64) (radix : I64) (prefix : String)
    (acc : I64) (n : I64) : Result CbError (Pair CbTok CbLex) :=
    let b : U8 := CbSrc.at l.src i in
    if cb_is_radix_digit b radix then
        cb_radix_digits l start (i + 1i64) radix prefix
            (I64.add (I64.mul acc radix) (cb_radix_value b radix)) (n + 1i64)
    else if U8.beq b 95u8 then cb_radix_sep l start i radix prefix acc n
    else cb_radix_finish l start i acc n prefix

/// A `_` in a radix literal: legal only between two digits.
#[terminating]
def cb_radix_sep (l : CbLex) (start : I64) (i : I64) (radix : I64) (prefix : String)
    (acc : I64) (n : I64) : Result CbError (Pair CbTok CbLex) :=
    if Bool.and (Bool.not (I64.beq n 0i64)) (cb_is_radix_digit (CbSrc.at l.src (i + 1i64)) radix)
    then cb_radix_digits l start (i + 1i64) radix prefix acc n
    else cb_lex_error start (i + 1i64) "a `_` separator must sit between two digits"

/// Whether `b` is a digit in `radix`. A separate predicate from
/// `cb_radix_value`'s -1 sentinel so the two questions read differently.
def cb_is_radix_digit (b : U8) (radix : I64) : Bool :=
    Bool.not (I64.lt (cb_radix_value b radix) 0i64)

/// A radix literal with no digits is an error; otherwise the token.
#[terminating]
def cb_radix_finish (l : CbLex) (start : I64) (end : I64) (acc : I64) (n : I64)
    (prefix : String) : Result CbError (Pair CbTok CbLex) :=
    if I64.beq n 0i64 then
        cb_lex_error start end
            (String.concat prefix " must be followed by at least one digit")
    else cb_finish (CbTokKind.cb_tk_number (I64.to_f64 acc) true) start end l false

/// A decimal literal: digits, an optional `.` + digits, an optional exponent.
///
/// `i` is the index to continue from and `digits` how many integer-part digits
/// have been taken, so `1.` and `.5` are both accepted (which the spec does) and
/// `1..toString` is a number followed by `.` by the "no second dot" rule.
#[terminating]
def cb_scan_decimal (l : CbLex) (start : I64) (i : I64) (digits : I64) (seen_dot : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    let b : U8 := CbSrc.at l.src i in
    if cb_is_digit b then cb_scan_decimal l start (i + 1i64) (digits + 1i64) seen_dot
    else if Bool.and (U8.beq b 95u8) (I64.gt digits 0i64) then cb_scan_decimal_sep l start i
    else if Bool.and (U8.beq b 46u8) (Bool.not seen_dot) then
        cb_scan_decimal l start (i + 1i64) digits true
    else cb_scan_exponent l start i

/// A `_` separator: legal only between two digits, so the byte after it must be
/// one.
#[terminating]
def cb_scan_decimal_sep (l : CbLex) (start : I64) (i : I64)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_digit (CbSrc.at l.src (i + 1i64)) then
        cb_scan_decimal l start (i + 1i64) 0i64 false
    else cb_lex_error start (i + 1i64) "a `_` separator must sit between two digits"

/// The optional exponent: `e`/`E`, an optional sign, then at least one digit.
#[terminating]
def cb_scan_exponent (l : CbLex) (start : I64) (i : I64)
    : Result CbError (Pair CbTok CbLex) :=
    let b : U8 := CbSrc.at l.src i in
    if Bool.or (U8.beq b 101u8) (U8.beq b 69u8) then
        cb_scan_exp_sign l start (i + 1i64)
    else cb_number_token l start i

/// The sign after `e`, if any.
#[terminating]
def cb_scan_exp_sign (l : CbLex) (start : I64) (i : I64)
    : Result CbError (Pair CbTok CbLex) :=
    let b : U8 := CbSrc.at l.src i in
    if Bool.or (U8.beq b 43u8) (U8.beq b 45u8) then cb_scan_exp_digits l start (i + 1i64)
    else cb_scan_exp_digits l start i

/// The exponent's digits: at least one, then as many as follow.
///
/// The first digit is checked here (an exponent needs one, and the literal's `start`
/// index is still in scope, so the error span is the `e`); the REST are scanned by
/// `cb_scan_exp_more`, because taking exactly one digit made `1e21` lex as TWO number
/// tokens -- `1e2` and then `1` -- which a program sees as `1e2 1`, a parse error.
/// Every exponent of two or more digits was affected.
#[terminating]
def cb_scan_exp_digits (l : CbLex) (start : I64) (i : I64)
    : Result CbError (Pair CbTok CbLex) :=
    let b : U8 := CbSrc.at l.src i in
    if cb_is_digit b then cb_scan_exp_more l start (i + 1i64)
    else if U8.beq b 95u8 then
        cb_lex_error start (i + 1i64) "a `_` separator may not appear in an exponent"
    else cb_lex_error start (i + 1i64) "an exponent needs at least one digit"

/// The exponent's remaining digits, which is where an exponent ENDS.
///
/// A `_` is legal between two digits here, exactly as in the integer part: the spec
/// permits separators anywhere a digit group is, so refusing them only in the exponent
/// would reject `1e1_0` while accepting `1_0`.
#[terminating]
def cb_scan_exp_more (l : CbLex) (start : I64) (i : I64)
    : Result CbError (Pair CbTok CbLex) :=
    let b : U8 := CbSrc.at l.src i in
    if cb_is_digit b then cb_scan_exp_more l start (i + 1i64)
    else if U8.beq b 95u8 then cb_scan_exp_sep l start i
    else cb_number_token l start i

/// A `_` in the exponent: legal only between two digits.
#[terminating]
def cb_scan_exp_sep (l : CbLex) (start : I64) (i : I64)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_digit (CbSrc.at l.src (i + 1i64)) then
        cb_scan_exp_more l start (i + 1i64)
    else cb_lex_error start (i + 1i64) "a `_` separator must sit between two digits"

/// Turn `[start, end)` into a number token. `is_int` is true when the source
/// spelled no `.` and no exponent, which is what keeps `1` and `1.0` apart for
/// `typeof` and for `Object.prototype.toString`'s integer fast path.
#[terminating]
def cb_number_token (l : CbLex) (start : I64) (end : I64)
    : Result CbError (Pair CbTok CbLex) :=
    cb_number_value l start end (CbSrc.text l.src start end) (cb_number_is_int l.src start end)

/// The value, from the literal's own text, via the pure parser.
///
/// The text has its `_` separators REMOVED first: they are a readability feature
/// of the SOURCE spelling and `Parse.f64` reads a plain decimal, so `1_000` would
/// otherwise be "not a numeric literal". The span still covers the underscores,
/// because the token is what the author wrote.
#[terminating]
def cb_number_value (l : CbLex) (start : I64) (end : I64) (text : String) (is_int : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    cb_number_parse l start end
        (String.from_list (List.reverse (cb_drop_underscores (String.to_list text) List.empty)))
        is_int

/// `bytes` without its `_` separators, reversed.
#[terminating]
def cb_drop_underscores (bytes : List U8) (acc : List U8) : List U8 :=
    match bytes {
        List.empty => acc,
        List.cons b rest =>
            if U8.beq b 95u8 then cb_drop_underscores rest acc
            else cb_drop_underscores rest (List.cons b acc),
    }

#[terminating]
def cb_number_parse (l : CbLex) (start : I64) (end : I64) (text : String) (is_int : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    match Parse.f64 text {
        Option.none =>
            cb_lex_error start end (String.concat "not a numeric literal: " text),
        Option.some v => cb_finish (CbTokKind.cb_tk_number v is_int) start end l false,
    }

/// Whether the literal had no `.` and no exponent.
#[terminating]
def cb_number_is_int (s : CbSrc) (start : I64) (end : I64) : Bool :=
    Bool.not (cb_has_number_marker s start end)

#[terminating]
def cb_has_number_marker (s : CbSrc) (i : I64) (end : I64) : Bool :=
    if Bool.not (I64.lt i end) then false
    else cb_is_marker_or_next s i end (CbSrc.at s i)

#[terminating]
def cb_is_marker_or_next (s : CbSrc) (i : I64) (end : I64) (b : U8) : Bool :=
    if Bool.or (U8.beq b 46u8) (Bool.or (U8.beq b 101u8) (U8.beq b 69u8)) then true
    else cb_has_number_marker s (i + 1i64) end

/// A `.`: a number if a digit follows (`.5`), otherwise the punctuator `.`
/// (member access) or the start of `...`.
#[terminating]
def cb_scan_dot (l : CbLex) (start : I64) : Result CbError (Pair CbTok CbLex) :=
    if cb_is_digit (CbSrc.at l.src (start + 1i64)) then
        cb_scan_decimal l start (start + 1i64) 0i64 true
    else cb_scan_punct l start

// ─── strings ───

/// A `'...'` or `"..."` literal. the delimiter is the quote byte, which is the OTHER
/// quote's escape-free status: inside `"` a `'` is an ordinary character.
def cb_scan_string (l : CbLex) (start : I64) (q : U8)
    : Result CbError (Pair CbTok CbLex) :=
    cb_string_body l start q (start + 1i64) List.empty

/// The body of a string literal, accumulating code units newest-first.
///
/// An unescaped line terminator is an error (a string cannot span lines; that is
/// what a template is for), and so is running out of source before the closing
/// quote. Neither becomes U+FFFD: both are things the author must fix.
#[terminating]
def cb_string_body (l : CbLex) (start : I64) (q : U8) (i : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    if Bool.not (CbSrc.has l.src i) then
        cb_lex_error start i "unterminated string literal"
    else cb_string_step l start q i acc (CbSrc.at l.src i)

#[terminating]
def cb_string_step (l : CbLex) (start : I64) (q : U8) (i : I64) (acc : List I64) (b : U8)
    : Result CbError (Pair CbTok CbLex) :=
    if U8.beq b q then cb_string_finish l start (i + 1i64) acc
    else if U8.beq b 92u8 then cb_string_escape l start q i acc
    else if cb_is_line_terminator_at l.src i then
        cb_lex_error start (i + 1i64) "a line terminator may not appear in a string literal"
    else if U8.lt b 127u8 then
        cb_string_body l start q (i + 1i64) (List.cons (U8.to_i64 b) acc)
    else cb_string_mb l start q i acc

/// A non-ASCII character in a string: a scalar above the BMP becomes a surrogate
/// pair, which is what `.length` counts.
#[terminating]
def cb_string_mb (l : CbLex) (start : I64) (q : U8) (i : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    let decoded : CbCp := cb_decode_at l.src i in
    cb_string_body l start q (i + CbCp.width decoded)
        (List.append (List.reverse (cb_units_of_cp (CbCp.cp decoded))) acc)

/// A backslash inside a string. `i` is the index OF the backslash.
#[terminating]
def cb_string_escape (l : CbLex) (start : I64) (q : U8) (i : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    cb_string_escape_at l start q i acc (CbSrc.at l.src (i + 1i64))

/// The escape's own character, named once.
#[terminating]
def cb_string_escape_at (l : CbLex) (start : I64) (q : U8) (i : I64) (acc : List I64)
    (e : U8) : Result CbError (Pair CbTok CbLex) :=
    if Bool.not (CbSrc.has l.src (i + 1i64)) then
        cb_lex_error start (i + 1i64) "a string literal ends with a lone backslash"
    else if U8.beq e 110u8 then cb_string_body l start q (i + 2i64) (List.cons 10i64 acc)
    else if U8.beq e 116u8 then cb_string_body l start q (i + 2i64) (List.cons 9i64 acc)
    else if U8.beq e 114u8 then cb_string_body l start q (i + 2i64) (List.cons 13i64 acc)
    else if U8.beq e 98u8 then cb_string_body l start q (i + 2i64) (List.cons 8i64 acc)
    else if U8.beq e 102u8 then cb_string_body l start q (i + 2i64) (List.cons 12i64 acc)
    else if U8.beq e 118u8 then cb_string_body l start q (i + 2i64) (List.cons 11i64 acc)
    else if U8.beq e 48u8 then cb_string_nul l start q i acc
    else if U8.beq e 120u8 then cb_string_hex_escape l start q i acc
    else if U8.beq e 117u8 then cb_string_unicode_escape l start q i acc
    else if U8.beq e 13u8 then cb_string_body l start q (cb_crlf_end l.src (i + 1i64)) acc
    else if U8.beq e 10u8 then cb_string_body l start q (i + 2i64) acc
    else if cb_is_line_terminator_cp (CbCp.cp (cb_decode_at l.src (i + 1i64))) then
        cb_string_body l start q (i + 1i64 + CbCp.width (cb_decode_at l.src (i + 1i64))) acc
    else if U8.lt e 127u8 then
        // `\'`, `\"`, `\\` and every legacy NonEscapeCharacter: the character
        // stands for itself.
        cb_string_body l start q (i + 2i64) (List.cons (U8.to_i64 e) acc)
    else cb_string_escape_mb l start q i acc

/// `\0` is NUL only when no digit follows; `\07` would be a legacy octal escape,
/// which strict code (and so every module) rejects.
#[terminating]
def cb_string_nul (l : CbLex) (start : I64) (q : U8) (i : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_digit (CbSrc.at l.src (i + 2i64)) then
        cb_lex_error start (i + 3i64)
            "a legacy octal escape is not allowed; write \\0 or \\x00"
    else cb_string_body l start q (i + 2i64) (List.cons 0i64 acc)

/// `\xHH`.
#[terminating]
def cb_string_hex_escape (l : CbLex) (start : I64) (q : U8) (i : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    if Bool.and (cb_is_hex (CbSrc.at l.src (i + 2i64))) (cb_is_hex (CbSrc.at l.src (i + 3i64)))
    then
        cb_string_body l start q (i + 4i64)
            (List.cons (cb_hex_add (U8.to_i64 (CbSrc.at l.src (i + 2i64)))
                (CbSrc.at l.src (i + 3i64))) acc)
    else cb_lex_error start (i + 2i64) "a \\x escape needs two hex digits"

/// `\uXXXX` or `\u{...}`.
#[terminating]
def cb_string_unicode_escape (l : CbLex) (start : I64) (q : U8) (i : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    match cb_codepoint_escape l.src i (i + 2i64) {
        Result.err e => Result.err e,
        Result.ok decoded => cb_string_push_escape l start q decoded acc,
    }

/// Push a decoded escape's units and carry on. The pair reaches a helper so each
/// half is a parameter named once.
#[terminating]
def cb_string_push_escape (l : CbLex) (start : I64) (q : U8)
    (decoded : Pair I64 I64) (acc : List I64) : Result CbError (Pair CbTok CbLex) :=
    match decoded {
        Pair.pair cp after => cb_string_escape_units l start q cp after acc,
    }

#[terminating]
def cb_string_escape_units (l : CbLex) (start : I64) (q : U8) (cp : I64) (after : I64)
    (acc : List I64) : Result CbError (Pair CbTok CbLex) :=
    cb_string_body l start q after (List.append (List.reverse (cb_units_of_cp cp)) acc)

/// A non-ASCII character after a backslash: the character stands for itself,
/// which is the legacy NonEscapeCharacter rule extended past ASCII.
#[terminating]
def cb_string_escape_mb (l : CbLex) (start : I64) (q : U8) (i : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    let decoded : CbCp := cb_decode_at l.src (i + 1i64) in
    cb_string_body l start q (i + 1i64 + CbCp.width decoded)
        (List.append (List.reverse (cb_units_of_cp (CbCp.cp decoded))) acc)

/// A finished string literal, as a `String` token.
def cb_string_finish (l : CbLex) (start : I64) (end : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    cb_finish (CbTokKind.cb_tk_string (cb_str_new (List.reverse acc))) start end l false

// ─── template literals ───

/// A template literal's text run, from `i`, in one of three positions:
/// `after` is the index just past the opening `` ` `` (a HEAD), or just past the
/// `}` that closed a substitution (a MIDDLE-or-TAIL).
///
/// A run that ends at an unescaped `` ` `` with no `${` in it is a plain
/// TEMPLATE token (`cb_tk_template_plain`), which the parser reads as an
/// ordinary string in primary position and as a tagged template after an
/// expression.
def cb_scan_template (l : CbLex) (start : I64) (k : I64)
    : Result CbError (Pair CbTok CbLex) :=
    cb_template_body l start (start + 1i64) k List.empty

/// The body of a template run. `k` is 0 for a head and 1 for a middle-or-tail, so
/// the same walk produces the right kind at each exit.
#[terminating]
def cb_template_body (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    if Bool.not (CbSrc.has l.src i) then
        cb_lex_error start i "unterminated template literal"
    else cb_template_step l start i k acc (CbSrc.at l.src i)

#[terminating]
def cb_template_step (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64) (b : U8)
    : Result CbError (Pair CbTok CbLex) :=
    if U8.beq b 96u8 then cb_template_tail l start (i + 1i64) k acc
    else if U8.beq b 36u8 then cb_template_dollar l start i k acc
    else if U8.beq b 92u8 then cb_template_escape l start i k acc
    else if cb_is_line_terminator_at l.src i then
        // A raw line terminator is LEGAL in a template, and normalized to `\n`
        // for the cooked value (a `\r\n` pair counts once).
        cb_template_body l start (cb_template_newline_end l.src i) k (List.cons 10i64 acc)
    else if U8.lt b 127u8 then
        cb_template_body l start (i + 1i64) k (List.cons (U8.to_i64 b) acc)
    else cb_template_mb l start i k acc

/// The index past a raw line terminator in a template.
def cb_template_newline_end (s : CbSrc) (i : I64) : I64 :=
    if U8.beq (CbSrc.at s i) 13u8 then cb_crlf_end s i else i + 1i64

/// A non-ASCII character in a template run.
#[terminating]
def cb_template_mb (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    let decoded : CbCp := cb_decode_at l.src i in
    cb_template_body l start (i + CbCp.width decoded) k
        (List.append (List.reverse (cb_units_of_cp (CbCp.cp decoded))) acc)

/// A `$`: `${` opens a substitution, and a `$` anywhere else is a character.
#[terminating]
def cb_template_dollar (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    if U8.beq (CbSrc.at l.src (i + 1i64)) 123u8 then
        cb_template_head_end l start (i + 2i64) k acc
    else cb_template_body l start (i + 1i64) k (List.cons 36i64 acc)

/// A substitution opener: emit the head (or the middle) and enter the
/// substitution with a fresh brace-depth frame.
#[terminating]
def cb_template_head_end (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    let text : CbStr := cb_str_new (List.reverse acc) in
    let kind : CbTokKind :=
        if I64.beq k 0i64 then CbTokKind.cb_tk_template_head text
        else CbTokKind.cb_tk_template_middle text in
    cb_template_head_finish kind start i l

def cb_template_head_finish (kind : CbTokKind) (start : I64) (end : I64) (l : CbLex)
    : Result CbError (Pair CbTok CbLex) :=
    let tok : CbTok := cb_tok kind (CbSpan.span start end) l.newline false in
    let next : CbLex := cb_lex_with_stack (cb_lex_move l end) (List.cons 0i64 l.stack) in
    Result.ok (Pair.pair tok next)

/// A run that ended at a backtick: the tail, or a whole plain template when the
/// template had no substitutions at all. The no-substitution case is its OWN
/// token kind rather than a string, so the parser can recognise a tagged
/// template (`` tag`abc` ``) without mistaking `a "b"` for one.
def cb_template_tail (l : CbLex) (start : I64) (end : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    let text : CbStr := cb_str_new (List.reverse acc) in
    let kind : CbTokKind :=
        if I64.beq k 0i64 then CbTokKind.cb_tk_template_plain text
        else CbTokKind.cb_tk_template_tail text in
    cb_finish kind start end l false

/// An escape in a template. `\`` and `\$` are escapes here, everything else is a
/// string's escape set.
#[terminating]
def cb_template_escape (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    cb_template_escape_at l start i k acc (CbSrc.at l.src (i + 1i64))

#[terminating]
def cb_template_escape_at (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    (e : U8) : Result CbError (Pair CbTok CbLex) :=
    if Bool.not (CbSrc.has l.src (i + 1i64)) then
        cb_lex_error start (i + 1i64) "a template literal ends with a lone backslash"
    else if U8.beq e 110u8 then cb_template_body l start (i + 2i64) k (List.cons 10i64 acc)
    else if U8.beq e 116u8 then cb_template_body l start (i + 2i64) k (List.cons 9i64 acc)
    else if U8.beq e 114u8 then cb_template_body l start (i + 2i64) k (List.cons 13i64 acc)
    else if U8.beq e 98u8 then cb_template_body l start (i + 2i64) k (List.cons 8i64 acc)
    else if U8.beq e 102u8 then cb_template_body l start (i + 2i64) k (List.cons 12i64 acc)
    else if U8.beq e 118u8 then cb_template_body l start (i + 2i64) k (List.cons 11i64 acc)
    else if U8.beq e 48u8 then cb_template_nul l start i k acc
    else if U8.beq e 120u8 then cb_template_hex l start i k acc
    else if U8.beq e 117u8 then cb_template_unicode l start i k acc
    else if U8.beq e 13u8 then cb_template_body l start (cb_crlf_end l.src (i + 1i64)) k acc
    else if U8.beq e 10u8 then cb_template_body l start (i + 2i64) k acc
    else if U8.lt e 127u8 then
        cb_template_body l start (i + 2i64) k (List.cons (U8.to_i64 e) acc)
    else cb_template_escape_mb l start i k acc

#[terminating]
def cb_template_nul (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_digit (CbSrc.at l.src (i + 2i64)) then
        cb_lex_error start (i + 3i64)
            "a legacy octal escape is not allowed; write \\0 or \\x00"
    else cb_template_body l start (i + 2i64) k (List.cons 0i64 acc)

#[terminating]
def cb_template_hex (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    if Bool.and (cb_is_hex (CbSrc.at l.src (i + 2i64))) (cb_is_hex (CbSrc.at l.src (i + 3i64)))
    then
        cb_template_body l start (i + 4i64) k
            (List.cons (cb_hex_add (U8.to_i64 (CbSrc.at l.src (i + 2i64)))
                (CbSrc.at l.src (i + 3i64))) acc)
    else cb_lex_error start (i + 2i64) "a \\x escape needs two hex digits"

#[terminating]
def cb_template_unicode (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    match cb_codepoint_escape l.src i (i + 2i64) {
        Result.err e => Result.err e,
        Result.ok decoded => cb_template_push_escape l start k decoded acc,
    }

#[terminating]
def cb_template_push_escape (l : CbLex) (start : I64) (k : I64)
    (decoded : Pair I64 I64) (acc : List I64) : Result CbError (Pair CbTok CbLex) :=
    match decoded {
        Pair.pair cp after => cb_template_escape_units l start k cp after acc,
    }

#[terminating]
def cb_template_escape_units (l : CbLex) (start : I64) (k : I64) (cp : I64) (after : I64)
    (acc : List I64) : Result CbError (Pair CbTok CbLex) :=
    cb_template_body l start after k (List.append (List.reverse (cb_units_of_cp cp)) acc)

#[terminating]
def cb_template_escape_mb (l : CbLex) (start : I64) (i : I64) (k : I64) (acc : List I64)
    : Result CbError (Pair CbTok CbLex) :=
    let decoded : CbCp := cb_decode_at l.src (i + 1i64) in
    cb_template_body l start (i + 1i64 + CbCp.width decoded) k
        (List.append (List.reverse (cb_units_of_cp (CbCp.cp decoded))) acc)

// ─── regex literals and the slash ───

/// `/` is either division or a regex literal, decided by whether the previous
/// token could END an expression. That single bit is the whole reason the scanner
/// carries `prev_ends` (`token.mo`'s `CbTokKind.ends_expression`).
def cb_scan_slash (l : CbLex) (start : I64) (prev_ends : Bool)
    : Result CbError (Pair CbTok CbLex) :=
    if prev_ends then cb_scan_punct l start
    else cb_scan_regex l start (start + 1i64) false 0i64

/// The pattern, then the flags.
///
/// `in_class` tracks `[...]`, because `/[/]/` is a regex whose pattern contains a
/// slash: inside a character class a `/` does NOT close the literal. `n` counts
/// pattern characters so an empty pattern `/　/` (or a bare `//`, which the trivia
/// loop would have eaten) can be told from a real one -- an empty regex body is
/// still a legal literal, so `n` is only used to keep the walk honest.
#[terminating]
def cb_scan_regex (l : CbLex) (start : I64) (i : I64) (in_class : Bool) (n : I64)
    : Result CbError (Pair CbTok CbLex) :=
    if Bool.not (CbSrc.has l.src i) then
        cb_lex_error start i "unterminated regular expression literal"
    else cb_scan_regex_byte l start i in_class n (CbSrc.at l.src i)

#[terminating]
def cb_scan_regex_byte (l : CbLex) (start : I64) (i : I64) (in_class : Bool) (n : I64)
    (b : U8) : Result CbError (Pair CbTok CbLex) :=
    if cb_is_line_terminator_at l.src i then
        cb_lex_error start (i + 1i64) "a line terminator may not appear in a regular expression"
    else if U8.beq b 92u8 then cb_scan_regex_escape l start i in_class n
    else if U8.beq b 91u8 then cb_scan_regex l start (i + 1i64) true (n + 1i64)
    else if U8.beq b 93u8 then cb_scan_regex l start (i + 1i64) false (n + 1i64)
    else if Bool.and (U8.beq b 47u8) (Bool.not in_class) then
        cb_scan_regex_flags l start i (i + 1i64)
    else cb_scan_regex l start (cb_regex_step l.src i) in_class (n + 1i64)

/// The index past one regex pattern character: a whole UTF-8 sequence for a
/// non-ASCII byte, so a multi-byte character counts once.
#[terminating]
def cb_regex_step (s : CbSrc) (i : I64) : I64 :=
    if U8.lt (CbSrc.at s i) 127u8 then i + 1i64
    else i + CbCp.width (cb_decode_at s i)

/// A backslash in a pattern: the next character is part of the pattern whatever
/// it is (including `/` and `]`).
#[terminating]
def cb_scan_regex_escape (l : CbLex) (start : I64) (i : I64) (in_class : Bool) (n : I64)
    : Result CbError (Pair CbTok CbLex) :=
    if Bool.not (CbSrc.has l.src (i + 1i64)) then
        cb_lex_error start (i + 1i64) "a regular expression ends with a lone backslash"
    else cb_scan_regex l start (cb_regex_step l.src (i + 1i64)) in_class (n + 1i64)

/// The flags: identifier parts, which is `\u`-escape-free by the spec (a flag is
/// a plain name).
#[terminating]
def cb_scan_regex_flags (l : CbLex) (start : I64) (pat_end : I64) (i : I64)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_is_ascii_id_part (CbSrc.at l.src i) then cb_scan_regex_flags l start pat_end (i + 1i64)
    else cb_regex_token l start pat_end i

#[terminating]
def cb_regex_token (l : CbLex) (start : I64) (pat_end : I64) (flag_end : I64)
    : Result CbError (Pair CbTok CbLex) :=
    let pattern : String := CbSrc.text l.src (start + 1i64) pat_end in
    let flags : String := CbSrc.text l.src (pat_end + 1i64) flag_end in
    cb_finish (CbTokKind.cb_tk_regex pattern flags) start flag_end l false

// ─── braces and the template stack ───

/// `{` inside a substitution opens a nested block, so the head's depth rises.
def cb_scan_brace_open (l : CbLex) (start : I64) : Result CbError (Pair CbTok CbLex) :=
    cb_scan_punct (cb_lex_with_stack l (cb_depth_rise l.stack)) start

/// `}` either closes a nested block or CLOSES the substitution, in which case
/// scanning resumes inside the template and the token is a middle or a tail.
def cb_scan_brace_close (l : CbLex) (start : I64) : Result CbError (Pair CbTok CbLex) :=
    if Bool.not (cb_depth_zero l.stack) then cb_scan_punct (cb_lex_with_stack l (cb_depth_fall l.stack)) start
    else cb_scan_template (cb_lex_with_stack l (List.tail l.stack)) start 1i64

/// Whether the innermost open substitution is at brace depth zero, i.e. the next
/// `}` closes it.
def cb_depth_zero (stack : List I64) : Bool :=
    match stack {
        List.empty => false,
        List.cons d _ => I64.beq d 0i64,
    }

/// One level deeper inside the innermost substitution.
def cb_depth_rise (stack : List I64) : List I64 :=
    match stack {
        List.empty => List.empty,
        List.cons d rest => List.cons (d + 1i64) rest,
    }

/// One level shallower, never below zero.
def cb_depth_fall (stack : List I64) : List I64 :=
    match stack {
        List.empty => List.empty,
        List.cons d rest => List.cons (if I64.gt d 0i64 then d - 1i64 else 0i64) rest,
    }

// ─── punctuators ───

/// A punctuator, longest match first.
///
/// The scan tries four bytes, then three, then two, then one, and takes the first
/// length whose slice is in `cb_punctuators`. Every punctuator is a distinct
/// string, so a length-`n` slice can only equal a length-`n` entry: the single
/// membership test is exact rather than a prefix match.
#[terminating]
def cb_scan_punct (l : CbLex) (start : I64) : Result CbError (Pair CbTok CbLex) :=
    cb_punct_try l start 4i64

#[terminating]
def cb_punct_try (l : CbLex) (start : I64) (n : I64) : Result CbError (Pair CbTok CbLex) :=
    if I64.lt n 1i64 then cb_lex_error start (start + 1i64) (cb_unexpected_text l.src start)
    else if Bool.not (CbSrc.has l.src (I64.sub (start + n) 1i64)) then
        cb_punct_try l start (I64.sub n 1i64)
    else cb_punct_check l start n (CbSrc.text l.src start (start + n))

#[terminating]
def cb_punct_check (l : CbLex) (start : I64) (n : I64) (text : String)
    : Result CbError (Pair CbTok CbLex) :=
    if cb_member text cb_punctuators then
        cb_finish (CbTokKind.cb_tk_punct text) start (start + n) l false
    else cb_punct_try l start (I64.sub n 1i64)

/// The message for a byte that begins no token.
pub def cb_unexpected_text (s : CbSrc) (i : I64) : String :=
    String.concat "unexpected character " (cb_cp_text (CbCp.cp (cb_decode_at s i)))

/// Every `Punctuator` in the grammar, INCLUDING the four-character form so the
/// longest-match walk has something to find at length four. `/` and `/=` are here
/// because `cb_scan_slash` delegates to this scan when the slash is division.
///
/// `cb_punctuators` deliberately omits nothing the grammar lists: a missing entry
/// would make a legal program a lex error, which is the failure mode worth
/// avoiding in a table.
pub def cb_punctuators : List String :=
    ["...", "===", "!==", "**=", "<<=", ">>=", ">>>", "&&=", "||=", "??=", ">>>=",
        "=>", "==", "!=", "<=", ">=", "&&", "||", "??", "?.", "++", "--", "+=", "-=", "*=",
        "/=", "%=", "&=", "|=", "^=", "<<", ">>", "**",
        "{", "}", "(", ")", "[", "]", ".", ";", ",", "<", ">", "+", "-", "*", "/", "%", "&",
        "|", "^", "!", "~", "?", ":", "="]
