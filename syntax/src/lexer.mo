/// A lossless, policy-free tokenizer for Monad source.
///
/// This is the single source of truth for Monad's lexical grammar. The
/// self-hosted parser (`lang/`), the formatter (`fmt/`), the LSP, and any
/// linter all consume tokens from here.
///
/// It carries no formatting policy. `kind` is a lexical category, `text` is
/// the source slice verbatim, and `gap` records the trivia before the token.
///
/// ## Cost model
///
/// Every scanner threads the remaining SUFFIX and peeks at byte 0. That is not
/// a style choice: `String.get s i` is O(1) only at `i == 0` on the compiled
/// backend (any other index pays a `strlen` for its bounds check), and
/// `String.is_empty` is defined in terms of `String.length` (`strlen`). A
/// per-byte scan using absolute indices is therefore O(n^2). Dropping one byte
/// from a suffix is O(1), so each scanner is linear.
///
/// ## Termination
///
/// Every scan loop recurses on `String.drop w s` where `w > 0`, so the suffix
/// strictly shrinks each call. This is structural termination on the string
/// suffix — no `#[partial]` needed. The mote is born termination-clean.

use lib::token {TokKind, Token, Gap, LexError, Scan, Lex.kind_tag}
use lib::char_preds {
    is_digit_byte, is_digit_or_underscore_byte, is_ident_char_byte, is_space_byte,
    is_hex_byte, is_ident_start_byte, is_op_byte, utf8_width,
}

// ---------------------------------------------------------------------------
// Suffix helpers
// ---------------------------------------------------------------------------

/// Byte 0 of the suffix, or NUL at end of input.
def head (s : String) : U8 :=
    match String.get s 0 {
        Option.some b => b,
        Option.none => 0u8,
    }

def head_is (s : String) (b : U8) : Bool :=
    U8.beq (head s) b

/// End of input. Deliberately not `String.is_empty`: that is `length == 0`,
/// i.e. a `strlen`, and this is called once per byte.
def at_end (s : String) : Bool :=
    match String.get s 0 {
        Option.some _ => false,
        Option.none => true,
    }

/// Drop one ASCII byte. Safe only when the head is known to be ASCII.
def tail (s : String) : String :=
    String.drop 1 s

/// Width of the character at the head, 0 at end of input.
def width_at (s : String) : I64 :=
    if at_end s then 0 else utf8_width (head s)

def has_prefix (prefix : String) (s : String) : Bool :=
    String.starts_with prefix s

def ok_scan (kind : TokKind) (len : I64) : Result LexError Scan :=
    let s : Scan := { kind := kind, len := len } in
    Result.ok s

def err_len (offset : I64) (message : String) : Result LexError I64 :=
    let e : LexError := { offset := offset, message := message } in
    Result.err e

def err_scan (offset : I64) (message : String) : Result LexError Scan :=
    let e : LexError := { offset := offset, message := message } in
    Result.err e

// ---------------------------------------------------------------------------
// Run lengths — all structurally terminating on the string suffix
// ---------------------------------------------------------------------------

/// Length of a `//` line comment (including the `//`).
/// Termination: recurses on `String.drop w s` where `w = width_at s > 0`.
#[terminating]
def line_comment_len (s : String) (n : I64) : I64 :=
    if at_end s then n
    else if head_is s 10u8 then n
    else
        let w : I64 := width_at s in
        line_comment_len (String.drop w s) (I64.add n w)

/// Length of a `/* */` block comment. First `*/`, or EOF when unterminated.
/// Termination: recurses on `String.drop w s` where `w > 0`.
#[terminating]
def block_comment_len (s : String) (n : I64) : I64 :=
    if at_end s then n
    else if has_prefix "*/" s then I64.add n 2
    else
        let w : I64 := width_at s in
        block_comment_len (String.drop w s) (I64.add n w)

/// Length of an identifier run.
/// Termination: recurses on `tail s` (drops exactly 1 byte).
#[terminating]
def ident_run (s : String) (n : I64) : I64 :=
    if at_end s then n
    else if is_ident_char_byte (head s) then ident_run (tail s) (I64.add n 1)
    else n

/// Length of an operator run.
/// Termination: recurses on `tail s` (drops exactly 1 byte).
#[terminating]
def op_run (s : String) (n : I64) : I64 :=
    if at_end s then n
    else if is_op_byte (head s) then op_run (tail s) (I64.add n 1)
    else n

/// Length of a decimal digit/underscore run.
/// Termination: recurses on `tail s`.
#[terminating]
def decimal_run (s : String) (n : I64) : I64 :=
    if at_end s then n
    else if is_digit_or_underscore_byte (head s) then decimal_run (tail s) (I64.add n 1)
    else n

/// Length of a fraction digit run (after the `.`).
/// Termination: recurses on `tail s`.
#[terminating]
def fraction_run (s : String) (n : I64) : I64 :=
    if at_end s then n
    else if is_digit_byte (head s) then fraction_run (tail s) (I64.add n 1)
    else n

/// Length of a hex digit run.
/// Termination: recurses on `tail s`.
#[terminating]
def hex_run (s : String) (n : I64) : I64 :=
    if at_end s then n
    else if is_hex_byte (head s) then hex_run (tail s) (I64.add n 1)
    else n

/// Count `#` characters at the head.
/// Termination: recurses on `tail s`.
#[terminating]
def skip_hashes (s : String) (n : I64) : I64 :=
    if at_end s then n
    else if head_is s 35u8 then skip_hashes (tail s) (I64.add n 1)
    else n

/// Count `#` characters, capped at `count`.
/// Termination: recurses on `tail s`.
#[terminating]
def hashes_capped (s : String) (count : I64) (n : I64) : I64 :=
    if I64.beq count n then count
    else if at_end s then count
    else if head_is s 35u8 then hashes_capped (tail s) (I64.add count 1) n
    else count

// ---------------------------------------------------------------------------
// String, char, raw-string, number lengths
// ---------------------------------------------------------------------------

/// `s` is the byte after the opening `"`; `pos` counts consumed bytes.
/// Termination: recurses on `String.drop w s` where `w > 0`.
#[terminating]
def string_len (s : String) (pos : I64) : Result LexError I64 :=
    if at_end s then err_len pos "unterminated string literal"
    else if head_is s 92u8 then
        let after := tail s in
        if at_end after then err_len (I64.add pos 1) "unterminated string literal"
        else
            let w : I64 := width_at after in
            string_len (String.drop w after) (I64.add pos (I64.add 1 w))
    else if head_is s 34u8 then Result.ok (I64.add pos 1)
    else
        let w : I64 := width_at s in
        string_len (String.drop w s) (I64.add pos w)

/// `s` is the byte after the opening `'`; `pos` counts consumed bytes.
/// Termination: non-recursive (dispatches to `char_escape_len` which recurses).
def char_len (s : String) (pos : I64) : Result LexError I64 :=
    if at_end s then err_len pos "unterminated char literal"
    else if head_is s 92u8 then char_escape_len (tail s) (I64.add pos 1)
    else
        let width : I64 := utf8_width (head s) in
        let after : String := String.drop width s in
        if head_is after 39u8 then Result.ok (I64.add pos (I64.add width 1))
        else err_len pos "unterminated char literal"

/// `s` is the byte after the backslash; `pos` includes the backslash.
/// Termination: non-recursive (uses `find_byte` which recurses on suffix).
def char_escape_len (s : String) (pos : I64) : Result LexError I64 :=
    if at_end s then err_len pos "unterminated char literal"
    else if head_is s 117u8 then
        match find_byte (tail s) 125u8 0 {
            Option.none => err_len pos "unterminated unicode escape",
            Option.some at =>
                let close : String := String.drop at (tail s) in
                if head_is close 125u8 && head_is (tail close) 39u8
                then Result.ok (I64.add pos (I64.add at 3))
                else err_len (I64.add pos (I64.add at 1)) "expected closing quote after unicode escape",
        }
    else if head_is (tail s) 39u8 then Result.ok (I64.add pos 2)
    else err_len pos "unterminated char literal"

/// Find the first occurrence of byte `want`, returning its offset.
/// Termination: recurses on `String.drop w s` where `w > 0`.
#[terminating]
def find_byte (s : String) (want : U8) (at : I64) : Option I64 :=
    if at_end s then Option.none
    else if head_is s want then Option.some at
    else
        let w : I64 := width_at s in
        find_byte (String.drop w s) want (I64.add at w)

/// `s` is the raw string's body; `n` is the opening hash count; `pos` counts
/// the `r`, hashes, and opening quote already consumed.
/// Termination: recurses on `String.drop w s` where `w > 0`.
#[terminating]
def raw_body_len (s : String) (n : I64) (pos : I64) : Result LexError I64 :=
    if at_end s then err_len pos "unterminated raw string literal"
    else if head_is s 34u8 then
        let seen : I64 := hashes_capped (tail s) 0 n in
        if I64.beq seen n then Result.ok (I64.add (I64.add pos 1) n)
        else raw_body_len (String.drop (I64.add 1 seen) s) n (I64.add pos (I64.add 1 seen))
    else
        let w : I64 := width_at s in
        raw_body_len (String.drop w s) n (I64.add pos w)

def int_suffix_len (rest : String) : I64 :=
    if has_prefix "i8" rest then 2
    else if has_prefix "i16" rest then 3
    else if has_prefix "i32" rest then 3
    else if has_prefix "i64" rest then 3
    else if has_prefix "u8" rest then 2
    else if has_prefix "u16" rest then 3
    else if has_prefix "u32" rest then 3
    else if has_prefix "u64" rest then 3
    else 0

def float_suffix_len (rest : String) : I64 :=
    if has_prefix "f32" rest then 3
    else if has_prefix "f64" rest then 3
    else 0

/// `s` starts at a digit. Non-recursive — dispatches to run-length scanners.
def scan_number (s : String) : Result LexError Scan :=
    let one : String := String.drop 1 s in
    if head_is s 48u8 && (head_is one 120u8 || head_is one 88u8) then
        let digits : I64 := hex_run (String.drop 2 s) 0 in
        let base : I64 := I64.add 2 digits in
        ok_scan TokKind.number (I64.add base (int_suffix_len (String.drop base s)))
    else
        let digits : I64 := decimal_run s 0 in
        let after_int : String := String.drop digits s in
        if head_is after_int 46u8 then
            let frac : I64 := fraction_run (tail after_int) 0 in
            let base : I64 := I64.add digits (I64.add 1 frac) in
            ok_scan TokKind.number (I64.add base (float_suffix_len (String.drop base s)))
        else
            ok_scan TokKind.number (I64.add digits (int_suffix_len after_int))

// ---------------------------------------------------------------------------
// Token dispatch
// ---------------------------------------------------------------------------

/// `s` starts at `r`. A raw string is `r` + zero or more `#` + `"`.
def scan_r_word (s : String) : Result LexError Scan :=
    let after_r : String := tail s in
    let n : I64 := skip_hashes after_r 0 in
    let after_hashes : String := String.drop n after_r in
    if head_is after_hashes 34u8 then
        match raw_body_len (tail after_hashes) n (I64.add n 2) {
            Result.err e => Result.err e,
            Result.ok len => ok_scan TokKind.str_lit len,
        }
    else ok_scan TokKind.word (I64.add 1 (ident_run after_r 0))

def scan_string (s : String) : Result LexError Scan :=
    match string_len (tail s) 1 {
        Result.err e => Result.err e,
        Result.ok len => ok_scan TokKind.str_lit len,
    }

def scan_char (s : String) : Result LexError Scan :=
    match char_len (tail s) 1 {
        Result.err e => Result.err e,
        Result.ok len => ok_scan TokKind.str_lit len,
    }

def scan_colon (s : String) : Result LexError Scan :=
    if has_prefix "::" s || has_prefix ":=" s
    then ok_scan TokKind.punct 2
    else ok_scan TokKind.punct 1

def scan_hash (s : String) : Result LexError Scan :=
    if has_prefix "#![" s then ok_scan TokKind.punct 3
    else if has_prefix "#[" s then ok_scan TokKind.punct 2
    else ok_scan TokKind.punct 1

/// Scan one token from the head of `s`.
/// Non-recursive — dispatches to the scanners above.
def scan_token (s : String) : Result LexError Scan :=
    if has_prefix "//" s then
        ok_scan TokKind.comment (line_comment_len (String.drop 2 s) 2)
    else if has_prefix "/*" s then
        ok_scan TokKind.comment (block_comment_len (String.drop 2 s) 2)
    else if head_is s 34u8 then scan_string s
    else if head_is s 39u8 then scan_char s
    else if head_is s 114u8 then scan_r_word s
    else if is_digit_byte (head s) then scan_number s
    else if is_ident_start_byte (head s) then ok_scan TokKind.word (ident_run s 0)
    else if head_is s 40u8 || head_is s 91u8 || head_is s 123u8 then ok_scan TokKind.opener 1
    else if head_is s 41u8 || head_is s 93u8 || head_is s 125u8 then ok_scan TokKind.closer 1
    else if head_is s 44u8 || head_is s 59u8 then ok_scan TokKind.sep 1
    else if head_is s 58u8 then scan_colon s
    else if head_is s 35u8 then scan_hash s
    else if head_is s 37u8 || head_is s 63u8 || head_is s 92u8 then ok_scan TokKind.punct 1
    else if has_prefix "ꟛ" s then ok_scan TokKind.punct 3
    else if is_op_byte (head s) then ok_scan TokKind.op (op_run s 0)
    else err_scan 0 ("unexpected character " ++ U8.to_string (head s))

// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------

/// Drop trailing spaces/tabs/`\r` from a line comment, leaving its text
/// otherwise verbatim.
/// Termination: recurses on `I64.sub end 1` — strictly decreasing integer.
#[terminating]
def trim_ws_end (s : String) (end : I64) : I64 :=
    if I64.gt end 0 then
        let b : U8 := match String.get s (I64.sub end 1) {
            Option.some x => x,
            Option.none => 0u8,
        } in
        if U8.beq b 32u8 || U8.beq b 9u8 || U8.beq b 13u8
        then trim_ws_end s (I64.sub end 1)
        else end
    else 0

/// The main lexing loop. Threads the remaining suffix, absolute offset,
/// trivia counters, and an accumulator (reversed at the end).
///
/// Termination: recurses on `String.drop scan.len rest` where `scan.len > 0`
/// (every successful scan consumes at least one byte), or on `tail rest`
/// for whitespace (drops exactly 1 byte).
#[terminating]
def lex_loop
    (rest : String) (offset : I64)
    (newlines : I64) (spaces : I64) (indent : I64)
    (acc : List Token) : Result LexError (List Token) :=
    if at_end rest then Result.ok (List.reverse acc)
    else
        let b : U8 := head rest in
        if is_space_byte b then
            if U8.beq b 10u8
            then lex_loop (tail rest) (I64.add offset 1)
                (I64.add newlines 1) (I64.add spaces 1) 0 acc
            else lex_loop (tail rest) (I64.add offset 1)
                newlines (I64.add spaces 1) (I64.add indent 1) acc
        else
            match scan_token rest {
                Result.err e =>
                    let abs : LexError := {
                        offset := I64.add offset e.offset,
                        message := e.message,
                    } in
                    Result.err abs,
                Result.ok scan =>
                    let raw : String := String.slice rest 0 scan.len in
                    let text : String :=
                        if I64.beq (Lex.kind_tag scan.kind) (Lex.kind_tag TokKind.comment) &&
                            has_prefix "//" raw
                        then String.slice raw 0 (trim_ws_end raw (String.length raw))
                        else raw in
                    let gap : Gap := { newlines := newlines, spaces := spaces, indent := indent } in
                    let token : Token := { kind := scan.kind, text := text, gap := gap } in
                    lex_loop (String.drop scan.len rest) (I64.add offset scan.len)
                        0 0 0 (List.cons token acc),
            }

/// Tokenize a source string into a list of tokens.
pub def Lex.lex (src : String) : Result LexError (List Token) :=
    lex_loop src 0 0 0 0 List.empty

/// Split into lines without their terminators. A trailing newline does not
/// produce a final empty line. CRLF loses its `\r`.
///
/// Termination: recurses on `String.drop w rest` where `w > 0`.
#[terminating]
def lines_loop
    (line_start : String) (rest : String) (consumed : I64) (last_cr : Bool)
    (acc : List String) : List String :=
    if at_end rest then
        if I64.beq consumed 0 then List.reverse acc
        else
            let n : I64 := if last_cr then I64.sub consumed 1 else consumed in
            List.reverse (List.cons (String.slice line_start 0 n) acc)
    else if head_is rest 10u8 then
        let n : I64 := if last_cr then I64.sub consumed 1 else consumed in
        let line : String := String.slice line_start 0 n in
        lines_loop (tail rest) (tail rest) 0 false (List.cons line acc)
    else
        let w : I64 := width_at rest in
        lines_loop line_start (String.drop w rest) (I64.add consumed w)
            (head_is rest 13u8) acc

pub def Lex.lines (s : String) : List String :=
    lines_loop s s 0 false List.empty
