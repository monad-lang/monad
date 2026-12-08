/// Character classification for the lexer.
///
/// ## ASCII first, `motes/unicode` second
///
/// Every JavaScript token that is not an identifier is ASCII, so the per-byte
/// tests here are byte comparisons against `U8` literals. Only an identifier
/// START or CONTINUE above 0x7F needs the UCD, and that is where
/// `Unicode.is_id_start` / `is_id_continue` come in (they were added for
/// exactly this reason -- see `motes/unicode/src/tests/ident_tests.mo`).
///
/// ## The identifier rule is the spec's, not UAX#31's
///
/// ECMAScript's `IdentifierStart` is `UnicodeIDStart` **plus `$` and `_`**, and
/// `IdentifierPart` is `UnicodeIDContinue` **plus `$`, `_`, ZWNJ and ZWJ**. The
/// UCD's `ID_Continue` already contains ZWNJ/ZWJ (`Other_ID_Continue`), but
/// neither set contains `$` or `_` -- `_` is `Pc`, which is `ID_Continue` but
/// NOT `ID_Start`, and JavaScript allows `_x`, so the addition is load-bearing
/// rather than defensive.
///
/// ## Whitespace is the spec's `WhiteSpace`, not UAX#44's
///
/// `cb_is_unicode_space` deliberately does not call `Unicode.is_white_space`:
/// that is UAX#44's `White_Space` property, which OMITS U+FEFF, so using it
/// would make a byte-order mark a lex error instead of whitespace. ECMAScript's
/// `WhiteSpace` is `USP` (Zs) plus TAB, VT, FF, SP, NBSP and ZWNJ-free
/// `ZWNBSP` (U+FEFF).
///
/// ## Decoding is over the byte cursor
///
/// `cb_decode_at` reads `CbSrc`, not a `String`, because the source is a
/// `Buf U8` (see `source.mo`) and re-slicing a `String` per codepoint is what
/// made the JSON parser quadratic before it was rewritten.
use unicode::classify {Unicode.is_id_continue, Unicode.is_id_start}
use unicode::utf8 {Unicode.utf8_of_codepoint}
use lib::source {CbSrc}

// ─── byte tests ───

/// `0`-`9`.
pub def cb_is_digit (b : U8) : Bool := Bool.and (Bool.not (U8.lt b 48u8)) (U8.lt b 58u8)

/// `0`-`9`, `a`-`f`, `A`-`F`.
pub def cb_is_hex (b : U8) : Bool :=
    Bool.or (cb_is_digit b)
        (Bool.or (Bool.and (Bool.not (U8.lt b 97u8)) (U8.lt b 103u8))
            (Bool.and (Bool.not (U8.lt b 65u8)) (U8.lt b 71u8)))

/// `1`-`9`: a decimal literal's first digit when it is not `0` (which begins a
/// radix prefix, a fraction, an exponent, or a legacy octal literal).
pub def cb_is_nonzero_digit (b : U8) : Bool := Bool.and (Bool.not (U8.lt b 49u8)) (U8.lt b 58u8)

pub def cb_is_lower (b : U8) : Bool := Bool.and (Bool.not (U8.lt b 97u8)) (U8.lt b 123u8)

pub def cb_is_upper (b : U8) : Bool := Bool.and (Bool.not (U8.lt b 65u8)) (U8.lt b 91u8)

pub def cb_is_letter (b : U8) : Bool := Bool.or (cb_is_lower b) (cb_is_upper b)

/// The ASCII bytes ECMAScript calls `WhiteSpace`: TAB (0x09), VT (0x0B),
/// FF (0x0C) and SP (0x20). The line terminators LF/CR are NOT here because
/// the scanner must distinguish them (they set `newline_before`).
pub def cb_is_ascii_space (b : U8) : Bool :=
    Bool.or (U8.beq b 32u8)
        (Bool.or (U8.beq b 9u8) (Bool.or (U8.beq b 11u8) (U8.beq b 12u8)))

/// LF or CR: the ASCII half of ECMAScript's `LineTerminator`, and the reason
/// this is separate from `cb_is_ascii_space`.
pub def cb_is_crlf (b : U8) : Bool := Bool.or (U8.beq b 10u8) (U8.beq b 13u8)

/// The ASCII part of `IdentifierStart`: `$`, `_`, or a letter. The non-ASCII
/// part needs the UCD, which is `cb_cp_is_id_start` below.
pub def cb_is_ascii_id_start (b : U8) : Bool :=
    Bool.or (U8.beq b 36u8) (Bool.or (U8.beq b 95u8) (cb_is_letter b))

/// The ASCII part of `IdentifierPart`: `IdentifierStart` or a digit.
pub def cb_is_ascii_id_part (b : U8) : Bool :=
    Bool.or (cb_is_ascii_id_start b) (cb_is_digit b)

/// The value of an ASCII hex digit, or -1. Used for `\u`/`\x` escapes.
pub def cb_hex_value (b : U8) : I64 :=
    if cb_is_digit b then U8.to_i64 b - 48i64
    else if Bool.and (Bool.not (U8.lt b 97u8)) (U8.lt b 103u8) then U8.to_i64 b - 87i64
    else if Bool.and (Bool.not (U8.lt b 65u8)) (U8.lt b 71u8) then U8.to_i64 b - 55i64
    else I64.neg 1i64

/// The value of `b` as a digit in `radix`, or -1.
pub def cb_radix_value (b : U8) (radix : I64) : I64 :=
    let v : I64 :=
        if cb_is_digit b then U8.to_i64 b - 48i64
        else if Bool.and (Bool.not (U8.lt b 97u8)) (U8.lt b 123u8) then U8.to_i64 b - 87i64
        else if Bool.and (Bool.not (U8.lt b 65u8)) (U8.lt b 91u8) then U8.to_i64 b - 55i64
        else I64.neg 1i64 in
    if Bool.and (Bool.not (I64.lt v 0i64)) (I64.lt v radix) then v else I64.neg 1i64

// ─── codepoint tests ───

/// `UnicodeIDStart`: the UCD's `ID_Start`. `$` and `_` are the caller's
/// addition (`cb_is_identifier_start_cp` in `lexer.mo`), because the spec
/// defines the JavaScript set as that union.
pub def cb_cp_is_id_start (cp : I64) : Bool :=
    Unicode.is_id_start (I64.to_u32 cp)

/// `UnicodeIDContinue`: the UCD's `ID_Continue`.
pub def cb_cp_is_id_continue (cp : I64) : Bool :=
    Unicode.is_id_continue (I64.to_u32 cp)

/// A line terminator: LF, CR, LS (U+2028) or PS (U+2029).
///
/// LS and PS are why this cannot be a byte test alone: both are three-byte
/// UTF-8 sequences, so the caller decodes first. All four end a `//` comment
/// and all four are forbidden (unescaped) inside a string literal.
pub def cb_is_line_terminator_cp (cp : I64) : Bool :=
    Bool.or (I64.beq cp 10i64)
        (Bool.or (I64.beq cp 13i64) (Bool.or (I64.beq cp 8232i64) (I64.beq cp 8233i64)))

/// `WhiteSpace` above ASCII: NBSP (U+00A0), OGHAM SPACE MARK (U+1680),
/// U+2000..U+200A, NARROW NBSP (U+202F), MEDIUM MATH SPACE (U+205F),
/// IDEOGRAPHIC SPACE (U+3000) and ZWNBSP (U+FEFF).
///
/// U+FEFF is the entry that matters: it is `Cf`, not `Zs`, so `White_Space`
/// omits it, and a source file starting with a BOM must not be a lex error.
pub def cb_is_unicode_space (cp : I64) : Bool :=
    Bool.or (I64.beq cp 160i64)
        (Bool.or (I64.beq cp 5760i64)
            (Bool.or (Bool.and (Bool.not (I64.lt cp 8192i64)) (I64.lt cp 8203i64))
                (Bool.or (I64.beq cp 8239i64)
                    (Bool.or (I64.beq cp 8287i64)
                        (Bool.or (I64.beq cp 12288i64) (I64.beq cp 65279i64))))))

/// Whether a codepoint is whitespace OR a line terminator: the whole of what a
/// scanner skips between tokens.
pub def cb_is_trivia_cp (cp : I64) : Bool :=
    Bool.or (cb_is_unicode_space cp) (cb_is_line_terminator_cp cp)

// ─── the codepoint as a diagnostic spells it ───

/// `U+0041`, `U+1F600`. Upper-case hex, the convention every Unicode
/// diagnostic uses, so a reader can look the codepoint up directly.
pub def cb_cp_name (cp : I64) : String :=
    String.concat "U+" (cb_hex_digits cp (cb_hex_width cp))

/// How many hex digits `cp` needs: at least four, which is what `U+XXXX`
/// means.
def cb_hex_width (cp : I64) : I64 :=
    if I64.lt cp 65536i64 then 4i64
    else if I64.lt cp 1048576i64 then 5i64
    else 6i64

/// `n` hex digits of `cp`, most significant first, zero-padded.
///
/// `cb_hex_list` accumulates NEWEST-first while it walks downward from the most
/// significant nibble, so the result is reversed here. Getting this wrong is
/// invisible until a diagnostic prints `U+A000` for a newline.
#[terminating]
def cb_hex_digits (cp : I64) (n : I64) : String :=
    String.concat_list (List.reverse (cb_hex_list cp n List.empty))

#[terminating]
def cb_hex_list (cp : I64) (n : I64) (acc : List String) : List String :=
    if Bool.not (I64.gt n 0i64) then acc
    else
        let sh : I64 := I64.mul (I64.sub n 1i64) 4i64 in
        let nib : I64 := I64.and (I64.shr cp sh) 15i64 in
        cb_hex_list cp (I64.sub n 1i64) (List.cons (cb_hex_digit nib) acc)

def cb_hex_digit (n : I64) : String :=
    if I64.beq n 0i64 then "0"
    else if I64.beq n 1i64 then "1"
    else if I64.beq n 2i64 then "2"
    else if I64.beq n 3i64 then "3"
    else if I64.beq n 4i64 then "4"
    else if I64.beq n 5i64 then "5"
    else if I64.beq n 6i64 then "6"
    else if I64.beq n 7i64 then "7"
    else if I64.beq n 8i64 then "8"
    else if I64.beq n 9i64 then "9"
    else if I64.beq n 10i64 then "A"
    else if I64.beq n 11i64 then "B"
    else if I64.beq n 12i64 then "C"
    else if I64.beq n 13i64 then "D"
    else if I64.beq n 14i64 then "E"
    else "F"

/// A codepoint as text for a diagnostic: the scalar itself when it is
/// printable ASCII, `U+XXXX` otherwise (so a control byte or an astral scalar
/// never lands in a terminal as itself).
pub def cb_cp_text (cp : I64) : String :=
    if Bool.and (Bool.not (I64.lt cp 32i64)) (I64.lt cp 127i64) then
        Unicode.utf8_of_codepoint cp
    else cb_cp_name cp

// ─── UTF-8 decoding over the byte cursor ───

/// A decoded codepoint and how many bytes its sequence claimed.
pub struct CbCp {
    cp : I64,
    width : I64,
}

/// Two integers, so reading both fields of one value is not two uses.
pub instance Copy CbCp {
    def copy (c : CbCp) : Pair CbCp CbCp := Pair.pair c c
}

pub def cb_cp (cp : I64) (width : I64) : CbCp :=
    let c : CbCp := { cp := cp, width := width } in c

pub def CbCp.cp (c : CbCp) : I64 := c.cp

pub def CbCp.width (c : CbCp) : I64 := c.width

/// The codepoint starting at `i`, and its byte width.
///
/// The width comes from the LEAD byte alone (the same rule
/// `Unicode.char_width` uses), so a damaged sequence still consumes what its
/// lead byte claimed and a scanner always makes progress. A missing or
/// non-continuation byte inside the sequence yields U+FFFD; the width is
/// unchanged, so the cursor never stalls on a byte it did not consume.
pub def cb_decode_at (s : CbSrc) (i : I64) : CbCp :=
    let b0 : I64 := U8.to_i64 (CbSrc.at s i) in
    if I64.lt b0 128i64 then cb_cp b0 1i64
    else if I64.lt b0 194i64 then cb_cp 65533i64 1i64
    else if I64.lt b0 224i64 then cb_cp (cb_fold s i (I64.and b0 31i64) 1i64 1i64) 2i64
    else if I64.lt b0 240i64 then cb_cp (cb_fold s i (I64.and b0 15i64) 1i64 2i64) 3i64
    else if I64.lt b0 245i64 then cb_cp (cb_fold s i (I64.and b0 7i64) 1i64 3i64) 4i64
    else cb_cp 65533i64 1i64

/// Fold `n` continuation bytes onto `acc`, the first at `i + k`.
///
/// `#[terminating]` because the measure is `n` counting down, which the
/// structural checker does not infer from `n - 1`.
#[terminating]
def cb_fold (s : CbSrc) (i : I64) (acc : I64) (k : I64) (n : I64) : I64 :=
    if Bool.not (I64.gt n 0i64) then acc
    else cb_fold_byte s i (CbSrc.at s (i + k)) acc k n

/// One continuation byte. Split out so the byte is a parameter: the reject arm
/// and the arithmetic both name it, and a `let` binder is affine.
#[terminating]
def cb_fold_byte (s : CbSrc) (i : I64) (b : U8) (acc : I64) (k : I64) (n : I64) : I64 :=
    if Bool.or (U8.lt b 128u8) (U8.lt 191u8 b) then 65533i64
    else
        cb_fold s i (I64.or (I64.shl acc 6i64) (I64.and (U8.to_i64 b) 63i64)) (k + 1i64)
            (n - 1i64)
