/// Byte-wise character predicates for the Monad lexer.
///
/// These are the single source of truth for character classes. The String-based
/// predicates that used to live in `motes/parsec/src/char_preds.mo` are
/// deleted — they were 3-6x slower (measured in `bench/src/parser_take_while.mo`)
/// and duplicated these byte-wise definitions.

use parsec::char_preds {
    is_digit_byte, is_ident_char_byte,
}

// Re-export parsec's byte predicates so consumers import from one place.
pub use parsec::char_preds {
    is_digit_byte, is_digit_or_underscore_byte, is_ident_char_byte, is_space_byte,
}

/// `0`-`9`, `A`-`F`, `a`-`f`. `is_hex_digit_byte` is not `pub` in parsec.
pub def is_hex_byte (b : U8) : Bool :=
    is_digit_byte b ||
    (U8.gt b 64u8 && Bool.not (U8.gt b 70u8)) ||
    (U8.gt b 96u8 && Bool.not (U8.gt b 102u8))

/// Identifier start: alphabetic or `_`, but not a digit.
pub def is_ident_start_byte (b : U8) : Bool :=
    is_ident_char_byte b && Bool.not (is_digit_byte b)

/// `+ & = | < > * / - ! . @` — the operator character set.
/// Mirrors `lib::op_chars`'s `op_chars` list.
pub def is_op_byte (b : U8) : Bool :=
    U8.beq b 43u8 || U8.beq b 38u8 || U8.beq b 61u8 || U8.beq b 124u8 ||
    U8.beq b 60u8 || U8.beq b 62u8 || U8.beq b 42u8 || U8.beq b 47u8 ||
    U8.beq b 45u8 || U8.beq b 33u8 || U8.beq b 46u8 || U8.beq b 64u8

/// Width in bytes of the UTF-8 character starting with `b`.
/// Only used for char-literal contents; valid input is assumed, and a
/// malformed lead byte is reported as width 1.
pub def utf8_width (b : U8) : I64 :=
    if U8.gt b 239u8 then 4
    else if U8.gt b 223u8 then 3
    else if U8.gt b 191u8 then 2
    else 1
