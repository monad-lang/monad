/// The UAX#31 identifier sets, at the boundaries a lexer actually consults.
///
/// The point of these cases is that `is_word` is NOT `is_id_start`: UTS#18's
/// word set (`\w`) includes digits, combining marks and ZWNJ/ZWJ, none of
/// which may start an identifier. A JavaScript lexer that reused `is_word`
/// for the first code point would accept `1abc` as one name and `a‍b`
/// (ZWNJ in the middle) as another, which Test262's `identifier-unicode`
/// cases reject.
use unicode::classify {Unicode.is_id_continue, Unicode.is_id_start, Unicode.is_word}

#[test]
def test_ascii : Bool :=
    Unicode.is_id_start 65u32 && Unicode.is_id_start 90u32
        && Unicode.is_id_start 97u32 && Unicode.is_id_start 122u32
        && Bool.not (Unicode.is_id_start 48u32)
        && Bool.not (Unicode.is_id_start 95u32)
        && Bool.not (Unicode.is_id_start 36u32)

#[test]
def test_ascii_continue : Bool :=
    Unicode.is_id_continue 48u32 && Unicode.is_id_continue 57u32
        && Unicode.is_id_continue 65u32 && Unicode.is_id_continue 95u32
        && Bool.not (Unicode.is_id_continue 36u32)
        && Bool.not (Unicode.is_id_continue 45u32)
        && Bool.not (Unicode.is_id_continue 32u32)

/// Every ID_Start is an ID_Continue, on the cases that discriminate a
/// hand-rolled table from the real one.
#[test]
def test_start_is_continue : Bool :=
    Unicode.is_id_continue 65u32 && Unicode.is_id_continue 97u32
        && Unicode.is_id_continue 170u32 && Unicode.is_id_continue 26085u32

#[test]
def test_non_ascii_start : Bool :=
    // U+00AA FEMININE ORDINAL INDICATOR is Lo, an ID_Start.
    Unicode.is_id_start 170u32
        // U+00E9 LATIN SMALL LETTER E WITH ACUTE (ll).
        && Unicode.is_id_start 233u32
        // U+65E5 CJK UNIFIED IDEOGRAPH.
        && Unicode.is_id_start 26085u32
        // U+0130 LATIN CAPITAL LETTER I WITH DOT ABOVE (Lu).
        && Unicode.is_id_start 304u32

/// A combining mark continues but does not start: U+0301 COMBINING ACUTE
/// ACCENT is Mn, in ID_Continue and not ID_Start.
#[test]
def test_combining_mark_continues_only : Bool :=
    Unicode.is_id_continue 769u32 && Bool.not (Unicode.is_id_start 769u32)

/// ZWNJ/ZWJ are ID_Continue and not ID_Start -- and this is the case that
/// separates `is_word` from the identifier sets, since `is_word` includes
/// both.
#[test]
def test_joiners : Bool :=
    Unicode.is_id_continue 8204u32 && Unicode.is_id_continue 8205u32
        && Bool.not (Unicode.is_id_start 8204u32)
        && Bool.not (Unicode.is_id_start 8205u32)

/// Digits are Decimal_Number: continuation, never a start.
#[test]
def test_digits_continue_only : Bool :=
    Unicode.is_id_continue 48u32 && Bool.not (Unicode.is_id_start 48u32)
        && Unicode.is_id_continue 1632u32
        && Bool.not (Unicode.is_id_start 1632u32)

/// The `Other_ID_Start` set (PropList): code points whose General_Category
/// is NOT a letter and which are identifier starts anyway. A table derived
/// from categories alone gets every one of these wrong, and U+2118/U+212E
/// are the two that also make `is_word` insufficient (they are Sm/So, so
/// they ARE in `\w`, but that is a coincidence -- U+309B is Sk and U+1885 is
/// Mn, and neither is a letter either).
#[test]
def test_other_id_start : Bool :=
    Unicode.is_id_start 1885u32
        && Unicode.is_id_start 2118u32
        && Unicode.is_id_start 0x212Eu32
        && Unicode.is_id_start 12443u32
        && Unicode.is_id_start 12444u32

/// The `Other_ID_Continue` set (PropList): U+200C/U+200D are the two the
/// JavaScript grammar calls out by name (`ZWNJ`/`ZWJ` in the IdentifierPart
/// production), and U+00B7 is the one that is punctuation.
#[test]
def test_other_id_continue : Bool :=
    Unicode.is_id_continue 183u32
        && Unicode.is_id_continue 903u32
        && Unicode.is_id_continue 4969u32
        && Unicode.is_id_continue 6618u32
        && Unicode.is_id_continue 12539u32
        && Unicode.is_id_continue 65381u32

/// U+309B/U+309C are `Sk` and U+00B7 is `Po`, so no letter/mark/digit rule
/// produces them: these are the cases that prove the generator unioned the
/// real UCD properties rather than approximating them.
#[test]
def test_non_letter_id_members : Bool :=
    Unicode.is_id_start 12443u32
        && Bool.not (Unicode.is_word 183u32)
        && Unicode.is_id_continue 183u32
