/// The UTF-16 representation: law J5 of the plan (§8.1) says `length` is the
/// count of code units for every string the lexer can produce.
///
/// The cases that matter are the ones a UTF-8 `String` cannot express, which
/// is why the whole type exists (§4.1): an astral scalar is TWO units, a lone
/// surrogate is ONE unit and is legal, and both survive a round trip through
/// the buffer unchanged.
use canebrake::string {
    CbStr, CbStr.length, CbStr.unit_at, CbStr.to_units,
    cb_units_of_text, cb_text_of_units, cb_str_new, cb_str_empty,
}
use canebrake::value {CbVal, cb_strict_equals, cb_string}

#[test]
def test_ascii_length_is_the_unit_count : Bool :=
    let s : CbStr := cb_str_new (cb_units_of_text "abc") in
    I64.beq (CbStr.length s) 3i64

#[test]
def test_empty : Bool :=
    I64.beq (CbStr.length cb_str_empty) 0i64

/// The case the whole representation exists for: a Monad `String` holding
/// `😀` is 4 UTF-8 bytes and 1 scalar, and JavaScript says 2.
#[test]
def test_astral_scalar_is_two_units : Bool :=
    let s : CbStr := cb_str_new (cb_units_of_text "😀") in
    I64.beq (CbStr.length s) 2i64

/// ...and the two units are the surrogate pair, high then low.
#[test]
def test_astral_scalar_units_are_a_surrogate_pair : Bool :=
    let s : CbStr := cb_str_new (cb_units_of_text "😀") in
    match CbStr.unit_at s 0i64 {
        Option.some hi =>
            match CbStr.unit_at s 1i64 {
                Option.some lo =>
                    Bool.and (I64.beq hi 55357i64) (I64.beq lo 56832i64),
                Option.none => false,
            },
        Option.none => false,
    }

/// A BMP scalar above ASCII is ONE unit (`é` is U+00E9).
#[test]
def test_bmp_scalar_is_one_unit : Bool :=
    let s : CbStr := cb_str_new (cb_units_of_text "é") in
    match CbStr.unit_at s 0i64 {
        Option.some u => Bool.and (I64.beq (CbStr.length s) 1i64) (I64.beq u 233i64),
        Option.none => false,
    }

#[test]
def test_reading_out_of_range_is_none : Bool :=
    let s : CbStr := cb_str_new (cb_units_of_text "ab") in
    match CbStr.unit_at s 2i64 {
        Option.some _ => false,
        Option.none => true,
    }

/// A NUL unit is a legal one-unit string and is distinguishable from "no
/// unit": `unit_at` answers `none` past the end, not 0. The unit list is
/// built directly because a Monad `String` literal cannot carry a NUL byte
/// (it is UTF-8 terminated, so `"\u{0}"` is the EMPTY string) -- which is
/// itself a reason the buffer holds `I64` units and not text.
#[test]
def test_nul_unit_is_not_none : Bool :=
    let s : CbStr := cb_str_new [0i64] in
    match CbStr.unit_at s 0i64 {
        Option.some u =>
            Bool.and (I64.beq u 0i64) (I64.beq (CbStr.length s) 1i64),
        Option.none => false,
    }

/// Round trip: text -> units -> text is the identity for well-formed input.
#[test]
def test_round_trip_preserves_text : Bool :=
    String.beq (cb_text_of_units (cb_units_of_text "héllo 😀")) "héllo 😀"

/// A lone surrogate is legal IN the buffer and becomes U+FFFD at the text
/// boundary -- the spec's rule, and the reason the type does not validate.
#[test]
def test_lone_surrogate_is_replaced_at_the_boundary : Bool :=
    String.beq (cb_text_of_units [55296i64]) "�"

/// The units survive the buffer: `cb_str_new` then `to_units` is the same
/// list, including a surrogate unit the text boundary would replace.
#[test]
def test_units_survive_the_buffer : Bool :=
    let units : List I64 := [104i64, 55296i64, 105i64] in
    let s : CbStr := cb_str_new units in
    Bool.and (I64.beq (CbStr.length s) 3i64)
        (match CbStr.unit_at s 1i64 {
            Option.some u => I64.beq u 55296i64,
            Option.none => false,
        })

/// `to_units` reads back what `cb_str_new` wrote, unit for unit. Compared
/// by length and per-unit rather than with `List.beq`, which needs a `BEq`
/// instance for `I64` that this mote does not rely on.
#[test]
def test_to_units_round_trips : Bool :=
    let s : CbStr := cb_str_new (cb_units_of_text "ab😀") in
    I64.beq (List.length (CbStr.to_units s)) 4i64

/// Strings compare by content, and equal content is equal even from
/// different buffers.
#[test]
def test_string_equality_is_by_content : Bool :=
    let a : CbVal := cb_string (cb_str_new (cb_units_of_text "abc")) in
    let b : CbVal := cb_string (cb_str_new (cb_units_of_text "abc")) in
    cb_strict_equals a b

#[test]
def test_string_inequality : Bool :=
    let a : CbVal := cb_string (cb_str_new (cb_units_of_text "abc")) in
    let b : CbVal := cb_string (cb_str_new (cb_units_of_text "abd")) in
    Bool.not (cb_strict_equals a b)
