use canebrake::coerce {
    cb_truthy, cb_to_number_prim, cb_string_to_number, cb_to_string_prim,
    cb_number_to_text, cb_int_in_radix, cb_loose_equals_prim, cb_trim_units,
}
use canebrake::value {
    CbVal, cb_number, cb_number_of_i64, cb_bool_of, cb_string,
    cb_to_int32, cb_to_uint32, cb_to_int8, cb_to_int16, cb_to_uint8, cb_to_uint16,
    cb_to_uint8_clamp,
}
use canebrake::string {cb_str_new, cb_units_of_text, cb_str_empty}
use init::math {F64.nan, F64.infinity, F64.is_nan}

// ─── helpers ───

/// A JS string from Monad text, which is the only way a test can build one.
def s (text : String) : CbVal := cb_string (cb_str_new (cb_units_of_text text))

def n (value : I64) : CbVal := cb_number_of_i64 value

def f (value : F64) : CbVal := cb_number value

/// `ToNumber` of a Monad string literal, as a float.
def num_of (text : String) : F64 := cb_string_to_number (cb_str_new (cb_units_of_text text))

// ═══ §4.2: the ToInt32/ToUint32 vectors, in the plan's own order ═══
//
// These are listed in javascript-engine.md §4.2 as "the vectors that
// discriminate a correct implementation from a plausible one". The first one is
// the case a FLOOR-FIRST spelling gets wrong.

/// `ToInt32 2147483647.5` is 2147483647. A `floor`-first residue lands on
/// -2147483648 here, which is why truncation must come first.
#[test]
def test_to_int32_truncates_before_it_reduces : Bool :=
    I64.beq (cb_to_int32 2147483647.5) 2147483647i64

/// `ToInt32 4294967296` is 0: the modulo wraps.
#[test]
def test_to_int32_wraps_2_32_to_zero : Bool := I64.beq (cb_to_int32 4294967296.0) 0i64

/// `ToInt32 2147483648` is -2147483648: the sign step.
#[test]
def test_to_int32_reads_the_residue_as_signed : Bool :=
    I64.beq (cb_to_int32 2147483648.0) -2147483648i64

/// `ToInt32 -1` is -1, and `ToInt32 -0.5` is 0: truncation toward zero, not
/// toward negative infinity.
#[test]
def test_to_int32_truncates_toward_zero : Bool :=
    Bool.and (I64.beq (cb_to_int32 -1.0) -1i64) (I64.beq (cb_to_int32 -0.5) 0i64)

/// `ToInt32 NaN` and `ToInt32 Infinity` are both 0.
#[test]
def test_to_int32_of_a_non_finite_is_zero : Bool :=
    Bool.and (I64.beq (cb_to_int32 F64.nan) 0i64) (I64.beq (cb_to_int32 F64.infinity) 0i64)

#[test]
def test_to_uint32_wraps_to_an_unsigned_residue : Bool :=
    Bool.and (I64.beq (cb_to_uint32 4294967296.0) 0i64)
        (I64.beq (cb_to_uint32 -1.0) 4294967295i64)

// The narrow family, one vector each: each is `ToUint32` plus a modulo and a
// sign step, except `ToUint8Clamp`, which clamps and rounds half to EVEN.
#[test]
def test_to_uint8_is_the_low_byte : Bool :=
    Bool.and (I64.beq (cb_to_uint8 257.0) 1i64) (I64.beq (cb_to_uint8 -1.0) 255i64)

#[test]
def test_to_int8_reads_the_byte_as_signed : Bool :=
    Bool.and (I64.beq (cb_to_int8 200.0) -56i64) (I64.beq (cb_to_int8 127.0) 127i64)

#[test]
def test_to_uint16_is_the_low_pair : Bool :=
    Bool.and (I64.beq (cb_to_uint16 65536.0) 0i64) (I64.beq (cb_to_uint16 65535.0) 65535i64)

#[test]
def test_to_int16_reads_the_pair_as_signed : Bool :=
    Bool.and (I64.beq (cb_to_int16 32768.0) -32768i64) (I64.beq (cb_to_int16 32767.0) 32767i64)

/// `ToUint8Clamp` is the one member that does NOT reduce: `-1` is 0 (not 255)
/// and `257` is 255 (not 1).
#[test]
def test_to_uint8_clamp_clamps_rather_than_wrapping : Bool :=
    Bool.and (I64.beq (cb_to_uint8_clamp -1.0) 0i64) (I64.beq (cb_to_uint8_clamp 257.0) 255i64)

/// Half-to-EVEN: `0.5` and `2.5` round down, `1.5` and `3.5` round up.
#[test]
def test_to_uint8_clamp_rounds_half_to_even : Bool :=
    Bool.and (I64.beq (cb_to_uint8_clamp 0.5) 0i64)
        (Bool.and (I64.beq (cb_to_uint8_clamp 1.5) 2i64)
            (Bool.and (I64.beq (cb_to_uint8_clamp 2.5) 2i64)
                (I64.beq (cb_to_uint8_clamp 3.5) 4i64)))

// ═══ ToBoolean ═══

/// The false set is exactly six values, and `"0"`/`"false"` are NOT in it.
#[test]
def test_to_boolean_falsy_set : Bool :=
    Bool.and (Bool.not (cb_truthy CbVal.cb_undefined))
        (Bool.and (Bool.not (cb_truthy CbVal.cb_null))
            (Bool.and (Bool.not (cb_truthy (cb_bool_of false)))
                (Bool.and (Bool.not (cb_truthy (n 0i64)))
                    (Bool.and (Bool.not (cb_truthy (f (0.0 - 0.0))))
                        (Bool.and (Bool.not (cb_truthy (f F64.nan)))
                            (Bool.not (cb_truthy (s ""))))))))

/// `"0"`, `"false"` and `" "` are all TRUTHY, which is the cell a `Bool`-typed
/// mental model gets wrong.
#[test]
def test_a_nonempty_string_is_truthy_even_when_it_says_false : Bool :=
    Bool.and (cb_truthy (s "0")) (Bool.and (cb_truthy (s "false")) (cb_truthy (s " ")))

// ═══ ToNumber, the primitive matrix ═══

#[test]
def test_to_number_of_undefined_is_nan_and_of_null_is_zero : Bool :=
    Bool.and (F64.is_nan (cb_to_number_prim CbVal.cb_undefined))
        (F64.beq (cb_to_number_prim CbVal.cb_null) 0.0)

#[test]
def test_to_number_of_booleans : Bool :=
    Bool.and (F64.beq (cb_to_number_prim (cb_bool_of true)) 1.0)
        (F64.beq (cb_to_number_prim (cb_bool_of false)) 0.0)

/// The string grammar: empty is 0, padded is trimmed, a radix prefix is
/// honoured, and a trailing character is NaN.
#[test]
def test_to_number_of_the_empty_string_is_zero : Bool := F64.beq (num_of "") 0.0

#[test]
def test_to_number_trims_surrounding_whitespace : Bool := F64.beq (num_of "  12  ") 12.0

#[test]
def test_to_number_honours_a_radix_prefix : Bool :=
    Bool.and (F64.beq (num_of "0x10") 16.0)
        (Bool.and (F64.beq (num_of "0o17") 15.0) (F64.beq (num_of "0b101") 5.0))

/// `"12px"` is NaN: the WHOLE string must be a number, which is what
/// distinguishes `ToNumber` from `parseInt`.
#[test]
def test_to_number_rejects_a_trailing_character : Bool :=
    Bool.and (F64.is_nan (num_of "12px")) (F64.is_nan (num_of "1 2"))

#[test]
def test_to_number_of_infinity : Bool := F64.beq (num_of "Infinity") F64.infinity

#[test]
def test_to_number_of_a_signed_infinity : Bool :=
    F64.beq (num_of "-Infinity") (0.0 - F64.infinity)

/// A decimal with an exponent, and the exactness that matters: `"0.1"` must be
/// the SAME double as the literal `0.1`, which is why the parse goes through
/// `bits_of_string` rather than repeated multiplication.
#[test]
def test_decimal_parsing_is_correctly_rounded : Bool :=
    Bool.and (F64.beq (num_of "0.1") 0.1)
        (Bool.and (F64.beq (num_of "1.23") 1.23) (F64.beq (num_of "1e3") 1000.0))

#[test]
def test_a_fraction_with_an_exponent : Bool := F64.beq (num_of "1.5e-2") 0.015

/// A lone `.` and a lone `e` are NaN, but `".5"` and `"5."` are real.
#[test]
def test_partial_literals : Bool :=
    Bool.and (F64.is_nan (num_of "."))
        (Bool.and (F64.is_nan (num_of "e5"))
            (Bool.and (F64.beq (num_of ".5") 0.5) (F64.beq (num_of "5.") 5.0)))

/// A malformed exponent poisons the WHOLE conversion: `Number("1e")` is
/// `NaN`, not `1`. (This was a bug -- the failed exponent parse answered
/// `none`, which the finish read as "no exponent seen", and a sign with no
/// digits folded as exponent 0.)
#[test]
def test_a_malformed_exponent_is_nan : Bool :=
    Bool.and (F64.is_nan (num_of "1e"))
        (Bool.and (F64.is_nan (num_of "1e+"))
            (Bool.and (F64.is_nan (num_of "1e5x")) (F64.beq (num_of "1e5") 100000.0)))

/// A radix prefix with no digits is NaN.
#[test]
def test_a_bare_radix_prefix_is_nan : Bool :=
    Bool.and (F64.is_nan (num_of "0x")) (F64.is_nan (num_of "0b"))

/// `"0"` alone is the number zero, not a radix prefix.
#[test]
def test_a_lone_zero_is_zero : Bool := F64.beq (num_of "0") 0.0

// ═══ ToString, numbers ═══

#[test]
def test_number_text_of_an_integer : Bool :=
    String.beq (cb_number_to_text 1.0) "1"

#[test]
def test_number_text_of_a_half : Bool :=
    String.beq (cb_number_to_text 0.5) "0.5"

/// The specials are CAPITALISED, unlike `F64.to_string`'s `inf`/`nan`.
#[test]
def test_number_text_of_the_specials : Bool :=
    Bool.and (String.beq (cb_number_to_text F64.infinity) "Infinity")
        (Bool.and (String.beq (cb_number_to_text (0.0 - F64.infinity)) "-Infinity")
            (String.beq (cb_number_to_text F64.nan) "NaN"))

/// `-0` prints `"0"`: the sign is not observable through `String(-0)`, though it
/// IS through `1/-0`.
#[test]
def test_number_text_of_negative_zero_is_zero : Bool :=
    String.beq (cb_number_to_text (0.0 - 0.0)) "0"

/// The exponential branch: at or above 1e21, and below 1e-6.
#[test]
def test_number_text_switches_to_exponent_form_at_1e21 : Bool :=
    Bool.and (String.beq (cb_number_to_text 1000000000000000000000.0) "1e+21")
        (String.beq (cb_number_to_text 100000000000000000000.0) "100000000000000000000")

#[test]
def test_number_text_of_a_tiny_value_is_exponent_form : Bool :=
    Bool.and (String.beq (cb_number_to_text 0.0000001) "1e-7")
        (String.beq (cb_number_to_text 0.000001) "0.000001")

/// `0.1 + 0.2` is the canonical shortest-round-trip test.
#[test]
def test_number_text_is_the_shortest_round_trip : Bool :=
    String.beq (cb_number_to_text (0.1 + 0.2)) "0.30000000000000004"

// ═══ ToString in a radix ═══

#[test]
def test_radix_conversion : Bool :=
    Bool.and (String.beq (cb_int_in_radix 255i64 16i64) "ff")
        (Bool.and (String.beq (cb_int_in_radix 5i64 2i64) "101")
            (String.beq (cb_int_in_radix -10i64 10i64) "-10"))

// ═══ loose equality ═══

/// `null == undefined` is true and `null == 0` is FALSE, which is the pair that
/// separates `==` from a naive `ToNumber`-on-both-sides rule.
#[test]
def test_loose_equality_of_nullish_pairs : Bool :=
    Bool.and (cb_loose_equals_prim CbVal.cb_null CbVal.cb_undefined)
        (Bool.not (cb_loose_equals_prim CbVal.cb_null (n 0i64)))

/// `"1" == 1` is true (the string converts), `"1" === 1` is not.
#[test]
def test_loose_equality_converts_a_string_to_a_number : Bool :=
    Bool.and (cb_loose_equals_prim (s "1") (n 1i64))
        (Bool.not (cb_loose_equals_prim (s "1") (n 2i64)))

/// A boolean converts to a number: `true == 1` and `false == 0`.
#[test]
def test_loose_equality_converts_a_boolean_to_a_number : Bool :=
    Bool.and (cb_loose_equals_prim (cb_bool_of true) (n 1i64))
        (cb_loose_equals_prim (cb_bool_of false) (n 0i64))

/// Two strings compare as text, not as numbers: `"a" == "a"`, and `"10" != "9"`.
#[test]
def test_loose_equality_of_two_strings_is_textual : Bool :=
    Bool.and (cb_loose_equals_prim (s "a") (s "a"))
        (Bool.not (cb_loose_equals_prim (s "10") (s "9")))

/// `NaN` equals nothing, `==` included.
#[test]
def test_nan_is_not_equal_to_itself : Bool :=
    Bool.not (cb_loose_equals_prim (f F64.nan) (f F64.nan))

// ═══ trimming ═══

#[test]
def test_trimming_strips_both_ends : Bool :=
    let raw : List I64 := List.cons 32i64 (List.cons 55i64 (List.cons 32i64 List.empty)) in
    let trimmed : List I64 := cb_trim_units raw in
    match trimmed {
        List.cons a rest => Bool.and (I64.beq a 55i64) (List.is_empty rest),
        List.empty => false,
    }

/// `ToNumber` of a string with an exponent and surrounding whitespace, i.e. the
/// two normalisations at once.
#[test]
def test_trim_then_parse : Bool := F64.beq (num_of " 2.5e2 ") 250.0
