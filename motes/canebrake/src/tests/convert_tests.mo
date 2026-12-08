/// The `ToInt32`/`ToUint32` family, on the vectors that discriminate a
/// correct implementation from a plausible one.
///
/// The spec's order is truncate -> reduce mod 2^32 -> read as signed, and
/// each case below fails under a different wrong spelling:
///
///   * `2147483647.5` is the one a FLOOR-FIRST spelling gets wrong, because
///     flooring before the reduction leaves the residue at `2147483647.5`,
///     which overshoots the sign threshold and then loses the fraction with
///     the wrong sign (`-2147483648`).
///   * `4294967296` and `2147483648` fail any implementation that casts
///     straight to `I64`: `F64.to_i64` SATURATES past `I64`'s range instead of
///     reducing, so a bare cast answers `4294967296`, not `0`.
///   * `-0.5` distinguishes TRUNCATE from FLOOR on the sign-side input.
///
/// This is law J2 of the plan (§8.1), and it is a test rather than a
/// `#[proof]` because `#[proof]` over `F64` is not this language's facility
/// today (§8.2).
///
/// ONE assertion per `def`, deliberately. A `#[test]` that returns `false`
/// is reported by name, so a split case names exactly which vector broke;
/// and a single wrong case cannot take its neighbours down with it.
use init::math {F64.infinity, F64.nan}
use canebrake::value {
    cb_to_int32, cb_to_uint32, cb_to_int8, cb_to_int16, cb_to_uint8,
    cb_to_uint16, cb_to_uint8_clamp,
}

// ─── ToInt32: the truncate-before-reduce order ───

#[test]
def test_to_int32_fractional_truncates_before_reducing : Bool :=
    I64.beq (cb_to_int32 2147483647.5) 2147483647i64

#[test]
def test_to_int32_fractional_truncates_down : Bool :=
    I64.beq (cb_to_int32 2147483646.5) 2147483646i64

#[test]
def test_to_int32_wraps_2_32 : Bool :=
    I64.beq (cb_to_int32 4294967296.0) 0i64

#[test]
def test_to_int32_wraps_2_32_plus_one : Bool :=
    I64.beq (cb_to_int32 4294967297.0) 1i64

#[test]
def test_to_int32_sign_threshold : Bool :=
    I64.beq (cb_to_int32 2147483648.0) -2147483648i64

#[test]
def test_to_int32_negative_one : Bool :=
    I64.beq (cb_to_int32 -1.0) -1i64

#[test]
def test_to_int32_negative_half : Bool :=
    I64.beq (cb_to_int32 -0.5) 0i64

#[test]
def test_to_int32_below_the_negative_threshold : Bool :=
    I64.beq (cb_to_int32 -2147483649.0) 2147483647i64

/// The inputs are `init::math`'s named constants rather than `0.0 / 0.0`
/// literals: a float literal in a non-float position type-checks and then
/// dies in codegen (`plans/implementations/float-literal-in-i64-position.md`),
/// and a test is not the place to depend on that.
#[test]
def test_to_int32_nan_is_zero : Bool :=
    I64.beq (cb_to_int32 F64.nan) 0i64

#[test]
def test_to_int32_infinity_is_zero : Bool :=
    I64.beq (cb_to_int32 F64.infinity) 0i64

#[test]
def test_to_int32_negative_infinity_is_zero : Bool :=
    I64.beq (cb_to_int32 (0.0 - F64.infinity)) 0i64

// ─── ToUint32 ───

#[test]
def test_to_uint32_wraps_2_32 : Bool :=
    I64.beq (cb_to_uint32 4294967296.0) 0i64

#[test]
def test_to_uint32_max : Bool :=
    I64.beq (cb_to_uint32 4294967295.0) 4294967295i64

#[test]
def test_to_uint32_negative_one : Bool :=
    I64.beq (cb_to_uint32 -1.0) 4294967295i64

#[test]
def test_to_uint32_nan_is_zero : Bool :=
    I64.beq (cb_to_uint32 F64.nan) 0i64

// ─── the narrow widths, which reduce through ToUint32 ───

#[test]
def test_to_uint8_reduces : Bool :=
    I64.beq (cb_to_uint8 257.0) 1i64

#[test]
def test_to_uint16_reduces : Bool :=
    I64.beq (cb_to_uint16 65537.0) 1i64

#[test]
def test_to_int8_reads_the_byte_as_signed : Bool :=
    I64.beq (cb_to_int8 255.0) -1i64

#[test]
def test_to_int16_reads_the_pair_as_signed : Bool :=
    I64.beq (cb_to_int16 65535.0) -1i64

#[test]
def test_to_int8_min : Bool :=
    I64.beq (cb_to_int8 128.0) -128i64

#[test]
def test_to_int8_wraps_from_below : Bool :=
    I64.beq (cb_to_int8 -129.0) 127i64

// ─── ToUint8Clamp, which clamps and rounds half to even ───

#[test]
def test_to_uint8_clamp_clamps_low : Bool :=
    I64.beq (cb_to_uint8_clamp -1.0) 0i64

#[test]
def test_to_uint8_clamp_clamps_high : Bool :=
    I64.beq (cb_to_uint8_clamp 257.0) 255i64

#[test]
def test_to_uint8_clamp_in_range : Bool :=
    I64.beq (cb_to_uint8_clamp 255.4) 255i64

#[test]
def test_to_uint8_clamp_tie_zero : Bool :=
    I64.beq (cb_to_uint8_clamp 0.5) 0i64

#[test]
def test_to_uint8_clamp_tie_one : Bool :=
    I64.beq (cb_to_uint8_clamp 1.5) 2i64

#[test]
def test_to_uint8_clamp_tie_two : Bool :=
    I64.beq (cb_to_uint8_clamp 2.5) 2i64

#[test]
def test_to_uint8_clamp_tie_three : Bool :=
    I64.beq (cb_to_uint8_clamp 3.5) 4i64

#[test]
def test_to_uint8_clamp_rounds_down : Bool :=
    I64.beq (cb_to_uint8_clamp 0.4) 0i64

#[test]
def test_to_uint8_clamp_rounds_up : Bool :=
    I64.beq (cb_to_uint8_clamp 0.6) 1i64
