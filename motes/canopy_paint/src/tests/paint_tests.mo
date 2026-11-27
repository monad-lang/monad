// `canopy_paint`'s tests: the drawing vocabulary, pinned.
//
// Small on purpose. The interesting behaviour is a `Color`'s byte conversion (the
// one place a fractional design value becomes something a frame buffer can hold)
// and `PathCmd`'s introspection, which a renderer's own tests will lean on. Both are
// exact-value checks, so no tolerance knob is needed.
use canopy_layout {Point}
use lib::paths {PathCmd, PathCmd.end_point, PathCmd.is_segment, PathCmd.point_count}
use lib::color {
    Color, Color.beq, Color.black, Color.grey, Color.mix, Color.rgb, Color.to_bytes,
    Color.transparent, Color.white, Color.with_alpha,
    ColorBytes, ColorBytes.beq,
}

// ═══ Helpers ═══

def p (x : F64) (y : F64) : Point :=
    let q : Point := { x := x, y := y } in q

def at (c : Color) (x : F64) (y : F64) : Bool :=
    Bool.and (F64.beq c.r x) (Bool.and (F64.beq c.g y) (Bool.and (F64.beq c.b y) (F64.beq c.a 1.0)))

// ═══ 1. Colour construction ═══

#[test]
def test_rgb_divides_by_255 : Bool :=
    let c : Color := Color.rgb 255i64 128i64 0i64 in
    Bool.and (F64.beq c.r 1.0) (Bool.and (F64.beq c.a 1.0) (F64.beq c.b 0.0))

#[test]
def test_grey_is_its_own_shorthand : Bool :=
    Color.beq (Color.grey 96i64) (Color.rgb 96i64 96i64 96i64)

#[test]
def test_black_white_and_transparent_are_the_three_defaults : Bool :=
    let clear : Color := Color.transparent in
    Bool.and (at Color.black 0.0 0.0)
        (Bool.and (at Color.white 1.0 1.0) (F64.beq clear.a 0.0))

#[test]
def test_with_alpha_changes_only_the_alpha : Bool :=
    let base : Color := Color.rgb 10i64 20i64 30i64 in
    let c : Color := Color.with_alpha base 0.25 in
    Bool.and (F64.beq c.a 0.25) (F64.beq c.r base.r)

// ═══ 2. Mixing ═══

#[test]
def test_mix_at_zero_is_the_first_colour : Bool :=
    Color.beq (Color.mix Color.black Color.white 0.0) Color.black

#[test]
def test_mix_at_one_is_the_second_colour : Bool :=
    Color.beq (Color.mix Color.black Color.white 1.0) Color.white

#[test]
def test_mix_at_a_half_is_the_midpoint : Bool :=
    let c : Color := Color.mix Color.black Color.white 0.5 in
    Bool.and (F64.beq c.r 0.5) (Bool.and (F64.beq c.g 0.5) (F64.beq c.b 0.5))

#[test]
def test_mix_moves_alpha_too : Bool :=
    // A disabled widget fades toward the background, alpha included; a mix that left
    // alpha alone would make the fade invisible over a transparent parent.
    let c : Color := Color.mix (Color.with_alpha Color.black 1.0) (Color.with_alpha Color.black 0.0) 0.5 in
    F64.beq c.a 0.5

// ═══ 3. Bytes, the rasterizer's boundary ═══

#[test]
def test_black_and_white_convert_to_the_extremes : Bool :=
    Bool.and (ColorBytes.beq (Color.to_bytes Color.black) (bytes 0u8 0u8 0u8 255u8))
        (ColorBytes.beq (Color.to_bytes Color.white) (bytes 255u8 255u8 255u8 255u8))

#[test]
def test_a_round_trip_through_bytes_is_exact : Bool :=
    // Every byte value must come back unchanged: `rgb v v v` then `to_bytes` is the
    // identity, which pins both the /255 and the *255 together.
    Bool.and (ColorBytes.beq (Color.to_bytes (Color.rgb 17i64 17i64 17i64)) (bytes 17u8 17u8 17u8 255u8))
        (ColorBytes.beq (Color.to_bytes (Color.rgb 200i64 200i64 200i64)) (bytes 200u8 200u8 200u8 255u8))

#[test]
def test_conversion_rounds_rather_than_truncating : Bool :=
    // 0.5 * 255 = 127.5, which rounds to 128. Truncating would give 127 and every
    // mid-tone a step darker than the theme stated.
    let c : Color := { r := 0.5, g := 0.5, b := 0.5, a := 1.0 } in
    ColorBytes.beq (Color.to_bytes c) (bytes 128u8 128u8 128u8 255u8)

#[test]
def test_conversion_clamps_out_of_range_channels : Bool :=
    // A mix with a theme's overshoot can exceed 1.0 in the last bit; a byte must
    // saturate rather than wrap.
    let high : Color := { r := 1.0001, g := 1.0001, b := 1.0001, a := 1.0001 } in
    let low : Color := { r := 0.0 - 0.0001, g := 0.0 - 0.0001, b := 0.0 - 0.0001, a := 0.0 - 0.0001 } in
    Bool.and (ColorBytes.beq (Color.to_bytes high) (bytes 255u8 255u8 255u8 255u8))
        (ColorBytes.beq (Color.to_bytes low) (bytes 0u8 0u8 0u8 0u8))

/// A `ColorBytes` from four components.
def bytes (r : U8) (g : U8) (b : U8) (a : U8) : ColorBytes :=
    let v : ColorBytes := { r := r, g := g, b := b, a := a } in v

// ═══ 4. Path commands ═══

#[test]
def test_a_segment_command_is_a_segment : Bool :=
    Bool.and (PathCmd.is_segment (PathCmd.line_to (p 1.0 2.0)))
        (Bool.and (PathCmd.is_segment (PathCmd.quad_to (p 0.0 0.0) (p 1.0 1.0)))
            (PathCmd.is_segment (PathCmd.cubic_to (p 0.0 0.0) (p 1.0 1.0) (p 2.0 2.0))))

#[test]
def test_move_and_close_are_not_segments : Bool :=
    // A renderer that emitted a segment for a `move_to` would draw a line from the
    // previous contour's end, which is the classic "stray line across the glyph" bug.
    Bool.and (Bool.not (PathCmd.is_segment (PathCmd.move_to (p 0.0 0.0))))
        (Bool.not (PathCmd.is_segment PathCmd.close))

#[test]
def test_end_point_reports_the_final_point_only : Bool :=
    match PathCmd.end_point (PathCmd.cubic_to (p 0.0 0.0) (p 1.0 1.0) (p 2.0 3.0)) {
        Option.some q => point_is q 2.0 3.0,
        Option.none => false,
    }

/// Whether `q` is `(x, y)`. A def rather than an inline comparison because reading
/// two fields of one binder is a second use, and the test file has no `Copy Point`.
def point_is (q : Point) (x : F64) (y : F64) : Bool :=
    Bool.and (F64.beq q.x x) (F64.beq q.y y)

#[test]
def test_close_has_no_end_point : Bool :=
    match PathCmd.end_point PathCmd.close {
        Option.some q => false,
        Option.none => true,
    }

#[test]
def test_point_count_includes_control_points : Bool :=
    Bool.and (I64.beq (PathCmd.point_count (PathCmd.move_to (p 0.0 0.0))) 1i64)
        (Bool.and (I64.beq (PathCmd.point_count (PathCmd.quad_to (p 0.0 0.0) (p 1.0 1.0))) 2i64)
            (Bool.and (I64.beq (PathCmd.point_count (PathCmd.cubic_to (p 0.0 0.0) (p 1.0 1.0) (p 2.0 2.0))) 3i64)
                (I64.beq (PathCmd.point_count PathCmd.close) 0i64)))
