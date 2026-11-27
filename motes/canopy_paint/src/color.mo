/// Colour, in the unit square.
///
/// Fractional rather than byte-valued because a theme derives its tints by
/// MIXING (a hover state is the base colour lerped toward white), and a
/// renderer's blending wants the fraction anyway. Converting to bytes happens
/// once, at the rasterizer's own boundary, so no rounding decision leaks into a
/// layout or a widget style.
///
/// The alpha channel is NOT premultiplied. That is the form a theme and an app
/// author think in (`Color.rgb 255 0 0` with alpha 0.5 is still red), and a
/// rasterizer that needs premultiplied bytes does it in one pass at the point of
/// blending -- the same reason `canopy_raster` converts on write rather than
/// carrying bytes through the pipeline.
pub struct Color {
    r : F64,
    g : F64,
    b : F64,
    a : F64,
}

/// `Color` is a value: four immutable floats, so duplicating the struct lets no
/// one observe a change through one view. The instance is what lets `mix` read its
/// two arguments and what lets `with_alpha` update one field.
pub instance Copy Color {
    def copy (c : Color) : Pair Color Color := Pair.pair c c
}

/// An opaque colour from 0-255 components, the way CSS and a design tool spell
/// one. `Color.rgb 255 0 0` is red.
pub def Color.rgb (r : I64) (g : I64) (b : I64) : Color :=
    { r := I64.to_f64 r / 255.0,
        g := I64.to_f64 g / 255.0,
        b := I64.to_f64 b / 255.0,
        a := 1.0 }

/// Grey at byte level `v`: shorthand for the common `rgb v v v`.
pub def Color.grey (v : I64) : Color := Color.rgb v v v

/// Black, white and full transparency: the three a widget's default style needs
/// before a theme is applied.
pub def Color.black : Color := Color.rgb 0i64 0i64 0i64
pub def Color.white : Color := Color.rgb 255i64 255i64 255i64
pub def Color.transparent : Color := { r := 0.0, g := 0.0, b := 0.0, a := 0.0 }

/// The same colour at a different opacity, for a `disabled` or hover tint.
pub def Color.with_alpha (c : Color) (a : F64) : Color := { c with a := a }

/// `a` and `b` mixed by `t` in `[0, 1]`, component by component (alpha included).
/// The one operation a theme needs: a pressed button is its base colour mixed
/// toward black, a disabled one toward the background.
pub def Color.mix (a : Color) (b : Color) (t : F64) : Color :=
    { r := a.r + (b.r - a.r) * t,
        g := a.g + (b.g - a.g) * t,
        b := a.b + (b.b - a.b) * t,
        a := a.a + (b.a - a.a) * t }

/// `(r, g, b, a)` as bytes, ROUNDED rather than truncated and clamped to
/// `[0, 255]`. This is the rasterizer's boundary: a colour's fractional value is
/// a design decision, but a byte is what a frame buffer holds, and truncating
/// would make every mid-grey a step darker than the theme said.
pub def Color.to_bytes (c : Color) : ColorBytes :=
    { r := channel c.r, g := channel c.g, b := channel c.b, a := channel c.a }

/// A colour as four bytes, ready to write into an RGBA8 frame buffer.
pub struct ColorBytes {
    r : U8,
    g : U8,
    b : U8,
    a : U8,
}

/// One channel in `[0, 255]`: scaled, rounded, clamped. The clamp is not
/// cosmetic -- a theme's mix can overshoot slightly at `t = 1` through floating
/// point, and `U8` conversion of `-0.0001` would wrap to 0 anyway but of `1.0001`
/// would overflow a byte.
def channel (v : F64) : U8 :=
    let scaled : F64 := v * 255.0 in
    let rounded : F64 := F64.round scaled in
    // `F64.lt` is private to `init`; `F64.gt` is the public comparison. The clamps
    // are written with it rather than with `0.0 - rounded` arithmetic, which would
    // read as a comparison in disguise.
    if F64.gt 0.0 rounded
    then 0u8
    else if F64.gt rounded 255.0
    then 255u8
    else U32.to_u8 (I64.to_u32 (F64.to_i64 rounded))

/// Whether two colours are the same value, component by component. Exact on
/// purpose: a damage diff compares what a widget STATED, so two colours that
/// differ in the last bit are two different statements and repainting is the
/// correct outcome.
pub def Color.beq (a : Color) (b : Color) : Bool :=
    Bool.and (F64.beq a.r b.r) (Bool.and (F64.beq a.g b.g) (Bool.and (F64.beq a.b b.b) (F64.beq a.a b.a)))

/// Four immutable bytes, so the same argument as `Color`'s instance.
pub instance Copy ColorBytes {
    def copy (c : ColorBytes) : Pair ColorBytes ColorBytes := Pair.pair c c
}

/// Whether two byte colours are the same.
pub def ColorBytes.beq (a : ColorBytes) (b : ColorBytes) : Bool :=
    Bool.and (U8.beq a.r b.r)
        (Bool.and (U8.beq a.g b.g) (Bool.and (U8.beq a.b b.b) (U8.beq a.a b.a)))
