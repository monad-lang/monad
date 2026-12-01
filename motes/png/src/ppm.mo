/// RGBA8 -> P6 PPM, for looking at a decoded PNG (and for a golden a reviewer
/// can diff). The alpha channel is DROPPED and the colour is composited over
/// white, the same choice `canopy_raster/src/ppm.mo` makes: PPM has no alpha,
/// and compositing makes an anti-aliased/translucent pixel look like it does on
/// a white page rather than writing meaningless RGB.
use std::io {IO.write_file_bytes}
use std::path {Path}
use lib::png {PngImage, PngPixel, PngImage.width, PngImage.height, PngImage.pixel}

pub def ppm_header (w : I64) (h : I64) : String :=
    String.concat "P6\n"
        (String.concat (I64.to_string w)
            (String.concat " " (String.concat (I64.to_string h) "\n255\n")))

def one_channel (v : I64) (a : F64) (keep : F64) : U8 :=
    let out : F64 := I64.to_f64 v * a + 255.0 * keep in
    let rounded : F64 := F64.round out in
    if F64.gt 0.0 rounded
    then 0u8
    else if F64.gt rounded 255.0
    then 255u8
    else U32.to_u8 (I64.to_u32 (F64.to_i64 rounded))

/// Prepend one pixel's RGB (composited over white) to the reversed
/// accumulator. The channels go in REVERSE (b, g, r) because the whole list is
/// reversed once at the end; that restores r, g, b per pixel.
def prepend_px (acc : List U8) (px : PngPixel) : List U8 :=
    let a : F64 := I64.to_f64 (U8.to_i64 px.a) / 255.0 in
    let keep : F64 := 1.0 - a in
    let r : U8 := one_channel (U8.to_i64 px.r) a keep in
    let g : U8 := one_channel (U8.to_i64 px.g) a keep in
    let b : U8 := one_channel (U8.to_i64 px.b) a keep in
    List.cons b (List.cons g (List.cons r acc))

#[partial]
def body_rev (img : PngImage) (n : I64) (i : I64) (acc : List U8) : List U8 :=
    if I64.lt (I64.sub n 1i64) i
    then acc
    else
        let x : I64 := I64.mod i img.width in
        let y : I64 := I64.div i img.width in
        let px : PngPixel := PngImage.pixel img x y in
        body_rev img n (I64.add i 1i64) (prepend_px acc px)

/// The image as a complete P6 PPM.
pub def ppm_bytes (img : PngImage) : List U8 :=
    let w : I64 := PngImage.width img in
    let h : I64 := PngImage.height img in
    let n : I64 := I64.mul w h in
    List.append (String.to_list (ppm_header w h))
        (List.reverse (body_rev img n 0i64 List.empty))

pub def write_ppm (img : PngImage) (path : Path) : IO (Result String Unit) := do {
    let r <- IO.write_file_bytes path (ppm_bytes img);
    match r {
        Result.err e => IO.pure (Result.err (String.concat "writing PPM: " e.message)),
        Result.ok _ => IO.pure (Result.ok Unit.unit),
    }
}
