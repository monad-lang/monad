/// P6 PPM bytes, for a golden.
///
/// PPM, not PNG, because the gate has to compare pixels and a PPM is the format
/// with nothing between the pixels and the bytes: a 4-byte header, then RGB
/// triples. No compression, no checksum, no library -- so a golden PPM can be
/// written by the renderer and diffed by `cmp`, and a failing golden shows the
/// reviewer exactly which pixels differ.
///
/// The alpha channel is DROPPED and the colour is composited over white instead,
/// because PPM has no alpha. That is a real choice: compositing over white makes an
/// anti-aliased edge visible as a lighter tint (which is what a screenshot looks
/// like), where writing the straight colour would put a fully transparent pixel's
/// meaningless RGB into the file.
use std::io {IO.write_file}
use std::path {Path}
use lib::buffer {Canvas, Canvas.width, Canvas.height, Canvas.pixel}
use canopy_paint {ColorBytes}

/// The P6 header: magic, dimensions, maximum value.
pub def header (width : I64) (height : I64) : String :=
    String.concat "P6\n"
        (String.concat (I64.to_string width)
            (String.concat " " (String.concat (I64.to_string height) "\n255\n")))

/// The canvas as a P6 byte list: the header, then a row-major RGB triple per pixel,
/// each composited over white.
pub def to_ppm_bytes (c : Canvas) : List U8 :=
    let w : I64 := Canvas.width c in
    let h : I64 := Canvas.height c in
    List.append (string_bytes (header w h)) (body c 0i64 0i64 w h)

/// Every row's bytes, top to bottom.
#[terminating]
def body (c : Canvas) (y : I64) (x : I64) (w : I64) (h : I64) : List U8 :=
    if I64.lt (I64.sub h 1i64) y
    then List.empty
    else
        let row : List U8 := row_bytes c y 0i64 w in
        List.append row (body c (I64.add y 1i64) x w h)

/// One row's RGB triples.
#[terminating]
def row_bytes (c : Canvas) (y : I64) (x : I64) (w : I64) : List U8 :=
    if I64.lt (I64.sub w 1i64) x
    then List.empty
    else
        let px : ColorBytes := Canvas.pixel c x y in
        List.append (pixel_bytes px) (row_bytes c y (I64.add x 1i64) w)

/// One pixel's three bytes, composited over white.
///
/// `out = src * a + 255 * (1 - a)`, rounded. At `a = 1` this is the source colour
/// exactly, so an opaque golden is unaffected by the white background.
pub def pixel_bytes (px : ColorBytes) : List U8 :=
    let a : F64 := I64.to_f64 (U8.to_i64 px.a) / 255.0 in
    let keep : F64 := 1.0 - a in
    List.cons (over_white (U8.to_i64 px.r) a keep)
        (List.cons (over_white (U8.to_i64 px.g) a keep)
            (List.cons (over_white (U8.to_i64 px.b) a keep) List.empty))

/// One channel composited over white.
pub def over_white (v : I64) (a : F64) (keep : F64) : U8 :=
    let out : F64 := I64.to_f64 v * a + 255.0 * keep in
    let rounded : F64 := F64.round out in
    if F64.gt 0.0 rounded
    then 0u8
    else if F64.gt rounded 255.0
    then 255u8
    else U32.to_u8 (I64.to_u32 (F64.to_i64 rounded))

/// A string's UTF-8 bytes.
#[terminating]
def string_bytes (s : String) : List U8 :=
    string_bytes_from s 0i64

#[terminating]
def string_bytes_from (s : String) (i : I64) : List U8 :=
    if I64.lt (I64.sub (String.length s) 1i64) i
    then List.empty
    else
        match String.get s i {
            Option.some b => List.cons b (string_bytes_from s (I64.add i 1i64)),
            Option.none => List.empty,
        }

/// Write the canvas to `path` as a P6 PPM. The BYTES are written, not a string: a
/// PPM's payload is not text, and any encoding step (UTF-8 validation, a Latin-1
/// widening) would either mangle a byte above 0x7F or fail outright.
pub def write_ppm (c : Canvas) (path : Path) : IO Unit := do {
    let r <- IO.write_file_bytes path (to_ppm_bytes c);
    match r {
        Result.ok _ => IO.pure Unit.unit,
        Result.err _ => IO.pure Unit.unit,
    }
}
