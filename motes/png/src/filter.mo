/// Reverse the five PNG row filters (0 None, 1 Sub, 2 Up, 3 Average,
/// 4 Paeth), in place on the inflated scanline buffer.
///
/// The buffer is `height` records of `[filter_byte][row_bytes payload]`. Rows
/// are reconstructed top to bottom, so a row's "up" and "upper-left" bytes are
/// already the reconstructed values; within a row, "left" is the reconstructed
/// byte `bpp` positions earlier. All arithmetic is modulo 256.
///
/// Encoding always uses filter 0 (`png.mo` writes it), so there is no forward
/// filter here.
use init::view {View, View.clone}
use std::buf {Buf, Buf.get_u8, Buf.set_u8_own}

/// The Paeth predictor of `(a, b, c) = (left, above, upper-left)`.
pub def paeth (a : I64) (b : I64) (c : I64) : I64 :=
    let p : I64 := I64.sub (I64.add a b) c in
    let pa : I64 := I64.abs (I64.sub p a) in
    let pb : I64 := I64.abs (I64.sub p b) in
    let pc : I64 := I64.abs (I64.sub p c) in
    if Bool.and (Bool.not (I64.gt pa pb)) (Bool.not (I64.gt pa pc))
    then a
    else if Bool.not (I64.gt pb pc)
    then b
    else c

/// The predictor for filter `ft`; `ft` is assumed to be 0..4.
def pred_for (ft : I64) (left : I64) (above : I64) (upleft : I64) : I64 :=
    if I64.beq ft 0i64
    then 0i64
    else if I64.beq ft 1i64
    then left
    else if I64.beq ft 2i64
    then above
    else if I64.beq ft 3i64
    then I64.div (I64.add left above) 2i64
    else paeth left above upleft

/// Unfilter every row of `buf` in place. `row_bytes` excludes the filter byte;
/// `bpp` is the PNG bytes-per-pixel (`max 1 (ceil(bits_per_pixel / 8))`).
///
/// The caller's `Shared` handle is read once into an owned handle
/// (`Shared.read_with` hands the payload to the lambda), which the loops thread
/// through `Buf.set_u8_own`; the writes land in the same buffer the caller's
/// handle views, so the public signature is unchanged.
pub def unfilter_all (buf : Shared (Buf U8)) (height : I64) (row_bytes : I64) (bpp : I64)
    : IO (Result String Unit) := do {
    let r <- Shared.with_view buf (fn v => unfilter_rows (View.clone v) height row_bytes bpp 0i64);
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok _ => IO.pure (Result.ok Unit.unit),
    }
}

#[partial]
def unfilter_rows (buf : Buf U8) (height : I64) (row_bytes : I64) (bpp : I64)
    (y : I64) : IO (Result String (Buf U8)) :=
    let buf2 := buf in
    if I64.lt (I64.sub height 1i64) y
    then IO.pure (Result.ok buf2)
    else
        let base : I64 := I64.mul y (I64.add row_bytes 1i64) in
        let ft : I64 := U8.to_i64 (Buf.get_u8 buf2 base) in
        if I64.lt 4i64 ft
        then IO.pure (Result.err "invalid PNG filter type")
        else do {
            let r <- unfilter_row buf2 y base ft row_bytes bpp 0i64;
            match r {
                Result.err e => IO.pure (Result.err e),
                Result.ok buf3 => unfilter_rows buf3 height row_bytes bpp (I64.add y 1i64),
            }
        }

#[partial]
def unfilter_row (buf : Buf U8) (y : I64) (base : I64) (ft : I64)
    (row_bytes : I64) (bpp : I64) (x : I64) : IO (Result String (Buf U8)) :=
    let buf2 := buf in
    if I64.lt (I64.sub row_bytes 1i64) x
    then IO.pure (Result.ok buf2)
    else do {
        let idx : I64 := I64.add base (I64.add x 1i64);
        let stride : I64 := I64.add row_bytes 1i64;
        let raw : I64 := U8.to_i64 (Buf.get_u8 buf2 idx);
        let has_left : Bool := I64.lt (I64.sub bpp 1i64) x;
        let has_up : Bool := I64.lt 0i64 y;
        let left : I64 := if has_left then U8.to_i64 (Buf.get_u8 buf2 (I64.sub idx bpp)) else 0i64;
        let up_idx : I64 := I64.sub idx stride;
        let above : I64 := if has_up then U8.to_i64 (Buf.get_u8 buf2 up_idx) else 0i64;
        let upleft : I64 :=
            if Bool.and has_up has_left then U8.to_i64 (Buf.get_u8 buf2 (I64.sub up_idx bpp)) else 0i64;
        let pred : I64 := pred_for ft left above upleft;
        let outb : U8 := U32.to_u8 (I64.to_u32 (I64.add raw pred));
        let buf3 := Buf.set_u8_own buf2 idx outb;
        unfilter_row buf3 y base ft row_bytes bpp (I64.add x 1i64)
    }
