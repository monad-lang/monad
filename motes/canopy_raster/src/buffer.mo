/// The canvas: an RGBA8 frame buffer plus the rectangle it addresses.
///
/// The buffer is `std`'s `Buf U8`, `width * height * 4` bytes, laid out row-major
/// with no padding between rows. A pixel's index is `(y * width + x) * 4`, and the
/// four bytes are red, green, blue and alpha in that order -- the same layout a
/// PPM writer and a `<canvas>`'s `ImageData` both want, so no conversion sits
/// between the renderer and either consumer.
///
/// ## Straight alpha, not premultiplied
///
/// The plan says premultiplied; this is straight, and the difference is recorded
/// here rather than smoothed over. Premultiplied is faster to blend (one multiply
/// less per channel) but it makes the BUFFER unrepresentable for a caller:
/// `to_ppm` would have to divide by alpha, a fully transparent pixel's colour
/// would be lost, and `Raster.pixel` would answer a colour nobody wrote. Since
/// the plan's own gate is "golden PPMs" and `Canvas.pixel` is what a test asserts
/// on, a buffer whose bytes ARE the colour is the shape that makes those two
/// checks mean something. Blending does the multiply, once, per touched pixel.
///
/// ## The read/write asymmetry
///
/// A pixel read goes through `Shared (Buf U8)` (the buffer is copied into every
/// pixel, which a rasterizer does constantly). A pixel WRITE cannot go through
/// the `Shared` view -- no view-accepting `Buf` setter exists -- so a write
/// reads the payload out with `Shared.read_with` and threads the owned handle
/// through `Buf.set_u8_own`; the writes land in the same buffer the caller's
/// handle views. That is why every drawing function in this mote keeps taking a
/// `Shared (Buf U8)`: the public signatures are unchanged and the owned handle
/// lives only inside the writing call.
use init::view {View, View.clone}
use std::buf {Buf}
use std::array {Array}
use canopy_layout {Point, Rect}
use canopy_paint {Color, Color.to_bytes, ColorBytes}

/// A frame buffer of `width * height` pixels.
///
/// `buf` is the bytes; `width`/`height` are the surface's extent. The extent is
/// carried alongside rather than derived from `Buf.length`, because a caller that
/// resized the buffer would otherwise silently reinterpret its rows.
pub struct Canvas {
    buf : Shared (Buf U8),
    width : I64,
    height : I64,
}

/// A canvas of `width * height` transparent pixels.
pub def Canvas.new (width : I64) (height : I64) : IO Canvas := do {
    let w : I64 := if I64.lt width 1i64 then 1i64 else width;
    let h : I64 := if I64.lt height 1i64 then 1i64 else height;
    let b <- Buf.new_u8 (I64.mul (I64.mul w h) 4i64);
    return (mk_canvas (Shared.of b) w h)
}

/// Wrap an existing buffer, which must already be `width * height * 4` bytes.
pub def mk_canvas (buf : Shared (Buf U8)) (width : I64) (height : I64) : Canvas :=
    let c : Canvas := { buf := buf, width := width, height := height } in c

/// The canvas's pixel width.
pub def Canvas.width (c : Canvas) : I64 := c.width

/// The canvas's pixel height.
pub def Canvas.height (c : Canvas) : I64 := c.height

/// The canvas's surface as a `Rect` at the origin, for a caller that wants to
/// hand it to `canopy_layout` or to a clip.
pub def Canvas.area (c : Canvas) : Rect :=
    let r : Rect := { x := 0.0, y := 0.0, width := I64.to_f64 c.width, height := I64.to_f64 c.height } in r

/// The backing buffer, for a shell that has to hand the pixels to a texture or a
/// `<canvas>`.
pub def Canvas.buffer (c : Canvas) : Shared (Buf U8) := c.buf

// ═══ Pixels ═══

/// The byte index of pixel `(x, y)`, clamped into the surface. A negative or
/// out-of-range coordinate reads the nearest edge pixel rather than a byte inside
/// a neighbouring row -- `Buf`'s own accessors clamp an index, but clamping X and
/// Y separately is what keeps `(x, y)` from sliding into the wrong row.
pub def Canvas.index (c : Canvas) (x : I64) (y : I64) : I64 :=
    let cx : I64 := clamp_i64 x 0i64 (I64.sub c.width 1i64) in
    let cy : I64 := clamp_i64 y 0i64 (I64.sub c.height 1i64) in
    I64.mul (I64.add (I64.mul cy c.width) cx) 4i64

/// `v` clamped into `[lo, hi]`.
pub def clamp_i64 (v : I64) (lo : I64) (hi : I64) : I64 :=
    if I64.lt v lo then lo else if I64.lt hi v then hi else v

/// The colour of pixel `(x, y)` as the bytes stored there. Reads through `Shared`,
/// so this is cheap enough to assert on per pixel in a golden.
pub def Canvas.pixel (c : Canvas) (x : I64) (y : I64) : ColorBytes :=
    let i : I64 := Canvas.index c x y in
    let r : U8 := Shared.read_with (fn pb => Buf.get_u8 pb i) c.buf in
    let g : U8 := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add i 1i64)) c.buf in
    let b : U8 := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add i 2i64)) c.buf in
    let a : U8 := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add i 3i64)) c.buf in
    let px : ColorBytes := { r := r, g := g, b := b, a := a } in
    px

/// Store `px` at `(x, y)` outright, with no blending.
pub def Canvas.set_pixel (c : Canvas) (x : I64) (y : I64) (px : ColorBytes) : IO Unit :=
    let i : I64 := Canvas.index c x y in
    Shared.with_view c.buf (fn __view => do {
        let b1 := Buf.set_u8_own (View.clone __view) i px.r;
        let b2 := Buf.set_u8_own b1 (I64.add i 1i64) px.g;
        let b3 := Buf.set_u8_own b2 (I64.add i 2i64) px.b;
        let b4 := Buf.set_u8_own b3 (I64.add i 3i64) px.a;
        IO.pure Unit.unit
    })

/// Composite `c` over the pixel at `(x, y)` with coverage `cov` in `[0, 1]`.
///
/// This is the one blend the whole renderer uses. `cov` multiplies the source
/// alpha, which is how anti-aliasing enters: a path's per-pixel coverage IS the
/// alpha of the colour being drawn there, so a half-covered edge pixel is the
/// colour blended at half strength.
///
/// Src-over with straight alpha: `out = src * a + dst * (1 - a)`, and the
/// destination alpha accumulates as `a + dst_a * (1 - a)` so painting onto a
/// transparent canvas eventually reaches opaque. A fully covered opaque source
/// overwrites, which is the case the rect fast path takes -- and it takes it
/// without calling this at all.
pub def Canvas.blend (c : Canvas) (x : I64) (y : I64) (px : ColorBytes) (cov : F64) : IO Unit :=
    let i : I64 := Canvas.index c x y in
    let sa : F64 := (I64.to_f64 (U8.to_i64 px.a) / 255.0) * cov in
    if F64.gt 0.0 sa
    then IO.pure Unit.unit
    else if F64.gt sa 0.999999
    then Canvas.set_pixel c x y px
    else Shared.with_view c.buf (fn __view => do {
        let dr : I64 := U8.to_i64 (Buf.get_u8 (View.clone __view) i);
        let dg : I64 := U8.to_i64 (Buf.get_u8 (View.clone __view) (I64.add i 1i64));
        let db : I64 := U8.to_i64 (Buf.get_u8 (View.clone __view) (I64.add i 2i64));
        let da : I64 := U8.to_i64 (Buf.get_u8 (View.clone __view) (I64.add i 3i64));
        let keep : F64 := 1.0 - sa;
        let r : U8 := mix_channel (I64.to_f64 (U8.to_i64 px.r)) dr sa keep;
        let g : U8 := mix_channel (I64.to_f64 (U8.to_i64 px.g)) dg sa keep;
        let bb : U8 := mix_channel (I64.to_f64 (U8.to_i64 px.b)) db sa keep;
        let a : U8 := mix_alpha da sa keep;
        let b1 := Buf.set_u8_own (View.clone __view) i r;
        let b2 := Buf.set_u8_own b1 (I64.add i 1i64) g;
        let b3 := Buf.set_u8_own b2 (I64.add i 2i64) bb;
        let b4 := Buf.set_u8_own b3 (I64.add i 3i64) a;
        IO.pure Unit.unit
    })

/// One blended colour channel: `src * a + dst * (1 - a)`, rounded and clamped.
pub def mix_channel (src : F64) (dst : I64) (a : F64) (keep : F64) : U8 :=
    let v : F64 := src * a + I64.to_f64 dst * keep in
    channel_byte v

/// The destination alpha after a source with alpha `a` is composited over it.
pub def mix_alpha (dst_a : I64) (a : F64) (keep : F64) : U8 :=
    let v : F64 := a * 255.0 + I64.to_f64 dst_a * keep in
    channel_byte v

/// A `[0, 255]` float as a byte, rounded and clamped. Truncating would darken
/// every blended pixel by up to one step per composite, which a golden over two
/// overlapping shapes shows immediately.
pub def channel_byte (v : F64) : U8 :=
    let rounded : F64 := F64.round v in
    if F64.gt 0.0 rounded
    then 0u8
    else if F64.gt rounded 255.0
    then 255u8
    else U32.to_u8 (I64.to_u32 (F64.to_i64 rounded))

// ═══ Clear and fill ═══

/// Every pixel set to `col`, opacity included. The one whole-surface operation,
/// and the first thing a frame does.
pub def Canvas.clear (c : Canvas) (col : Color) : IO Unit :=
    let px : ColorBytes := Color.to_bytes col in
    Canvas.fill_pixels c 0i64 0i64 c.width c.height px

/// Fill the whole-pixel region `[x0, x1) × [y0, y1)` with `px`, overwriting.
///
/// One filled row template, then one `Buf.copy_into` per row: a native memmove
/// per row instead of four `set_u8` calls per pixel. That matters because a
/// frame clears its whole surface and paints every box, and the per-pixel path
/// was measured at ~5.7 s for one 720x560 widget frame -- the window appeared
/// only after its own 2.5 s budget had run out.
///
/// The region must already be clipped to the canvas. A region with no pixels
/// fills nothing, so an empty or inverted rect is a no-op.
pub def Canvas.fill_pixels (c : Canvas) (x0 : I64) (y0 : I64) (x1 : I64) (y1 : I64)
    (px : ColorBytes) : IO Unit :=
    let w : I64 := I64.sub x1 x0 in
    if Bool.or (I64.lt w 1i64) (I64.lt (I64.sub y1 y0) 1i64)
    then IO.pure Unit.unit
    else do {
        let row_bytes : I64 := I64.mul w 4i64;
        let template <- Buf.new_u8 row_bytes;
        let ts <- fill_bytes template row_bytes px 0i64;
        copy_rows c (Shared.of ts) x0 y0 y1
    }

/// `n` bytes of `px` from byte 0 -- one row's worth for `fill_pixels`' template.
/// Threads the owned handle and answers it, so the caller wraps it in `Shared.of`
/// once for `copy_rows`.
#[terminating]
def fill_bytes (s : Buf U8) (n : I64) (px : ColorBytes) (i : I64) : IO (Buf U8) :=
    if I64.lt (I64.sub n 4i64) i
    then IO.pure s
    else do {
        let s1 := Buf.set_u8_own s i px.r;
        let s2 := Buf.set_u8_own s1 (I64.add i 1i64) px.g;
        let s3 := Buf.set_u8_own s2 (I64.add i 2i64) px.b;
        let s4 := Buf.set_u8_own s3 (I64.add i 3i64) px.a;
        fill_bytes s4 n px (I64.add i 4i64)
    }

/// Copy the filled template row into `[x0, x0 + w)` of every row in `[y0, y1)`.
///
/// The copy length is the template's own `Buf.length`, and `copy_into` clamps to
/// what the destination has left, so the final row cannot overrun the surface.
/// `Buf.copy_into` consumes both handles, so each row re-reads them out of their
/// `Shared` cells.
#[terminating]
def copy_rows (c : Canvas) (ts : Shared (Buf U8)) (x0 : I64) (y : I64) (y1 : I64) : IO Unit :=
    if I64.lt (I64.sub y1 1i64) y
    then IO.pure Unit.unit
    else do {
        let off : I64 := I64.mul (I64.add (I64.mul y c.width) x0) 4i64;
        // TWO VIEWS, TWO CLONES, ONE COPY. `Buf.copy_into` consumes both handles,
        // so each is pulled out of its own view with `View.clone` (`Buf U8` is
        // `Copy`). Neither view can be turned into the other, so the reads nest.
        let _ <- Shared.with_view c.buf (fn dv =>
            Shared.with_view ts (fn sv =>
                Buf.copy_into (View.clone dv) off (View.clone sv)));
        copy_rows c ts x0 (I64.add y 1i64) y1
    }

/// Fill `r` with `col`, clipped to the surface. Every pixel in the rect is
/// OVERWRITTEN (not blended), which is what a damage repaint wants: the region is
/// about to be redrawn from scratch.
pub def Canvas.clear_rect (c : Canvas) (r : Rect) (col : Color) : IO Unit :=
    let px : ColorBytes := Color.to_bytes col in
    let x0 : I64 := clamp_i64 (F64.to_i64 (F64.floor r.x)) 0i64 c.width in
    let y0 : I64 := clamp_i64 (F64.to_i64 (F64.floor r.y)) 0i64 c.height in
    let x1 : I64 := clamp_i64 (F64.to_i64 (F64.floor (r.x + r.width))) 0i64 c.width in
    let y1 : I64 := clamp_i64 (F64.to_i64 (F64.floor (r.y + r.height))) 0i64 c.height in
    Canvas.fill_pixels c x0 y0 x1 y1 px

/// Copy `src` into `dst` over the rect `at`. A blit, not a blend: used by the
/// shell to present a damage rect, and by the golden writer.
pub def Canvas.blit (dst : Canvas) (src : Canvas) (at : Rect) : IO Unit :=
    blit_rows dst src (F64.to_i64 at.x) (F64.to_i64 at.y) (F64.to_i64 at.width)
        (F64.to_i64 at.height) 0i64

#[terminating]
def blit_rows (dst : Canvas) (src : Canvas) (x : I64) (y : I64) (w : I64) (h : I64) (row : I64)
    : IO Unit :=
    if I64.lt (I64.sub h 1i64) row
    then IO.pure Unit.unit
    else do {
        let _ <- blit_row dst src x (I64.add y row) w 0i64;
        blit_rows dst src x y w h (I64.add row 1i64)
    }

#[terminating]
def blit_row (dst : Canvas) (src : Canvas) (x : I64) (y : I64) (w : I64) (col : I64) : IO Unit :=
    if I64.lt (I64.sub w 1i64) col
    then IO.pure Unit.unit
    else do {
        let px : ColorBytes := Canvas.pixel src (I64.add x col) y;
        let _ <- Canvas.set_pixel dst (I64.add x col) y px;
        blit_row dst src x y w (I64.add col 1i64)
    }
