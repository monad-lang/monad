/// Decoded images: the pixels a `Primitive.image` refers to, and the two
/// decoders that produce them.
///
/// ## Why decoding lives in the rasterizer's mote
///
/// `Primitive.image` carries an `I64` handle, not pixels, because a display list is
/// a pure value that gets copied, diffed and compared: putting a pixel block inside
/// one would make `damage` compare megabytes per entry. So the pixels live in a
/// store the RENDERER owns, and the handle is an index into it. That store is here
/// rather than in `canopy` because `canopy` has no notion of a pixel at all.
///
/// ## Two formats, both trivially decodable
///
/// **PPM (P6)** because `canopy_raster` already WRITES it for goldens, so a test
/// fixture round-trips through the same code that produces a golden. **QOI**
/// because it is the smallest useful compressed format that needs no external
/// library: 14 bytes of header, four opcodes, 20 lines of decoder. PNG would need
/// zlib and inflate; JPEG would need a DCT and a Huffman table. A GUI library that
/// can draw a screenshot and an icon is what Phase 6 promised, not a general
/// image codec, and a real codec belongs behind an FFI mote (the plan's Phase 9).
///
/// A decoder answers `Result String Image`, where the message names what was wrong
/// in the file rather than where in this module -- an author with a broken PNG wants
/// to read "not a QOI file", not "assertion failed at byte 12".
///
/// ## Straight alpha, like the canvas
///
/// `Image.pixels` is `width * height * 4` bytes of R G B A, the same layout
/// `Canvas` uses, so a blit is a copy rather than a swizzle. PPM has no alpha and
/// decodes to fully opaque; QOI's alpha channel passes through.
use std::buf {Buf}
use canopy_layout {Rect}
use canopy_paint {Color, Color.to_bytes, ColorBytes}
use lib::buffer {
    Canvas, Canvas.blend, Canvas.height, Canvas.index, Canvas.set_pixel, Canvas.width,
    channel_byte,
}

/// A decoded image: its extent and its RGBA bytes, row-major with no padding.
pub struct Image {
    width : I64,
    height : I64,
    pixels : Shared (Buf U8),
}

/// `Image` IS `Copy`: the pixels are behind a `Shared` handle, so a "copy" passes two
/// words rather than the buffer. The instance is required rather than convenient --
/// `blit_image` reads the extent and then the pixels, which the affine rule counts as
/// two uses of one binder.
pub instance Copy Image {
    def copy (i : Image) : Pair Image Image := Pair.pair i i
}

pub def Image.width (i : Image) : I64 := i.width
pub def Image.height (i : Image) : I64 := i.height
pub def Image.pixels (i : Image) : Shared (Buf U8) := i.pixels

/// An image from its parts. The buffer must already be `width * height * 4` bytes.
pub def Image.of_parts (width : I64) (height : I64) (pixels : Shared (Buf U8)) : Image :=
    let i : Image := { width := width, height := height, pixels := pixels } in i

/// Whether an image has any pixels at all. A decoder that rejected a file answers
/// `Result.err`, so this only guards against a zero-extent header.
pub def Image.is_empty (i : Image) : Bool :=
    I64.lt i.width 1i64 || I64.lt i.height 1i64

// ═══ Pixel addressing ═══

/// The byte index of pixel `(x, y)`, clamped into the image the way `Canvas.index`
/// clamps into a canvas.
pub def Image.index (i : Image) (x : I64) (y : I64) : I64 :=
    let cx : I64 := clamp_i x 0i64 (I64.sub i.width 1i64) in
    let cy : I64 := clamp_i y 0i64 (I64.sub i.height 1i64) in
    I64.mul (I64.add (I64.mul cy i.width) cx) 4i64

/// `v` clamped into `[lo, hi]`.
pub def clamp_i (v : I64) (lo : I64) (hi : I64) : I64 :=
    if I64.lt v lo then lo else if I64.lt hi v then hi else v

/// The colour of pixel `(x, y)`.
pub def Image.pixel (i : Image) (x : I64) (y : I64) : ColorBytes :=
    let at : I64 := Image.index i x y in
    let r : U8 := Shared.read_with (fn pb => Buf.get_u8 pb at) i.pixels in
    let g : U8 := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add at 1i64)) i.pixels in
    let b : U8 := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add at 2i64)) i.pixels in
    let a : U8 := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add at 3i64)) i.pixels in
    let px : ColorBytes := { r := r, g := g, b := b, a := a } in
    px

// ═══ The store ═══
//
// Handles start at 1 so `0` can mean "no image", which is what a `Primitive.image`
// built by a view that has not loaded its file yet carries. A shell that never
// registers anything draws the placeholder `canopy_raster` already had.

/// A store of images, indexed by handle.
///
/// An association list rather than a `Buf`: a UI has a handful of images, the lookup
/// happens once per `Primitive.image` per frame, and a list needs no allocation
/// policy. A shell with a thousand thumbnails would want a real array, which is the
/// measurement this note exists to invite.
pub struct ImageStore {
    items : List (Pair I64 Image),
    next : I64,
}

/// `ImageStore` is `Copy`: two `(I64, Image)` pairs deep is a list of handles.
pub instance Copy ImageStore {
    def copy (s : ImageStore) : Pair ImageStore ImageStore := Pair.pair s s
}

/// An empty store. Its first handle is 1.
pub def ImageStore.empty : ImageStore :=
    let items : List (Pair I64 Image) := List.empty in
    let s : ImageStore := { items := items, next := 1i64 } in s

/// `s` with `img` registered under a fresh handle, and that handle.
pub def ImageStore.add (s : ImageStore) (img : Image) : Pair I64 ImageStore :=
    let handle : I64 := s.next in
    let items : List (Pair I64 Image) := List.cons (Pair.pair handle img) s.items in
    let s2 : ImageStore := { items := items, next := I64.add handle 1i64 } in
    Pair.pair handle s2

/// The image registered under `handle`, if any.
#[terminating]
pub def ImageStore.find (s : ImageStore) (handle : I64) : Option Image :=
    match s.items {
        List.empty => Option.none,
        List.cons p rest =>
            match p {
                Pair.pair k v =>
                    if I64.beq k handle then Option.some v else ImageStore.find (tail_store rest) handle,
            },
    }

/// A store from its items, for the recursion above (a def cannot build a struct
/// literal in a `List.cons` argument position on both hosts).
def tail_store (items : List (Pair I64 Image)) : ImageStore :=
    let s : ImageStore := { items := items, next := 0i64 } in s

// ═══ Blitting ═══

/// `canvas` with `img` drawn into the rect `at`, scaled to fit.
///
/// Nearest-neighbour, deliberately: a bilinear filter is a second pass over the
/// destination with four source reads each, and an icon at its natural size -- the
/// overwhelmingly common case -- resamples nothing at all under nearest-neighbour
/// while still paying for the filter. A UI that scales photos wants a mip chain and
/// a filtered sampler, which is Phase 8's GPU work.
///
/// The source coordinate is computed from the DESTINATION pixel's centre, so scaling
/// up an image by an integer factor repeats each source pixel evenly rather than
/// biasing the whole image half a pixel left.
pub def blit_image (canvas : Canvas) (img : Image) (at : Rect) : IO Unit :=
    let dw : I64 := F64.to_i64 (F64.floor at.width) in
    let dh : I64 := F64.to_i64 (F64.floor at.height) in
    if I64.lt dw 1i64 || I64.lt dh 1i64
    then IO.pure Unit.unit
    else if Image.is_empty img
    then IO.pure Unit.unit
    else blit_rows canvas img at dw dh 0i64

#[terminating]
def blit_rows (canvas : Canvas) (img : Image) (at : Rect) (dw : I64) (dh : I64) (row : I64)
    : IO Unit :=
    if I64.lt (I64.sub dh 1i64) row
    then IO.pure Unit.unit
    else do {
        let _ <- blit_row canvas img at dw dh row 0i64;
        blit_rows canvas img at dw dh (I64.add row 1i64)
    }

#[terminating]
def blit_row (canvas : Canvas) (img : Image) (at : Rect) (dw : I64) (dh : I64) (row : I64)
    (col : I64) : IO Unit :=
    if I64.lt (I64.sub dw 1i64) col
    then IO.pure Unit.unit
    else do {
        let _ <- blit_pixel canvas img at dw dh row col;
        blit_row canvas img at dw dh row (I64.add col 1i64)
    }

/// One destination pixel: the source pixel under it, composited.
///
/// A BLEND rather than a write, because a QOI or PNG may carry transparency and a
/// straight write would put a transparent image's meaningless RGB on the canvas.
/// A fully opaque source takes `Canvas.blend`'s `set_pixel` fast path, so an opaque
/// PPM costs what a copy costs.
def blit_pixel (canvas : Canvas) (img : Image) (at : Rect) (dw : I64) (dh : I64)
    (row : I64) (col : I64) : IO Unit :=
    let sx : I64 := source_coord col dw (Image.width img) in
    let sy : I64 := source_coord row dh (Image.height img) in
    let px : ColorBytes := Image.pixel img sx sy in
    let dx : I64 := I64.add (F64.to_i64 (F64.floor at.x)) col in
    let dy : I64 := I64.add (F64.to_i64 (F64.floor at.y)) row in
    Canvas.blend canvas dx dy px 1.0

/// The source coordinate for destination index `d` of `dest_n` samples from
/// `src_n` source pixels.
///
/// `(d + 0.5) * src / dest`, truncated: the destination pixel's CENTRE projected
/// into the source, which is what keeps an upscale symmetric.
pub def source_coord (d : I64) (dest_n : I64) (src_n : I64) : I64 :=
    if I64.lt dest_n 1i64
    then 0i64
    else
        let centre : F64 := I64.to_f64 d + 0.5 in
        let ratio : F64 := I64.to_f64 src_n / I64.to_f64 dest_n in
        clamp_i (F64.to_i64 (F64.floor (centre * ratio))) 0i64 (I64.sub src_n 1i64)

/// A solid-colour image, which is what a test fixture and a placeholder want.
pub def solid (w : I64) (h : I64) (c : Color) : IO Image := do {
    let n : I64 := I64.mul (I64.mul (clamp_i w 1i64 100000i64) (clamp_i h 1i64 100000i64)) 4i64;
    let b <- Buf.new_u8 n;
    let px : ColorBytes := Color.to_bytes c;
    let filled <- fill_image b n px 0i64;
    IO.pure (Image.of_parts w h (Shared.of filled))
}

/// Threads the owned handle and answers it, so `solid` wraps it in `Shared.of`
/// once for `Image.of_parts`.
#[terminating]
def fill_image (b : Buf U8) (n : I64) (px : ColorBytes) (i : I64) : IO (Buf U8) :=
    if I64.lt (I64.sub n 4i64) i
    then IO.pure b
    else do {
        let b1 := Buf.set_u8_own b i px.r;
        let b2 := Buf.set_u8_own b1 (I64.add i 1i64) px.g;
        let b3 := Buf.set_u8_own b2 (I64.add i 2i64) px.b;
        let b4 := Buf.set_u8_own b3 (I64.add i 3i64) px.a;
        fill_image b4 n px (I64.add i 4i64)
    }
