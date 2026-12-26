/// The PNG image value and the decode/encode orchestration.
///
/// Decoding: parse the chunk grammar (`chunk.mo`, which validates every CRC),
/// verify the IHDR, concatenate the IDAT spans once, inflate (`zlib`),
/// reverse the row filters (`filter.mo`), and expand to RGBA8
/// (`color.mo`). Encoding: build filter-0 scanlines from the image, compress
/// with the stored-block zlib encoder, and write signature + IHDR + IDAT +
/// IEND, computing each chunk's CRC over its type+data bytes.
///
/// The image is RGBA8, row-major, in a `Shared (Buf U8)`. Reads clone a `Copy`
/// element out of the view (`Shared.read_with`); writes go through
/// `Shared.with_view` and clone the view into an owned handle that is threaded
/// through `Buf.set_u8_own`, because a write through a `Shared` view is
/// untypeable. Every public signature is unchanged.
use std::buf {Buf, Buf.get_u8, Buf.length, Buf.new_u8, Buf.set_u8_own}
use init::view {View}
use init::shared {Shared, Shared.with_view}
use std::io {IO.read_file_bytes, IO.write_file_bytes}
use std::path {Path}
use parsec::core {ParseError, ParseResult}
use parsec::input {Input, InputBytes}
use parsec::parser {Parser}
use zlib {
    crc32_range, crc32_table, inflate_into, zlib_compress_stored,
    buf_to_list, list_to_buf,
}
use lib::chunk {PngHeader, PngChunk, png_file}
use lib::filter {unfilter_all}
use lib::color {expand, png_header_ok, png_row_bytes, png_filter_bpp}

// ─── The image value ─────────────────────────────────────────────────

pub struct PngImage {
    width : I64,
    height : I64,
    pixels : Shared (Buf U8),
}

pub instance Copy PngImage {
    def copy (i : PngImage) : Pair PngImage PngImage := Pair.pair i i
}

pub struct PngPixel {
    r : U8,
    g : U8,
    b : U8,
    a : U8,
}

pub instance Copy PngPixel {
    def copy (p : PngPixel) : Pair PngPixel PngPixel := Pair.pair p p
}

pub def PngImage.width (i : PngImage) : I64 := i.width
pub def PngImage.height (i : PngImage) : I64 := i.height
pub def PngImage.pixels (i : PngImage) : Shared (Buf U8) := i.pixels

pub def PngImage.is_empty (i : PngImage) : Bool :=
    I64.lt i.width 1i64 || I64.lt i.height 1i64

pub def PngImage.of_parts (w : I64) (h : I64) (pixels : Shared (Buf U8)) : PngImage :=
    let i : PngImage := { width := w, height := h, pixels := pixels } in
    i

/// A zeroed (fully transparent) image.
pub def PngImage.new (w : I64) (h : I64) : IO PngImage := do {
    let ww : I64 := if I64.lt w 1i64 then 1i64 else w;
    let hh : I64 := if I64.lt h 1i64 then 1i64 else h;
    let b <- Buf.new_u8 (I64.mul (I64.mul ww hh) 4i64);
    IO.pure (PngImage.of_parts ww hh (Shared.of b))
}

/// The byte index of pixel `(x, y)`, clamped into the image.
pub def PngImage.index (i : PngImage) (x : I64) (y : I64) : I64 :=
    let cx : I64 := if I64.lt x 0i64 then 0i64
        else if I64.gt x (I64.sub i.width 1i64) then I64.sub i.width 1i64 else x in
    let cy : I64 := if I64.lt y 0i64 then 0i64
        else if I64.gt y (I64.sub i.height 1i64) then I64.sub i.height 1i64 else y in
    I64.mul (I64.add (I64.mul cy i.width) cx) 4i64

pub def PngImage.pixel (i : PngImage) (x : I64) (y : I64) : PngPixel :=
    let at : I64 := PngImage.index i x y in
    let px : PngPixel := {
        r := Shared.read_with (fn pb => Buf.get_u8 pb at) i.pixels,
        g := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add at 1i64)) i.pixels,
        b := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add at 2i64)) i.pixels,
        a := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add at 3i64)) i.pixels,
    } in
    px

/// Write one pixel. The `Shared` handle is read once into an owned handle
/// (`Shared.read_with` hands the payload to the lambda), which the four writes
/// thread through `Buf.set_u8_own`; the writes land in the same buffer the
/// caller's handle views, so the public signature is unchanged.
/// Write one pixel. A `Shared` is read by handing out its VIEW
/// (`Shared.with_view`), never the payload as an owner: the four writes thread
/// the owned handle through `Buf.set_u8_own`, and they land in the same buffer
/// the caller's handle views, so the public signature is unchanged.
pub def PngImage.set_pixel (i : PngImage) (x : I64) (y : I64) (px : PngPixel) : IO Unit :=
    let at : I64 := PngImage.index i x y in
    Shared.with_view i.pixels (fn v => do {
        let b := View.clone v;
        let b1 := Buf.set_u8_own b at px.r;
        let b2 := Buf.set_u8_own b1 (I64.add at 1i64) px.g;
        let b3 := Buf.set_u8_own b2 (I64.add at 2i64) px.b;
        let b4 := Buf.set_u8_own b3 (I64.add at 3i64) px.a;
        IO.pure Unit.unit
    })

pub def PngImage.fill (i : PngImage) (px : PngPixel) : IO Unit :=
    Shared.with_view i.pixels (fn v =>
        fill_from (View.clone v) (I64.mul (I64.mul i.width i.height) 4i64) 0i64 px)

#[partial]
def fill_from (buf : Buf U8) (n : I64) (at : I64) (px : PngPixel) : IO Unit :=
    if I64.lt (I64.sub n 1i64) at
    then IO.pure Unit.unit
    else do {
        let b1 := Buf.set_u8_own buf at px.r;
        let b2 := Buf.set_u8_own b1 (I64.add at 1i64) px.g;
        let b3 := Buf.set_u8_own b2 (I64.add at 2i64) px.b;
        let b4 := Buf.set_u8_own b3 (I64.add at 3i64) px.a;
        fill_from b4 n (I64.add at 4i64) px
    }

// ─── Chunk-list wrapper ──────────────────────────────────────────────
//
// The decoder walks the chunk list several times (total IDAT size, copy IDAT,
// find PLTE, find tRNS). A bare `List PngChunk` is affine, so it cannot be
// used twice; a `Copy` wrapper is sound here because the list is immutable and
// a "copy" passes its pointer.

struct PngChunks {
    items : List PngChunk,
}

instance Copy PngChunks {
    def copy (c : PngChunks) : Pair PngChunks PngChunks := Pair.pair c c
}

def mk_chunks (items : List PngChunk) : PngChunks :=
    let c : PngChunks := { items := items } in c

// ─── Inspection ──────────────────────────────────────────────────────

pub def parse_error_message (e : ParseError) : String :=
    match e {
        ParseError.custom msg _ => msg,
        ParseError.tag expected _ => String.concat "expected " expected,
    }

def parse_error_text (e : ParseError) : String :=
    String.concat (parse_error_message e)
        (String.concat " at byte " (I64.to_string (ParseError.error_offset e)))

pub def inspect_buf (b : Shared (Buf U8)) : Result ParseError (Pair PngHeader (List PngChunk)) :=
    inspect (InputBytes.of_buf b)

/// Parse a PNG starting at the cursor's position, stopping at its end. This is
/// what makes a PNG embedded in a larger buffer (`InputBytes.at`) decode correctly.
pub def inspect (input : InputBytes) : Result ParseError (Pair PngHeader (List PngChunk)) :=
    match Parser.run_p (png_file input.b crc32_table) input {
        ParseResult.success _ out => Result.ok out,
        ParseResult.fail e => Result.err e,
    }

// ─── Decode ──────────────────────────────────────────────────────────

/// Sum the IDAT payload lengths.
#[terminating]
def idat_total (cs : PngChunks) (acc : I64) : I64 :=
    match cs.items {
        List.empty => acc,
        List.cons c rest => idat_total_one c (mk_chunks rest) acc,
    }

#[terminating]
def idat_total_one (c : PngChunk) (rest : PngChunks) (acc : I64) : I64 :=
    if String.beq c.kind "IDAT"
    then idat_total rest (I64.add acc (Input.input_len c.data))
    else idat_total rest acc

/// Copy every IDAT payload, in order, into `dst` starting at `at`. The owned
/// destination handle threads through the walk and comes back, so the caller
/// wraps it in `Shared.of` once at the end.
#[terminating]
def copy_idat (cs : PngChunks) (src : Shared (Buf U8)) (dst : Buf U8) (at : I64)
    : IO (Buf U8) :=
    match cs.items {
        List.empty => IO.pure dst,
        List.cons c rest => copy_idat_one c (mk_chunks rest) src dst at,
    }

#[terminating]
def copy_idat_one (c : PngChunk) (rest : PngChunks) (src : Shared (Buf U8))
    (dst : Buf U8) (at : I64) : IO (Buf U8) :=
    if String.beq c.kind "IDAT"
    then do {
        let n : I64 := Input.input_len c.data;
        let dst2 <- copy_span c.data src dst at 0i64 n;
        copy_idat rest src dst2 (I64.add at n)
    }
    else copy_idat rest src dst at

#[partial]
def copy_span (span : InputBytes) (src : Shared (Buf U8)) (dst : Buf U8) (dst_at : I64)
    (i : I64) (n : I64) : IO (Buf U8) :=
    if I64.lt (I64.sub n 1i64) i
    then IO.pure dst
    else do {
        let b : U8 := Shared.read_with (fn sb => Buf.get_u8 sb (I64.add (Input.input_offset span) i)) src;
        let dst2 := Buf.set_u8_own dst (I64.add dst_at i) b;
        copy_span span src dst2 dst_at (I64.add i 1i64) n
    }

/// The first chunk of `kind`'s data span.
#[terminating]
def find_chunk (cs : PngChunks) (kind : String) : Option InputBytes :=
    match cs.items {
        List.empty => Option.none,
        List.cons c rest => find_chunk_one c (mk_chunks rest) kind,
    }

#[terminating]
def find_chunk_one (c : PngChunk) (rest : PngChunks) (kind : String) : Option InputBytes :=
    if String.beq c.kind kind then Option.some c.data else find_chunk rest kind

def known_kind (kind : String) : Bool :=
    String.beq kind "IHDR" || String.beq kind "PLTE" || String.beq kind "IDAT"
        || String.beq kind "IEND"

/// A critical chunk is one whose first letter is uppercase; the four known
/// ones are accepted, any other critical chunk is a hard error.
def critical_unknown (kind : String) : Bool :=
    match String.get kind 0i64 {
        Option.some b =>
            let ch : I64 := U8.to_i64 b in
            let upper : Bool := Bool.and (I64.gt ch 64i64) (I64.lt ch 91i64) in
            if upper then Bool.not (known_kind kind) else false,
        Option.none => false,
    }

#[terminating]
def unknown_critical (cs : PngChunks) : Option String :=
    match cs.items {
        List.empty => Option.none,
        List.cons c rest => unknown_critical_one c (mk_chunks rest),
    }

#[terminating]
def unknown_critical_one (c : PngChunk) (rest : PngChunks) : Option String :=
    if critical_unknown c.kind then Option.some c.kind else unknown_critical rest

def chunk_present (cs : PngChunks) (kind : String) : Bool :=
    match find_chunk cs kind {
        Option.some _ => true,
        Option.none => false,
    }

def decode_checked (b : Shared (Buf U8)) (h : PngHeader) (cs : PngChunks)
    : IO (Result String PngImage) :=
    match unknown_critical cs {
        Option.some kind => IO.pure (Result.err (String.concat "unknown critical chunk " kind)),
        Option.none => decode_header_ok b h cs,
    }

def decode_header_ok (b : Shared (Buf U8)) (h : PngHeader) (cs : PngChunks)
    : IO (Result String PngImage) :=
    match png_header_ok h {
        Result.err e => IO.pure (Result.err e),
        Result.ok _ => decode_plte b h cs,
    }

def decode_plte (b : Shared (Buf U8)) (h : PngHeader) (cs : PngChunks)
    : IO (Result String PngImage) :=
    if Bool.and (I64.beq h.color_type 3i64) (Bool.not (chunk_present cs "PLTE"))
    then IO.pure (Result.err "palette PNG is missing PLTE")
    else decode_interlace b h cs

def decode_interlace (b : Shared (Buf U8)) (h : PngHeader) (cs : PngChunks)
    : IO (Result String PngImage) :=
    if Bool.not (I64.beq h.interlace_method 0i64)
    then IO.pure (Result.err "interlaced PNG (Adam7) is not supported yet; non-interlaced only")
    else decode_dims b h cs

def decode_dims (b : Shared (Buf U8)) (h : PngHeader) (cs : PngChunks)
    : IO (Result String PngImage) :=
    if I64.lt h.width 1i64 || I64.lt h.height 1i64
    then IO.pure (Result.err "PNG has a zero dimension")
    else if I64.gt (I64.mul h.width h.height) 100000000i64
    then IO.pure (Result.err "PNG image is larger than 100 million pixels")
    else decode_pixels b h cs

def decode_pixels (b : Shared (Buf U8)) (h : PngHeader) (cs : PngChunks)
    : IO (Result String PngImage) := do {
    let total : I64 := idat_total cs 0i64;
    let row_bytes : I64 := png_row_bytes h;
    let raw_size : I64 := I64.mul h.height (I64.add row_bytes 1i64);
    if I64.lt total 1i64
    then IO.pure (Result.err "PNG has no IDAT data")
    else if I64.gt total (I64.add (I64.mul raw_size 2i64) 65536i64)
    then IO.pure (Result.err "PNG IDAT is implausibly large for its dimensions")
    else do {
        let idat_b <- Buf.new_u8 total;
        let idat <- copy_idat cs b idat_b 0i64;
        let bpp : I64 := png_filter_bpp h;
        decode_unfilter (Shared.of idat) total h cs row_bytes bpp
    }
}

def inflate_raw (idat : Shared (Buf U8)) (total : I64) (raw_size : I64)
    : IO (Result String (Shared (Buf U8))) := do {
    let raw_b <- Buf.new_u8 raw_size;
    let raw : Shared (Buf U8) := Shared.of raw_b;
    let r <- inflate_into idat total raw raw_size;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok _ => IO.pure (Result.ok raw),
    }
}

def after_inflate (raw : Shared (Buf U8)) (h : PngHeader) (cs : PngChunks)
    (row_bytes : I64) (bpp : I64) : IO (Result String PngImage) := do {
    let u <- unfilter_all raw h.height row_bytes bpp;
    match u {
        Result.err e => IO.pure (Result.err e),
        Result.ok _ => decode_expand raw h cs,
    }
}

def decode_unfilter (idat : Shared (Buf U8)) (total : I64) (h : PngHeader) (cs : PngChunks)
    (row_bytes : I64) (bpp : I64) : IO (Result String PngImage) := do {
    let raw_size : I64 := I64.mul h.height (I64.add row_bytes 1i64);
    let r <- inflate_raw idat total raw_size;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok raw => after_inflate raw h cs row_bytes bpp,
    }
}

def decode_expand (raw : Shared (Buf U8)) (h : PngHeader) (cs : PngChunks)
    : IO (Result String PngImage) := do {
    let plte : Option InputBytes := find_chunk cs "PLTE";
    let trns : Option InputBytes := find_chunk cs "tRNS";
    let r <- expand raw h plte trns;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok pixels => IO.pure (Result.ok (PngImage.of_parts h.width h.height pixels)),
    }
}

def decode_parsed (b : Shared (Buf U8)) (pair : Pair PngHeader (List PngChunk))
    : IO (Result String PngImage) :=
    match pair {
        Pair.pair h chunks => decode_checked b h (mk_chunks chunks),
    }

pub def decode_buf (b : Shared (Buf U8)) : IO (Result String PngImage) :=
    match inspect_buf b {
        Result.err e => IO.pure (Result.err (parse_error_text e)),
        Result.ok pair => decode_parsed b pair,
    }

pub def decode (input : InputBytes) : IO (Result String PngImage) :=
    match inspect input {
        Result.err e => IO.pure (Result.err (parse_error_text e)),
        Result.ok pair => decode_parsed input.b pair,
    }

pub def decode_bytes (xs : List U8) : IO (Result String PngImage) := do {
    let b <- list_to_buf xs;
    decode_buf b
}

pub def decode_file (path : Path) : IO (Result String PngImage) := do {
    let read <- IO.read_file_bytes path;
    match read {
        Result.err e => IO.pure (Result.err (String.concat "reading file: " e.message)),
        Result.ok xs => decode_bytes xs,
    }
}

// ─── Encode ──────────────────────────────────────────────────────────

def byte_of (v : I64) : U8 := U32.to_u8 (I64.to_u32 v)

/// Single-byte write through a `Shared` handle: the handle hands out its VIEW
/// (`Shared.with_view`), the view is cloned to the owned buffer, and the write
/// lands in the buffer the caller's handle views.
def write_u8 (out : Shared (Buf U8)) (at : I64) (v : U8) : IO Unit :=
    Shared.with_view out (fn view => do {
        let b := View.clone view;
        let _b2 := Buf.set_u8_own b at v;
        IO.pure Unit.unit
    })

def write_be32 (out : Shared (Buf U8)) (at : I64) (v : I64) : IO Unit :=
    Shared.with_view out (fn view => do {
        let b := View.clone view;
        let b1 := Buf.set_u8_own b at (byte_of (I64.and (I64.shr v 24i64) 0xFFi64));
        let b2 := Buf.set_u8_own b1 (I64.add at 1i64)
            (byte_of (I64.and (I64.shr v 16i64) 0xFFi64));
        let b3 := Buf.set_u8_own b2 (I64.add at 2i64)
            (byte_of (I64.and (I64.shr v 8i64) 0xFFi64));
        let b4 := Buf.set_u8_own b3 (I64.add at 3i64) (byte_of (I64.and v 0xFFi64));
        IO.pure Unit.unit
    })

def write_tag (out : Shared (Buf U8)) (at : I64) (a : U8) (b : U8) (c : U8) (d : U8) : IO Unit :=
    Shared.with_view out (fn view => do {
        let ob := View.clone view;
        let o1 := Buf.set_u8_own ob at a;
        let o2 := Buf.set_u8_own o1 (I64.add at 1i64) b;
        let o3 := Buf.set_u8_own o2 (I64.add at 2i64) c;
        let o4 := Buf.set_u8_own o3 (I64.add at 3i64) d;
        IO.pure Unit.unit
    })

def write_sig (out : Shared (Buf U8)) : IO Unit := do {
    let _ <- write_tag out 0i64 0x89u8 0x50u8 0x4Eu8 0x47u8;
    write_tag out 4i64 0x0Du8 0x0Au8 0x1Au8 0x0Au8
}

#[partial]
def copy_buf (src : Shared (Buf U8)) (dst : Shared (Buf U8)) (dst_at : I64) (n : I64)
    (i : I64) : IO Unit :=
    Shared.with_view dst (fn v => copy_buf_go src (View.clone v) dst_at n i)

#[partial]
def copy_buf_go (src : Shared (Buf U8)) (dst : Buf U8) (dst_at : I64) (n : I64)
    (i : I64) : IO Unit :=
    if I64.lt (I64.sub n 1i64) i
    then IO.pure Unit.unit
    else do {
        let b : U8 := Shared.read_with (fn sb => Buf.get_u8 sb i) src;
        let dst2 := Buf.set_u8_own dst (I64.add dst_at i) b;
        copy_buf_go src dst2 dst_at n (I64.add i 1i64)
    }

/// Write filter-0 scanlines: each row is a 0 byte then the row's RGBA bytes.
#[partial]
def write_rows (raw : Shared (Buf U8)) (pixels : Shared (Buf U8)) (w : I64) (h : I64)
    (row : I64) : IO Unit :=
    Shared.with_view raw (fn v => write_rows_go (View.clone v) pixels w h row)

#[partial]
def write_rows_go (raw : Buf U8) (pixels : Shared (Buf U8)) (w : I64) (h : I64)
    (row : I64) : IO Unit :=
    if I64.lt (I64.sub h 1i64) row
    then IO.pure Unit.unit
    else do {
        let stride : I64 := I64.add (I64.mul w 4i64) 1i64;
        let at : I64 := I64.mul row stride;
        let raw2 := Buf.set_u8_own raw at 0u8;
        let raw3 <- write_row_go raw2 pixels (I64.mul w 4i64) (I64.mul (I64.mul row w) 4i64)
            (I64.add at 1i64) 0i64;
        write_rows_go raw3 pixels w h (I64.add row 1i64)
    }

#[partial]
def write_row_go (raw : Buf U8) (pixels : Shared (Buf U8)) (n : I64) (src_at : I64)
    (dst_at : I64) (i : I64) : IO (Buf U8) :=
    if I64.lt (I64.sub n 1i64) i
    then IO.pure raw
    else do {
        let b : U8 := Shared.read_with (fn pb => Buf.get_u8 pb (I64.add src_at i)) pixels;
        let raw2 := Buf.set_u8_own raw (I64.add dst_at i) b;
        write_row_go raw2 pixels n src_at dst_at (I64.add i 1i64)
    }

def encode_chunks (img : PngImage) (z : Shared (Buf U8)) (zlen : I64)
    : IO (Result String (Shared (Buf U8))) := do {
    let total : I64 := I64.add 57i64 zlen;
    let out_b <- Buf.new_u8 total;
    let out : Shared (Buf U8) := Shared.of out_b;
    let _ <- write_sig out;
    let _ <- write_be32 out 8i64 13i64;
    let _ <- write_tag out 12i64 0x49u8 0x48u8 0x44u8 0x52u8;
    let _ <- write_be32 out 16i64 img.width;
    let _ <- write_be32 out 20i64 img.height;
    let _ <- write_u8 out 24i64 8u8;
    let _ <- write_u8 out 25i64 6u8;
    let _ <- write_u8 out 26i64 0u8;
    let _ <- write_u8 out 27i64 0u8;
    let _ <- write_u8 out 28i64 0u8;
    let ihdr_crc : U32 := crc32_range out 12i64 29i64;
    let _ <- write_be32 out 29i64 (U32.to_i64 ihdr_crc);
    let _ <- write_be32 out 33i64 zlen;
    let _ <- write_tag out 37i64 0x49u8 0x44u8 0x41u8 0x54u8;
    let _ <- copy_buf z out 41i64 zlen 0i64;
    let idat_crc_at : I64 := I64.add 41i64 zlen;
    let idat_crc : U32 := crc32_range out 37i64 idat_crc_at;
    let _ <- write_be32 out idat_crc_at (U32.to_i64 idat_crc);
    let iend_len_at : I64 := I64.add 45i64 zlen;
    let _ <- write_be32 out iend_len_at 0i64;
    let iend_type_at : I64 := I64.add 49i64 zlen;
    let _ <- write_tag out iend_type_at 0x49u8 0x45u8 0x4Eu8 0x44u8;
    let iend_crc_at : I64 := I64.add 53i64 zlen;
    let iend_crc : U32 := crc32_range out iend_type_at iend_crc_at;
    let _ <- write_be32 out iend_crc_at (U32.to_i64 iend_crc);
    IO.pure (Result.ok out)
}

def encode_go (img : PngImage) : IO (Result String (Shared (Buf U8))) := do {
    let raw_size : I64 := I64.mul img.height (I64.add (I64.mul img.width 4i64) 1i64);
    let raw_b <- Buf.new_u8 raw_size;
    let raw : Shared (Buf U8) := Shared.of raw_b;
    let _ <- write_rows raw img.pixels img.width img.height 0i64;
    let z <- zlib_compress_stored raw raw_size;
    let zlen : I64 := Shared.read_with (fn b => Buf.length b) z;
    encode_chunks img z zlen
}

pub def encode_buf (img : PngImage) : IO (Result String (Shared (Buf U8))) :=
    if I64.lt img.width 1i64 || I64.lt img.height 1i64
    then IO.pure (Result.err "cannot encode an empty image")
    else if Bool.not (I64.beq (Shared.read_with (fn b => Buf.length b) img.pixels)
        (I64.mul (I64.mul img.width img.height) 4i64))
    then IO.pure (Result.err "pixel buffer size does not match the image extent")
    else encode_go img

pub def encode_bytes (img : PngImage) : IO (Result String (List U8)) := do {
    let r <- encode_buf img;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok z => do {
            let xs <- buf_to_list z;
            IO.pure (Result.ok xs)
        },
    }
}

pub def encode_file (img : PngImage) (path : Path) : IO (Result String Unit) := do {
    let r <- encode_bytes img;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok xs => do {
            let w <- IO.write_file_bytes path xs;
            match w {
                Result.err e => IO.pure (Result.err (String.concat "writing file: " e.message)),
                Result.ok _ => IO.pure (Result.ok Unit.unit),
            }
        },
    }
}
