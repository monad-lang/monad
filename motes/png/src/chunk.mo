/// The PNG container grammar: the 8-byte signature, IHDR, and the chunk
/// stream, over `parsec`'s binary `InputBytes` cursor.
///
/// Every chunk's CRC is validated as it is read (`crc32_range` from the `zlib`
/// mote over the contiguous `[type, data)` bytes). A chunk's `data` is a
/// zero-copy `InputBytes` span, so IDATs and PLTE/tRNS are not copied until the
/// decoder actually needs them.
///
/// `chunks` stops at IEND; `png_file` then requires end of input, so trailing
/// bytes are a parse error. The result pairs the IHDR with every chunk.
use std::array {Array}
use std::buf {Buf}
use parsec::core {ParseResult, parse_error_at}
use parsec::input {Input, InputBytes}
use parsec::parser {Parser}
use parsec::binary {byte, be32, take_bytes, bytes_tag, require, eof}
use zlib {crc32_range, crc32_table}

/// The 13 IHDR fields. `compression_method`/`filter_method`/`interlace_method`
/// are spelled out rather than shortened: `compression` and `filter` read
/// fine but `interlace` would shadow nothing useful, and the long names keep
/// the wire fields unambiguous.
pub struct PngHeader {
    width : I64,
    height : I64,
    bit_depth : I64,
    color_type : I64,
    compression_method : I64,
    filter_method : I64,
    interlace_method : I64,
}

pub instance Copy PngHeader {
    def copy (h : PngHeader) : Pair PngHeader PngHeader := Pair.pair h h
}

/// One chunk: its 4-character type, declared data length, zero-copy data
/// span, and the CRC that was checked. `kind` is a `String` because it is
/// always four printable ASCII bytes.
pub struct PngChunk {
    kind : String,
    length : I64,
    data : InputBytes,
    crc : U32,
}

pub instance Copy PngChunk {
    def copy (c : PngChunk) : Pair PngChunk PngChunk := Pair.pair c c
}

/// `\x89PNG\r\n\x1a\n`.
pub def png_signature : Parser InputBytes Unit :=
    bytes_tag [0x89u8, 0x50u8, 0x4Eu8, 0x47u8, 0x0Du8, 0x0Au8, 0x1Au8, 0x0Au8]

/// The 13 bytes of an IHDR payload. `eof` makes an over- or short-length
/// IHDR a parse error rather than silently reading a prefix.
pub def ihdr_data : Parser InputBytes PngHeader := do {
    let width <- be32;
    let height <- be32;
    let bd_b <- byte;
    let ct_b <- byte;
    let cm_b <- byte;
    let fm_b <- byte;
    let im_b <- byte;
    let _ <- eof;
    let bd : I64 := U8.to_i64 bd_b;
    let ct : I64 := U8.to_i64 ct_b;
    let cm : I64 := U8.to_i64 cm_b;
    let fm : I64 := U8.to_i64 fm_b;
    let im : I64 := U8.to_i64 im_b;
    let h : PngHeader := {
        width := width, height := height, bit_depth := bd, color_type := ct,
        compression_method := cm, filter_method := fm, interlace_method := im,
    };
    return h
}

/// An ASCII letter (`A-Z` or `a-z`).
def is_ascii_letter (b : U8) : Bool :=
    let v : I64 := U8.to_i64 b in
    Bool.or (Bool.and (I64.gt v 64i64) (I64.lt v 91i64))
        (Bool.and (I64.gt v 96i64) (I64.lt v 123i64))

def is_letter_at (s : InputBytes) (i : I64) : Bool :=
    match Input.input_byte_at i s {
        Option.some b => is_ascii_letter b,
        Option.none => false,
    }

/// The PNG spec requires a chunk's 4-byte type to be ASCII letters; the
/// critical/ancillary bit is the first byte's case, so a non-letter type is
/// malformed rather than ancillary.
def type_ok (s : InputBytes) : Bool :=
    Bool.and (is_letter_at s 0i64)
        (Bool.and (is_letter_at s 1i64)
            (Bool.and (is_letter_at s 2i64) (is_letter_at s 3i64)))

/// One chunk. `buf` is the whole input buffer, so the CRC is computed over
/// `[type, data)` without reaching into the `InputBytes` cursor's fields.
pub def chunk (buf : Shared (Buf U8)) (table : Array U32) : Parser InputBytes PngChunk := do {
    let length <- be32;
    let _ <- require (I64.lt length 2147483648i64) "chunk length is too large";
    let type_span <- take_bytes 4i64;
    let _ <- require (type_ok type_span) "chunk type is not four ASCII letters";
    let data <- take_bytes length;
    let crc_i <- be32;
    let kind : String := Input.input_text 4i64 type_span;
    let start : I64 := Input.input_offset type_span;
    let finish : I64 := I64.add (Input.input_offset data) (Input.input_len data);
    let computed : U32 := crc32_range buf start finish;
    let _ <- require (U32.beq computed (I64.to_u32 crc_i))
        (String.concat "bad CRC in chunk " kind);
    let c : PngChunk := {
        kind := kind, length := length, data := data, crc := I64.to_u32 crc_i,
    };
    return c
}

/// The chunk that tells `chunks_decide` whether to stop.
#[terminating]
def chunks_decide (buf : Shared (Buf U8)) (table : Array U32) (rem : InputBytes) (c : PngChunk)
    : ParseResult InputBytes (Pair (List PngChunk) Bool) :=
    if String.beq c.kind "IEND"
    then ParseResult.success rem (Pair.pair (List.cons c List.empty) true)
    else chunks_after buf table rem c

/// Prepend `c` to whatever the next chunk produced.
#[terminating]
def chunks_after (buf : Shared (Buf U8)) (table : Array U32) (rem : InputBytes) (c : PngChunk)
    : ParseResult InputBytes (Pair (List PngChunk) Bool) :=
    match chunks buf table rem {
        ParseResult.fail e => ParseResult.fail e,
        ParseResult.success rem2 p =>
            match p {
                Pair.pair rest seen =>
                    ParseResult.success rem2 (Pair.pair (List.cons c rest) seen),
            },
    }

/// Read chunks until IEND. The `Bool` says IEND was seen (a stream that ends
/// without one is caught by `png_file`).
#[terminating]
def chunks (buf : Shared (Buf U8)) (table : Array U32) (s : InputBytes)
    : ParseResult InputBytes (Pair (List PngChunk) Bool) :=
    match Parser.run_p (chunk buf table) s {
        ParseResult.fail e => ParseResult.fail e,
        ParseResult.success rem c => chunks_decide buf table rem c,
    }

def fail_at {A : Type} (msg : String) (s : InputBytes) : ParseResult InputBytes A :=
    ParseResult.fail (parse_error_at msg s)

def fail_parser {A : Type} (msg : String) : Parser InputBytes A :=
    Parser.of_fn (fail_at msg)

def attach_ihdr_run (c : PngChunk) (rest : List PngChunk) (s : InputBytes)
    : ParseResult InputBytes (Pair PngHeader (List PngChunk)) :=
    let r : ParseResult InputBytes PngHeader := Parser.run_p ihdr_data c.data in
    match r {
        ParseResult.fail e => ParseResult.fail e,
        ParseResult.success _ h =>
            let out : Pair PngHeader (List PngChunk) := Pair.pair h (List.cons c rest) in
            ParseResult.success s out,
    }

def attach_ihdr (c : PngChunk) (rest : List PngChunk)
    : Parser InputBytes (Pair PngHeader (List PngChunk)) :=
    Parser.of_fn (attach_ihdr_run c rest)

def attach_header (cs : List PngChunk) : Parser InputBytes (Pair PngHeader (List PngChunk)) :=
    match cs {
        List.empty => fail_parser "missing IHDR chunk",
        List.cons c rest =>
            if String.beq c.kind "IHDR"
            then attach_ihdr c rest
            else fail_parser "first chunk is not IHDR",
    }

def finish_chunks (p : Pair (List PngChunk) Bool)
    : Parser InputBytes (Pair PngHeader (List PngChunk)) :=
    match p {
        Pair.pair cs seen =>
            if seen
            then attach_header cs
            else fail_parser "missing IEND chunk",
    }

/// A whole PNG file: signature, IHDR, chunks, and end of input.
pub def png_file (buf : Shared (Buf U8)) (table : Array U32)
    : Parser InputBytes (Pair PngHeader (List PngChunk)) := do {
    let _ <- png_signature;
    let parsed <- Parser.of_fn (chunks buf table);
    let _ <- eof;
    let out <- finish_chunks parsed;
    return out
}

/// The table the grammar validates CRCs with.
pub def png_crc_table : Array U32 := crc32_table
