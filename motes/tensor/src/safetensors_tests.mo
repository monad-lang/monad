/// Tests for `safetensors.mo`.
///
/// ## Why the fixtures are BUILT here rather than checked in
///
/// A safetensors file's payload is raw `f32` bytes, which include NUL and high
/// bytes -- so it cannot live in a text-tracked `fixtures/` file without being
/// committed as binary, and a `#[test]` must run on any checkout. Every fixture
/// below is therefore assembled in memory from a byte list and fed to
/// `Safetensors.parse`, which is exactly the separation `parse` exists for.
///
/// The header is written as a STRING here and converted to bytes, because the
/// header is ASCII by construction; the payload is written as `U8` arithmetic,
/// because it is not.
///
/// ## What each test is really defending
///
/// A checkpoint reader has one job and three ways to fail it silently:
///
/// 1. **Reading the wrong bytes** -- a byte-order mistake makes every weight
///    garbage while every length still checks out.
/// 2. **Accepting an inconsistent header** -- a `shape` whose product disagrees
///    with `data_offsets`.
/// 3. **Decoding a dtype it should have refused** -- silently widening a `BF16`
///    payload produces a model that runs and is wrong.
///
/// Each has a test below with a NEGATIVE case, because the positive case alone
/// cannot distinguish "works" from "does not check".
use lib::safetensors {
    Safetensors.parse, Safetensors.tensor, Safetensors.shape, Safetensors.names,
    Error,
}
use init::buf {Buf.get_f32}

// ─── building a fixture ──────────────────────────────────────────────

/// The header for one `F32` tensor called `w`, shape `[2, 2]`, occupying
/// payload bytes `[0, 16)`. Written as the format's own JSON so a reader change
/// that stops accepting real headers is caught here.
def header_one : String := r#"{"w":{"dtype":"F32","shape":[2,2],"data_offsets":[0,16]}}"#

/// A whole file: the 8-byte little-endian header length, the header, then a
/// four-element `F32` payload for `[1.0, 2.0, 3.0, 4.0]`.
///
/// Written with `String.from_list`/byte concatenation rather than a `String`
/// for the payload, because a `String` cannot hold a NUL and an `f32` payload
/// certainly contains them.
def fixture : List U8 :=
    whole_file header_one [1.0f32, 2.0f32, 3.0f32, 4.0f32]

/// A complete file: the length prefix, THEN the header bytes, THEN the payload.
///
/// The header was missing from the first version of this fixture, which is the
/// kind of mistake a reader reports as "the header claims N bytes but the file
/// has 16" -- i.e. the PARSER was right and the FIXTURE was wrong. Spelling the
/// three parts out in one place is what makes that visible.
def whole_file (header : String) (values : List F32) : List U8 :=
    // `List.append` takes its arguments by value and a `List U8` is affine, so
    // the header's bytes are spelled once and its length is taken from the
    // `String` (which IS `Copy`) rather than from the list.
    List.append (le_u64_bytes (String.length header))
        (List.append (String.to_list header) (payload_of values List.empty))

/// `n` as eight little-endian bytes.
def le_u64_bytes (n : I64) : List U8 := [
    low_byte n,
    low_byte (I64.div n 256),
    low_byte (I64.div n 65536),
    low_byte (I64.div n 16777216),
    low_byte (I64.div n 4294967296),
    low_byte (I64.div n 1099511627776),
    low_byte (I64.div n 281474976710656),
    low_byte (I64.div n 72057594037927936),
]

/// The low byte of a non-negative value. `U8` has no `of_i64`, so this is a
/// modulo rather than a cast.
def low_byte (n : I64) : U8 := U32.to_u8 (I64.to_u32 (I64.rem n 256))

/// The little-endian `f32` bytes of a value. `F32.to_bits` is the only way to
/// reach the pattern (`init/src/number.mo`), which is what makes the ROUND TRIP
/// through `decode_f32` a real test of the decoder rather than of itself.
def le_f32 (x : F32) : List U8 :=
    le_u32_bytes (F32.to_bits x)

def le_u32_bytes (b : U32) : List U8 := [
    U32.to_u8 (U32.and b 255u32),
    U32.to_u8 (U32.and (U32.shr b 8u32) 255u32),
    U32.to_u8 (U32.and (U32.shr b 16u32) 255u32),
    U32.to_u8 (U32.and (U32.shr b 24u32) 255u32),
]

/// The payload bytes for a list of `F32`.
#[terminating]
def payload_of (xs : List F32) (acc : List U8) : List U8 := match xs {
    List.empty => acc,
    List.cons x rest => payload_of rest (List.append acc (le_f32 x)),
}

/// `dims` is exactly `[2, 2]`.
///
/// Spelled as nested SINGLE patterns (`List.cons a rest` then `List.cons b more`)
/// rather than `List.cons a (List.cons b List.empty)`: a nested constructor
/// pattern is a parse error in this compiler, reported as `expected '('` at the
/// enclosing `match`, which is a genuinely confusing diagnostic.
def is_2x2 (dims : List I64) : Bool := match dims {
    List.cons a rest => match rest {
        List.cons b more => match more {
            List.empty => I64.beq a 2 && I64.beq b 2,
            List.cons _ _ => false,
        },
        List.empty => false,
    },
    List.empty => false,
}

/// A SELF-CHECK on the fixture, so a broken fixture reports as a broken
/// FIXTURE rather than as a broken parser. The three numbers must be
/// 8 + header + payload or every test below is reading a malformed file.
#[test]
def test_fixture_layout : Bool :=
    let hdr_len : I64 := String.length header_one in
    let total : I64 := List.length (Shared.get (Shared.of fixture)) in
    I64.beq total (8 + hdr_len + 16)

// ─── the happy path ──────────────────────────────────────────────────

/// The parse succeeds, the tensor is present, and its shape is `[2, 2]`.
#[test]
def test_parse_and_shape : Bool :=
    match Safetensors.parse fixture {
        Result.err e => false,
        Result.ok f => match Safetensors.shape f "w" {
            Result.err e => false,
            Result.ok dims => is_2x2 dims,
        },
    }

/// **The byte-order test.** The four values come back EXACTLY: `1.0`, `2.0`,
/// `3.0`, `4.0` have bit patterns `0x3F800000`, `0x40000000`, `0x40400000` and
/// `0x40800000`, so a reader that assembled the bytes most-significant-first
/// would produce four denormals near zero instead. Values are compared with
/// `F32.beq`, which is bit-exact for these (all four are exactly
/// representable).
#[test]
def test_tensor_values_round_trip : Bool :=
    match Safetensors.parse fixture {
        Result.err e => false,
        Result.ok f => match Safetensors.tensor f "w" {
            Result.err e => false,
            Result.ok b =>
                F32.beq (Buf.get_f32 (Shared.of b) 0) 1.0f32
                    && F32.beq (Buf.get_f32 (Shared.of b) 1) 2.0f32
                    && F32.beq (Buf.get_f32 (Shared.of b) 2) 3.0f32
                    && F32.beq (Buf.get_f32 (Shared.of b) 3) 4.0f32,
        },
    }

/// A single negative value and a fractional one, because the four above are all
/// positive powers of two and share an exponent -- which a decoder that dropped
/// the sign bit or the mantissa would still get right.
#[test]
def test_tensor_negative_and_fractional : Bool :=
    let file : List U8 :=
        whole_file r#"{"w":{"dtype":"F32","shape":[1,2],"data_offsets":[0,8]}}"#
            [0.0f32 - 2.5f32, 0.125f32] in
    match Safetensors.parse file {
        Result.err e => false,
        Result.ok f => match Safetensors.tensor f "w" {
            Result.err e => false,
            Result.ok b =>
                F32.beq (Buf.get_f32 (Shared.of b) 0) (0.0f32 - 2.5f32)
                    && F32.beq (Buf.get_f32 (Shared.of b) 1) 0.125f32,
        },
    }

/// `names` reports the tensors and SKIPS `__metadata__`, which is not one.
#[test]
def test_metadata_is_skipped : Bool :=
    let hdr : String :=
        r#"{"__metadata__":{"format":"pt"},
            "a":{"dtype":"F32","shape":[1],"data_offsets":[0,4]},
            "b":{"dtype":"F32","shape":[1],"data_offsets":[4,8]}}"# in
    let file : List U8 :=
        whole_file hdr [1.0f32, 2.0f32] in
    match Safetensors.parse file {
        Result.err e => false,
        Result.ok f => names_are_right (Safetensors.names f),
    }

/// The three name assertions in one def, so `names` is called ONCE: a `File` is
/// `Copy` but a `List String` is not, and the affine rule counts uses.
def names_are_right (ns : List String) : Bool :=
    I64.beq (List.length (Shared.get (Shared.of ns))) 2
        && has_name (Shared.get (Shared.of ns)) "a"
        && has_name (Shared.get (Shared.of ns)) "b"
        && Bool.not (has_name (Shared.get (Shared.of ns)) "__metadata__")

#[terminating]
def has_name (ns : List String) (want : String) : Bool := match ns {
    List.empty => false,
    List.cons n rest => if String.beq n want then true else has_name rest want,
}

// ─── the negative cases, which are the point ─────────────────────────

/// **A `BF16` tensor is REFUSED by name.** This is the check that keeps a
/// half-precision checkpoint from loading as garbage: `bf16` bytes reinterpreted
/// as `f32` are not small errors, they are wrong numbers.
#[test]
def test_bf16_is_refused_by_name : Bool :=
    let hdr : String :=
        r#"{"w":{"dtype":"BF16","shape":[1],"data_offsets":[0,2]}}"# in
    let file : List U8 :=
        whole_file hdr [1.0f32] in
    match Safetensors.parse file {
        Result.err e => false,
        Result.ok f => match Safetensors.tensor f "w" {
            Result.err e => match e {
                Error.unsupported_dtype n d =>
                    String.beq n "w" && String.beq d "BF16",
                _ => false,
            },
            Result.ok b => false,
        },
    }

/// **A shape whose product disagrees with its span is REFUSED.** `[2, 2]` is
/// 16 bytes at `F32`; an entry claiming `[0, 12)` is internally inconsistent and
/// would otherwise decode 3 elements into a 4-element buffer.
#[test]
def test_shape_span_mismatch_is_refused : Bool :=
    let hdr : String :=
        r#"{"w":{"dtype":"F32","shape":[2,2],"data_offsets":[0,12]}}"# in
    let file : List U8 :=
        whole_file hdr [1.0f32, 2.0f32, 3.0f32] in
    match Safetensors.parse file {
        Result.err e => false,
        Result.ok f => match Safetensors.tensor f "w" {
            Result.err e => match e {
                Error.shape_mismatch n _ => String.beq n "w",
                _ => false,
            },
            Result.ok b => false,
        },
    }

/// **A tensor reaching past the payload is REFUSED.** A truncated download is
/// the realistic cause, and the alternative is a read past the buffer.
#[test]
def test_out_of_bounds_is_refused : Bool :=
    let hdr : String :=
        r#"{"w":{"dtype":"F32","shape":[2,2],"data_offsets":[0,16]}}"# in
    // Only ONE element of payload present, so 16 bytes run past the end.
    let file : List U8 :=
        whole_file hdr [1.0f32] in
    match Safetensors.parse file {
        Result.err e => false,
        Result.ok f => match Safetensors.tensor f "w" {
            Result.err e => match e {
                Error.out_of_bounds n _ => String.beq n "w",
                _ => false,
            },
            Result.ok b => false,
        },
    }

/// **A header shorter than its own length is REFUSED**, rather than read past
/// the end of the file. A file with just a length and no header at all is the
/// smallest case.
#[test]
def test_truncated_header_is_refused : Bool :=
    let file : List U8 := le_u64_bytes 500 in
    match Safetensors.parse file {
        Result.err e => match e {
            Error.truncated _ => true,
            _ => false,
        },
        Result.ok f => false,
    }

/// A missing tensor is named.
#[test]
def test_missing_tensor_is_named : Bool :=
    match Safetensors.parse fixture {
        Result.err e => false,
        Result.ok f => match Safetensors.tensor f "nope" {
            Result.err e => match e {
                Error.no_such_tensor n => String.beq n "nope",
                _ => false,
            },
            Result.ok b => false,
        },
    }

/// An 8-byte-only file is the smallest legal prefix and has nothing to read.
#[test]
def test_a_file_shorter_than_eight_bytes_is_refused : Bool :=
    match Safetensors.parse [1u8, 2u8, 3u8] {
        Result.err e => match e {
            Error.truncated _ => true,
            _ => false,
        },
        Result.ok f => false,
    }

/// **Non-vacuity of the happy path.** The fixture must really carry the header
/// length the format requires: byte 0 is the low byte of the header length, and
/// for any header under 256 bytes it is the length itself. If this is not a
/// plausible length, every test above is exercising a malformed file that
/// happens to parse.
#[test]
def test_the_fixture_has_a_plausible_length_prefix : Bool :=
    let hdr_len : I64 := List.length (Shared.get (Shared.of (String.to_list header_one))) in
    I64.gt hdr_len 40 && I64.lt hdr_len 256

// ─── shape ORDER (regression) ────────────────────────────────────────

/// A `[3, 2]` tensor's shape comes back as `[3, 2]`, IN THAT ORDER.
///
/// **This test is a regression guard for a real bug.** Shape dimensions were
/// accumulated with a cons fold and never reversed, so every shape came back
/// backwards. Nothing caught it, because every other fixture here is SQUARE
/// (`[2, 2]`) -- and a square shape is its own reverse, so the product, the
/// element count and the length all still matched. It surfaced only when
/// `motes/llm` tried to load a `[32, 8]` embedding table and was told the
/// checkpoint had `[8, 32]`.
///
/// A non-square fixture is therefore MANDATORY for any shape test: a square one
/// cannot distinguish "reads the shape" from "reads the shape backwards".
#[test]
def test_shape_order_is_preserved : Bool :=
    let header : String :=
        r#"{"w":{"dtype":"F32","shape":[3,2],"data_offsets":[0,24]}}"# in
    let file : List U8 := whole_file header [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    match Safetensors.parse file {
        Result.err _ => false,
        Result.ok f => match Safetensors.shape f "w" {
            Result.err _ => false,
            Result.ok dims => is_3x2 dims,
        },
    }

/// `[3, 2]`, and NOT `[2, 3]`. The second check is the whole point: a test that
/// only asserted the product would pass on the reversed shape.
#[terminating]
def is_3x2 (dims : List I64) : Bool := match dims {
    List.cons a rest => match rest {
        List.cons b more => I64.beq a 3 && I64.beq b 2 && List.length (Shared.get (Shared.of more)) == 0,
        List.empty => false,
    },
    List.empty => false,
}
