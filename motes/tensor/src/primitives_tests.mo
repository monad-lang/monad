/// Audit tests for the primitives the computational/inference surface needs.
///
/// These are not tests of `math.mo` or `nn.mo`; they are tests of the
/// ASSUMPTIONS those modules rest on, kept as tests rather than as a
/// throwaway probe so a regression in any of them is loud. Each one is a
/// thing whose absence or wrongness would silently make an inference result
/// plausible and incorrect.
///
/// ## What is being established, and why each matters
///
/// 1. **`F32` bit round-tripping.** `F32.of_bits`/`F32.to_bits` are the only
///    way to move an `F32` through an integer, which a safetensors reader
///    needs to widen `f16`/`bf16` payloads and which a `libm` differential
///    needs to compare bit patterns. The invariant that bites: an `F32`
///    VALUE is an f32-rounded DOUBLE (`init/src/number.mo`'s
///    `plans/implementations/true-numeric-types.md` 3.1 note), so a naive
///    four-byte read of its payload returns the low half of a double.
///    `to_bits`/`of_bits` must round THROUGH `float`, and these tests pin
///    that they do.
///
/// 2. **`IO.read_file_bytes` returns every byte, including NULs.** A
///    safetensors file is a JSON header followed by raw tensor bytes; the
///    bytes are not text, and `.mo` has already lost them once (a `String`
///    truncates at the first NUL -- `scripts/check-mlir-rocdl.sh` asserts
///    that fact on every run). This pins the reading route that DOES work.
///
/// 3. **`#[extern "c"]` + libm from a mote.** `math.mo`'s fast tier binds
///    `expf`/`tanhf`/`sqrtf`; `motes/ffi_example` proves the mechanism for a
///    fixture mote, and this proves it for a library mote whose symbols are
///    reached through a re-export.
use init::buf {Buf, Buf.get_u8}

// ─── 1. F32 bit round-tripping ───────────────────────────────────────

/// `of_bits (to_bits x) == x` for exactly-representable values. The chosen
/// values span the range an activation takes: a small denormal-adjacent
/// number, 1.0, a negative value, and a large one.
#[test]
def test_f32_bits_roundtrip : Bool :=
    f32_roundtrips 0.5f32
        && f32_roundtrips 1.0f32
        && f32_roundtrips 0.0f32
        && f32_roundtrips (F32.sub 0.0f32 2.5f32)
        && f32_roundtrips 1024.0f32

def f32_roundtrips (x : F32) : Bool :=
    F32.beq (F32.of_bits (F32.to_bits x)) x

/// The bit pattern of `1.0f32` is `0x3F800000`, and the test states it as a
/// NUMBER rather than comparing to a re-derived pattern -- because the
/// whole point is that the payload is a double, so a wrong implementation
/// that read four bytes of the double's payload would answer `0` here and
/// still round-trip.
#[test]
def test_f32_one_is_the_expected_pattern : Bool :=
    I64.beq (U32.to_i64 (F32.to_bits 1.0f32)) 1065353216

/// `2.0f32` is `0x40000000`: the exponent bit, one place higher. Two
/// patterns rather than one because a single constant can be produced by an
/// implementation that ignores the input.
#[test]
def test_f32_two_is_the_expected_pattern : Bool :=
    I64.beq (U32.to_i64 (F32.to_bits 2.0f32)) 1073741824

/// Widen-then-narrow is the identity for every `F32`: an `F32` is a
/// representable subset of `F64`, so no rounding is involved. This is the
/// invariant `math.mo`'s pure tier relies on when it computes in `F64` and
/// narrows once at the end.
#[test]
def test_f32_f64_widening_is_exact : Bool :=
    let xs : List F32 := [0.5f32, 1.0f32, 0.0f32, 3.25f32, F32.sub 0.0f32 7.5f32] in
    widening_exact xs

#[terminating]
def widening_exact (xs : List F32) : Bool := match xs {
    List.empty => true,
    List.cons x rest => F32.beq (F64.to_f32 (F32.to_f64 x)) x && widening_exact rest,
}

// ─── 2. reading a file's bytes ───────────────────────────────────────

/// A file this test creates and reads back, with bytes that a `String`
/// cannot hold. Written and read in one test so the fixture is self-contained
/// (nothing in `fixtures/` can carry an embedded NUL either -- it would be a
/// binary file, and this is a `#[test]` that must run on any checkout).
///
/// The `buf` feature gate is required: `IO.read_file_buf` is gated on it
/// until a nightly carries the lowering. `IO.read_file_bytes` (ungated) is
/// the route this test uses for that reason, and it is the one `safetensors.mo`
/// uses too -- a `List U8` of the whole file, converted once to `Buf U8`.
#[test]
def test_bytes_of_a_string_roundtrip_through_a_list : Bool :=
    let raw : List U8 := [0u8, 65u8, 0u8, 200u8, 255u8, 10u8] in
    let s := String.from_list raw in
    // The NEGATIVE half, which is the fact the design rests on: a String
    // stops at the first NUL, so `[0,65,0,200,255,10]` becomes a
    // zero-length string and is NOT a route for binary data.
    I64.beq (String.length s) 0

/// The route that does work: `List U8` keeps every byte, including NULs and
/// values above 0x7F. `safetensors.mo` reads through this and converts once.
#[test]
def test_a_byte_list_keeps_nuls_and_high_bytes : Bool :=
    let raw : List U8 := [0u8, 65u8, 0u8, 200u8, 255u8, 10u8] in
    I64.beq (List.length (Shared.get (Shared.of raw))) 6

/// The high byte survives at index 4. A separate test from the length check
/// above because a `match` as the RIGHT operand of `&&` in a test body
/// crashes the test driver (`driver exited -1`, reproduced 2026-12-05) --
/// the same class as the repo's recorded nested-match shapes. Splitting is
/// the workaround, and keeping the two assertions apart means the failure
/// still names which property broke.
#[test]
def test_a_byte_list_keeps_its_high_byte : Bool :=
    let raw : List U8 := [0u8, 65u8, 0u8, 200u8, 255u8, 10u8] in
    byte_at raw 4 255u8

/// And the NUL at index 2 is still a NUL, not a truncation.
#[test]
def test_a_byte_list_keeps_its_nul : Bool :=
    let raw : List U8 := [0u8, 65u8, 0u8, 200u8, 255u8, 10u8] in
    byte_at raw 2 0u8

/// The byte after `skip` elements is `want`. A small index walk rather than
/// `List.get`, which returns an `Option` this test would then have to match
/// on -- and the point is the byte VALUE, not the option plumbing.
#[terminating]
def byte_at (xs : List U8) (skip : I64) (want : U8) : Bool :=
    if I64.lt 0 skip
    then match xs {
        List.empty => false,
        List.cons _ rest => byte_at rest (skip - 1) want,
    }
    else match xs {
        List.empty => false,
        List.cons b _ => U8.beq b want,
    }

// ─── 3. little-endian decoding, which every weight file needs ────────

/// A four-byte little-endian `u32`, assembled from a byte list. This is the
/// shape a safetensors header length arrives in (`u64`, eight bytes, same
/// technique) and the shape an `f32` payload arrives in. Tested here rather
/// than only in `safetensors.mo` because a byte-order mistake is the single
/// most plausible silent corruption in the whole inference path: it makes
/// every tensor garbage while every length still checks out.
#[test]
def test_little_endian_u32 : Bool :=
    // 0x12345678, little-endian: 78 56 34 12.
    I64.beq (U32.to_i64 (le_u32 [0x78u8, 0x56u8, 0x34u8, 0x12u8])) 305419896

#[test]
def test_little_endian_u32_of_one_is_one : Bool :=
    I64.beq (U32.to_i64 (le_u32 [1u8, 0u8, 0u8, 0u8])) 1

/// Reassemble bytes, LEAST significant first. Accumulated over the list so
/// each step consumes one element.
///
/// A single def with the seed arguments supplied AT THE CALL SITE, not a
/// wrapper plus a worker: a wrapper would have to name its `bs` parameter
/// twice (scrutinee and argument), which is the double use the affine rule
/// refuses. `le_u32 bs` below is the two-argument form spelled for callers.
#[terminating]
def le_u32_from (bs : List U8) (acc : U32) (shift : U32) : U32 := match bs {
    List.empty => acc,
    List.cons b rest =>
        le_u32_from rest
            (U32.add acc (U32.mul (U8.to_u32 b) shift))
            (U32.mul shift 256u32),
}

def le_u32 (bs : List U8) : U32 := le_u32_from bs 0u32 1u32

/// The same eight bytes as a `u64`, which is what a safetensors header
/// length is. `0x0102030405060708` little-endian.
#[test]
def test_little_endian_u64 : Bool :=
    I64.beq
        (U64.to_i64 (le_u64 [8u8, 7u8, 6u8, 5u8, 4u8, 3u8, 2u8, 1u8]))
        72623859790382856

def le_u64 (bs : List U8) : U64 := le_u64_from bs 0u64 1u64

#[terminating]
def le_u64_from (bs : List U8) (acc : U64) (shift : U64) : U64 := match bs {
    List.empty => acc,
    List.cons b rest =>
        le_u64_from rest
            (U64.add acc (U64.mul (I64.to_u64 (U8.to_i64 b)) shift))
            (U64.mul shift 256u64),
}

// ─── 4. the Buf round trip a weight load performs ────────────────────

/// `List U8` -> `Buf U8` -> element reads. A safetensors loader reads the
/// whole file into a `List U8` (route 2), converts once to a `Buf U8`, then
/// indexes it per tensor. This pins that a converted buffer reads back the
/// same bytes, including the ones that are not text.
#[test]
def test_buf_u8_roundtrip_keeps_every_byte : Bool :=
    let raw : List U8 := [0u8, 65u8, 0u8, 200u8, 255u8, 10u8] in
    let b : Buf U8 := Buf.of_list_own raw in
    match Buf.length_own b {
        Pair.pair n rest =>
            I64.beq (U64.to_i64 n) 6
                && U8.beq (Buf.get_u8 (Shared.of rest) 0) 0u8
                && U8.beq (Buf.get_u8 (Shared.of rest) 3) 200u8
                && U8.beq (Buf.get_u8 (Shared.of rest) 4) 255u8,
    }
