/// The byte source everything in `canopy_text` reads.
///
/// A font file is a byte array plus offsets, so every reader in this mote is a
/// function of `(Bytes, offset)`. `Bytes` wraps a plain `List U8` rather than a
/// `Buf U8` deliberately: `Buf.of_list` is a native the current nightly does
/// not carry yet (`bootstrap/next-features.txt` names `std/buf`), and taking a
/// `List U8` keeps the whole mote pure, portable to wasm, and usable from a
/// test that hands over a literal. A `List U8` index is O(n) under the
/// interpreter, which is why a `Bytes` is built ONCE per font and every later
/// read goes through `Array.get_or`'s O(1) slot.
use std::array {Array}

/// A random-access window over a font's bytes. The array is the whole file; the
/// offsets in an sfnt table are absolute, so there is no window arithmetic.
pub struct Bytes {
    data : Array U8,
    len : I64,
}

/// Wrap a byte list. `data` is the array the caller already built, so a caller
/// that also wants to checksum the file can do so without a second copy.
pub def Bytes.of_array (data : Array U8) : Bytes :=
    let n : I64 := Array.length data in
    { data := data, len := n }

/// Wrap a byte list, building the array.
pub def Bytes.of_list (xs : List U8) : Bytes := Bytes.of_array (Array.from_list xs)

/// How many bytes the source holds.
pub def Bytes.length (b : Bytes) : I64 := b.len

/// `Bytes` is a READ-ONLY handle: `data` is a frozen `Array` (`Array.set` copies,
/// nothing here mutates in place) and `len` is an immutable count, so duplicating
/// the handle lets no one observe a change through one view and not the other.
/// That is `Array`'s own argument (`std/src/array.mo`'s unconditional instance)
/// applied one level up, and it is what lets a parser read its source at every
/// field instead of threading a `Shared` through every helper.
pub instance Copy Bytes {
    def copy (b : Bytes) : Pair Bytes Bytes := Pair.pair b b
}

/// The byte at `i`, or `0` outside the source. Total on purpose: every reader in
/// this mote is bounds-checked through here, so a truncated or hostile font file
/// yields wrong numbers rather than a crash. That is the same clamp
/// `std/src/buf.mo`'s accessors apply, and the same choice `parsec::input`'s
/// byte readers make.
pub def Bytes.at (b : Bytes) (i : I64) : U8 :=
    if Bool.and (I64.lt (0 - 1i64) i) (I64.lt i b.len)
    then Array.get_or b.data i 0u8
    else 0u8

/// An unsigned big-endian 16-bit field. A font's sfnt tables are big-endian
/// throughout, regardless of the host.
pub def Bytes.u16 (b : Bytes) (i : I64) : I64 :=
    I64.add
        (I64.mul (U8.to_i64 (Bytes.at b i)) 256i64)
        (U8.to_i64 (Bytes.at b (I64.add i 1i64)))

/// A SIGNED big-endian 16-bit field (`xMin`, `leftSideBearing`, `idDelta`).
/// Two's complement, written out because the language has no `I16` cast from a
/// wider int and a negative coordinate is the common case in an outline.
pub def Bytes.i16 (b : Bytes) (i : I64) : I64 :=
    let u : I64 := Bytes.u16 b i in
    if I64.lt 32767i64 u then I64.sub u 65536i64 else u

/// A SIGNED 8-bit field, for a component record's narrow arguments. The narrow
/// form stores `int8`, not `uint8`, so a negative offset needs the sign extended
/// -- reading it unsigned would place a component a long way to the right.
pub def Bytes.i8 (b : Bytes) (i : I64) : I64 :=
    let u : I64 := U8.to_i64 (Bytes.at b i) in
    if I64.lt 127i64 u then I64.sub u 256i64 else u

/// An unsigned big-endian 32-bit field (`tableOffset`, `tableLength`).
pub def Bytes.u32 (b : Bytes) (i : I64) : I64 :=
    let hi : I64 := Bytes.u16 b i in
    let lo : I64 := Bytes.u16 b (I64.add i 2i64) in
    I64.add (I64.mul hi 65536i64) lo

/// The four bytes at `i` as a tag, for comparing table and platform names.
/// Returned as the raw 32-bit value a caller compares against a literal, so no
/// string decoding is involved in a table lookup.
pub def Bytes.tag (b : Bytes) (i : I64) : I64 := Bytes.u32 b i

/// `"abcd"` as the integer `Bytes.tag` returns, so a caller can write
/// `Bytes.tag_of "head"` and mean it.
pub def tag_of (s : String) : I64 :=
    let n : I64 := String.length s in
    if I64.lt n 4i64
    then 0i64
    else
        let d0 : I64 := byte_or_zero s 0i64 in
        let d1 : I64 := byte_or_zero s 1i64 in
        let d2 : I64 := byte_or_zero s 2i64 in
        let d3 : I64 := byte_or_zero s 3i64 in
        I64.add (I64.mul d0 16777216i64)
            (I64.add (I64.mul d1 65536i64) (I64.add (I64.mul d2 256i64) d3))

/// `s`'s byte at `i`, or 0 past the end.
def byte_or_zero (s : String) (i : I64) : I64 :=
    match String.get s i {
        Option.some b => U8.to_i64 b,
        Option.none => 0i64,
    }
