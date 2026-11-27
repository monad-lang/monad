/// `kern`: pair kerning, format 0.
///
/// Format 0 is a flat array of `(leftGlyph, rightGlyph, value)` triples sorted by
/// `(left << 16) | right`, so a pair is a search over keys rather than a
/// per-glyph index. The `value` is in font units and usually negative: it is
/// ADDED to the left glyph's advance when the two glyphs are adjacent.
///
/// Only the first format-0 subtable is read. That is deliberate and it is what
/// most engines do: per-script or vertical subtables need the coverage bits and a
/// shaping engine to feed them a script, and v1 has neither. A font whose kerning
/// lives in `GPOS` (most modern fonts, Nunito included) has no `kern` table at
/// all and kerning reads zero everywhere -- correct behaviour rather than a
/// fallback, because `GPOS` is Phase 9 work behind HarfBuzz.
///
/// Apple's and Microsoft's headers differ, and the version words tell them apart:
/// Apple's is `u16 version = 0, u16 nTables` with each subtable headed by
/// `u16 version, u16 length, u16 coverage`; Microsoft's is `u32 version = 1,
/// u32 nTables`, which reads as `u16 0, u16 1` at offset 0. That collision is why
/// `Kern.at_version` looks at the SECOND word as well as the first.
use lib::bytes {Bytes}
use lib::sfnt {Sfnt}

/// A parsed kerning table.
pub struct Kern {
    /// Where the pair array starts. Meaningless when `pair_count` is 0.
    pair_base : I64,
    pair_count : I64,
}

/// Read the first format-0 subtable of the `kern` table.
pub def Kern.parse (b : Bytes) (s : Sfnt) : Kern :=
    match Sfnt.find s "kern" {
        Option.none => Kern.empty,
        Option.some off => Kern.at_version b off,
    }

/// Choose the header layout and read the first format-0 subtable.
///
/// The two headers are told apart by the whole 32-bit version word, not by its
/// first 16 bits: Microsoft's is `0x00010000` and Apple's is `0x00000000`, so the
/// u32 comparison is unambiguous where the u16 one would confuse "Microsoft, one
/// table" with "Apple, one table" (both read `u16 0` at offset 0).
def Kern.at_version (b : Bytes) (off : I64) : Kern :=
    let version : I64 := Bytes.u32 b off in
    if I64.beq version 65536i64
    then microsoft_first b off
    else if I64.beq (Bytes.u16 b off) 0i64
    then apple_walk b (Bytes.u16 b (I64.add off 2i64)) (I64.add off 4i64) 0i64
    else Kern.empty

/// No kerning: every pair reads zero.
pub def Kern.empty : Kern := { pair_base := 0i64, pair_count := 0i64 }

/// How many pairs the table holds.
pub def Kern.pair_count (k : Kern) : I64 := k.pair_count

/// Walk Apple's flat subtable list until one is a format-0 (kerning-pairs) table.
///
/// In Apple's layout the subtable's FIRST word is its version, and for `kern` that
/// version IS the format -- `0` is the pair array. The `coverage` word carries
/// direction and cross-stream flags (bit 0 horizontal, bit 15 vertical), NOT the
/// format, which is why this reads `at` and not `at + 4`: reading the coverage's
/// low byte here finds `1` in a perfectly ordinary horizontal format-0 table and
/// reports "no kerning".
///
/// A zero `length` would spin forever, so the step is at least the header's 6
/// bytes.
#[terminating]
def apple_walk (b : Bytes) (n : I64) (at : I64) (i : I64) : Kern :=
    if I64.lt (I64.sub n 1i64) i
    then Kern.empty
    else
        let format : I64 := Bytes.u16 b at in
        let length : I64 := Bytes.u16 b (I64.add at 2i64) in
        if I64.beq format 0i64
        then
            let pairs : I64 := Bytes.u16 b (I64.add at 6i64) in
            { pair_base := I64.add at 14i64, pair_count := pairs }
        else
            let step : I64 := if I64.lt length 6i64 then 6i64 else length in
            apple_walk b n (I64.add at step) (I64.add i 1i64)

/// Microsoft's version-1 header: `u32 version, u32 nTables`, then per subtable
/// `u32 length, u16 coverage, u16 tupleIndex`, with the pair array at `+8`.
///
/// Here the format IS in the coverage's low byte (OpenType's own layout, unlike
/// Apple's), so the two walks deliberately read the format from different places.
/// Only the first subtable is read (see the module doc).
def microsoft_first (b : Bytes) (off : I64) : Kern :=
    let n : I64 := Bytes.u32 b (I64.add off 4i64) in
    if I64.lt n 1i64
    then Kern.empty
    else
        let sub : I64 := I64.add off 8i64 in
        let coverage : I64 := Bytes.u16 b (I64.add sub 4i64) in
        if I64.beq (I64.and coverage 0x00FFi64) 0i64
        then
            let pairs : I64 := Bytes.u16 b (I64.add sub 8i64) in
            { pair_base := I64.add sub 10i64, pair_count := pairs }
        else Kern.empty

/// The kerning adjustment for `(left, right)`, in font units. `0` when the pair
/// is absent, which is the same answer a font without a `kern` table gives.
///
/// The scan stops as soon as it passes the pair's sorted position, so a miss does
/// not read the whole array. It is linear rather than binary because
/// `pair_count` is a few thousand at most and a shaping pass asks one question
/// per glyph transition -- revisit when a shaping benchmark says otherwise.
pub def Kern.lookup (k : Kern) (b : Bytes) (left : I64) (right : I64) : I64 :=
    if I64.beq k.pair_count 0i64
    then 0i64
    else lookup_go b k.pair_base left right 0i64 k.pair_count

#[terminating]
def lookup_go (b : Bytes) (base : I64) (left : I64) (right : I64) (i : I64) (n : I64) : I64 :=
    if I64.lt (I64.sub n 1i64) i
    then 0i64
    else
        let at : I64 := I64.add base (I64.mul i 6i64) in
        let l : I64 := Bytes.u16 b at in
        let r : I64 := Bytes.u16 b (I64.add at 2i64) in
        if Bool.and (I64.beq l left) (I64.beq r right)
        then Bytes.i16 b (I64.add at 4i64)
        else if past left right l r
        then 0i64
        else lookup_go b base left right (I64.add i 1i64) n

/// `(left, right)` sorts before `(l, r)`.
def past (left : I64) (right : I64) (l : I64) (r : I64) : Bool :=
    Bool.or (I64.lt left l) (Bool.and (I64.beq left l) (I64.lt right r))
