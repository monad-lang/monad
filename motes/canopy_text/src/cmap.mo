/// `cmap`: code point -> glyph id.
///
/// Three subtable formats cover essentially every font in circulation:
///
///   * **4** -- the segmented BMP map, used by every font that predates
///     emoji. Segments carry an `idDelta` or an `idRangeOffset` glyph array.
///   * **12** -- the segmented coverage map, the same idea with 32-bit code
///     points, which is the only way a font can map an emoji.
///   * **6** -- a trimmed array, still emitted by a few subsetters.
///
/// Format 0 (a 256-byte array) and formats 2/8/10/13/14 are out of scope: 0 is
/// trivially handled by 4 or 6 in every font that has a Unicode subtable at all,
/// and the rest are either ancient or variation-selector tables that v1 has no
/// use for.
///
/// Subtables are tried in PREFERENCE order (4, then 12, then 6) rather than in
/// file order, and the first one that answers wins. That matters in practice: a
/// font with both a `(0, 3)` and a `(3, 1)` format-4 subtable stores the same map
/// twice, while a font with a format-12 subtable needs it for anything above the
/// BMP -- and its format-4 neighbour must be consulted first, because a
/// format-12 subtable covering the BMP too would otherwise win with a
/// coarser mapping.
///
/// Segments are scanned linearly. A `cmap` has tens of segments, not thousands,
/// so a binary search would buy nothing and the loop is easier to read.
use std::list {List.filter}
use lib::bytes {Bytes}
use lib::sfnt {Sfnt}

/// A parsed `cmap`: the subtable offsets, in the order `Cmap.lookup` tries them.
pub struct Cmap {
    /// `(format, offset)` pairs, best first.
    subtables : List (Pair I64 I64),
    /// The font's own glyph count, so a lookup can reject a `gid` past it. A
    /// hostile or buggy font maps a code point to a glyph that does not exist,
    /// and `.notdef` is the honest answer.
    num_glyphs : I64,
}

/// Read the subtable array. A font with no `cmap` gets an empty list, which
/// makes every lookup `.notdef` (glyph 0) -- the same total posture as
/// `Sfnt.parse`.
pub def Cmap.parse (b : Bytes) (s : Sfnt) (num_glyphs : I64) : Cmap :=
    match Sfnt.find s "cmap" {
        Option.none => { subtables := List.empty, num_glyphs := num_glyphs },
        Option.some off =>
            let n : I64 := Bytes.u16 b (I64.add off 2i64) in
            let raw : List (Pair I64 I64) := records b off n 0i64 List.empty in
            { subtables := Cmap.preferred raw, num_glyphs := num_glyphs },
    }

/// The encoding records, as `(format, subtable offset)` pairs. Each record's
/// subtable offset is relative to the `cmap` table's start, so it is made
/// absolute here and no reader below has to add it again.
#[terminating]
def records (b : Bytes) (cmap_off : I64) (n : I64) (i : I64) (acc : List (Pair I64 I64))
    : List (Pair I64 I64) :=
    if I64.lt (I64.sub n 1i64) i
    then List.reverse acc
    else
        let rec_off : I64 := I64.add (I64.add cmap_off 4i64) (I64.mul i 8i64) in
        let sub_off : I64 := Bytes.u32 b (I64.add rec_off 4i64) in
        let fmt : I64 := Bytes.u16 b (I64.add cmap_off sub_off) in
        let pair : Pair I64 I64 := Pair.pair fmt (I64.add cmap_off sub_off) in
        records b cmap_off n (I64.add i 1i64) (List.cons pair acc)

/// `raw` reordered so a format-4 subtable comes first, then a format-12, then a
/// format-6; anything else is dropped. `List.filter` preserves order, so two
/// format-4 subtables keep their file order.
pub def Cmap.preferred (raw : List (Pair I64 I64)) : List (Pair I64 I64) :=
    let usable : List (Pair I64 I64) := List.filter Cmap.usable raw in
    let f4 : List (Pair I64 I64) := List.filter (Cmap.has_format 4i64) usable in
    let f12 : List (Pair I64 I64) := List.filter (Cmap.has_format 12i64) usable in
    let f6 : List (Pair I64 I64) := List.filter (Cmap.has_format 6i64) usable in
    List.append f4 (List.append f12 f6)

/// Whether a record's format is one this module implements.
pub def Cmap.usable (p : Pair I64 I64) : Bool :=
    match p {
        Pair.pair fmt _ =>
            Bool.or (I64.beq fmt 4i64) (Bool.or (I64.beq fmt 12i64) (I64.beq fmt 6i64)),
    }

/// Whether `p`'s format is `want`.
pub def Cmap.has_format (want : I64) (p : Pair I64 I64) : Bool :=
    match p {
        Pair.pair fmt _ => I64.beq fmt want,
    }

/// The first usable subtable, as `(format, offset)`. A parse test addresses a
/// format directly through this, so it can pin the SEGMENT arithmetic rather than
/// only the answer `Cmap.lookup` gives.
pub def Cmap.first_subtable (c : Cmap) : Option (Pair I64 I64) :=
    match c.subtables {
        List.empty => Option.none,
        List.cons p rest => Option.some p,
    }

/// The glyph for `cp`: the first subtable that answers wins, `.notdef` otherwise.
pub def Cmap.lookup (c : Cmap) (b : Bytes) (cp : I64) : I64 :=
    lookup_in c b cp c.subtables

#[terminating]
def lookup_in (c : Cmap) (b : Bytes) (cp : I64) (tables : List (Pair I64 I64)) : I64 :=
    match tables {
        List.empty => 0i64,
        List.cons p rest =>
            match p {
                Pair.pair fmt off =>
                    let gid : I64 := Cmap.subtable_lookup b fmt off cp in
                    if I64.beq gid 0i64
                    then lookup_in c b cp rest
                    else if I64.lt c.num_glyphs gid then 0i64 else gid,
            },
    }

/// One subtable's answer for `cp`, before the glyph-count check. `0` means "this
/// subtable has no mapping", which is also what a real `.notdef` mapping is --
/// so a font that maps a code point explicitly to glyph 0 gets `.notdef` either
/// way.
pub def Cmap.subtable_lookup (b : Bytes) (fmt : I64) (off : I64) (cp : I64) : I64 :=
    if I64.beq fmt 4i64
    then Cmap.format4 b off cp
    else if I64.beq fmt 12i64
    then Cmap.format12 b off cp
    else if I64.beq fmt 6i64
    then Cmap.format6 b off cp
    else 0i64

/// Format 4's segment scan. The four parallel arrays follow the header in the
/// order `endCode[]`, `reservedPad`, `startCode[]`, `idDelta[]`,
/// `idRangeOffset[]`, and every one is `segCount` words long with a fixed
/// `2 * segCount`-sized gap at the end -- which is why the bases are derived
/// once here and passed down rather than recomputed per segment.
pub def Cmap.format4 (b : Bytes) (off : I64) (cp : I64) : I64 :=
    let seg_x2 : I64 := Bytes.u16 b (I64.add off 6i64) in
    let segs : I64 := I64.div seg_x2 2i64 in
    let end_base : I64 := I64.add off 14i64 in
    let start_base : I64 := I64.add end_base (I64.add seg_x2 2i64) in
    let delta_base : I64 := I64.add start_base seg_x2 in
    let range_base : I64 := I64.add delta_base seg_x2 in
    format4_seek b cp end_base start_base delta_base range_base 0i64 segs

#[terminating]
def format4_seek (b : Bytes) (cp : I64) (end_base : I64) (start_base : I64)
    (delta_base : I64) (range_base : I64) (i : I64) (segs : I64) : I64 :=
    if I64.lt (I64.sub segs 1i64) i
    then 0i64
    else
        let end_code : I64 := Bytes.u16 b (I64.add end_base (I64.mul i 2i64)) in
        if I64.lt end_code cp
        then format4_seek b cp end_base start_base delta_base range_base (I64.add i 1i64) segs
        else
            let start_code : I64 := Bytes.u16 b (I64.add start_base (I64.mul i 2i64)) in
            if I64.lt cp start_code
            then 0i64
            else
                let delta : I64 := Bytes.i16 b (I64.add delta_base (I64.mul i 2i64)) in
                let range : I64 := Bytes.u16 b (I64.add range_base (I64.mul i 2i64)) in
                if I64.beq range 0i64
                then I64.rem (I64.add cp delta) 65536i64
                else
                    format4_glyph b cp start_code delta (I64.add range_base (I64.mul i 2i64)) range

/// The `idRangeOffset` path, whose addressing rule is the one genuinely
/// surprising thing in `cmap`: the glyph slot is found from the offset WORD's OWN
/// address, plus the offset, plus two bytes per code point past `startCode` --
/// not from the table's start.
///
/// A resolved glyph that is still 0 is `.notdef` and must NOT have `idDelta`
/// added to it, or every unmapped code point inside a segment would land on a
/// real glyph.
def format4_glyph (b : Bytes) (cp : I64) (start_code : I64) (delta : I64) (slot : I64)
    (range : I64) : I64 :=
    let at : I64 := I64.add (I64.add slot range) (I64.mul 2i64 (I64.sub cp start_code)) in
    let gid : I64 := Bytes.u16 b at in
    if I64.beq gid 0i64 then 0i64 else I64.rem (I64.add gid delta) 65536i64

/// Format 12's group array: `(startCharCode, endCharCode, startGlyphID)` triples,
/// where a group maps its whole range to consecutive glyph ids.
pub def Cmap.format12 (b : Bytes) (off : I64) (cp : I64) : I64 :=
    let n : I64 := Bytes.u32 b (I64.add off 12i64) in
    format12_seek b off cp 0i64 n

#[terminating]
def format12_seek (b : Bytes) (off : I64) (cp : I64) (i : I64) (n : I64) : I64 :=
    if I64.lt (I64.sub n 1i64) i
    then 0i64
    else
        let g : I64 := I64.add (I64.add off 16i64) (I64.mul i 12i64) in
        let start_cp : I64 := Bytes.u32 b g in
        let end_cp : I64 := Bytes.u32 b (I64.add g 4i64) in
        if I64.lt cp start_cp
        then 0i64
        else if I64.lt end_cp cp
        then format12_seek b off cp (I64.add i 1i64) n
        else I64.add (Bytes.u32 b (I64.add g 8i64)) (I64.sub cp start_cp)

/// Format 6's trimmed array: `firstCode`, `entryCount`, then the glyph ids.
pub def Cmap.format6 (b : Bytes) (off : I64) (cp : I64) : I64 :=
    let first : I64 := Bytes.u16 b (I64.add off 6i64) in
    let count : I64 := Bytes.u16 b (I64.add off 8i64) in
    let i : I64 := I64.sub cp first in
    if Bool.or (I64.lt i 0i64) (I64.lt (I64.sub count 1i64) i)
    then 0i64
    else Bytes.u16 b (I64.add (I64.add off 10i64) (I64.mul i 2i64))
