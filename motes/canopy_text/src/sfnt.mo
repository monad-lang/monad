/// The sfnt table directory: which tables a font has, and where.
///
/// A TrueType or OpenType file begins with a 12-byte header and a 16-byte
/// record per table, each carrying a four-byte tag, a checksum, an offset and a
/// length. Nothing else is needed to find `glyf`. The directory is parsed once
/// into a `List (I64, I64)` of `(tag, offset)` and then searched, so a caller
/// that wants three tables walks one list rather than the file.
///
/// Two sfnt flavours have to be told apart before anything else: `0x00010000`
/// (or `"true"`) is TrueType with `glyf` outlines, `"OTTO"` is CFF. v1 handles
/// the first and REPORTS the second rather than reading garbage -- see
/// `Sfnt.kind`.
use lib::bytes {Bytes, tag_of}

/// Which outline format a font carries. `Sfnt.unknown` is the honest answer for
/// bytes that are not an sfnt at all, so a caller can say so instead of drawing
/// an empty string.
pub type FontKind {
    truetype,
    cff,
    unknown,
}

/// A parsed table directory.
pub struct Sfnt {
    kind : FontKind,
    num_tables : I64,
    /// `(tag, offset)` pairs in file order.
    tables : List (Pair I64 I64),
}

/// The sfnt version at offset 0, as `Sfnt.kind` reads it.
pub def Sfnt.kind_of (b : Bytes) : FontKind :=
    let v : I64 := Bytes.u32 b 0i64 in
    if I64.beq v 65536i64 then FontKind.truetype
    else if I64.beq v (tag_of "true") then FontKind.truetype
    else if I64.beq v (tag_of "OTTO") then FontKind.cff
    else FontKind.unknown

/// Parse the directory of `b`. Never fails: a file that is not an sfnt comes
/// back as `FontKind.unknown` with no tables, and every later lookup answers
/// `Option.none`, so a caller has ONE thing to check (`Sfnt.find`) rather than
/// a `Result` at every step.
pub def Sfnt.parse (b : Bytes) : Sfnt :=
    let kind : FontKind := Sfnt.kind_of b in
    let n : I64 := Bytes.u16 b 4i64 in
    let tables : List (Pair I64 I64) := directory b n 0i64 List.empty in
    { kind := kind, num_tables := n, tables := tables }

/// The directory's `i`-th record and the rest, accumulating `(tag, offset)`.
#[terminating]
def directory (b : Bytes) (n : I64) (i : I64) (acc : List (Pair I64 I64))
    : List (Pair I64 I64) :=
    if I64.lt (I64.sub n 1i64) i
    then List.reverse acc
    else
        let rec_off : I64 := I64.add 12i64 (I64.mul i 16i64) in
        let tag : I64 := Bytes.tag b rec_off in
        let off : I64 := Bytes.u32 b (I64.add rec_off 8i64) in
        let pair : Pair I64 I64 := Pair.pair tag off in
        directory b n (I64.add i 1i64) (List.cons pair acc)

/// How many tables the directory lists.
pub def Sfnt.table_count (s : Sfnt) : I64 := s.num_tables

/// The directory's `(tag, offset)` pairs, in file order.
pub def Sfnt.entries (s : Sfnt) : List (Pair I64 I64) := s.tables

/// The offset of the table named `tag`, if the font has it.
#[terminating]
pub def Sfnt.find (s : Sfnt) (tag : String) : Option I64 :=
    find_tag s.tables (tag_of tag)

#[terminating]
def find_tag (tables : List (Pair I64 I64)) (want : I64) : Option I64 :=
    match tables {
        List.empty => Option.none,
        List.cons p rest =>
            match p {
                Pair.pair tag off =>
                    if I64.beq tag want then Option.some off else find_tag rest want,
            },
    }

/// Whether the font has the table named `tag`.
pub def Sfnt.has (s : Sfnt) (tag : String) : Bool :=
    match Sfnt.find s tag {
        Option.some _ => true,
        Option.none => false,
    }

/// The table's length, read from its directory record. `find` returns only the
/// offset, so this re-walks; it exists because `cmap` and `glyf` both need their
/// own extent to iterate a subtable array that has no terminator.
#[terminating]
pub def Sfnt.table_length (b : Bytes) (s : Sfnt) (tag : String) : I64 :=
    table_length_go b s.tables (tag_of tag) s.num_tables 0i64

#[terminating]
def table_length_go (b : Bytes) (tables : List (Pair I64 I64)) (want : I64) (n : I64)
    (i : I64) : I64 :=
    if I64.lt (I64.sub n 1i64) i
    then 0i64
    else
        let rec_off : I64 := I64.add 12i64 (I64.mul i 16i64) in
        if I64.beq (Bytes.tag b rec_off) want
        then Bytes.u32 b (I64.add rec_off 12i64)
        else table_length_go b tables want n (I64.add i 1i64)
