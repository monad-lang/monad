/// CRC-32 (PNG/zlib polynomial, reflected) and Adler-32 (zlib trailer).
///
/// Both are pure and read bytes through `Buf.get_u8` or a `List U8`. CRC-32
/// is table-driven: a 256-entry `Array U32` built once at module load, then
/// one `Array.get_or` per byte. Adler-32 is a rolling pair reduced modulo
/// 65521, kept in `U32` so the additions wrap the way the specification
/// wants.
///
/// Nothing here imports `parsec`: the CRC over a container's chunk is
/// computed by the CALLER over a byte range (`crc32_range`), which is all a
/// format with its own cursor needs. This keeps the mote reusable.
use std::array {Array, Array.from_list, Array.get_or}
use std::buf {Buf, Buf.get_u8}

// ─── CRC-32 ──────────────────────────────────────────────────────────

/// The initial CRC register.
pub def crc32_start : U32 := 0xFFFFFFFFu32

/// Fold the final register: `crc32_start` and `crc32_finish` bracket a run.
pub def crc32_finish (c : U32) : U32 := U32.xor c 0xFFFFFFFFu32

/// The reflected CRC-32 polynomial.
def crc_poly : U32 := 0xEDB88320u32

/// One table entry: `k` starts at 0 and the 8 shift/xor rounds run for
/// `k = 0..7`.
#[terminating]
def crc_entry_go (k : I64) (c : U32) : U32 :=
    if I64.lt 7i64 k
    then c
    else crc_entry_go (I64.add k 1i64)
        (if U32.beq (U32.and c 1u32) 1u32
            then U32.xor crc_poly (U32.shr c 1u32)
            else U32.shr c 1u32)

def crc_entry (i : I64) : U32 := crc_entry_go 0i64 (I64.to_u32 i)

/// `i` from 0 to 255 inclusive, reversed so the list is in ascending order.
#[terminating]
def crc_table_entries (i : I64) (acc : List U32) : List U32 :=
    if I64.lt 255i64 i
    then List.reverse acc
    else crc_table_entries (I64.add i 1i64) (List.cons (crc_entry i) acc)

/// The 256-entry table, built once.
pub def crc32_table : Array U32 := Array.from_list (crc_table_entries 0i64 List.empty)

/// Advance the register by one byte.
pub def crc32_byte (table : Array U32) (c : U32) (b : U8) : U32 :=
    let idx : I64 := U32.to_i64 (U32.and (U32.xor c (U8.to_u32 b)) 0xFFu32) in
    U32.xor (Array.get_or table idx 0u32) (U32.shr c 8u32)

#[terminating]
def crc32_list_go (table : Array U32) (c : U32) (xs : List U8) : U32 :=
    match xs {
        List.empty => c,
        List.cons b rest => crc32_list_go table (crc32_byte table c b) rest,
    }

/// CRC-32 of a byte list.
pub def crc32_list (xs : List U8) : U32 :=
    crc32_finish (crc32_list_go crc32_table crc32_start xs)

/// `i >= to` (the exclusive end).
#[partial]
def crc_range_go (table : Array U32) (b : Shared (Buf U8)) (i : I64) (to : I64) (c : U32) : U32 :=
    if I64.lt (I64.sub to 1i64) i
    then c
    else crc_range_go table b (I64.add i 1i64) to
        (crc32_byte table c (Shared.read_with (fn buf => Buf.get_u8 buf i) b))

/// CRC-32 of `b[from..to)` (an exclusive end). Empty and reversed ranges are
/// just `crc32_finish crc32_start`.
pub def crc32_range (b : Shared (Buf U8)) (from : I64) (to : I64) : U32 :=
    crc32_finish (crc_range_go crc32_table b from to crc32_start)

/// The whole of `b[from..to)`; a name alias of `crc32_range` for callers that
/// think of it as "the buffer's CRC".
pub def crc32_buf (b : Shared (Buf U8)) (from : I64) (to : I64) : U32 :=
    crc32_range b from to

// ─── Adler-32 ────────────────────────────────────────────────────────

def adler_mod : U32 := 65521u32

#[terminating]
def adler_list_go (a : U32) (b : U32) (xs : List U8) : Pair U32 U32 :=
    match xs {
        List.empty => Pair.pair a b,
        List.cons x rest =>
            let a2 : U32 := U32.rem (U32.add a (U8.to_u32 x)) adler_mod in
            let b2 : U32 := U32.rem (U32.add b a2) adler_mod in
            adler_list_go a2 b2 rest,
    }

/// Adler-32 of a byte list.
pub def adler32_list (xs : List U8) : U32 :=
    match adler_list_go 1u32 0u32 xs {
        Pair.pair a b => U32.or (U32.shl b 16u32) a,
    }

#[partial]
def adler_range_go (b : Shared (Buf U8)) (i : I64) (to : I64) (a : U32) (acc : U32) : Pair U32 U32 :=
    if I64.lt (I64.sub to 1i64) i
    then Pair.pair a acc
    else
        let a2 : U32 := U32.rem (U32.add a (U8.to_u32 (Shared.read_with (fn buf => Buf.get_u8 buf i) b))) adler_mod in
        let b2 : U32 := U32.rem (U32.add acc a2) adler_mod in
        adler_range_go b (I64.add i 1i64) to a2 b2

/// Adler-32 of `b[from..to)`.
pub def adler32_buf (b : Shared (Buf U8)) (from : I64) (to : I64) : U32 :=
    match adler_range_go b from to 1u32 0u32 {
        Pair.pair a bb => U32.or (U32.shl bb 16u32) a,
    }
