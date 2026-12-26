/// A stored-block zlib encoder (RFC 1950 + RFC 1951 BTYPE 00).
///
/// This is the simplest VALID zlib stream: a 2-byte header, one or more
/// stored blocks (up to 65535 raw bytes each), and the 4-byte big-endian
/// Adler-32 trailer. It compresses nothing, so the output is slightly larger
/// than the input, but it is fast and needs no LZ77 or Huffman encoder.
///
/// `zlib_stored` is the seam: a future fixed/dynamic-Huffman encoder replaces
/// the block writer while keeping the signature. The inflater already accepts
/// those streams, so a better encoder needs no decoder change.
use std::buf {Buf, Buf.get_u8, Buf.new_u8, Buf.set_u8_own}
use lib::crc {adler32_buf}

/// The largest raw payload a single stored block may hold.
def max_stored : I64 := 65535i64

/// How many stored blocks `n` bytes need (an empty input still gets one).
def stored_block_count (n : I64) : I64 :=
    if I64.lt n 1i64
    then 1i64
    else I64.div (I64.add n (I64.sub max_stored 1i64)) max_stored

/// The exact zlib size for `n` raw bytes: header + blocks*(1+2+2) + data + Adler.
pub def zlib_stored_size (n : I64) : I64 :=
    let blocks : I64 := stored_block_count n in
    I64.add (I64.add 2i64 n) (I64.add (I64.mul blocks 5i64) 4i64)

def byte_of (v : I64) : U8 := U32.to_u8 (I64.to_u32 v)

def low_byte (v : I64) : I64 := I64.and v 0xFFi64

def high_byte (v : I64) : I64 := I64.and (I64.div v 256i64) 0xFFi64

/// `raw[0..n)` as a zlib stream.
///
/// The output buffer is built by threading the owned handle through
/// `Buf.set_u8_own` -- a write through a `Shared` view is untypeable under the
/// View/MutView rules -- and wrapped in `Shared.of` once at the end, so the
/// public signature is unchanged.
pub def zlib_stored (raw : Shared (Buf U8)) (n : I64) : IO (Shared (Buf U8)) := do {
    let size : I64 := zlib_stored_size n;
    let out <- Buf.new_u8 size;
    let s1 := Buf.set_u8_own out 0i64 0x78u8;
    let s2 := Buf.set_u8_own s1 1i64 0x01u8;
    let blocks : I64 := stored_block_count n;
    let s3 <- write_blocks s2 raw n blocks 0i64 2i64;
    let adler : U32 := adler32_buf raw 0i64 n;
    let base : I64 := I64.sub size 4i64;
    let s4 := Buf.set_u8_own s3 base (byte_of (U32.to_i64 (U32.shr adler 24u32)));
    let s5 := Buf.set_u8_own s4 (I64.add base 1i64)
        (byte_of (U32.to_i64 (U32.shr adler 16u32)));
    let s6 := Buf.set_u8_own s5 (I64.add base 2i64)
        (byte_of (U32.to_i64 (U32.shr adler 8u32)));
    let s7 := Buf.set_u8_own s6 (I64.add base 3i64) (byte_of (U32.to_i64 adler));
    IO.pure (Shared.of s7)
}

/// A friendlier name for the same encoder.
pub def zlib_compress_stored (raw : Shared (Buf U8)) (n : I64) : IO (Shared (Buf U8)) :=
    zlib_stored raw n

/// Write every stored block. `at` is the next free output offset. The output
/// handle is threaded owned through the `IO` return (see `zlib_stored`).
#[partial]
def write_blocks (out : Buf U8) (raw : Shared (Buf U8)) (n : I64) (blocks : I64)
    (b : I64) (at : I64) : IO (Buf U8) :=
    if I64.lt (I64.sub blocks 1i64) b
    then IO.pure out
    else do {
        let start : I64 := I64.mul b max_stored;
        let remain : I64 := I64.sub n start;
        let len : I64 := if I64.lt remain max_stored then remain else max_stored;
        let final : I64 := if I64.beq (I64.add b 1i64) blocks then 1i64 else 0i64;
        let nl : I64 := I64.and (I64.xor len 0xFFFFi64) 0xFFFFi64;
        let o1 := Buf.set_u8_own out at (byte_of final);
        let o2 := Buf.set_u8_own o1 (I64.add at 1i64) (byte_of (low_byte len));
        let o3 := Buf.set_u8_own o2 (I64.add at 2i64) (byte_of (high_byte len));
        let o4 := Buf.set_u8_own o3 (I64.add at 3i64) (byte_of (low_byte nl));
        let o5 := Buf.set_u8_own o4 (I64.add at 4i64) (byte_of (high_byte nl));
        let o6 <- copy_block o5 raw start (I64.add at 5i64) len 0i64;
        write_blocks o6 raw n blocks (I64.add b 1i64) (I64.add at (I64.add 5i64 len))
    }

/// Copy `len` bytes from `raw[src_from..]` to `out[dst_from..]`. Both handles
/// are threaded: `out` owned through the return, `raw` read through its
/// `Shared` handle.
#[partial]
def copy_block (out : Buf U8) (raw : Shared (Buf U8)) (src_from : I64) (dst_from : I64)
    (len : I64) (i : I64) : IO (Buf U8) :=
    if I64.lt (I64.sub len 1i64) i
    then IO.pure out
    else do {
        let v : U8 := Shared.read_with (fn b => Buf.get_u8 b (I64.add src_from i)) raw;
        let o1 := Buf.set_u8_own out (I64.add dst_from i) v;
        copy_block o1 raw src_from dst_from len (I64.add i 1i64)
    }
