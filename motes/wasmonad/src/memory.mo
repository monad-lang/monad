/// Linear memory as one flat, packed byte buffer.
///
/// A wasm memory is contiguous, byte-addressed and mutable. `Buf U8` is
/// exactly that: a packed native buffer with O(1) indexed access, whose
/// mutation is expressed by the pure consume-and-return `_own` surface
/// (`Buf.set_u8_own` returns the handle it consumed). That keeps the
/// executor pure and makes every load/store O(1).
///
/// This replaces the earlier paged `Array (Array I64)` representation. That
/// design was correct but each stored byte copied a whole page plus the page
/// table (`Array.set` is copy-then-write), so an `i64.store` copied ~520 KB;
/// measured, that was ~42 microseconds per executed instruction.
///
/// `wv_mem_grow` allocates a larger buffer, copies the old one with
/// `Buf.copy_into_own`, and releases the old handle. New pages are zeroed.
use std::list {}

use init::buf {
    Buf, Buf.new_u8_own, Buf.get_u8_own, Buf.set_u8_own, Buf.copy_into_own,
    Buf.length_own, Buf.free_own,
}

pub def wv_mem_page_bytes : I64 := 65536i64

/// A linear memory: `page_count` 64 KiB pages in one packed buffer.
pub struct WvMem {
    buf : Buf U8,
    page_count : I64,
    max_pages : Option I64,
}

pub def wv_mem_new (pages : I64) (max_pages : Option I64) : WvMem :=
    let n : I64 := if I64.lt pages 0i64 then 0i64 else pages in
    let b : Buf U8 := Buf.new_u8_own (I64.mul n wv_mem_page_bytes) in
    let m : WvMem := { buf := b, page_count := n, max_pages := max_pages } in
    m

pub def WvMem.page_count (m : WvMem) : I64 := m.page_count

pub def WvMem.bytes (m : WvMem) : I64 := I64.mul m.page_count wv_mem_page_bytes

/// The declared maximum, if any (used by `memory.grow`).
pub def WvMem.max_pages (m : WvMem) : Option I64 := m.max_pages

/// `len` bytes at `addr` fit, with no overflow in `addr + len`.
pub def wv_mem_in_bounds (m : WvMem) (addr : I64) (len : I64) : Bool :=
    let bytes : I64 := WvMem.bytes m in
    if Bool.or (I64.lt addr 0i64) (I64.lt len 0i64) then false
    else if I64.gt len bytes then false
    else Bool.not (I64.gt addr (I64.sub bytes len))

// ── Byte access (the handle is threaded through every access) ───────

pub def wv_mem_load_byte (m : WvMem) (addr : I64) : Pair U8 WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            match Buf.get_u8_own buf addr {
                Pair.pair b buf2 =>
                    let m2 : WvMem :=
                        { buf := buf2, page_count := page_count, max_pages := max_pages } in
                    Pair.pair b m2,
            },
    }

pub def wv_mem_store_byte (m : WvMem) (addr : I64) (b : U8) : WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            let buf2 : Buf U8 := Buf.set_u8_own buf addr b in
            let m2 : WvMem :=
                { buf := buf2, page_count := page_count, max_pages := max_pages } in
            m2,
    }

/// `len` (1, 2, 4 or 8) bytes little-endian, zero-extended.
pub def wv_mem_load (m : WvMem) (addr : I64) (len : I64) : Pair I64 WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            match wv_fold_load buf addr 0i64 len 0i64 {
                Pair.pair v buf2 =>
                    let m2 : WvMem :=
                        { buf := buf2, page_count := page_count, max_pages := max_pages } in
                    Pair.pair v m2,
            },
    }

#[terminating]
def wv_fold_load
    (buf : Buf U8) (addr : I64) (i : I64) (len : I64) (acc : I64)
    : Pair I64 (Buf U8) :=
    if I64.beq i len then Pair.pair acc buf
    else
        match Buf.get_u8_own buf (I64.add addr i) {
            Pair.pair b rest =>
                wv_fold_load rest addr (I64.add i 1i64) len
                    (I64.or acc (I64.shl (U8.to_i64 b) (I64.mul i 8i64))),
        }

pub def wv_mem_store (m : WvMem) (addr : I64) (len : I64) (v : I64) : WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            let buf2 : Buf U8 := wv_fold_store buf addr 0i64 len v in
            let m2 : WvMem :=
                { buf := buf2, page_count := page_count, max_pages := max_pages } in
            m2,
    }

#[terminating]
def wv_fold_store
    (buf : Buf U8) (addr : I64) (i : I64) (len : I64) (v : I64)
    : Buf U8 :=
    if I64.beq i len then buf
    else
        let byte : U8 :=
            U32.to_u8 (I64.to_u32 (I64.and (I64.shr v (I64.mul i 8i64)) 255i64)) in
        wv_fold_store (Buf.set_u8_own buf (I64.add addr i) byte) addr
            (I64.add i 1i64) len v

/// Copy `bytes` into memory at `dst` (data-segment initialization).
pub def wv_mem_init (m : WvMem) (dst : I64) (bytes : List U8) : WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            let buf2 : Buf U8 := wv_init_go buf dst 0i64 bytes in
            let m2 : WvMem :=
                { buf := buf2, page_count := page_count, max_pages := max_pages } in
            m2,
    }

#[terminating]
def wv_init_go (buf : Buf U8) (dst : I64) (i : I64) (bytes : List U8) : Buf U8 :=
    match bytes {
        List.empty => buf,
        List.cons b rest =>
            wv_init_go (Buf.set_u8_own buf (I64.add dst i) b) dst
                (I64.add i 1i64) rest,
    }

/// `memmove`: overlap-safe in both directions. The caller has already
/// bounds-checked both ranges, so this never accesses outside the buffer.
pub def wv_mem_copy (m : WvMem) (dst : I64) (src : I64) (len : I64) : WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            let buf2 : Buf U8 :=
                if Bool.and (I64.gt dst src) (I64.lt dst (I64.add src len))
                then wv_copy_backward buf src dst (I64.sub len 1i64)
                else wv_copy_forward buf src dst len 0i64 in
            let m2 : WvMem :=
                { buf := buf2, page_count := page_count, max_pages := max_pages } in
            m2,
    }

#[terminating]
def wv_copy_forward (buf : Buf U8) (src : I64) (dst : I64) (len : I64) (i : I64)
    : Buf U8 :=
    if I64.beq i len then buf
    else
        match Buf.get_u8_own buf (I64.add src i) {
            Pair.pair b rest =>
                wv_copy_forward (Buf.set_u8_own rest (I64.add dst i) b) src dst len
                    (I64.add i 1i64),
        }

#[terminating]
def wv_copy_backward (buf : Buf U8) (src : I64) (dst : I64) (i : I64) : Buf U8 :=
    if I64.lt i 0i64 then buf
    else
        match Buf.get_u8_own buf (I64.add src i) {
            Pair.pair b rest =>
                wv_copy_backward (Buf.set_u8_own rest (I64.add dst i) b) src dst
                    (I64.sub i 1i64),
        }

pub def wv_mem_fill (m : WvMem) (dst : I64) (value : I64) (len : I64) : WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            let byte : U8 := U32.to_u8 (I64.to_u32 (I64.and value 255i64)) in
            let buf2 : Buf U8 := wv_fill_go buf dst byte len 0i64 in
            let m2 : WvMem :=
                { buf := buf2, page_count := page_count, max_pages := max_pages } in
            m2,
    }

#[terminating]
def wv_fill_go (buf : Buf U8) (dst : I64) (b : U8) (len : I64) (i : I64)
    : Buf U8 :=
    if I64.beq i len then buf
    else
        wv_fill_go (Buf.set_u8_own buf (I64.add dst i) b) dst b len
            (I64.add i 1i64)

/// Grow by `delta` pages, capped by the declared max (or 65536) and the
/// 32-bit page limit. Returns `(new memory, old page count)` or `(m, -1)`.
pub def wv_mem_grow (m : WvMem) (delta : I64) : Pair WvMem I64 :=
    match m {
        { buf, page_count, max_pages } =>
            let declared : I64 :=
                match max_pages {
                    Option.none => 65536i64,
                    Option.some x => x,
                } in
            let target : I64 := I64.add page_count delta in
            if Bool.or (I64.lt delta 0i64)
                (Bool.or (I64.gt target 65536i64) (I64.gt target declared)) then
                let same : WvMem :=
                    { buf := buf, page_count := page_count, max_pages := max_pages } in
                Pair.pair same (0i64 - 1i64)
            else if I64.beq delta 0i64 then
                let same : WvMem :=
                    { buf := buf, page_count := page_count, max_pages := max_pages } in
                Pair.pair same page_count
            else
                let want : I64 := I64.mul target wv_mem_page_bytes in
                let nb : Buf U8 := Buf.new_u8_own want in
                match Buf.length_own nb {
                    Pair.pair got nb2 =>
                        if I64.lt (U64.to_i64 got) want then
                            let _free := Buf.free_own nb2 in
                            let same : WvMem :=
                                { buf := buf, page_count := page_count,
                                    max_pages := max_pages } in
                            Pair.pair same (0i64 - 1i64)
                        else
                            match Buf.copy_into_own nb2 0i64 buf {
                                Pair.pair dst2 src2 =>
                                    let _free := Buf.free_own src2 in
                                    let grown : WvMem :=
                                        { buf := dst2, page_count := target,
                                            max_pages := max_pages } in
                                    Pair.pair grown page_count,
                            },
                },
    }
