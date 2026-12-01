/// Linear memory as a paged persistent array.
///
/// The wasm memory is `Array (Array I64)`: one outer element per wasm page
/// (64 KiB), each 8192 I64 words.
/// Every page slot initially aliases one immutable zero page, which is safe
/// because `Array.set` is PERSISTENT (it returns a new array); the first
/// write to a page copies it. A read is O(1); a write costs the 512-word page
/// copy plus the outer array's copy. This is the shape the measured 129-page
/// wasi memory forces: `Buf.set_*` consumes the buffer, `Array.set` on a flat
/// byte array is O(n), and `Slice`'s unary `Nat` index would build 8.45M
/// `succ` cells before the first byte ran.
///
/// Only typed `Array` natives are used: no `Ptr`, no `Buf.with_ptr`.
use std::list {}

use std::array {Array, Array.new, Array.get_or, Array.set}

pub def wv_mem_page_words : I64 := 8192i64
pub def wv_mem_page_shift : I64 := 13i64
pub def wv_mem_page_mask : I64 := 8191i64
pub def wv_mem_page_bytes : I64 := 65536i64

def wv_zero_page : Array I64 := Array.new 8192i64 0i64

/// A linear memory: `page_count` 4 KiB pages.
pub struct WvMem {
    pages : Array (Array I64),
    page_count : I64,
}

pub def wv_mem_new (pages : I64) : WvMem :=
    let n : I64 := if I64.lt pages 0i64 then 0i64 else pages in
    let ps : Array (Array I64) := Array.new n wv_zero_page in
    let m : WvMem := { pages := ps, page_count := n } in
    m

pub def WvMem.page_count (m : WvMem) : I64 := m.page_count

pub def WvMem.bytes (m : WvMem) : I64 := I64.mul m.page_count wv_mem_page_bytes

pub def WvMem.pages (m : WvMem) : Array (Array I64) := m.pages

/// `len` bytes at `addr` fit, with no overflow in `addr + len`.
pub def wv_mem_in_bounds (m : WvMem) (addr : I64) (len : I64) : Bool :=
    let bytes : I64 := WvMem.bytes m in
    if Bool.or (I64.lt addr 0i64) (I64.lt len 0i64) then false
    else if I64.gt len bytes then false
    else Bool.not (I64.gt addr (I64.sub bytes len))

// ── Page-level primitives ───────────────────────────────────────────

def wv_load_byte_p (pages : Array (Array I64)) (addr : I64) : U8 :=
    let word_idx : I64 := I64.shr addr 3i64 in
    let page : I64 := I64.shr word_idx wv_mem_page_shift in
    let wip : I64 := I64.and word_idx wv_mem_page_mask in
    let page_arr : Array I64 := Array.get_or pages page wv_zero_page in
    let w : I64 := Array.get_or page_arr wip 0i64 in
    let sh : I64 := I64.mul (I64.and addr 7i64) 8i64 in
    U32.to_u8 (I64.to_u32 (I64.and (I64.shr w sh) 255i64))

def wv_store_byte_p (pages : Array (Array I64)) (addr : I64) (b : U8)
    : Array (Array I64) :=
    let word_idx : I64 := I64.shr addr 3i64 in
    let page : I64 := I64.shr word_idx wv_mem_page_shift in
    let wip : I64 := I64.and word_idx wv_mem_page_mask in
    let page_arr : Array I64 := Array.get_or pages page wv_zero_page in
    let w : I64 := Array.get_or page_arr wip 0i64 in
    let sh : I64 := I64.mul (I64.and addr 7i64) 8i64 in
    let cleared : I64 := I64.and w (I64.not (I64.shl 255i64 sh)) in
    let written : I64 := I64.or cleared (I64.shl (U8.to_i64 b) sh) in
    let page2 : Array I64 := Array.set page_arr wip written in
    Array.set pages page page2

pub def wv_mem_load_byte (m : WvMem) (addr : I64) : U8 :=
    match m {
        { pages, .. } => wv_load_byte_p pages addr,
    }

pub def wv_mem_store_byte (m : WvMem) (addr : I64) (b : U8) : WvMem :=
    match m {
        { pages, page_count } =>
            let m2 : WvMem :=
                { pages := wv_store_byte_p pages addr b, page_count := page_count } in
            m2,
    }

/// `len` (1, 2, 4 or 8) bytes little-endian, zero-extended.
pub def wv_mem_load (m : WvMem) (addr : I64) (len : I64) : I64 :=
    match m {
        { pages, .. } => wv_fold_load pages addr 0i64 len 0i64,
    }

#[terminating]
def wv_fold_load
    (pages : Array (Array I64)) (addr : I64) (i : I64) (len : I64) (acc : I64)
    : I64 :=
    if I64.beq i len then acc
    else
        let b : U8 := wv_load_byte_p pages (I64.add addr i) in
        wv_fold_load pages addr (I64.add i 1i64) len
            (I64.or acc (I64.shl (U8.to_i64 b) (I64.mul i 8i64)))

pub def wv_mem_store (m : WvMem) (addr : I64) (len : I64) (v : I64) : WvMem :=
    match m {
        { pages, page_count } =>
            let m2 : WvMem :=
                { pages := wv_fold_store pages addr 0i64 len v, page_count := page_count } in
            m2,
    }

#[terminating]
def wv_fold_store
    (pages : Array (Array I64)) (addr : I64) (i : I64) (len : I64) (v : I64)
    : Array (Array I64) :=
    if I64.beq i len then pages
    else
        let byte : U8 :=
            U32.to_u8 (I64.to_u32 (I64.and (I64.shr v (I64.mul i 8i64)) 255i64)) in
        wv_fold_store (wv_store_byte_p pages (I64.add addr i) byte) addr
            (I64.add i 1i64) len v

/// Copy `bytes` into memory at `dst` (data-segment initialization).
pub def wv_mem_init (m : WvMem) (dst : I64) (bytes : List U8) : WvMem :=
    match m {
        { pages, page_count } =>
            let m2 : WvMem :=
                { pages := wv_init_go pages dst 0i64 bytes, page_count := page_count } in
            m2,
    }

#[terminating]
def wv_init_go (pages : Array (Array I64)) (dst : I64) (i : I64) (bytes : List U8)
    : Array (Array I64) :=
    match bytes {
        List.empty => pages,
        List.cons b rest =>
            wv_init_go (wv_store_byte_p pages (I64.add dst i) b) dst
                (I64.add i 1i64) rest,
    }

/// Read `len` bytes into a list (for a memmove-safe copy).
#[terminating]
def wv_read_bytes
    (pages : Array (Array I64)) (src : I64) (len : I64) (i : I64) (acc : List U8)
    : List U8 :=
    if I64.beq i len then List.reverse acc
    else
        wv_read_bytes pages src len (I64.add i 1i64)
            (List.cons (wv_load_byte_p pages (I64.add src i)) acc)

pub def wv_mem_copy (m : WvMem) (dst : I64) (src : I64) (len : I64) : WvMem :=
    match m {
        { pages, page_count } =>
            let snapshot : List U8 := wv_read_bytes pages src len 0i64 List.empty in
            let m2 : WvMem :=
                { pages := wv_init_go pages dst 0i64 snapshot, page_count := page_count } in
            m2,
    }

pub def wv_mem_fill (m : WvMem) (dst : I64) (value : I64) (len : I64) : WvMem :=
    match m {
        { pages, page_count } =>
            let byte : U8 := U32.to_u8 (I64.to_u32 (I64.and value 255i64)) in
            let m2 : WvMem :=
                { pages := wv_fill_go pages dst byte len 0i64, page_count := page_count } in
            m2,
    }

#[terminating]
def wv_fill_go
    (pages : Array (Array I64)) (dst : I64) (b : U8) (len : I64) (i : I64)
    : Array (Array I64) :=
    if I64.beq i len then pages
    else
        wv_fill_go (wv_store_byte_p pages (I64.add dst i) b) dst b len
            (I64.add i 1i64)

/// Grow by `delta` pages, capped by the declared max (or 65536) and the
/// 32-bit page limit. Returns `(new memory, old page count)` or `(m, -1)`.
pub def wv_mem_grow (m : WvMem) (delta : I64) (max_pages : Option I64) : Pair WvMem I64 :=
    match m {
        { pages, page_count } =>
            let declared : I64 :=
                match max_pages {
                    Option.none => 65536i64,
                    Option.some x => x,
                } in
            let target : I64 := I64.add page_count delta in
            if Bool.or (I64.lt delta 0i64)
                (Bool.or (I64.gt target 65536i64) (I64.gt target declared)) then
                let same : WvMem := { pages := pages, page_count := page_count } in
                Pair.pair same (0i64 - 1i64)
            else
                let pages2 : Array (Array I64) :=
                    wv_copy_pages pages page_count target in
                let grown : WvMem := { pages := pages2, page_count := target } in
                Pair.pair grown page_count,
    }

#[terminating]
def wv_copy_pages
    (old : Array (Array I64)) (count : I64) (new_count : I64)
    : Array (Array I64) :=
    let init : Array (Array I64) := Array.new new_count wv_zero_page in
    wv_copy_pages_go old init count 0i64

#[terminating]
def wv_copy_pages_go
    (old : Array (Array I64)) (dst : Array (Array I64)) (count : I64) (i : I64)
    : Array (Array I64) :=
    if I64.beq i count then dst
    else
        let page : Array I64 := Array.get_or old i wv_zero_page in
        wv_copy_pages_go old (Array.set dst i page) count (I64.add i 1i64)
