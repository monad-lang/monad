/// Linear memory as one flat, packed byte buffer.
///
/// A wasm memory is contiguous, byte-addressed and mutable. `Buf U8` is
/// exactly that: a packed native buffer with O(1) indexed access, whose
/// mutation is expressed by the pure consume-and-return `_own` surface
/// (`wv_buf_set_u8` returns the handle it consumed). That keeps the
/// executor pure and makes every load/store O(1).
///
/// This replaces the earlier paged `Array (Array I64)` representation. That
/// design was correct but each stored byte copied a whole page plus the page
/// table (`Array.set` is copy-then-write), so an `i64.store` copied ~520 KB;
/// measured, that was ~42 microseconds per executed instruction.
///
/// `wv_mem_grow` allocates a larger buffer, copies the old one with
/// `wv_buf_copy_into`, and releases the old handle. New pages are zeroed.
use std::list {}

use init::buf {Buf}

/// The pure consume-and-return buffer surface.
///
/// These are thin aliases, not declarations: `init/src/buf.mo` owns the
/// `#[native]` targets (`buf_new_u8_own`, `buf_get_u8`, …) and exposes the
/// matching `Buf.*_own` wrappers. A `#[native]` is a claim about the
/// compiler's runtime table (`codegen/src/natives.mo` +
/// `runtime/src/*.c`), shared by every program built, so only the core
/// motes may declare one -- a library mote reaches the runtime through
/// them. This mote used to carry its own copy of the six declarations
/// (its own comment said they duplicated `init/buf.mo`); they are now just
/// names for the core wrappers, which keeps this file's one explicit
/// dependency surface without a second claim on the native table.
priv def wv_buf_new_u8 (n : I64) : Buf U8 := Buf.new_u8_own n

priv def wv_buf_get_u8 (b : Buf U8) (i : I64) : Pair U8 (Buf U8) := Buf.get_u8_own b i

priv def wv_buf_set_u8 (b : Buf U8) (i : I64) (v : U8) : Buf U8 := Buf.set_u8_own b i v

priv def wv_buf_copy_into [Copy E] (dst : Buf E) (offset : I64) (src : Buf E)
    : Pair (Buf E) (Buf E) := Buf.copy_into_own dst offset src

priv def wv_buf_len (b : Buf U8) : Pair U64 (Buf U8) := Buf.length_own b

priv def wv_buf_free {E : Type} (b : Buf E) : Unit := Buf.free_own b

pub def wv_mem_page_bytes : I64 := 65536i64

/// A linear memory: `page_count` 64 KiB pages in one packed buffer.
pub struct WvMem {
    buf : Buf U8,
    page_count : I64,
    max_pages : Option I64,
}

pub def wv_mem_new (pages : I64) (max_pages : Option I64) : WvMem :=
    let n : I64 := if I64.lt pages 0i64 then 0i64 else pages in
    let b : Buf U8 := wv_buf_new_u8 (I64.mul n wv_mem_page_bytes) in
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

/// Consume-and-return variant of `wv_mem_in_bounds`: the caller threads the
/// handle through the check so its binder is used once (the affine rule).
/// `WvMem` holds the linear buffer, so it is not `Copy`. The check reads
/// only `page_count`.
pub def wv_mem_in_bounds_own (m : WvMem) (addr : I64) (len : I64) : Pair Bool WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            let bytes : I64 := I64.mul page_count wv_mem_page_bytes in
            let inb : Bool :=
                if Bool.or (I64.lt addr 0i64) (I64.lt len 0i64) then false
                else if I64.gt len bytes then false
                else Bool.not (I64.gt addr (I64.sub bytes len)) in
            let m2 : WvMem := { buf := buf, page_count := page_count, max_pages := max_pages } in
            Pair.pair inb m2,
    }

// ── Byte access (the handle is threaded through every access) ───────

pub def wv_mem_load_byte (m : WvMem) (addr : I64) : Pair U8 WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            match wv_buf_get_u8 buf addr {
                Pair.pair b buf2 =>
                    let m2 : WvMem :=
                        { buf := buf2, page_count := page_count, max_pages := max_pages } in
                    Pair.pair b m2,
            },
    }

pub def wv_mem_store_byte (m : WvMem) (addr : I64) (b : U8) : WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            let buf2 : Buf U8 := wv_buf_set_u8 buf addr b in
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

/// `#[partial]`: the loop threads the opaque `Buf` handle returned by the
/// consume-and-return natives and counts with a computed I64 — no syntactic
/// subterm states the descent, so this is the exemption rather than a false
/// measure. The loop is bounded: it stops at `i == len` (len is 1, 2, 4, 8).
#[partial]
def wv_fold_load
    (buf : Buf U8) (addr : I64) (i : I64) (len : I64) (acc : I64)
    : Pair I64 (Buf U8) :=
    if I64.beq i len then Pair.pair acc buf
    else
        match wv_buf_get_u8 buf (I64.add addr i) {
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

/// `#[partial]`: same shape as `wv_fold_load` — opaque handle, I64 counter,
/// bounded by `len`.
#[partial]
def wv_fold_store
    (buf : Buf U8) (addr : I64) (i : I64) (len : I64) (v : I64)
    : Buf U8 :=
    if I64.beq i len then buf
    else
        let byte : U8 :=
            U32.to_u8 (I64.to_u32 (I64.and (I64.shr v (I64.mul i 8i64)) 255i64)) in
        wv_fold_store (wv_buf_set_u8 buf (I64.add addr i) byte) addr
            (I64.add i 1i64) len v

/// Copy `bytes` into memory at `dst` (data-segment initialization).
pub def wv_mem_init (m : WvMem) (dst : I64) (bytes : List U8) : WvMem :=
    match m {
        { buf, page_count, max_pages } =>
            let buf2 : Buf U8 := wv_init_go bytes buf dst 0i64 in
            let m2 : WvMem :=
                { buf := buf2, page_count := page_count, max_pages := max_pages } in
            m2,
    }

/// The recursion threads the byte list in FIRST position so the structural
/// rule sees the descent (`rest` is a strict subterm of `bytes`) and no
/// attribute is needed; the buffer handle rides along in a later position.
def wv_init_go (bytes : List U8) (buf : Buf U8) (dst : I64) (i : I64) : Buf U8 :=
    match bytes {
        List.empty => buf,
        List.cons b rest =>
            wv_init_go rest (wv_buf_set_u8 buf (I64.add dst i) b) dst
                (I64.add i 1i64),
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

/// `#[partial]`: forward memmove over the opaque handle with an I64 counter;
/// bounded by `len`, but no subterm states the descent.
#[partial]
def wv_copy_forward (buf : Buf U8) (src : I64) (dst : I64) (len : I64) (i : I64)
    : Buf U8 :=
    if I64.beq i len then buf
    else
        match wv_buf_get_u8 buf (I64.add src i) {
            Pair.pair b rest =>
                wv_copy_forward (wv_buf_set_u8 rest (I64.add dst i) b) src dst len
                    (I64.add i 1i64),
        }

/// `#[partial]`: backward memmove; the counter decrements but is a computed
/// I64 over an opaque handle, so no subterm states the descent.
#[partial]
def wv_copy_backward (buf : Buf U8) (src : I64) (dst : I64) (i : I64) : Buf U8 :=
    if I64.lt i 0i64 then buf
    else
        match wv_buf_get_u8 buf (I64.add src i) {
            Pair.pair b rest =>
                wv_copy_backward (wv_buf_set_u8 rest (I64.add dst i) b) src dst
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

/// `#[partial]`: fill loop over the opaque handle with an I64 counter,
/// bounded by `len`; no subterm states the descent.
#[partial]
def wv_fill_go (buf : Buf U8) (dst : I64) (b : U8) (len : I64) (i : I64)
    : Buf U8 :=
    if I64.beq i len then buf
    else
        wv_fill_go (wv_buf_set_u8 buf (I64.add dst i) b) dst b len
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
                let nb : Buf U8 := wv_buf_new_u8 want in
                match wv_buf_len nb {
                    Pair.pair got nb2 =>
                        if I64.lt (U64.to_i64 got) want then
                            let _free := wv_buf_free nb2 in
                            let same : WvMem :=
                                { buf := buf, page_count := page_count,
                                    max_pages := max_pages } in
                            Pair.pair same (0i64 - 1i64)
                        else
                            match wv_buf_copy_into nb2 0i64 buf {
                                Pair.pair dst2 src2 =>
                                    let _free := wv_buf_free src2 in
                                    let grown : WvMem :=
                                        { buf := dst2, page_count := target,
                                            max_pages := max_pages } in
                                    Pair.pair grown page_count,
                            },
                },
    }
