/// A pure-Monad zlib/DEFLATE decoder (RFC 1951 + RFC 1950).
///
/// `inflate_into` decodes a zlib stream into a caller-provided, already
/// allocated output buffer. PNG knows the exact raw scanline size from its
/// IHDR, so there is no growth policy here: the output is fixed and every
/// write is bounds-checked against it. `zlib_uncompress` allocates that buffer
/// and delegates.
///
/// ## Shape and the stack
///
/// The bit reader is PURE: a `ZlibInflState` is threaded by return value, so a
/// bit read costs no IO. The only IO is writing decoded bytes into the output
/// `Buf`. Huffman tables are `Buf I64` (native `get_i64`/`set_i64` are O(1);
/// `Array.set` copies).
///
/// The hot loops (`blocks`, `run_codes`, `copy_match`, `run_stored`) are each
/// **self-recursive** in tail position. `apply_self_tco` rewrites only
/// SELF-recursion, so a dispatcher that called a helper which called back
/// would cost one native stack frame per symbol and overflow on a large image.
/// Errors travel in the state's `err` flag, not a `Result` match binder, so
/// the loops stay self-recursive and the checker never sees an affine step
/// binder read twice.
use init::shared {Shared, Shared.with_view}
use init::view {View, View.clone}
use std::array {Array, Array.from_list, Array.get_or}
use std::buf {Buf, Buf.get_i64, Buf.get_i64_own, Buf.get_u8, Buf.get_u8_own, Buf.new_i64, Buf.new_u8, Buf.set_i64_own, Buf.set_u8_own}
use lib::crc {adler32_buf}

// ─── State and step types ────────────────────────────────────────────

/// The decoder's whole state. `end` is the end of the zlib buffer (including
/// the Adler trailer), because a refill may legitimately read trailer bytes;
/// `finish_inflate` recovers the exact stream end from `pos - nbits/8`.
/// `err` is sticky: once set, every loop returns immediately.
///
/// The output buffer is NOT in the state: it is threaded as an owned `Buf U8`
/// parameter through the loops (a write through a `Shared` view is untypeable
/// under the View/MutView rules), which is also why the state stays `Copy` --
/// every remaining field is `Copy`, so condition reads and record updates of
/// the state stay affine-clean.
struct ZlibInflState {
    src : Shared (Buf U8),
    pos : I64,
    end : I64,
    bits : U32,
    nbits : I64,
    out_pos : I64,
    out_cap : I64,
    err : Bool,
}

instance Copy ZlibInflState {
    def copy (s : ZlibInflState) : Pair ZlibInflState ZlibInflState := Pair.pair s s
}

/// A decode table: `table[idx] = (len << 16) | symbol`, 0 = invalid.
struct ZlibHuf {
    table : Shared (Buf I64),
    maxbits : I64,
}

instance Copy ZlibHuf {
    def copy (h : ZlibHuf) : Pair ZlibHuf ZlibHuf := Pair.pair h h
}

struct ZlibBitsStep {
    state : ZlibInflState,
    value : I64,
}

instance Copy ZlibBitsStep {
    def copy (s : ZlibBitsStep) : Pair ZlibBitsStep ZlibBitsStep := Pair.pair s s
}

struct ZlibSymStep {
    state : ZlibInflState,
    sym : I64,
}

instance Copy ZlibSymStep {
    def copy (s : ZlibSymStep) : Pair ZlibSymStep ZlibSymStep := Pair.pair s s
}

def bad (st : ZlibInflState) : ZlibInflState := { st with err := true }

def byte_of (v : I64) : U8 := U32.to_u8 (I64.to_u32 v)

// ─── Length/distance tables (RFC 1951 3.2.5) ─────────────────────────

def length_base : Array I64 := Array.from_list [
    3i64, 4i64, 5i64, 6i64, 7i64, 8i64, 9i64, 10i64, 11i64, 13i64, 15i64, 17i64, 19i64,
    23i64, 27i64, 31i64, 35i64, 43i64, 51i64, 59i64, 67i64, 83i64, 99i64, 115i64, 131i64,
    163i64, 195i64, 227i64, 258i64,
]

def length_extra_bits : Array I64 := Array.from_list [
    0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 0i64, 1i64, 1i64, 1i64, 1i64, 2i64,
    2i64, 2i64, 2i64, 3i64, 3i64, 3i64, 3i64, 4i64, 4i64, 4i64, 4i64, 5i64,
    5i64, 5i64, 5i64, 0i64,
]

def dist_base : Array I64 := Array.from_list [
    1i64, 2i64, 3i64, 4i64, 5i64, 7i64, 9i64, 13i64, 17i64, 25i64, 33i64, 49i64, 65i64,
    97i64, 129i64, 193i64, 257i64, 385i64, 513i64, 769i64, 1025i64, 1537i64, 2049i64,
    3073i64, 4097i64, 6145i64, 8193i64, 12289i64, 16385i64, 24577i64,
]

def dist_extra_bits : Array I64 := Array.from_list [
    0i64, 0i64, 0i64, 0i64, 1i64, 1i64, 2i64, 2i64, 3i64, 3i64, 4i64, 4i64, 5i64,
    5i64, 6i64, 6i64, 7i64, 7i64, 8i64, 8i64, 9i64, 9i64, 10i64, 10i64, 11i64,
    11i64, 12i64, 12i64, 13i64, 13i64,
]

/// The order the 19 code-length code lengths arrive in (RFC 1951 3.2.7).
def cl_order : Array I64 := Array.from_list [
    16i64, 17i64, 18i64, 0i64, 8i64, 7i64, 9i64, 6i64, 10i64, 5i64, 11i64, 4i64, 12i64,
    3i64, 13i64, 2i64, 14i64, 1i64, 15i64,
]

// ─── Bit reader (pure) ───────────────────────────────────────────────

/// Load bytes until at least `need` bits are buffered. `need` is at most 16, so
/// `nbits` stays well under 32 and a `U32` buffer never shifts live bits out.
#[partial]
def refill_to (st : ZlibInflState) (need : I64) : ZlibInflState :=
    if st.err
    then st
    else if I64.lt (I64.sub need 1i64) st.nbits
    then st
    else if I64.lt st.pos st.end
    then
        let byte : U32 := U8.to_u32 (Shared.read_with (fn b => Buf.get_u8 b st.pos) st.src) in
        let st_pos : ZlibInflState := { st with pos := I64.add st.pos 1i64 } in
        let st_bits : ZlibInflState := { st_pos with bits :=
            U32.or st_pos.bits (U32.shl byte (I64.to_u32 st_pos.nbits)) } in
        let st_n : ZlibInflState := { st_bits with nbits := I64.add st_bits.nbits 8i64 } in
        refill_to st_n need
    else st

/// Take `n` (0..16) bits, LSB-first. Sets `err` instead of returning a Result.
def take_bits (st : ZlibInflState) (n : I64) : ZlibBitsStep :=
    let st2 : ZlibInflState := refill_to st n in
    if I64.lt st2.nbits n
    then
        let step : ZlibBitsStep := { state := bad st2, value := 0i64 } in
        step
    else
        let mask : U32 := U32.sub (U32.shl 1u32 (I64.to_u32 n)) 1u32 in
        let value : I64 := U32.to_i64 (U32.and st2.bits mask) in
        let st_bits : ZlibInflState := { st2 with bits := U32.shr st2.bits (I64.to_u32 n) } in
        let st3 : ZlibInflState := { st_bits with nbits := I64.sub st_bits.nbits n } in
        let step : ZlibBitsStep := { state := st3, value := value } in
        step

/// Drop the partial bits of the current byte (stored blocks start byte-aligned).
def align_bits (st : ZlibInflState) : ZlibInflState :=
    let drop : I64 := I64.rem st.nbits 8i64 in
    let st_bits : ZlibInflState := { st with bits := U32.shr st.bits (I64.to_u32 drop) } in
    { st_bits with nbits := I64.sub st_bits.nbits drop }

// ─── Huffman tables ──────────────────────────────────────────────────

#[terminating]
def reverse_bits_go (c : I64) (len : I64) (k : I64) (rev : I64) : I64 :=
    if I64.lt (I64.sub len 1i64) k
    then rev
    else reverse_bits_go (I64.div c 2i64) len (I64.add k 1i64)
        (I64.add (I64.mul rev 2i64) (I64.and c 1i64))

def reverse_bits (c : I64) (len : I64) : I64 := reverse_bits_go c len 0i64 0i64

#[partial]
def count_lengths (lengths : Shared (Buf I64)) (start : I64) (n : I64)
    (counts : Buf I64) (i : I64) (max : I64) : IO (Pair I64 (Buf I64)) :=
    if I64.lt (I64.sub n 1i64) i
    then IO.pure (Pair.pair max counts)
    else do {
        let len : I64 := Shared.read_with (fn b => Buf.get_i64 b (I64.add start i)) lengths;
        if I64.lt len 1i64
        then count_lengths lengths start n counts (I64.add i 1i64) max
        else do {
            let rd := Buf.get_i64_own counts len;
            match rd {
                Pair.pair c counts1 => do {
                    let counts2 := Buf.set_i64_own counts1 len (I64.add c 1i64);
                    let max2 : I64 := if I64.lt max len then len else max;
                    count_lengths lengths start n counts2 (I64.add i 1i64) max2
                }
            }
        }
    }

#[partial]
def fill_next_code (counts : Shared (Buf I64)) (nc : Buf I64) (len : I64) (code : I64)
    : IO (Buf I64) :=
    if I64.lt 15i64 len
    then IO.pure nc
    else do {
        let c : I64 := Shared.read_with (fn b => Buf.get_i64 b (I64.sub len 1i64)) counts;
        let code2 : I64 := I64.shl (I64.add code c) 1i64;
        let nc2 := Buf.set_i64_own nc len code2;
        fill_next_code counts nc2 (I64.add len 1i64) code2
    }

#[partial]
def fill_entries (tab : Buf I64) (j : I64) (step : I64) (size : I64) (entry : I64)
    : IO (Buf I64) :=
    if I64.lt (I64.sub size 1i64) j
    then IO.pure tab
    else do {
        let tab2 := Buf.set_i64_own tab j entry;
        fill_entries tab2 (I64.add j step) step size entry
    }

#[partial]
def fill_codes (lengths : Shared (Buf I64)) (start : I64) (n : I64) (nc : Buf I64)
    (tab : Buf I64) (size : I64) (i : I64) : IO (Pair (Buf I64) (Buf I64)) :=
    if I64.lt (I64.sub n 1i64) i
    then IO.pure (Pair.pair nc tab)
    else do {
        let len : I64 := Shared.read_with (fn b => Buf.get_i64 b (I64.add start i)) lengths;
        if I64.lt len 1i64
        then fill_codes lengths start n nc tab size (I64.add i 1i64)
        else do {
            let rd := Buf.get_i64_own nc len;
            match rd {
                Pair.pair c nc1 => do {
                    let c2 : I64 := c;
                    let nc2 := Buf.set_i64_own nc1 len (I64.add c2 1i64);
                    let rev : I64 := reverse_bits c2 len;
                    let step : I64 := I64.shl 1i64 len;
                    let entry : I64 := I64.add (I64.shl len 16i64) i;
                    let tab2 <- fill_entries tab rev step size entry;
                    fill_codes lengths start n nc2 tab2 size (I64.add i 1i64)
                }
            }
        }
    }

def build_table (lengths : Shared (Buf I64)) (start : I64) (n : I64) : IO (ZlibHuf) := do {
    let counts_b <- Buf.new_i64 16i64;
    let mc <- count_lengths lengths start n counts_b 0i64 0i64;
    match mc {
        Pair.pair max counts => do {
            let max2 : I64 := max;
            let counts_h : Shared (Buf I64) := Shared.of counts;
            let nc_b <- Buf.new_i64 16i64;
            let nc <- fill_next_code counts_h nc_b 1i64 0i64;
            let size : I64 := if I64.lt max2 1i64 then 1i64 else I64.shl 1i64 max2;
            let tab_b <- Buf.new_i64 size;
            let ft <- fill_codes lengths start n nc tab_b size 0i64;
            match ft {
                Pair.pair _nc tab => do {
                    let h : ZlibHuf := { table := Shared.of tab, maxbits := max2 };
                    IO.pure h
                }
            }
        }
    }
}

/// Decode one symbol, consuming its code bits. Sets `err` on a bad/truncated
/// code instead of returning a Result.
def decode_symbol (h : ZlibHuf) (st : ZlibInflState) : ZlibSymStep :=
    let st2 : ZlibInflState := refill_to st h.maxbits in
    if st2.err
    then
        let step : ZlibSymStep := { state := st2, sym := 0i64 } in
        step
    else
        let mask : I64 := I64.sub (I64.shl 1i64 h.maxbits) 1i64 in
        let idx : I64 := I64.and (U32.to_i64 st2.bits) mask in
        let entry : I64 := Shared.read_with (fn t => Buf.get_i64 t idx) h.table in
        let len : I64 := I64.and (I64.div entry 65536i64) 0xFFFFi64 in
        if I64.lt len 1i64
        then
            let step : ZlibSymStep := { state := bad st2, sym := 0i64 } in
            step
        else if I64.lt st2.nbits len
        then
            let step : ZlibSymStep := { state := bad st2, sym := 0i64 } in
            step
        else
            let st_bits : ZlibInflState := { st2 with bits := U32.shr st2.bits (I64.to_u32 len) } in
            let st3 : ZlibInflState := { st_bits with nbits := I64.sub st_bits.nbits len } in
            let sym : I64 := I64.and entry 0xFFFFi64 in
            let step : ZlibSymStep := { state := st3, sym := sym } in
            step

// ─── Fixed Huffman trees ─────────────────────────────────────────────

#[partial]
def fill_fixed_lit (s : Buf I64) (i : I64) : IO (Buf I64) :=
    if I64.lt 287i64 i
    then IO.pure s
    else do {
        let len : I64 :=
            if I64.lt i 144i64 then 8i64
            else if I64.lt i 256i64 then 9i64
            else if I64.lt i 280i64 then 7i64
            else 8i64;
        let s2 := Buf.set_i64_own s i len;
        fill_fixed_lit s2 (I64.add i 1i64)
    }

#[partial]
def fill_fixed_dist (s : Buf I64) (i : I64) : IO (Buf I64) :=
    if I64.lt 31i64 i
    then IO.pure s
    else do {
        let s2 := Buf.set_i64_own s i 5i64;
        fill_fixed_dist s2 (I64.add i 1i64)
    }

def fixed_lit_lengths : IO (Shared (Buf I64)) := do {
    let b <- Buf.new_i64 288i64;
    let s <- fill_fixed_lit b 0i64;
    IO.pure (Shared.of s)
}

def fixed_dist_lengths : IO (Shared (Buf I64)) := do {
    let b <- Buf.new_i64 32i64;
    let s <- fill_fixed_dist b 0i64;
    IO.pure (Shared.of s)
}

// ─── Stored blocks ───────────────────────────────────────────────────

/// The next stored byte: from the bit buffer's whole bytes first, then from
/// `src` directly.
def stored_byte (st : ZlibInflState) : ZlibBitsStep :=
    if st.err
    then
        let step : ZlibBitsStep := { state := st, value := 0i64 } in
        step
    else if I64.lt 7i64 st.nbits
    then
        let value : I64 := U32.to_i64 (U32.and st.bits 0xFFu32) in
        let st_bits : ZlibInflState := { st with bits := U32.shr st.bits 8u32 } in
        let st2 : ZlibInflState := { st_bits with nbits := I64.sub st_bits.nbits 8i64 } in
        let step : ZlibBitsStep := { state := st2, value := value } in
        step
    else if I64.lt st.pos st.end
    then
        let value : I64 := U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b st.pos) st.src) in
        let st2 : ZlibInflState := { st with pos := I64.add st.pos 1i64 } in
        let step : ZlibBitsStep := { state := st2, value := value } in
        step
    else
        let step : ZlibBitsStep := { state := bad st, value := 0i64 } in
        step

/// Emit `remaining` stored bytes. Self-recursive in tail position. The output
/// handle is threaded owned through the return (see the state's note).
#[partial]
def run_stored (st : ZlibInflState) (out : Buf U8) (remaining : I64) : IO (Pair ZlibInflState (Buf U8)) :=
    if st.err
    then IO.pure (Pair.pair st out)
    else if I64.lt (I64.sub remaining 1i64) 0i64
    then IO.pure (Pair.pair st out)
    else
        let sb : ZlibBitsStep := stored_byte st in
        if sb.state.err
        then IO.pure (Pair.pair sb.state out)
        else if I64.lt sb.state.out_cap sb.state.out_pos
        then IO.pure (Pair.pair (bad sb.state) out)
        else do {
            let out2 := Buf.set_u8_own out sb.state.out_pos (byte_of sb.value);
            let st2 : ZlibInflState := { sb.state with out_pos := I64.add sb.state.out_pos 1i64 };
            run_stored st2 out2 (I64.sub remaining 1i64)
        }

/// Read a stored block's LEN/NLEN and emit its bytes.
def stored_block (st : ZlibInflState) (out : Buf U8) : IO (Pair ZlibInflState (Buf U8)) := do {
    let ast : ZlibInflState := align_bits st;
    let lstep : ZlibBitsStep := take_bits ast 16i64;
    let nstep : ZlibBitsStep := take_bits lstep.state 16i64;
    if nstep.state.err
    then IO.pure (Pair.pair nstep.state out)
    else if Bool.not (I64.beq
        (I64.and (I64.xor lstep.value nstep.value) 0xFFFFi64) 0xFFFFi64)
    then IO.pure (Pair.pair (bad nstep.state) out)
    else run_stored nstep.state out lstep.value
}

// ─── Compressed blocks ───────────────────────────────────────────────

/// Copy `length` bytes from `out_pos - distance`. Self-recursive in tail
/// position; byte-by-byte, so an overlapping copy (`distance == 1`) works.
/// The output handle is threaded owned (read via `get_u8_own`, written via
/// `set_u8_own`) through the return.
#[partial]
def copy_match (st : ZlibInflState) (out : Buf U8) (distance : I64) (length : I64)
    : IO (Pair ZlibInflState (Buf U8)) :=
    if st.err
    then IO.pure (Pair.pair st out)
    else if I64.lt (I64.sub length 1i64) 0i64
    then IO.pure (Pair.pair st out)
    else if I64.lt distance 1i64
    then IO.pure (Pair.pair (bad st) out)
    else if I64.gt distance st.out_pos
    then IO.pure (Pair.pair (bad st) out)
    else if I64.lt st.out_cap st.out_pos
    then IO.pure (Pair.pair (bad st) out)
    else do {
        let rd := Buf.get_u8_own out (I64.sub st.out_pos distance);
        match rd {
            Pair.pair b out1 => do {
                let out2 := Buf.set_u8_own out1 st.out_pos b;
                let st2 : ZlibInflState := { st with out_pos := I64.add st.out_pos 1i64 };
                copy_match st2 out2 distance (I64.sub length 1i64)
            }
        }
    }

/// Decode symbols until end-of-block. Self-recursive in tail position; every
/// length/distance step is inlined so no helper calls back into this loop.
#[partial]
def run_codes (st : ZlibInflState) (out : Buf U8) (lit : ZlibHuf) (dist : ZlibHuf)
    : IO (Pair ZlibInflState (Buf U8)) :=
    if st.err
    then IO.pure (Pair.pair st out)
    else
        let step : ZlibSymStep := decode_symbol lit st in
        if step.state.err
        then IO.pure (Pair.pair step.state out)
        else if I64.beq step.sym 256i64
        then IO.pure (Pair.pair step.state out)
        else if I64.lt step.sym 256i64
        then
            if I64.lt step.state.out_cap step.state.out_pos
            then IO.pure (Pair.pair (bad step.state) out)
            else do {
                let out2 := Buf.set_u8_own out step.state.out_pos (byte_of step.sym);
                let st2 : ZlibInflState := {
                    step.state with out_pos := I64.add step.state.out_pos 1i64 };
                run_codes st2 out2 lit dist
            }
        else if I64.lt 285i64 step.sym
        then IO.pure (Pair.pair (bad step.state) out)
        else do {
            let idx : I64 := I64.sub step.sym 257i64;
            let lbase : I64 := Array.get_or length_base idx 0i64;
            let lextra : I64 := Array.get_or length_extra_bits idx 0i64;
            let lstep : ZlibBitsStep := take_bits step.state lextra;
            let len : I64 := I64.add lbase lstep.value;
            let dstep : ZlibSymStep := decode_symbol dist lstep.state;
            if dstep.state.err
            then IO.pure (Pair.pair dstep.state out)
            else if I64.lt 29i64 dstep.sym
            then IO.pure (Pair.pair (bad dstep.state) out)
            else do {
                let dbase : I64 := Array.get_or dist_base dstep.sym 0i64;
                let dextra : I64 := Array.get_or dist_extra_bits dstep.sym 0i64;
                let bstep : ZlibBitsStep := take_bits dstep.state dextra;
                let distance : I64 := I64.add dbase bstep.value;
                let cm <- copy_match bstep.state out distance len;
                match cm {
                    Pair.pair cst out2 => run_codes cst out2 lit dist
                }
            }
        }

// ─── Dynamic blocks ──────────────────────────────────────────────────

/// Read `hclen` 3-bit code-length code lengths into the 19-entry `cl`.
#[partial]
def read_cl_lengths (st : ZlibInflState) (cl : Buf I64) (hclen : I64) (i : I64)
    : IO (Pair ZlibInflState (Buf I64)) :=
    if st.err
    then IO.pure (Pair.pair st cl)
    else if I64.lt (I64.sub hclen 1i64) i
    then IO.pure (Pair.pair st cl)
    else
        let step : ZlibBitsStep := take_bits st 3i64 in
        if step.state.err
        then IO.pure (Pair.pair step.state cl)
        else do {
            let slot : I64 := Array.get_or cl_order i 0i64;
            let cl2 := Buf.set_i64_own cl slot step.value;
            read_cl_lengths step.state cl2 hclen (I64.add i 1i64)
        }

/// Fill `count` copies of `value` at `lens[i..]`, then resume.
#[partial]
def fill_lengths (st : ZlibInflState) (lens : Buf I64) (total : I64) (i : I64)
    (value : I64) (count : I64) : IO (Pair ZlibInflState (Buf I64)) :=
    if st.err
    then IO.pure (Pair.pair st lens)
    else if I64.lt total (I64.add i count)
    then IO.pure (Pair.pair (bad st) lens)
    else if I64.lt (I64.sub count 1i64) 0i64
    then IO.pure (Pair.pair st lens)
    else do {
        let lens2 := Buf.set_i64_own lens i value;
        fill_lengths st lens2 total (I64.add i 1i64) value (I64.sub count 1i64)
    }

/// Decode `total` literal/distance code lengths into `lens`. `i` is the next
/// slot and `prev` the previous length (-1 before the first).
#[partial]
def read_lengths (cl_huf : ZlibHuf) (st : ZlibInflState) (lens : Buf I64)
    (total : I64) (i : I64) (prev : I64) : IO (Pair ZlibInflState (Buf I64)) :=
    if st.err
    then IO.pure (Pair.pair st lens)
    else if I64.lt (I64.sub total 1i64) i
    then IO.pure (Pair.pair st lens)
    else
        let step : ZlibSymStep := decode_symbol cl_huf st in
        if step.state.err
        then IO.pure (Pair.pair step.state lens)
        else if I64.lt step.sym 16i64
        then do {
            let lens2 := Buf.set_i64_own lens i step.sym;
            read_lengths cl_huf step.state lens2 total (I64.add i 1i64) step.sym
        }
        else if I64.beq step.sym 16i64
        then
            if I64.lt prev 0i64
            then IO.pure (Pair.pair (bad step.state) lens)
            else
                let b : ZlibBitsStep := take_bits step.state 2i64 in
                let count : I64 := I64.add 3i64 b.value in
                fill_then_read cl_huf b.state lens total i prev count
        else if I64.beq step.sym 17i64
        then
            let b : ZlibBitsStep := take_bits step.state 3i64 in
            let count : I64 := I64.add 3i64 b.value in
            fill_then_read cl_huf b.state lens total i 0i64 count
        else if I64.beq step.sym 18i64
        then
            let b : ZlibBitsStep := take_bits step.state 7i64 in
            let count : I64 := I64.add 11i64 b.value in
            fill_then_read cl_huf b.state lens total i 0i64 count
        else IO.pure (Pair.pair (bad step.state) lens)

/// Fill a repeat run, then continue `read_lengths` past it.
#[terminating]
def fill_then_read (cl_huf : ZlibHuf) (st : ZlibInflState) (lens : Buf I64)
    (total : I64) (i : I64) (value : I64) (count : I64) : IO (Pair ZlibInflState (Buf I64)) := do {
    let filled <- fill_lengths st lens total i value count;
    match filled {
        Pair.pair fst lens2 => do {
            let fst2 : ZlibInflState := fst;
            if fst2.err
            then IO.pure (Pair.pair fst2 lens2)
            else read_lengths cl_huf fst2 lens2 total (I64.add i count) value
        }
    }
}

/// Read the dynamic-block header, build its trees, and decode symbols.
def dynamic_block (st : ZlibInflState) (out : Buf U8) : IO (Pair ZlibInflState (Buf U8)) := do {
    let h1 : ZlibBitsStep := take_bits st 5i64;
    let h2 : ZlibBitsStep := take_bits h1.state 5i64;
    let h3 : ZlibBitsStep := take_bits h2.state 4i64;
    let hlit : I64 := I64.add h1.value 257i64;
    let hdist : I64 := I64.add h2.value 1i64;
    let hclen : I64 := I64.add h3.value 4i64;
    if h3.state.err
    then IO.pure (Pair.pair h3.state out)
    else do {
        let cl_b <- Buf.new_i64 19i64;
        let after_cl <- read_cl_lengths h3.state cl_b hclen 0i64;
        match after_cl {
            Pair.pair acl_state cl => do {
                let acl2 : ZlibInflState := acl_state;
                if acl2.err
                then IO.pure (Pair.pair acl2 out)
                else do {
                    let cl_h : Shared (Buf I64) := Shared.of cl;
                    let cl_huf <- build_table cl_h 0i64 19i64;
                    let total : I64 := I64.add hlit hdist;
                    let lens_b <- Buf.new_i64 total;
                    let after_lens <- read_lengths cl_huf acl2 lens_b total 0i64 (-1i64);
                    match after_lens {
                        Pair.pair al_state lens => do {
                            let al2 : ZlibInflState := al_state;
                            if al2.err
                            then IO.pure (Pair.pair al2 out)
                            else do {
                                let lens_h : Shared (Buf I64) := Shared.of lens;
                                if Bool.not (I64.lt 0i64 (Shared.read_with (fn b => Buf.get_i64 b 256i64) lens_h))
                                then IO.pure (Pair.pair (bad al2) out)
                                else do {
                                    let lit <- build_table lens_h 0i64 hlit;
                                    let dist <- build_table lens_h hlit hdist;
                                    run_codes al2 out lit dist
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// ─── Block loop ──────────────────────────────────────────────────────

/// Decode blocks until BFINAL. Self-recursive across blocks; each block's
/// inner loop is self-recursive too, so the stack depth is O(blocks), not
/// O(symbols).
#[partial]
def blocks (st : ZlibInflState) (out : Buf U8) (lit : ZlibHuf) (dist : ZlibHuf)
    : IO (Pair ZlibInflState (Buf U8)) :=
    if st.err
    then IO.pure (Pair.pair st out)
    else
        let hdr : ZlibBitsStep := take_bits st 3i64 in
        if hdr.state.err
        then IO.pure (Pair.pair hdr.state out)
        else
            let bfinal : I64 := I64.and hdr.value 1i64 in
            let btype : I64 := I64.and (I64.div hdr.value 2i64) 3i64 in
            if I64.beq btype 0i64
            then do {
                let s2 <- stored_block hdr.state out;
                match s2 {
                    Pair.pair s2st out2 => do {
                        let s2st2 : ZlibInflState := s2st;
                        if s2st2.err || I64.beq bfinal 1i64
                        then IO.pure (Pair.pair s2st2 out2)
                        else blocks s2st2 out2 lit dist
                    }
                }
            }
            else if I64.beq btype 1i64
            then do {
                let s2 <- run_codes hdr.state out lit dist;
                match s2 {
                    Pair.pair s2st out2 => do {
                        let s2st2 : ZlibInflState := s2st;
                        if s2st2.err || I64.beq bfinal 1i64
                        then IO.pure (Pair.pair s2st2 out2)
                        else blocks s2st2 out2 lit dist
                    }
                }
            }
            else if I64.beq btype 2i64
            then do {
                let s2 <- dynamic_block hdr.state out;
                match s2 {
                    Pair.pair s2st out2 => do {
                        let s2st2 : ZlibInflState := s2st;
                        if s2st2.err || I64.beq bfinal 1i64
                        then IO.pure (Pair.pair s2st2 out2)
                        else blocks s2st2 out2 lit dist
                    }
                }
            }
            else IO.pure (Pair.pair (bad hdr.state) out)

// ─── zlib wrapper ────────────────────────────────────────────────────

def check_zlib_header (zdata : Shared (Buf U8)) (zlen : I64) : Result String Unit :=
    if I64.lt zlen 6i64
    then Result.err "zlib stream is too short"
    else
        let cmf : I64 := U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b 0i64) zdata) in
        let flg : I64 := U8.to_i64 (Shared.read_with (fn b => Buf.get_u8 b 1i64) zdata) in
        let cm : I64 := I64.and cmf 0x0Fi64 in
        let cinfo : I64 := I64.div cmf 16i64 in
        let fcheck : I64 := I64.rem (I64.add (I64.mul cmf 256i64) flg) 31i64 in
        let fdict : I64 := I64.and flg 0x20i64 in
        if Bool.not (I64.beq cm 8i64)
        then Result.err "not a zlib stream: compression method is not deflate"
        else if I64.gt cinfo 7i64
        then Result.err "bad zlib window size"
        else if Bool.not (I64.beq fcheck 0i64)
        then Result.err "bad zlib header check"
        else if Bool.not (I64.beq fdict 0i64)
        then Result.err "zlib preset dictionaries are not supported"
        else Result.ok Unit.unit

def be32_at (b : Shared (Buf U8)) (at : I64) : U32 :=
    Shared.read_with (fn buf =>
        U32.or
            (U32.or (U32.shl (U8.to_u32 (Buf.get_u8 buf at)) 24u32)
                (U32.shl (U8.to_u32 (Buf.get_u8 buf (I64.add at 1i64))) 16u32))
            (U32.or (U32.shl (U8.to_u32 (Buf.get_u8 buf (I64.add at 2i64))) 8u32)
                (U8.to_u32 (Buf.get_u8 buf (I64.add at 3i64))))) b

/// After the final block: recover the stream end, check the Adler-32 trailer,
/// and require the output to be exactly the declared size.
def finish_inflate (st : ZlibInflState) (out : Buf U8) (zdata : Shared (Buf U8)) (zlen : I64)
    (out_size : I64) : IO (Result String I64) := do {
    let st1 : ZlibInflState := align_bits st;
    let extra : I64 := I64.div st1.nbits 8i64;
    let stream_end : I64 := I64.sub st1.pos extra;
    if Bool.not (I64.beq stream_end (I64.sub zlen 4i64))
    then IO.pure (Result.err "trailing bytes after the deflate stream")
    else if Bool.not (I64.beq st1.out_pos out_size)
    then IO.pure (Result.err "deflate output size does not match the header")
    else
        let expect : U32 := be32_at zdata (I64.sub zlen 4i64) in
        let got : U32 := adler32_buf (Shared.of out) 0i64 out_size in
        if Bool.not (U32.beq expect got)
        then IO.pure (Result.err "zlib Adler-32 mismatch")
        else IO.pure (Result.ok out_size)
}

/// Decode a zlib stream into `out`, which must be `out_size` bytes. Answers
/// the number of bytes produced (`out_size` on success).
///
/// The caller's `Shared` output handle is read once into an owned handle
/// (`Shared.read_with` hands the payload to the lambda), which the decode loops
/// then thread through `Buf.set_u8_own`; the writes land in the same buffer
/// the caller's handle views, so the public signature is unchanged.
pub def inflate_into (zdata : Shared (Buf U8)) (zlen : I64) (out : Shared (Buf U8))
    (out_size : I64) : IO (Result String I64) :=
    match check_zlib_header zdata zlen {
        Result.err e => IO.pure (Result.err e),
        // The body IS an `IO` action, so it is read through the view and the
        // owned buffer is cloned out of it (`Buf U8` is `Copy`).
        Result.ok _ => Shared.with_view out (fn v =>
            inflate_body zdata zlen (View.clone v) out_size),
    }

def inflate_body (zdata : Shared (Buf U8)) (zlen : I64) (out : Buf U8)
    (out_size : I64) : IO (Result String I64) := do {
    let lit_len <- fixed_lit_lengths;
    let dist_len <- fixed_dist_lengths;
    let lit <- build_table lit_len 0i64 288i64;
    let dist <- build_table dist_len 0i64 32i64;
    let st : ZlibInflState := {
        src := zdata, pos := 2i64, end := zlen, bits := 0u32, nbits := 0i64,
        out_pos := 0i64, out_cap := out_size, err := false,
    };
    let done <- blocks st out lit dist;
    match done {
        Pair.pair final out2 => do {
            let final2 : ZlibInflState := final;
            if final2.err
            then IO.pure (Result.err "invalid or truncated deflate stream")
            else finish_inflate final2 out2 zdata zlen out_size
        }
    }
}

/// Decode a zlib stream, allocating an `out_size` output buffer.
pub def zlib_uncompress (zdata : Shared (Buf U8)) (zlen : I64) (out_size : I64)
    : IO (Result String (Shared (Buf U8))) := do {
    let out_b <- Buf.new_u8 out_size;
    let out : Shared (Buf U8) := Shared.of out_b;
    let r <- inflate_into zdata zlen out out_size;
    match r {
        Result.err e => IO.pure (Result.err e),
        Result.ok _ => IO.pure (Result.ok out),
    }
}
