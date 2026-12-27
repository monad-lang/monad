/// Strict LEB128, the decode primitive the whole module format rests on.
///
/// "Strict" is the point: the spec bounds an unsigned integer at
/// `ceil(bits / 7)` bytes, rejects an over-long encoding, and requires the
/// final byte's unused bits to be zero (unsigned) or a sign extension
/// (signed). A permissive decoder accepts modules the oracle rejects, which
/// would make every differential test a false alarm before it started.
///
/// `U8` has no bitwise surface in `init` (`init/src/number.mo` exposes only
/// `add`/`sub`/`mul`/`div`/`eq`/`lt`/`gt`/`to_*` for `U8`), so a byte mask is
/// written through `I64`: `I64.and (U8.to_i64 b) 127`. `U8.to_u64` exists but
/// is not `pub`, so the accumulator widens through `I64.to_u64`.
use std::list {}

use lib::error {WvDecodeError, wv_decode_error}
use lib::bytes {WvBytes, wv_take, WvBytes.position}

/// Test the continuation bit (0x80) of a LEB128 byte.
def wv_is_cont (b : U8) : Bool := I64.beq (I64.and (U8.to_i64 b) 128i64) 128i64

/// The low seven bits of a LEB128 byte.
def wv_payload (b : U8) : I64 := I64.and (U8.to_i64 b) 127i64

/// `a >= b` without relying on an operator instance at a definition site.
def wv_ge (a : I64) (b : I64) : Bool := Bool.not (I64.lt a b)

/// Sign-extend `v` from bit `p - 1` into all higher bits. `p` is in 1..63
/// (64 needs no extension, and a shift by 64 is undefined).
def wv_sext_from (v : I64) (p : I64) : I64 :=
    let s : I64 := I64.sub 64i64 p in
    I64.shr (I64.shl v s) s

/// Keep only the low `bits` bits of the accumulator.
def wv_mask (acc : U64) (bits : I64) : U64 :=
    if wv_ge bits 64i64
    then acc
    else U64.and acc (U64.sub (U64.shl 1u64 (I64.to_u64 bits)) 1u64)

/// Unsigned LEB128 of at most `bits` bits. The recursion threads the byte
/// list itself rather than the rebuilt cursor, so the structural rule sees
/// the descent: `more` is a strict subterm of `rest`.
def wv_uleb_go
    (rest : List U8) (pos : I64) (bits : I64) (shift : I64) (acc : U64)
    : Result WvDecodeError (Pair WvBytes U64) :=
    match rest {
        List.empty => Result.err (wv_decode_error pos "unexpected end of input"),
        List.cons byte more =>
            let payload : I64 := wv_payload byte in
            let acc2 : U64 :=
                U64.or acc (U64.shl (I64.to_u64 payload) (I64.to_u64 shift)) in
            let last : Bool := wv_ge shift (I64.sub bits 7i64) in
            let pos1 : I64 := I64.add pos 1i64 in
            if wv_is_cont byte then
                if last then
                    Result.err (wv_decode_error pos1 "LEB128 integer too long")
                else wv_uleb_go more pos1 bits (I64.add shift 7i64) acc2
            else
                let outcome : Result WvDecodeError U64 :=
                    if last then
                        let meaningful : I64 := I64.sub bits shift in
                        let high : I64 := I64.shr payload meaningful in
                        if I64.beq high 0i64
                        then Result.ok (wv_mask acc2 bits)
                        else Result.err (wv_decode_error pos1 "LEB128 integer too large")
                    else Result.ok acc2 in
                match outcome {
                    Result.err e => Result.err e,
                    Result.ok v =>
                        let nx : WvBytes := { rest := more, pos := pos1 } in
                        Result.ok (Pair.pair nx v),
                },
    }

pub def wv_uleb (b : WvBytes) (bits : I64) : Result WvDecodeError (Pair WvBytes U64) :=
    match b {
        { rest, pos } => wv_uleb_go rest pos bits 0i64 0u64,
    }

/// The signed value the accumulated bits encode, sign-extended from the
/// width actually written (or from `bits` when the encoding is full width).
def wv_sleb_value (acc : U64) (bits : I64) (total : I64) : I64 :=
    let raw : I64 := U64.to_i64 acc in
    let p : I64 := if wv_ge total bits then bits else total in
    if wv_ge p 64i64 then raw else wv_sext_from raw p

/// Signed LEB128 of at most `bits` bits. The final byte's unused bits must be
/// a faithful sign extension of the value, or the encoding is over-wide.
/// Like `wv_uleb_go`, the recursion threads the byte list so the structural
/// rule sees the descent.
def wv_sleb_go
    (rest : List U8) (pos : I64) (bits : I64) (shift : I64) (acc : U64)
    : Result WvDecodeError (Pair WvBytes I64) :=
    match rest {
        List.empty => Result.err (wv_decode_error pos "unexpected end of input"),
        List.cons byte more =>
            let payload : I64 := wv_payload byte in
            let acc2 : U64 :=
                U64.or acc (U64.shl (I64.to_u64 payload) (I64.to_u64 shift)) in
            let last : Bool := wv_ge shift (I64.sub bits 7i64) in
            let pos1 : I64 := I64.add pos 1i64 in
            if wv_is_cont byte then
                if last then
                    Result.err (wv_decode_error pos1 "LEB128 signed integer too long")
                else wv_sleb_go more pos1 bits (I64.add shift 7i64) acc2
            else
                let total : I64 := I64.add shift 7i64 in
                let outcome : Result WvDecodeError I64 :=
                    if last then
                        let meaningful : I64 := I64.sub bits shift in
                        let sign : I64 := I64.and (I64.shr payload (I64.sub meaningful 1i64)) 1i64 in
                        let high : I64 := I64.shr payload meaningful in
                        let expect : I64 :=
                            if I64.beq sign 1i64
                            then I64.sub (I64.shl 1i64 (I64.sub 7i64 meaningful)) 1i64
                            else 0i64 in
                        if I64.beq high expect
                        then Result.ok (wv_sleb_value acc2 bits total)
                        else Result.err (wv_decode_error pos1 "LEB128 signed integer too large")
                    else Result.ok (wv_sleb_value acc2 bits total) in
                match outcome {
                    Result.err e => Result.err e,
                    Result.ok v =>
                        let nx : WvBytes := { rest := more, pos := pos1 } in
                        Result.ok (Pair.pair nx v),
                },
    }

pub def wv_sleb (b : WvBytes) (bits : I64) : Result WvDecodeError (Pair WvBytes I64) :=
    match b {
        { rest, pos } => wv_sleb_go rest pos bits 0i64 0u64,
    }

/// A 32-bit unsigned LEB128 as a non-negative `I64` (indices and lengths).
pub def wv_u32 (b : WvBytes) : Result WvDecodeError (Pair WvBytes I64) :=
    match wv_uleb b 32i64 {
        Result.err e => Result.err e,
        Result.ok pr =>
            match pr {
                Pair.pair next v => Result.ok (Pair.pair next (U64.to_i64 v)),
            },
    }

/// A 64-bit unsigned LEB128.
pub def wv_u64 (b : WvBytes) : Result WvDecodeError (Pair WvBytes U64) :=
    wv_uleb b 64i64

/// A 32-bit signed LEB128.
pub def wv_s32 (b : WvBytes) : Result WvDecodeError (Pair WvBytes I64) :=
    wv_sleb b 32i64

/// A 64-bit signed LEB128.
pub def wv_s64 (b : WvBytes) : Result WvDecodeError (Pair WvBytes I64) :=
    wv_sleb b 64i64

/// A 33-bit signed LEB128: the block-type encoding (a valtype byte, -64 for
/// the empty type, or a non-negative type index).
pub def wv_s33 (b : WvBytes) : Result WvDecodeError (Pair WvBytes I64) :=
    wv_sleb b 33i64
