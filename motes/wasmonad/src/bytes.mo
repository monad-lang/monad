/// The byte cursor every decoder threads.
///
/// The image is a `List U8` (what `IO.read_file_bytes` returns), not a
/// `String`: a `.wasm` is arbitrary bytes, and `String.get` pays a full
/// `strlen` per non-zero index in compiled code, so a byte-indexed scan over
/// a string would be quadratic. A list cons is O(1); position is absolute so
/// every diagnostic can name the byte in the module image.
use std::list {}

use lib::error {WvDecodeError, wv_decode_error}

/// A cursor over `rest`, whose first byte sits at absolute `pos`.
pub struct WvBytes {
    rest : List U8,
    pos : I64,
}

pub def wv_bytes (bytes : List U8) : WvBytes :=
    let b : WvBytes := { rest := bytes, pos := 0i64 } in b

pub def WvBytes.position (b : WvBytes) : I64 := b.pos

pub def WvBytes.is_empty (b : WvBytes) : Bool := List.is_empty b.rest

/// Read one byte and advance. A `Result`, not a trap: a truncated module is
/// a decode error, which the spec distinguishes from a runtime trap.
pub def wv_take (b : WvBytes) : Result WvDecodeError (Pair WvBytes U8) :=
    match b {
        { rest, pos } =>
            match rest {
                List.empty => Result.err (wv_decode_error pos "unexpected end of input"),
                List.cons x more =>
                    let next : WvBytes := { rest := more, pos := I64.add pos 1i64 } in
                    Result.ok (Pair.pair next x),
            },
    }

/// Read exactly `n` bytes, in order. A short read is an error positioned
/// where the input ended. The recursion threads the byte list itself rather
/// than the rebuilt cursor, so the structural rule sees the descent: `more`
/// is a strict subterm of `rest`.
def wv_take_n_go
    (rest : List U8) (pos : I64) (n : I64) (acc : List U8)
    : Result WvDecodeError (Pair WvBytes (List U8)) :=
    if I64.beq n 0i64 then
        let out : List U8 := List.reverse acc in
        let b : WvBytes := { rest := rest, pos := pos } in
        Result.ok (Pair.pair b out)
    else
        match rest {
            List.empty => Result.err (wv_decode_error pos "unexpected end of input"),
            List.cons byte more =>
                wv_take_n_go more (I64.add pos 1i64) (I64.sub n 1i64) (List.cons byte acc),
        }

pub def wv_take_n (b : WvBytes) (n : I64) : Result WvDecodeError (Pair WvBytes (List U8)) :=
    match b {
        { rest, pos } =>
            if I64.lt n 0i64
            then Result.err (wv_decode_error pos "negative byte count")
            else wv_take_n_go rest pos n List.empty,
    }

/// `wv_take_n` that also hands back a cursor over just the taken bytes, so a
/// section body can be decoded with absolute positions preserved.
pub def wv_take_cursor
    (b : WvBytes) (n : I64)
    : Result WvDecodeError (Pair WvBytes WvBytes) :=
    match b {
        { rest, pos } =>
            let cur : WvBytes := { rest := rest, pos := pos } in
            match wv_take_n cur n {
                Result.err e => Result.err e,
                Result.ok pr =>
                    match pr {
                        Pair.pair next taken =>
                            let sub : WvBytes := { rest := taken, pos := pos } in
                            Result.ok (Pair.pair next sub),
                    },
            },
    }

/// The cursor and its position, so a decoder can read the offset of the byte
/// it is about to consume without a second borrow.
pub def wv_pos (b : WvBytes) : Pair WvBytes I64 :=
    match b {
        { rest, pos } =>
            let cur : WvBytes := { rest := rest, pos := pos } in
            Pair.pair cur pos,
    }
