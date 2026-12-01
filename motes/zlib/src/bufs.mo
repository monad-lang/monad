/// `List U8` <-> `Buf U8` helpers, using only the ungated `Buf` natives.
///
/// `std` has `Buf.of_list` / `Buf.of_bytebuf`, but both are behind the `buf`
/// feature and absent from the stock nightly; there is no `Buf U8 -> List U8`
/// at all. These two defs close both gaps with `Buf.new_u8`, `Buf.get_u8` and
/// `Buf.set_u8`, so every caller (this mote's tests included) stays
/// feature-free.
///
/// The shapes mirror `std/src/buf.mo`'s `Buf.from_list_f32` /
/// `Buf.to_list_f32`: the List -> Buf direction writes under `IO` and returns
/// the shared handle; the other direction reads through the handle and
/// reverses the accumulator once.
use std::buf {Buf, Buf.get_u8, Buf.length, Buf.new_u8, Buf.set_u8}

/// A fresh `Buf U8` holding `xs`.
///
/// `xs` is measured (for the allocation size) and then walked, which is two
/// uses of an affine `List U8`. A `Shared` handle makes the second a read of
/// the same value rather than a second move (`Shared.of` is a borrow).
pub def list_to_buf (xs : List U8) : IO (Shared (Buf U8)) := do {
    let shared : Shared (List U8) := Shared.of xs;
    let n : I64 := List.length (Shared.get shared);
    let b <- Buf.new_u8 n;
    let s := Shared.of b;
    let _ <- list_to_buf_go s (Shared.get shared) 0i64;
    IO.pure s
}

#[terminating]
def list_to_buf_go (s : Shared (Buf U8)) (xs : List U8) (i : I64) : IO Unit :=
    match xs {
        List.empty => IO.pure Unit.unit,
        List.cons x rest => do {
            let _ <- Buf.set_u8 (Shared.get s) i x;
            list_to_buf_go s rest (I64.add i 1i64)
        },
    }

/// The first `Buf.length s` bytes of `s`, in order.
pub def buf_to_list (s : Shared (Buf U8)) : IO (List U8) := do {
    let n : I64 := Buf.length s;
    IO.pure (List.reverse (buf_to_list_go s n 0i64 List.empty))
}

#[partial]
def buf_to_list_go (s : Shared (Buf U8)) (n : I64) (i : I64) (acc : List U8) : List U8 :=
    if I64.lt (I64.sub n 1i64) i
    then acc
    else buf_to_list_go s n (I64.add i 1i64) (List.cons (Buf.get_u8 s i) acc)
