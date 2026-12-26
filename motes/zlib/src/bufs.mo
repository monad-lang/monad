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
use std::buf {Buf, Buf.get_u8, Buf.length, Buf.new_u8, Buf.set_u8_own}

/// A fresh `Buf U8` holding `xs`.
///
/// `xs` is measured (for the allocation size) and then walked, which is two
/// uses of an affine `List U8`, so the walk goes through a bare alias. The
/// buffer is built by threading the owned handle through `Buf.set_u8_own`
/// (a write through a `Shared` view is untypeable) and wrapped once at the
/// end, so callers still receive a `Shared (Buf U8)`.
pub def list_to_buf (xs : List U8) : IO (Shared (Buf U8)) := do {
    let xs2 := xs;
    let n : I64 := List.length xs2;
    let b <- Buf.new_u8 n;
    let filled <- list_to_buf_go b xs2 0i64;
    IO.pure (Shared.of filled)
}

#[terminating]
def list_to_buf_go (s : Buf U8) (xs : List U8) (i : I64) : IO (Buf U8) :=
    match xs {
        List.empty => IO.pure s,
        List.cons x rest => do {
            let s2 := Buf.set_u8_own s i x;
            list_to_buf_go s2 rest (I64.add i 1i64)
        },
    }

/// The first `Buf.length s` bytes of `s`, in order.
pub def buf_to_list (s : Shared (Buf U8)) : IO (List U8) := do {
    let n : I64 := Shared.read_with (fn b => Buf.length b) s;
    IO.pure (List.reverse (buf_to_list_go s n 0i64 List.empty))
}

#[partial]
def buf_to_list_go (s : Shared (Buf U8)) (n : I64) (i : I64) (acc : List U8) : List U8 :=
    if I64.lt (I64.sub n 1i64) i
    then acc
    else buf_to_list_go s n (I64.add i 1i64)
        (List.cons (Shared.read_with (fn b => Buf.get_u8 b i) s) acc)
