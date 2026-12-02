/// GPU kernels that actually run: built with `MONAD_GPU_CHIP=sm_75` (or
/// `monad build --gpu-chip sm_75`), each kernel is compiled to PTX and
/// launched through `runtime/src/cuda_shim.c`, and its result is compared
/// here against an ordinary Monad reference loop.
///
/// The sizes are chosen for the mapping Phase 4 landed: saxpy's outermost
/// walk becomes the x-grid, so 1000 elements over 128-thread blocks needs
/// eight blocks and the `gid < n` guard fires on the last one. The matmul's
/// outer walk becomes the grid too (one thread per row; the inner two walks
/// stay `scf.for`). The values are small integers, exactly representable in
/// `F32`, so any mismatch is a driver/ABI bug rather than rounding.
///
/// ## Bare buffers wherever the affine rule allows them
///
/// A read is a `Buf.get_f32` on a *borrowed view* (`Shared.of b` at the read
/// site), so a buffer that is only read stays a plain `Buf F32` parameter and
/// is passed on unchanged. Only the destination of a kernel walk keeps a
/// long-lived `Shared` handle: the walk writes it on every iteration, and the
/// kernel must still return that parameter (`IO.pure dst`), which a bare
/// `Buf` could not do because handing it to a write consumes it.
///
/// Run by `scripts/check-gpu-execution.sh`, never by the default sweep.
use std::buf {
    Buf, Buf.from_list_f32, Buf.get_f32, Buf.new_f32, Buf.set_f32,
}
open IO {println}

/// The pure consume-and-return write, declared locally.
///
/// `init/src/buf.mo` keeps this surface behind `init/buf-linear` while a
/// published nightly catches up with its wrap kind, so a mote that wants it
/// declares the same wired target package-private (the `motes/wasmonad`
/// precedent). Threading the returned handle is what lets a plain `Buf`
/// destination cross an iteration without `Shared`.
#[native "buf_set_f32_own"]
priv def buf_set_f32_own (b : Buf F32) (i : I64) (v : F32) : Buf F32

// ─── the kernels ─────────────────────────────────────────────────────

/// `dst[i] = a * x[i] + y[i]` for `i` in `[0, 1000)`.
#[kernel]
def saxpy (dst : Buf F32) (x : Buf F32) (y : Buf F32)
    (n : I64) (xn : I64) (yn : I64) (a : F32) : IO (Buf F32) := do {
    let _u <- saxpy_loop (Shared.of dst) x y 0 n a;
    IO.pure dst
}

#[terminating]
def saxpy_loop (dst : Shared (Buf F32)) (x : Buf F32) (y : Buf F32)
    (i : I64) (n : I64) (a : F32) : IO Unit :=
    if I64.lt i n
    then do {
        let _w <- Buf.set_f32 (Shared.get dst) i
            (a * Buf.get_f32 (Shared.of x) i + Buf.get_f32 (Shared.of y) i);
        saxpy_loop dst x y (i + 1) n a
    }
    else IO.pure Unit.unit

/// A flat 8x8 `c = a * b`; the reduction goes through `c` so no loop needs
/// `scf.for` `iter_args`.
#[kernel]
def matmul (a : Buf F32) (b : Buf F32) (c : Buf F32)
    (la : I64) (lb : I64) (lc : I64)
    (m : I64) (n : I64) (kdim : I64) : IO (Buf F32) := do {
    let _u <- matmul_i (Shared.of a) (Shared.of b) (Shared.of c) 0 m n kdim;
    IO.pure c
}

// The three matmul walks keep `Shared` for all three buffers: each level
// passes the same inputs to the inner walk AND to its own recursive call,
// and the destination is read-modified-rewritten at every step. That is the
// affine rule's shape, not a choice.

#[terminating]
def matmul_i (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Shared (Buf F32))
    (i : I64) (m : I64) (n : I64) (kdim : I64) : IO Unit :=
    if I64.lt i m
    then do {
        let _j <- matmul_j a b c i 0 n kdim;
        matmul_i a b c (i + 1) m n kdim
    }
    else IO.pure Unit.unit

#[terminating]
def matmul_j (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Shared (Buf F32))
    (i : I64) (j : I64) (n : I64) (kdim : I64) : IO Unit :=
    if I64.lt j n
    then do {
        let _k <- matmul_k a b c i j 0 n kdim;
        matmul_j a b c i (j + 1) n kdim
    }
    else IO.pure Unit.unit

#[terminating]
def matmul_k (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Shared (Buf F32))
    (i : I64) (j : I64) (p : I64) (n : I64) (kdim : I64) : IO Unit :=
    if I64.lt p kdim
    then do {
        let idx := i * n + j;
        let v := Buf.get_f32 c idx
            + Buf.get_f32 a (i * kdim + p) * Buf.get_f32 b (p * n + j);
        let _w <- Buf.set_f32 (Shared.get c) idx v;
        matmul_k a b c i j (p + 1) n kdim
    }
    else IO.pure Unit.unit

// ─── the reference loops (ordinary Monad, no MLIR) ───────────────────

/// The same saxpy as a pure consume-and-return loop: no `Shared` parameter,
/// the destination handle is threaded by the write itself.
#[terminating]
def ref_saxpy (dst : Buf F32) (x : Buf F32) (y : Buf F32)
    (i : I64) (n : I64) (a : F32) : Buf F32 :=
    if I64.lt i n
    then ref_saxpy
        (buf_set_f32_own dst i
            (a * Buf.get_f32 (Shared.of x) i + Buf.get_f32 (Shared.of y) i))
        x y (i + 1) n a
    else dst

#[terminating]
def ref_matmul (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (m : I64) (n : I64) (kdim : I64) : Buf F32 :=
    if I64.lt i m
    then ref_matmul a b (ref_matmul_row a b c i 0 n kdim) (i + 1) m n kdim
    else c

#[terminating]
def ref_matmul_row (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (n : I64) (kdim : I64) : Buf F32 :=
    if I64.lt j n
    then ref_matmul_row a b (ref_matmul_cell a b c i j 0 n kdim) i (j + 1) n kdim
    else c

#[terminating]
def ref_matmul_cell (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (p : I64) (n : I64) (kdim : I64) : Buf F32 :=
    if I64.lt p kdim
    then
        let idx := i * n + j in
        let v := Buf.get_f32 (Shared.of c) idx
            + Buf.get_f32 a (i * kdim + p) * Buf.get_f32 b (p * n + j) in
        ref_matmul_cell a b (buf_set_f32_own c idx v) i j (p + 1) n kdim
    else c

// ─── inputs and comparison ───────────────────────────────────────────

/// `[i, i+1, ..., n-1]` as `F32`.
#[terminating]
def index_list (n : I64) (i : I64) : List F32 :=
    if I64.lt i n
    then List.cons (F64.to_f32 (I64.to_f64 i)) (index_list n (i + 1))
    else List.empty

#[terminating]
def repeat_f32 (n : I64) (v : F32) : List F32 :=
    if I64.lt 0 n then List.cons v (repeat_f32 (n - 1) v) else List.empty

def abs_f64 (x : F64) : F64 := if F64.gt 0.0 x then 0.0 - x else x

/// `|a - b| < 0.001`. The values here are exact, but the plan's F32
/// criterion is a tolerance, and comparing with `F32.beq` would turn a
/// future non-integer fixture into a flaky test.
def close_enough (a b : F32) : Bool :=
    F64.gt 0.001 (abs_f64 (F32.to_f64 a - F32.to_f64 b))

#[terminating]
def same_buffer (a : Buf F32) (b : Buf F32) (i : I64) (n : I64) : IO Bool :=
    if I64.lt i n
    then
        if close_enough (Buf.get_f32 (Shared.of a) i) (Buf.get_f32 (Shared.of b) i)
        then same_buffer a b (i + 1) n
        else IO.pure false
    else IO.pure true

def report (label : String) (ok : Bool) : IO Bool := do {
    if ok
    then do {
        println (String.concat label " ok");
        return true
    } else do {
        println (String.concat label " MISMATCH");
        return false
    }
}

def main : IO I64 := do {
    // saxpy: 1000 = 7*128 + 104, so the grid is eight blocks and the last
    // block's guard excludes 24 threads.
    //
    // The kernel CONSUMES its buffers (that is the affine surface), so the
    // reference gets its own copies rather than borrowing the ones the launch
    // already moved.
    let dst <- Buf.new_f32 1000;
    let x <- Buf.from_list_f32 (index_list 1000 0);
    let y <- Buf.from_list_f32 (repeat_f32 1000 1.0f32);
    let got <- saxpy dst x y 1000 1000 1000 2.0f32;
    let rx <- Buf.from_list_f32 (index_list 1000 0);
    let ry <- Buf.from_list_f32 (repeat_f32 1000 1.0f32);
    let want <- Buf.new_f32 1000;
    let want_done := ref_saxpy want rx ry 0 1000 2.0f32;
    let ok1 <- same_buffer got want_done 0 1000;
    let ok_a <- report "saxpy" ok1;

    // matmul: A is all 1, B is all 2; every C cell is 8 terms of 2 = 16.
    let aa <- Buf.from_list_f32 (repeat_f32 64 1.0f32);
    let bb <- Buf.from_list_f32 (repeat_f32 64 2.0f32);
    let cc <- Buf.new_f32 64;
    let m_got <- matmul aa bb cc 64 64 64 8 8 8;
    let ra <- Buf.from_list_f32 (repeat_f32 64 1.0f32);
    let rb <- Buf.from_list_f32 (repeat_f32 64 2.0f32);
    let m_want <- Buf.new_f32 64;
    let m_want_done := ref_matmul (Shared.of ra) (Shared.of rb) m_want 0 8 8 8;
    let ok2 <- same_buffer m_got m_want_done 0 64;
    let ok_b <- report "matmul" ok2;

    if ok_a && ok_b then IO.pure 0 else IO.pure 1
}
