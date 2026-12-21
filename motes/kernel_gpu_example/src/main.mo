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
/// ## Owned destinations, `Shared` sources
///
/// A read is a `Buf.get_f32` on a *borrowed view* inside a `Shared.read`
/// lambda, so the sources travel as `Shared (Buf F32)` handles (`Shared` is
/// `Copy`, so one handle serves every walk that needs the same input). The
/// destination of a kernel walk is an OWNED `Buf F32` threaded through
/// `Buf.get_f32_own`/`Buf.set_f32_own` and returned at the end: `Shared`
/// wraps a read-only `View`, so a write through a `Shared` handle is
/// untypeable on both compilers.
///
/// Run by `scripts/check-gpu-execution.sh`, never by the default sweep.
use init::buf {
    Buf, Buf.from_list_f32, Buf.get_f32, Buf.get_f32_own, Buf.new_f32_own,
    Buf.set_f32_own,
}
open IO {println}

// ─── the kernels ─────────────────────────────────────────────────────

/// `dst[i] = a * x[i] + y[i]` for `i` in `[0, 1000)`.
///
/// Migration note (View/MutView PR): the walk threads the destination as an
/// OWNED `Buf F32` through `Buf.set_f32_own` and reads the sources through
/// `Shared` handles with `Shared.read` -- the shape `motes/tensor/src/kernel.mo`
/// uses. A write through a `Shared` handle is untypeable (`Shared` wraps a
/// read-only `View`), so the old in-place `Shared` destination no longer
/// typechecks; the kernel now compiles as its ordinary body.
#[kernel]
def saxpy (dst : Buf F32) (x : Buf F32) (y : Buf F32)
    (n : I64) (xn : I64) (yn : I64) (a : F32) : IO (Buf F32) := do {
    let done <- saxpy_loop dst (Shared.of x) (Shared.of y) 0 n a;
    IO.pure done
}

#[terminating]
def saxpy_loop (dst : Buf F32) (x : Shared (Buf F32)) (y : Shared (Buf F32))
    (i : I64) (n : I64) (a : F32) : IO (Buf F32) :=
    if I64.lt i n
    then
        let v := a * Shared.read x (fn xb => Buf.get_f32 xb i)
            + Shared.read y (fn yb => Buf.get_f32 yb i) in
        saxpy_loop (Buf.set_f32_own dst i v) x y (i + 1) n a
    else IO.pure dst

/// A flat 8x8 `c = a * b`; the reduction goes through `c` so no loop needs
/// `scf.for` `iter_args`.
#[kernel]
def matmul (a : Buf F32) (b : Buf F32) (c : Buf F32)
    (la : I64) (lb : I64) (lc : I64)
    (m : I64) (n : I64) (kdim : I64) : IO (Buf F32) := do {
    let done <- matmul_i (Shared.of a) (Shared.of b) c 0 m n kdim;
    IO.pure done
}

// The three matmul walks read the sources through `Shared` handles (each
// level passes the same inputs to the inner walk AND to its own recursive
// call) and thread the destination as an OWNED `Buf F32` returned through
// each walk -- the affine rule's shape under the current `init` API.

#[terminating]
def matmul_i (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (m : I64) (n : I64) (kdim : I64) : IO (Buf F32) :=
    if I64.lt i m
    then do {
        let c1 <- matmul_j a b c i 0 n kdim;
        matmul_i a b c1 (i + 1) m n kdim
    }
    else IO.pure c

#[terminating]
def matmul_j (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (n : I64) (kdim : I64) : IO (Buf F32) :=
    if I64.lt j n
    then do {
        let c1 <- matmul_k a b c i j 0 n kdim;
        matmul_j a b c1 i (j + 1) n kdim
    }
    else IO.pure c

#[terminating]
def matmul_k (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (p : I64) (n : I64) (kdim : I64) : IO (Buf F32) :=
    if I64.lt p kdim
    then
        let idx := i * n + j in
        match Buf.get_f32_own c idx {
            Pair.pair c0 c1 =>
                let v := c0
                    + Shared.read a (fn ab => Buf.get_f32 ab (i * kdim + p))
                    * Shared.read b (fn bb => Buf.get_f32 bb (p * n + j)) in
                matmul_k a b (Buf.set_f32_own c1 idx v) i j (p + 1) n kdim,
        }
    else IO.pure c

// ─── the reference loops (ordinary Monad, no MLIR) ───────────────────

/// The same saxpy as a pure consume-and-return loop: no `Shared` parameter,
/// the destination handle is threaded by the write itself. Each source is
/// read every step AND handed to the recursion, so it is bound once through
/// a bare alias (`let x2 := x`), which the affine rule exempts from the
/// multi-read count.
#[terminating]
def ref_saxpy (dst : Buf F32) (x : Buf F32) (y : Buf F32)
    (i : I64) (n : I64) (a : F32) : Buf F32 :=
    let x2 := x in
    let y2 := y in
    if I64.lt i n
    then ref_saxpy
        (Buf.set_f32_own dst i
            (a * Buf.get_f32 x2 i + Buf.get_f32 y2 i))
        x2 y2 (i + 1) n a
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
        match Buf.get_f32_own c idx {
            Pair.pair c0 c1 =>
                let v := c0
                    + Shared.read a (fn ab => Buf.get_f32 ab (i * kdim + p))
                    * Shared.read b (fn bb => Buf.get_f32 bb (p * n + j)) in
                ref_matmul_cell a b (Buf.set_f32_own c1 idx v) i j (p + 1) n kdim,
        }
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
    // Bare aliases: each buffer is read for the comparison AND handed to the
    // recursion, and a bare `let a2 := a` is exempt from the multi-read count.
    let a2 := a in
    let b2 := b in
    if I64.lt i n
    then
        if close_enough (Buf.get_f32 a2 i) (Buf.get_f32 b2 i)
        then same_buffer a2 b2 (i + 1) n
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
    let dst := Buf.new_f32_own 1000;
    let x <- Buf.from_list_f32 (index_list 1000 0);
    let y <- Buf.from_list_f32 (repeat_f32 1000 1.0f32);
    let got <- saxpy dst x y 1000 1000 1000 2.0f32;
    let rx <- Buf.from_list_f32 (index_list 1000 0);
    let ry <- Buf.from_list_f32 (repeat_f32 1000 1.0f32);
    let want := Buf.new_f32_own 1000;
    let want_done := ref_saxpy want rx ry 0 1000 2.0f32;
    let ok1 <- same_buffer got want_done 0 1000;
    let ok_a <- report "saxpy" ok1;

    // matmul: A is all 1, B is all 2; every C cell is 8 terms of 2 = 16.
    let aa <- Buf.from_list_f32 (repeat_f32 64 1.0f32);
    let bb <- Buf.from_list_f32 (repeat_f32 64 2.0f32);
    let cc := Buf.new_f32_own 64;
    let m_got <- matmul aa bb cc 64 64 64 8 8 8;
    let ra <- Buf.from_list_f32 (repeat_f32 64 1.0f32);
    let rb <- Buf.from_list_f32 (repeat_f32 64 2.0f32);
    let m_want := Buf.new_f32_own 64;
    let m_want_done := ref_matmul (Shared.of ra) (Shared.of rb) m_want 0 8 8 8;
    let ok2 <- same_buffer m_got m_want_done 0 64;
    let ok_b <- report "matmul" ok2;

    if ok_a && ok_b then IO.pure 0 else IO.pure 1
}
