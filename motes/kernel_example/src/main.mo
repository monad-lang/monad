/// Kernels compiled through `mlir-opt`, linked beside their reference bodies.
///
/// `axpy_clamped` is the scalar control: arithmetic, comparison and a two-arm
/// `if`. `saxpy` is the write path: a counted index walk over three `Buf F32`
/// arguments, lowered to `scf.for` with a `memref.load`/`memref.store` body.
///
/// `monad kernels motes/kernel_example` prints each verdict; a kernel that is
/// not ready still compiles, as its ordinary body.
use init::buf {
    Buf, Buf.from_list_f32, Buf.get_f32, Buf.new_f32_own, Buf.set_f32, Buf.to_list_f32,
}
open IO {println}

/// `a * x + y`, clamped below at zero.
#[kernel]
def axpy_clamped (a : I64) (x : I64) (y : I64) : I64 :=
    if I64.lt (a * x + y) 0 then 0 else a * x + y

/// `dst[i] = a * x[i] + y[i]` for `i` in `[0, n)`.
///
/// The dimension parameters `n`, `xn`, `yn` are folded into the memref shapes
/// at the call site; `saxpy_loop` is the counted index walk the emitter turns
/// into `scf.for`.
#[kernel]
def saxpy (dst : Buf F32) (x : Buf F32) (y : Buf F32)
    (n : I64) (xn : I64) (yn : I64) (a : F32) : IO (Buf F32) := do {
    let _u <- saxpy_loop (Shared.of dst) (Shared.of x) (Shared.of y) 0 n a;
    IO.pure dst
}

/// The permitted loop shape: a `#[terminating]` self-recursive def whose
/// recursive call passes `i + 1` and its other parameters unchanged.
#[terminating]
def saxpy_loop (dst : Shared (Buf F32)) (x : Shared (Buf F32)) (y : Shared (Buf F32))
    (i : I64) (n : I64) (a : F32) : IO Unit :=
    if I64.lt i n
    then do {
        let _w <- Buf.set_f32 (Shared.get dst) i
            (a * Buf.get_f32 x i + Buf.get_f32 y i);
        saxpy_loop dst x y (i + 1) n a
    }
    else IO.pure Unit.unit

def print_list (xs : List F32) : IO Unit := match xs {
    List.empty => IO.pure Unit.unit,
    List.cons v rest => do {
        println (F64.to_string (F32.to_f64 v));
        print_list rest
    },
}

/// `n` copies of `v`, for building the example's inputs.
#[terminating]
def repeat_f32 (n : I64) (v : F32) : List F32 :=
    if I64.lt 0 n then List.cons v (repeat_f32 (n - 1) v) else List.empty

// ─── matmul: nested counted walks, flat buffers ──────────────────────
//
// `c[i, j] = sum over p of a[i, p] * b[p, j]`, with all three buffers flat
// (`Buf` is one-dimensional). The reduction is done through `c` -- read, add,
// store -- so no loop carries a scalar accumulator and `scf.for` needs no
// `iter_args`. The six `I64`s after the buffers are dimensions: the first
// three size the memrefs, and all six are bound as constants in the body.

#[kernel]
def matmul (a : Buf F32) (b : Buf F32) (c : Buf F32)
    (la : I64) (lb : I64) (lc : I64)
    (m : I64) (n : I64) (kdim : I64) : IO (Buf F32) := do {
    let _u <- matmul_i (Shared.of a) (Shared.of b) (Shared.of c) 0 m n kdim;
    IO.pure c
}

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

def main : IO Unit := do {
    println (I64.to_string (axpy_clamped 3 4 5));
    println (I64.to_string (axpy_clamped 2 (0 - 7) 3));
    let dst := Buf.new_f32_own 4;
    let x <- Buf.from_list_f32 [1.0f32, 2.0f32, 3.0f32, 4.0f32];
    let y <- Buf.from_list_f32 [10.0f32, 20.0f32, 30.0f32, 40.0f32];
    let dst2 <- saxpy dst x y 4 4 4 2.0f32;
    let out <- Buf.to_list_f32 dst2;
    print_list out;
    // 4x4 matmul: A = all 1.0, B = all 2.0 -> every C element is 8.0.
    let a <- Buf.from_list_f32 (repeat_f32 16 1.0f32);
    let b <- Buf.from_list_f32 (repeat_f32 16 2.0f32);
    let c := Buf.new_f32_own 16;
    let c2 <- matmul a b c 16 16 16 4 4 4;
    let cells <- Buf.to_list_f32 c2;
    print_list cells
}
