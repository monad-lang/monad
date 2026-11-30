/// The Phase 3 kill-gate: saxpy and matmul, MLIR path vs the boxed-`i64` path.
///
/// ## How the comparison works
///
/// This file is built TWICE by `scripts/check-mlir-bench.sh`: once normally,
/// so each `#[kernel]` is compiled through MLIR into an object, and once with
/// `MONAD_KERNEL=off`, so the very same source compiles as ordinary Monad
/// bodies (boxed `i64` words, a native call per element). One algorithm, two
/// compilers -- which is what the plan's >5x gate asks about.
///
/// ## The call-site dimensions are LITERALS on purpose
///
/// `plan_kernel` reads a dimension from a call site's source literal; a `def`
/// constant or parameter is not one, and the kernel would then be "not ready"
/// and compile as its ordinary body in BOTH builds. The gate would compare
/// the boxed path with itself and pass vacuously. The script's build-log
/// assertion (`  kernel: <symbol>` present, no `compiles as its ordinary
/// body`) is the guard.
///
/// ## Shapes
///
/// saxpy: 1 MiB F32 buffers x 20 iterations; matmul: flat 64x64 x 20. Both
/// sizes keep the MLIR arm above `Bench.now`'s 1 ms resolution (the script
/// refuses a measurement under 10 ms) and the reference arm to seconds.
/// The inputs are filled once, outside the timed region; `saxpy_check` /
/// `matmul_check` print a result element so a fast-but-wrong kernel cannot
/// win the benchmark.
///
/// Run it through `scripts/check-mlir-bench.sh`; `monad test bench` sees no
/// `#[test]` here and reports a no-tests skip.
use std::bench {Bench.now}
use std::buf {Buf, Buf.get_f32, Buf.new_f32, Buf.set_f32}
open IO {println}

// ─── the kernels ─────────────────────────────────────────────────────

/// `dst[i] = a * x[i] + y[i]` for `i` in `[0, n)`.
#[kernel]
def saxpy (dst : Buf F32) (x : Buf F32) (y : Buf F32)
    (n : I64) (xn : I64) (yn : I64) (a : F32) : IO (Buf F32) := do {
    let _u <- saxpy_loop (Shared.of dst) (Shared.of x) (Shared.of y) 0 n a;
    IO.pure dst
}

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

/// Flat 4x4-family matmul: `c[i*n+j] += sum_p a[i*k+p] * b[p*n+j]`, reducing
/// through `c` so no loop needs `scf.for` `iter_args`.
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

// ─── setup ───────────────────────────────────────────────────────────

#[terminating]
def fill_loop (b : Shared (Buf F32)) (i : I64) (n : I64) (v : F32) : IO Unit :=
    if I64.lt i n
    then do {
        let _w <- Buf.set_f32 (Shared.get b) i v;
        fill_loop b (i + 1) n v
    }
    else IO.pure Unit.unit

/// Fill every element with `v` once, outside the timed region.
def fill_buf (b : Buf F32) (n : I64) (v : F32) : IO (Buf F32) := do {
    let _ <- fill_loop (Shared.of b) 0 n v;
    IO.pure b
}

// ─── timed drivers ───────────────────────────────────────────────────

/// The dimensions are literals: see the file header.
#[terminating]
def saxpy_iters (i : I64) (iters : I64) (dst : Buf F32) (x : Buf F32) (y : Buf F32)
    : IO (Buf F32) :=
    if I64.lt i iters
    then do {
        let d <- saxpy dst x y 1048576 1048576 1048576 2.0f32;
        saxpy_iters (i + 1) iters d x y
    }
    else IO.pure dst

#[terminating]
def matmul_iters (i : I64) (iters : I64) (a : Buf F32) (b : Buf F32) (c : Buf F32)
    : IO (Buf F32) :=
    if I64.lt i iters
    then do {
        let c2 <- matmul a b c 4096 4096 4096 64 64 64;
        matmul_iters (i + 1) iters a b c2
    }
    else IO.pure c

// ─── the measurement ─────────────────────────────────────────────────

def print_ms (label : String) (ms : I64) : IO Unit :=
    println (String.concat label (String.concat " " (I64.to_string ms)))

def print_check (label : String) (v : F32) : IO Unit :=
    println (String.concat label (String.concat " " (F64.to_string (F32.to_f64 v))))

def main : IO Unit := do {
    let n : I64 := 1048576;
    let dst0 <- Buf.new_f32 n;
    let x0 <- Buf.new_f32 n;
    let y0 <- Buf.new_f32 n;
    let x <- fill_buf x0 n 1.0f32;
    let y <- fill_buf y0 n 1.0f32;
    let t0 <- Bench.now;
    let dst <- saxpy_iters 0 20 dst0 x y;
    let t1 <- Bench.now;
    print_ms "saxpy_ms" (I64.sub t1 t0);
    print_check "saxpy_check" (Buf.get_f32 (Shared.of dst) 0);

    let len : I64 := 4096;
    let a0 <- Buf.new_f32 len;
    let b0 <- Buf.new_f32 len;
    let c0 <- Buf.new_f32 len;
    let a <- fill_buf a0 len 1.0f32;
    let b <- fill_buf b0 len 1.0f32;
    let t2 <- Bench.now;
    let c <- matmul_iters 0 30 a b c0;
    let t3 <- Bench.now;
    print_ms "matmul_ms" (I64.sub t3 t2);
    print_check "matmul_check" (Buf.get_f32 (Shared.of c) 0)
}
