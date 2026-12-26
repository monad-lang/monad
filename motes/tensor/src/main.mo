/// Phase 6's acceptance benchmark: the same 192x192 matmul written two ways,
/// in one binary, on one set of inputs.
///
/// * `matmul_naive` is Phase 2's shape: three nested counted index walks,
///   which the scalar emitter lowers to `scf.for`.
/// * `matmul_structured` calls `Tensor.matmul_kernel` (the kernel ABI in
///   `kernel.mo`; the host-facing `Tensor.matmul_into` is pure and cannot be
///   a kernel body); the compiler recognises that call and emits a rank-2
///   `linalg.matmul` tiled by the transform schedule.
///
/// Both are built from THIS source by `scripts/check-mlir-linalg.sh`, which
/// asserts the structured kernel really took the structured path (a silent
/// fallback would compare the naive kernel with itself) and, under
/// `--require-win`, that the structured arm is faster.
///
/// ## Literal dimensions
///
/// `mono.mo`'s `dim` rule reads a kernel's dimensions from the CALL SITE's
/// source literals. `36864 36864 36864 192 192 192` are the flat lengths
/// followed by `m k n`; a `def` constant here would make the kernel "not
/// ready" and the benchmark would compare the ordinary body with itself.
///
/// ## Why the runs allocate fresh buffers
///
/// `Buf` is affine, so one input cannot be handed to two kernel calls. Each
/// timed run allocates its own `a`, `b`, and `c` (outside the timed region);
/// `Buf.new_f32_own` zeroes `c`, which is what `linalg.matmul`'s accumulating
/// semantics needs. The values are exact integers in F32, so the two arms'
/// checksums must agree exactly.
use lib::kernel {Tensor.matmul_kernel}
use std::bench {Bench.now}
use init::buf {Buf, Buf.get_f32, Buf.get_f32_own, Buf.new_f32_own, Buf.set_f32_own}
open IO {println}

// ─── the kernels ─────────────────────────────────────────────────────

/// `c = a · b` with three nested counted walks. The reduction goes through
/// `c` (read-add-store) so no walk needs `scf.for` `iter_args`. The walks
/// thread the destination as an OWNED `Buf F32` and read the sources through
/// `Shared` handles; each store sits in a bind action and each continuation
/// rebinds the destination under the parameter's own name, which is the shape
/// the walk recogniser (`codegen/src/kernel/loop.mo`) accepts.
#[kernel]
def matmul_naive (a : Buf F32) (b : Buf F32) (c : Buf F32)
    (la : I64) (lb : I64) (lc : I64) (m : I64) (k : I64) (n : I64) : IO (Buf F32) := do {
    let c <- naive_i (Shared.of a) (Shared.of b) c 0 m k n;
    IO.pure c
}

#[terminating]
def naive_i (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (m : I64) (k : I64) (n : I64) : IO (Buf F32) :=
    if I64.lt i m
    then do {
        let c <- naive_j a b c i 0 k n;
        naive_i a b c (i + 1) m k n
    }
    else IO.pure c

#[terminating]
def naive_j (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (k : I64) (n : I64) : IO (Buf F32) :=
    if I64.lt j n
    then do {
        let c <- naive_p a b c i j 0 k n;
        naive_j a b c i (j + 1) k n
    }
    else IO.pure c

#[terminating]
def naive_p (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (p : I64) (k : I64) (n : I64) : IO (Buf F32) :=
    if I64.lt p k
    then do {
        let idx := i * n + j;
        let c <- IO.pure (match Buf.get_f32_own c idx {
            Pair.pair c0 c1 =>
                Buf.set_f32_own c1 idx (c0
                    + Shared.read_with (fn ab => Buf.get_f32 ab (i * k + p)) a
                    * Shared.read_with (fn bb => Buf.get_f32 bb (p * n + j)) b)
        });
        naive_p a b c i j (p + 1) k n
    }
    else IO.pure c

/// The same product through the tensor front door. The destination is
/// threaded as an owned buffer through the call's `IO` return, and the
/// continuation rebinds it under the parameter's own name -- the call shape
/// `structured.mo` recognises for the tiled `linalg.matmul` lowering.
#[kernel]
def matmul_structured (a : Buf F32) (b : Buf F32) (c : Buf F32)
    (la : I64) (lb : I64) (lc : I64) (m : I64) (k : I64) (n : I64) : IO (Buf F32) := do {
    let c <- Tensor.matmul_kernel a b c m k n;
    IO.pure c
}

// ─── buffers and timing ──────────────────────────────────────────────

def bench_fill_new (n : I64) (v : F32) : Buf F32 :=
    bench_fill_into (Buf.new_f32_own n) 0 n v

#[terminating]
def bench_fill_into (b : Buf F32) (i : I64) (n : I64) (v : F32) : Buf F32 :=
    if I64.lt i n
    then bench_fill_into (Buf.set_f32_own b i v) (i + 1) n v
    else b

def print_ms (label : String) (ms : I64) : IO Unit :=
    println (String.concat label (String.concat " " (I64.to_string ms)))

def print_check (label : String) (v : F32) : IO Unit :=
    println (String.concat label (String.concat " " (F64.to_string (F32.to_f64 v))))

def min_i64 (a : I64) (b : I64) : I64 := if I64.lt b a then b else a

/// One timed run; the checksum read is after `Bench.now`, outside the
/// measurement.
def naive_time : IO I64 := do {
    let a := bench_fill_new 36864 1.0f32;
    let b := bench_fill_new 36864 2.0f32;
    let c := Buf.new_f32_own 36864;
    let t0 <- Bench.now;
    let done <- matmul_naive a b c 36864 36864 36864 192 192 192;
    let t1 <- Bench.now;
    let _v := Buf.get_f32 (done) 0;
    IO.pure (I64.sub t1 t0)
}

def structured_time : IO I64 := do {
    let a := bench_fill_new 36864 1.0f32;
    let b := bench_fill_new 36864 2.0f32;
    let c := Buf.new_f32_own 36864;
    let t0 <- Bench.now;
    let done <- matmul_structured a b c 36864 36864 36864 192 192 192;
    let t1 <- Bench.now;
    let _v := Buf.get_f32 (done) 0;
    IO.pure (I64.sub t1 t0)
}

/// One untimed run whose element 0 is the check value.
def naive_check : IO F32 := do {
    let a := bench_fill_new 36864 1.0f32;
    let b := bench_fill_new 36864 2.0f32;
    let c := Buf.new_f32_own 36864;
    let done <- matmul_naive a b c 36864 36864 36864 192 192 192;
    IO.pure (Buf.get_f32 (done) 0)
}

def structured_check : IO F32 := do {
    let a := bench_fill_new 36864 1.0f32;
    let b := bench_fill_new 36864 2.0f32;
    let c := Buf.new_f32_own 36864;
    let done <- matmul_structured a b c 36864 36864 36864 192 192 192;
    IO.pure (Buf.get_f32 (done) 0)
}

/// Run `times` measurements and keep the smallest; the first call's page
/// faults and cache warm-up are why the minimum is the honest number here.
#[terminating]
def time_naive (r : I64) (times : I64) (best : I64) : IO I64 :=
    if I64.lt r times
    then do {
        let ms <- naive_time;
        time_naive (r + 1) times (min_i64 best ms)
    }
    else IO.pure best

#[terminating]
def time_structured (r : I64) (times : I64) (best : I64) : IO I64 :=
    if I64.lt r times
    then do {
        let ms <- structured_time;
        time_structured (r + 1) times (min_i64 best ms)
    }
    else IO.pure best

def main : IO Unit := do {
    // Warm-up: one untimed call per arm, so the timed runs measure the
    // kernels rather than the allocator and the first page faults.
    let _w1 <- naive_time;
    let _w2 <- structured_time;
    let naive_best <- time_naive 0 3 1000000;
    let structured_best <- time_structured 0 3 1000000;
    print_ms "matmul_naive_ms" naive_best;
    print_ms "matmul_structured_ms" structured_best;
    let c0 <- naive_check;
    print_check "matmul_naive_check" c0;
    let c1 <- structured_check;
    print_check "matmul_structured_check" c1;
    IO.pure Unit.unit
}
