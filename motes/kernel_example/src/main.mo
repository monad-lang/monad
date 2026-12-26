/// Kernels compiled through `mlir-opt`, linked beside their reference bodies.
///
/// `axpy_clamped` is the scalar control: arithmetic, comparison and a two-arm
/// `if`. `saxpy` is the write path: a counted index walk over three `Buf F32`
/// arguments, lowered to `scf.for` with a `memref.load`/`memref.store` body.
/// `pixel_scale` is the M4 cast path (plan option D): a `Buf U8` read widened
/// into `I64` arithmetic (`U8.to_i64` zero-extends) and narrowed back for the
/// store (`I64.to_u32` + `U32.to_u8` truncate -- no `I64.to_u8` native exists).
///
/// `monad kernels motes/kernel_example` prints each verdict; a kernel that is
/// not ready still compiles, as its ordinary body.
use init::buf {
    Buf, Buf.from_list_f32, Buf.get_f32, Buf.get_f32_own, Buf.get_u8_own, Buf.new_f32_own,
    Buf.new_u8_own, Buf.set_f32_own, Buf.set_u8_own, Buf.to_list_f32,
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
/// into `scf.for`. The walk threads the destination as an OWNED `Buf F32`
/// (a write through a `Shared` handle is untypeable) and reads the sources
/// through `Shared` handles; the store sits in a bind action so the walk
/// recogniser sees the recursive call in tail position with bare arguments.
#[kernel]
def saxpy (dst : Buf F32) (x : Buf F32) (y : Buf F32)
    (n : I64) (xn : I64) (yn : I64) (a : F32) : IO (Buf F32) := do {
    let dst <- saxpy_loop dst (Shared.of x) (Shared.of y) 0 n a;
    IO.pure dst
}

/// The permitted loop shape: a self-recursive def whose recursive call passes
/// `i + 1` and its other parameters unchanged.
///
/// `#[partial]`, not `#[terminating]`: the recursion descends an `I64` index
/// toward a parameter bound. That is well-founded, but it is not a structural
/// subterm, so no measure the checker can read states it (`#[terminating i]`
/// would be a claim the walk refuses). `#[partial]` is the honest
/// classification for an index walk, and it is what the rest of the corpus uses
/// for the same shape.
#[partial]
def saxpy_loop (dst : Buf F32) (x : Shared (Buf F32)) (y : Shared (Buf F32))
    (i : I64) (n : I64) (a : F32) : IO (Buf F32) :=
    if I64.lt i n
    then do {
        let v := a * Shared.read_with (fn xb => Buf.get_f32 xb i) x
            + Shared.read_with (fn yb => Buf.get_f32 yb i) y;
        let dst <- IO.pure (Buf.set_f32_own dst i v);
        saxpy_loop dst x y (i + 1) n a
    }
    else IO.pure dst

def print_list (xs : List F32) : IO Unit := match xs {
    List.empty => IO.pure Unit.unit,
    List.cons v rest => do {
        println (F64.to_string (F32.to_f64 v));
        print_list rest
    },
}

/// `n` copies of `v`, for building the example's inputs.
#[partial]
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
    let c <- matmul_i (Shared.of a) (Shared.of b) c 0 m n kdim;
    IO.pure c
}

#[partial]
def matmul_i (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (m : I64) (n : I64) (kdim : I64) : IO (Buf F32) :=
    if I64.lt i m
    then do {
        let c <- matmul_j a b c i 0 n kdim;
        matmul_i a b c (i + 1) m n kdim
    }
    else IO.pure c

#[partial]
def matmul_j (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (n : I64) (kdim : I64) : IO (Buf F32) :=
    if I64.lt j n
    then do {
        let c <- matmul_k a b c i j 0 n kdim;
        matmul_j a b c i (j + 1) n kdim
    }
    else IO.pure c

#[partial]
def matmul_k (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (p : I64) (n : I64) (kdim : I64) : IO (Buf F32) :=
    if I64.lt p kdim
    then do {
        let idx := i * n + j;
        let c <- IO.pure (match Buf.get_f32_own c idx {
            Pair.pair c0 c1 =>
                Buf.set_f32_own c1 idx (c0
                    + Shared.read_with (fn ab => Buf.get_f32 ab (i * kdim + p)) a
                    * Shared.read_with (fn bb => Buf.get_f32 bb (p * n + j)) b)
        });
        matmul_k a b c i j (p + 1) n kdim
    }
    else IO.pure c

/// The M4 pixel path in place: `buf[i] = buf[i] * k` over a `Buf U8`, the
/// read widened into `I64` arithmetic and narrowed back for the store.
#[kernel]
def pixel_scale (buf : Buf U8) (n : I64) (k : I64) : IO (Buf U8) := do {
    let buf <- pixel_loop buf 0 n k;
    IO.pure buf
}

#[partial]
def pixel_loop (buf : Buf U8) (i : I64) (n : I64) (k : I64) : IO (Buf U8) :=
    if I64.lt i n
    then do {
        let buf <- IO.pure (match Buf.get_u8_own buf i {
            Pair.pair v b => Buf.set_u8_own b i (U32.to_u8 (I64.to_u32 (U8.to_i64 v * k)))
        });
        pixel_loop buf (i + 1) n k
    }
    else IO.pure buf

/// Read a `Buf U8` back out through the owned accessor, one element at a
/// time -- the same Pair-match shape `matmul_k` uses inside a kernel.
#[partial]
def print_bytes (b : Buf U8) (i : I64) (n : I64) : IO Unit :=
    if I64.lt i n
    then
        match Buf.get_u8_own b i {
            Pair.pair v rest => println (I64.to_string (U8.to_i64 v)) >>= fn _u => print_bytes rest (i + 1) n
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
    print_list cells;
    // M4 pixel path: bytes 1,2,3,4 scaled by 3 -> 3,6,9,12.
    let p0 := Buf.new_u8_own 4;
    let p1 := Buf.set_u8_own p0 0 1u8;
    let p2 := Buf.set_u8_own p1 1 2u8;
    let p3 := Buf.set_u8_own p2 2 3u8;
    let p4 := Buf.set_u8_own p3 3 4u8;
    let pout <- pixel_scale p4 4 3;
    print_bytes pout 0 4
}
