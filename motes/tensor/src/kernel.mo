/// The kernel-facing matmul ABI, kept apart from the pure `tensor.mo`.
///
/// The counted-walk recogniser (`codegen/src/kernel/loop.mo`) requires every
/// non-index argument of the recursive call to be the SAME parameter term,
/// and `scalar.mo` emits a void `scf.for` with no `iter_args`. A pure
/// consume-and-return destination (`tensor.mo`'s `Tensor.matmul_into` is
/// `Buf F32 -> Buf F32`) is therefore not a kernel body: the destination
/// would change on every iteration. This module keeps the invariant
/// `Shared (Buf F32)` walk the emitter accepts.
///
/// `codegen/src/kernel/structured.mo` recognises a kernel body of exactly
///
///     do { let _u <- Tensor.matmul_kernel a b (Shared.of c) m k n;
///          IO.pure c }
///
/// and lowers it as a rank-2 tiled `linalg.matmul`. The scalar fallback uses
/// this same walk, which is also the ordinary Monad interpretation.
use init::buf {Buf, Buf.get_f32, Buf.set_f32}

pub def Tensor.matmul_kernel (a : Buf F32) (b : Buf F32) (c : Shared (Buf F32))
    (m : I64) (k : I64) (n : I64) : IO Unit := do {
    let _u <- matmul_kernel_i (Shared.of a) (Shared.of b) c 0 m k n;
    IO.pure Unit.unit
}

#[terminating]
def matmul_kernel_i (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Shared (Buf F32))
    (i : I64) (m : I64) (k : I64) (n : I64) : IO Unit :=
    if I64.lt i m
    then do {
        let _j <- matmul_kernel_j a b c i 0 k n;
        matmul_kernel_i a b c (i + 1) m k n
    }
    else IO.pure Unit.unit

#[terminating]
def matmul_kernel_j (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Shared (Buf F32))
    (i : I64) (j : I64) (k : I64) (n : I64) : IO Unit :=
    if I64.lt j n
    then do {
        let _p <- matmul_kernel_p a b c i j 0 k n;
        matmul_kernel_j a b c i (j + 1) k n
    }
    else IO.pure Unit.unit

#[terminating]
def matmul_kernel_p (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Shared (Buf F32))
    (i : I64) (j : I64) (p : I64) (k : I64) (n : I64) : IO Unit :=
    if I64.lt p k
    then do {
        let idx := i * n + j;
        let v := Buf.get_f32 c idx
            + Buf.get_f32 a (i * k + p) * Buf.get_f32 b (p * n + j);
        let _w <- Buf.set_f32 (Shared.get c) idx v;
        matmul_kernel_p a b c i j (p + 1) k n
    }
    else IO.pure Unit.unit
