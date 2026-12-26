/// The kernel-facing matmul ABI, kept apart from the pure `tensor.mo`.
///
/// `Tensor.matmul_kernel` is the call `structured.mo` recognises for the
/// tiled `linalg.matmul` lowering; the same walks are the scalar fallback and
/// the ordinary Monad interpretation. The walks thread the destination as an
/// OWNED `Buf F32` (a write through a `Shared` handle is untypeable) and read
/// the sources through `Shared` handles. Two shape rules keep the walks
/// recognisable (`codegen/src/kernel/loop.mo`) and emittable: the store sits
/// in a bind action so the recursive call stays in tail position with bare
/// same-named arguments, and each continuation rebinds the destination under
/// the parameter's own name.
use init::buf {Buf, Buf.get_f32, Buf.get_f32_own, Buf.set_f32_own}

pub def Tensor.matmul_kernel (a : Buf F32) (b : Buf F32) (c : Buf F32)
    (m : I64) (k : I64) (n : I64) : IO (Buf F32) := do {
    let c <- matmul_kernel_i (Shared.of a) (Shared.of b) c 0 m k n;
    IO.pure c
}

#[terminating]
def matmul_kernel_i (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (m : I64) (k : I64) (n : I64) : IO (Buf F32) :=
    if I64.lt i m
    then do {
        let c <- matmul_kernel_j a b c i 0 k n;
        matmul_kernel_i a b c (i + 1) m k n
    }
    else IO.pure c

#[terminating]
def matmul_kernel_j (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (k : I64) (n : I64) : IO (Buf F32) :=
    if I64.lt j n
    then do {
        let c <- matmul_kernel_p a b c i j 0 k n;
        matmul_kernel_j a b c i (j + 1) k n
    }
    else IO.pure c

#[terminating]
def matmul_kernel_p (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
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
        matmul_kernel_p a b c i j (p + 1) k n
    }
    else IO.pure c
