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
///     do { let _u <- Tensor.matmul_kernel a b (c) m k n;
///          IO.pure c }
///
/// and lowers it as a rank-2 tiled `linalg.matmul`. The scalar fallback uses
/// this same walk, which is also the ordinary Monad interpretation.
///
/// ## Migration note (View/MutView PR)
///
/// The walk below threads the destination as an OWNED `Buf F32` returned
/// through the `IO`, and reads the sources through `Shared` handles with
/// `Shared.read`. The previous shape -- a `Shared (Buf F32)` destination
/// written in place every iteration -- no longer typechecks: `Shared` wraps a
/// read-only `View`, and `init::buf` carries no setter that accepts a view
/// handle, so a write through a `Shared` is untypeable on both compilers.
/// The owned threading is the same consume-and-return shape `tensor.mo`'s
/// `Tensor.matmul_into` already uses. CONSEQUENCE, recorded for the codegen
/// owners: the same-param-term walk `loop.mo` recognises and the
/// `Shared.of c` call shape `structured.mo` recognises are not expressible
/// under the current `init` API, so the structured/scalar kernel lowering of
/// this body needs an `init` mutable-view setter (or a `codegen` update)
/// before it can be restored.
use init::buf {Buf, Buf.get_f32, Buf.get_f32_own, Buf.set_f32_own}

pub def Tensor.matmul_kernel (a : Buf F32) (b : Buf F32) (c : Buf F32)
    (m : I64) (k : I64) (n : I64) : IO (Buf F32) := do {
    let done <- matmul_kernel_i (Shared.of a) (Shared.of b) c 0 m k n;
    IO.pure done
}

#[terminating]
def matmul_kernel_i (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (m : I64) (k : I64) (n : I64) : IO (Buf F32) :=
    if I64.lt i m
    then do {
        let c1 <- matmul_kernel_j a b c i 0 k n;
        matmul_kernel_i a b c1 (i + 1) m k n
    }
    else IO.pure c

#[terminating]
def matmul_kernel_j (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (k : I64) (n : I64) : IO (Buf F32) :=
    if I64.lt j n
    then do {
        let c1 <- matmul_kernel_p a b c i j 0 k n;
        matmul_kernel_j a b c1 i (j + 1) k n
    }
    else IO.pure c

#[terminating]
def matmul_kernel_p (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (p : I64) (k : I64) (n : I64) : IO (Buf F32) :=
    if I64.lt p k
    then
        let idx := i * n + j in
        match Buf.get_f32_own c idx {
            Pair.pair c0 c1 =>
                let v := c0
                    + Shared.read a (fn ab => Buf.get_f32 ab (i * k + p))
                    * Shared.read b (fn bb => Buf.get_f32 bb (p * n + j)) in
                matmul_kernel_p a b (Buf.set_f32_own c1 idx v) i j (p + 1) k n,
        }
    else IO.pure c
