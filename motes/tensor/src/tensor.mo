/// A provisional, F32-only, two-dimensional tensor.
///
/// The real surface belongs to `plans/library-ideas/computational.md`
/// (`Tensor (shape : List Nat) A` with type-level shapes). That plan is at
/// 0%, so Phase 6 ships the smallest thing that can exercise the `linalg`
/// front door: a flat row-major buffer plus its two dimensions, six
/// operations, and one kernel-facing destination form.
///
/// ## Why `#[linear]`
///
/// A `Tensor` owns a `Buf`, and a value that owns a linear handle is linear
/// itself (`init/src/linked.mo` is the same marker on `Link`). That is what
/// keeps `Shared.of` of a whole tensor untypable (P11): two cursors into one
/// tensor is exactly the aliasing the type exists to prevent. The buffer
/// itself is still borrowed through `Shared` inside the loops, which is the
/// shape `motes/kernel_example` uses.
///
/// ## Row-major, flat
///
/// `data` is `rows * cols` contiguous elements; `a[i, j]` is
/// `data[i * cols + j]`. The same layout the MLIR backend assumes for a
/// `memref<rowsxcolsxf32>` with an identity layout, so a `Tensor`'s buffer
/// can be handed to a `linalg.matmul` kernel unchanged.
///
/// ## The six operations
///
/// `fill`, `map`, `zip_with`, `reduce`, `matmul`, plus the destination form
/// `Tensor.matmul_into`. The library is pure: sources are read through a
/// `Shared` view, destinations are allocated with `Buf.new_f32_own` and
/// threaded through `Buf.set_f32_own` (the consume-and-return surface
/// `init::buf` carries; `std::buf` is only a re-export shim).
///
/// ## The kernel ABI is separate
///
/// The MLIR kernel emitter needs the destination to be the *same*
/// `Shared (Buf F32)` parameter on every iteration of a counted walk
/// (`codegen/src/kernel/loop.mo`), and `scalar.mo` emits void `scf.for`
/// with no `iter_args`; a threaded `_own` destination is neither. The
/// kernel-facing form therefore lives in `kernel.mo` as
/// `Tensor.matmul_kernel`, and that is the call
/// `codegen/src/kernel/structured.mo` recognises as a tiled `linalg.matmul`.
/// Everything in THIS file runs in ordinary Monad only.
use init::buf {
    Buf, Buf.free_own, Buf.get_f32, Buf.get_f32_own, Buf.length_own,
    Buf.new_f32_own, Buf.set_f32_own,
}

/// A `rows x cols` F32 matrix in a flat row-major buffer.
#[linear]
pub struct Tensor {
    rows : I64,
    cols : I64,
    data : Buf F32,
}

// ─── construction and inspection ─────────────────────────────────────

/// A fresh, ZEROED `rows x cols` tensor (`Buf.new_f32_own` zeroes its
/// payload).
pub def Tensor.new (rows : I64) (cols : I64) : Tensor :=
    let data := Buf.new_f32_own (rows * cols) in
    let t : Tensor := { rows := rows, cols := cols, data := data } in
    t

/// A tensor over `xs`, which the CALLER guarantees has `rows * cols`
/// elements. Kept for tests and examples; a length check would need a
/// `Result` that the provisional surface does not earn yet.
pub def Tensor.from_list (rows : I64) (cols : I64) (xs : List F32) : Tensor :=
    let data := Buf.new_f32_own (rows * cols) in
    let filled := fill_from_list data 0 xs in
    let t : Tensor := { rows := rows, cols := cols, data := filled } in
    t

#[terminating]
def fill_from_list (dst : Buf F32) (i : I64) (xs : List F32) : Buf F32 :=
    match xs {
        List.empty => dst,
        List.cons x rest => fill_from_list (Buf.set_f32_own dst i x) (i + 1) rest,
    }

/// Consume the tensor and read its elements back as a list.
pub def Tensor.to_list (t : Tensor) : List F32 := match t {
    { data, .. } =>
        match Buf.length_own data {
            Pair.pair n b => to_list_from b 0 (U64.to_i64 n),
        },
}

#[terminating]
def to_list_from (src : Buf F32) (i : I64) (n : I64) : List F32 :=
    if I64.lt i n
    then match Buf.get_f32_own src i {
        Pair.pair v rest => List.cons v (to_list_from rest (i + 1) n),
    }
    else let _ := Buf.free_own src in List.empty

// ─── fill ────────────────────────────────────────────────────────────

/// A `rows x cols` tensor with every element equal to `v`.
pub def Tensor.fill (rows : I64) (cols : I64) (v : F32) : Tensor :=
    let data := Buf.new_f32_own (rows * cols) in
    let filled := fill_loop data 0 (rows * cols) v in
    let t : Tensor := { rows := rows, cols := cols, data := filled } in
    t

#[terminating]
def fill_loop (dst : Buf F32) (i : I64) (n : I64) (v : F32) : Buf F32 :=
    if I64.lt i n
    then fill_loop (Buf.set_f32_own dst i v) (i + 1) n v
    else dst

// ─── map ─────────────────────────────────────────────────────────────

/// Apply `f` to every element.
pub def Tensor.map (f : F32 -> F32) (t : Tensor) : Tensor := match t {
    { rows, cols, data } => map_with f rows cols data,
}

def map_with (f : F32 -> F32) (rows : I64) (cols : I64) (src : Buf F32) : Tensor :=
    let dst := Buf.new_f32_own (rows * cols) in
    let out := map_loop (Shared.of src) dst f 0 (rows * cols) in
    let r : Tensor := { rows := rows, cols := cols, data := out } in
    r

#[terminating]
def map_loop (src : Shared (Buf F32)) (dst : Buf F32)
    (f : F32 -> F32) (i : I64) (n : I64) : Buf F32 :=
    if I64.lt i n
    then map_loop src (Buf.set_f32_own dst i (f (Buf.get_f32 src i))) f (i + 1) n
    else dst

// ─── zip_with ────────────────────────────────────────────────────────

/// Combine two same-shaped tensors element by element.
pub def Tensor.zip_with (f : F32 -> F32 -> F32) (a : Tensor) (b : Tensor) : Tensor :=
    match a {
        { rows, cols, data } => zip_with_row f rows cols data b,
    }

def zip_with_row (f : F32 -> F32 -> F32) (rows : I64) (cols : I64) (left : Buf F32) (b : Tensor) : Tensor :=
    match b {
        { data, .. } => zip_with_with f rows cols left data,
    }

def zip_with_with (f : F32 -> F32 -> F32) (rows : I64) (cols : I64)
    (left : Buf F32) (right : Buf F32) : Tensor :=
    let dst := Buf.new_f32_own (rows * cols) in
    let out := zip_loop (Shared.of left) (Shared.of right) dst f 0 (rows * cols) in
    let r : Tensor := { rows := rows, cols := cols, data := out } in
    r

#[terminating]
def zip_loop (left : Shared (Buf F32)) (right : Shared (Buf F32)) (dst : Buf F32)
    (f : F32 -> F32 -> F32) (i : I64) (n : I64) : Buf F32 :=
    if I64.lt i n
    then zip_loop left right
        (Buf.set_f32_own dst i (f (Buf.get_f32 left i) (Buf.get_f32 right i)))
        f (i + 1) n
    else dst

// ─── reduce ──────────────────────────────────────────────────────────

/// Fold the whole tensor into one value, left to right in row-major order.
/// Pure: the loop only reads the buffer through a borrow.
pub def Tensor.reduce (f : F32 -> F32 -> F32) (init : F32) (t : Tensor) : F32 :=
    match t {
        { rows, cols, data } => reduce_loop (Shared.of data) f init 0 (rows * cols),
    }

#[terminating]
def reduce_loop (src : Shared (Buf F32)) (f : F32 -> F32 -> F32)
    (acc : F32) (i : I64) (n : I64) : F32 :=
    if I64.lt i n
    then reduce_loop src f (f acc (Buf.get_f32 src i)) (i + 1) n
    else acc

// ─── matmul ──────────────────────────────────────────────────────────

/// `c += a · b`, with `a : m x k`, `b : k x n`, `c : m x n`, returning `c`.
///
/// Pure: the destination is owned and threaded through `Buf.set_f32_own`;
/// the accumulator read borrows it (`Shared.of c`) exactly like
/// `motes/kernel_gpu_example`'s `ref_matmul_cell`. Kernel bodies cannot use
/// this form (see the header); the recognised kernel ABI is `kernel.mo`'s
/// `Tensor.matmul_kernel`.
pub def Tensor.matmul_into (a : Buf F32) (b : Buf F32) (c : Buf F32)
    (m : I64) (k : I64) (n : I64) : Buf F32 :=
    matmul_i (Shared.of a) (Shared.of b) c 0 m k n

#[terminating]
def matmul_i (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (m : I64) (k : I64) (n : I64) : Buf F32 :=
    if I64.lt i m
    then matmul_i a b (matmul_j a b c i 0 k n) (i + 1) m k n
    else c

#[terminating]
def matmul_j (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (k : I64) (n : I64) : Buf F32 :=
    if I64.lt j n
    then matmul_j a b (matmul_p a b c i j 0 k n) i (j + 1) k n
    else c

#[terminating]
def matmul_p (a : Shared (Buf F32)) (b : Shared (Buf F32)) (c : Buf F32)
    (i : I64) (j : I64) (p : I64) (k : I64) (n : I64) : Buf F32 :=
    if I64.lt p k
    then
        let idx := i * n + j in
        let v := Buf.get_f32 (Shared.of c) idx
            + Buf.get_f32 a (i * k + p) * Buf.get_f32 b (p * n + j) in
        matmul_p a b (Buf.set_f32_own c idx v) i j (p + 1) k n
    else c

/// The owning form: allocate `c`, run the destination form, and hand back
/// the product. The inner dimensions must agree.
pub def Tensor.matmul (a : Tensor) (b : Tensor) : Result String Tensor :=
    match a {
        { rows, cols, data } => matmul_row rows cols data b,
    }

def matmul_row (m : I64) (k : I64) (adata : Buf F32) (b : Tensor) : Result String Tensor :=
    match b {
        { rows, cols, data } => matmul_with m k adata rows cols data,
    }

def matmul_with (m : I64) (k : I64) (adata : Buf F32)
    (b_rows : I64) (n : I64) (bdata : Buf F32) : Result String Tensor :=
    if I64.beq k b_rows
    then
        let c := Buf.new_f32_own (m * n) in
        let out := Tensor.matmul_into adata bdata c m k n in
        let r : Tensor := { rows := m, cols := n, data := out } in
        Result.ok r
    else Result.err "Tensor.matmul: inner dimensions disagree"
