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
/// ## The operations
///
/// Phase 6's original six -- `fill`, `map`, `zip_with`, `reduce`, `matmul`
/// and the destination form `Tensor.matmul_into` -- plus what a transformer
/// forward pass needs on a flat buffer: `add`/`add_into`, `scale`/`scale_into`,
/// `slice`, `reshape`, `transpose2`, `row_max`, `row_sum` and `argmax`.
///
/// The library is pure: sources are read through a `Shared` view,
/// destinations are allocated with `Buf.new_f32_own` and threaded through
/// `Buf.set_f32_own` (the consume-and-return surface `init::buf` carries;
/// `std::buf` is only a re-export shim).
///
/// Two conventions the additions share, and both are deliberate:
///
/// * **A shape that cannot be honoured is an `Err`, never a clamp.** `slice`
///   checks its last read against the source's length, `reshape` refuses an
///   element-count change, and `add` refuses disagreeing shapes. Silently
///   reallocating or truncating would turn a call-site shape bug into a
///   plausible wrong number.
/// * **`argmax` breaks ties toward the FIRST maximum** (strict `>`). Greedy
///   decoding has to be deterministic, and `>=` would return the last of
///   several equal logits -- so two runs of one model would disagree about the
///   token while every individual step looked correct.
///
/// `row_max` seeds from the row's own first element rather than from `0`:
/// an all-negative row would otherwise report a maximum of zero, which is the
/// classic silent-softmax failure.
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

/// How many rows the tensor has.
///
/// The extents are read through ACCESSORS rather than by destructuring,
/// because the fields are private to this module and a consumer (`motes/llm`)
/// must not need them. Both are `I64`, so repeated reads are free.
pub def Tensor.rows (t : Tensor) : I64 := match t {
    { rows, .. } => rows,
}

/// How many columns the tensor has.
pub def Tensor.cols (t : Tensor) : I64 := match t {
    { cols, .. } => cols,
}

/// The extents TOGETHER.
///
/// `Tensor.rows t` and then `Tensor.cols t` is a use-twice error: a `Tensor`
/// is LINEAR, so it cannot be read through a `Shared` view either, and each
/// projection consumes it. One destructure yields both, which is the only way
/// a caller can ask for the pair.
pub def Tensor.size (t : Tensor) : Pair I64 I64 := match t {
    { rows, cols, .. } => Pair.pair rows cols,
}

/// A `rows x cols` tensor taking OWNERSHIP of `buf`.
///
/// The missing constructor, and the one a checkpoint loader needs: the
/// `safetensors` reader already hands back a `Buf F32` in row-major order, and
/// going through `Tensor.from_list` would copy it element by element through a
/// `List F32` for no reason.
///
/// The length is CHECKED. A `Buf` shorter than `rows * cols` would make every
/// later `Buf.get_f32` an out-of-range read that returns garbage rather than
/// failing, so this is an `Err` even though it costs a length call.
pub def Tensor.from_buf_own (rows : I64) (cols : I64) (buf : Buf F32)
    : Result String Tensor :=
    match Buf.length_own buf {
        // `U64.to_i64 n` is read more than once below, and a `Pair.pair` binder
        // has no written type for the affine checker to see `U64`'s `Copy`
        // instance through -- so widen ONCE into an `I64` local.
        Pair.pair n b =>
            let n64 : I64 := U64.to_i64 n in
            if I64.beq n64 (rows * cols)
            then
                let t : Tensor := { rows := rows, cols := cols, data := b } in
                Result.ok t
            else
                let _ := Buf.free_own b in
                Result.err ("Tensor.from_buf_own: got " ++ I64.to_string n64
                    ++ " elements, wanted " ++ I64.to_string (rows * cols)),
    }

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
    then map_loop src (Buf.set_f32_own dst i
        (f (Shared.read_with (fn b => Buf.get_f32 b i) src))) f (i + 1) n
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
        (Buf.set_f32_own dst i (f (Shared.read_with (fn b => Buf.get_f32 b i) left)
            (Shared.read_with (fn b => Buf.get_f32 b i) right)))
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
    then reduce_loop src f (f acc (Shared.read_with (fn b => Buf.get_f32 b i) src)) (i + 1) n
    else acc

// ─── matmul ──────────────────────────────────────────────────────────

/// `c += a · b`, with `a : m x k`, `b : k x n`, `c : m x n`, returning `c`.
///
/// Pure: the destination is owned and threaded through `Buf.set_f32_own`;
/// the accumulator read borrows it (`c`) exactly like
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
        match Buf.get_f32_own c idx {
            Pair.pair c0 c1 =>
                let v := c0
                    + Shared.read_with (fn ab => Buf.get_f32 ab (i * k + p)) a
                    * Shared.read_with (fn bb => Buf.get_f32 bb (p * n + j)) b in
                matmul_p a b (Buf.set_f32_own c1 idx v) i j (p + 1) k n,
        }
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

// ─── elementwise destination forms ───────────────────────────────────

/// `dst += src`, elementwise. Same shape required; `dst` is threaded.
///
/// `src` is a `Shared` BORROW rather than an owned `Buf`, so the caller keeps
/// it: `Tensor.add` below reads the same parameter in the `Shared`-walk shape
/// that `kernel.mo`'s emitter recognises, and a pure form must not consume
/// what an owning caller still needs.
#[terminating]
pub def Tensor.add_into (src : Shared (Buf F32)) (dst : Buf F32)
    (i : I64) (n : I64) : Buf F32 :=
    if I64.lt i n
    then match Buf.get_f32_own dst i {
        Pair.pair d0 d1 =>
            Tensor.add_into src (Buf.set_f32_own d1 i
                (d0 + Shared.read_with (fn b => Buf.get_f32 b i) src)) (i + 1) n,
    }
    else dst

/// The owning form: `a + b`, elementwise. Shapes must agree.
///
/// **`a` is COPIED into the destination first**, then `b` is accumulated into
/// it. `Buf.new_f32_own` zeroes its payload, so accumulating `b` into a fresh
/// buffer would silently return `0 + b` -- measured here: the first version of
/// this def did exactly that and `test_add_elementwise` caught it. The shape
/// is checked before the copy so a mismatch costs no allocation.
pub def Tensor.add (a : Tensor) (b : Tensor) : Result String Tensor :=
    match a {
        { rows, cols, data } => add_row rows cols data b,
    }

def add_row (rows : I64) (cols : I64) (adata : Buf F32) (b : Tensor) : Result String Tensor :=
    match b {
        { rows := brows, cols := bcols, data := bdata } =>
            if I64.beq rows brows && I64.beq cols bcols
            then
                let dst := Buf.new_f32_own (rows * cols) in
                let copied : Pair (Buf F32) (Buf F32) := Buf.copy_into_own dst 0 adata in
                match copied {
                    Pair.pair dst2 _src =>
                        let out := Tensor.add_into (Shared.of bdata) dst2 0 (rows * cols) in
                        let r : Tensor := { rows := rows, cols := cols, data := out } in
                        Result.ok r,
                }
            else Result.err "Tensor.add: shapes disagree",
    }

/// `dst *= k`, elementwise, threaded.
#[terminating]
pub def Tensor.scale_into (k : F32) (dst : Buf F32) (i : I64) (n : I64) : Buf F32 :=
    if I64.lt i n
    then match Buf.get_f32_own dst i {
        Pair.pair d0 d1 =>
            Tensor.scale_into k (Buf.set_f32_own d1 i (d0 * k)) (i + 1) n,
    }
    else dst

/// The owning form: every element multiplied by `k`.
///
/// The source is copied in first for the same reason `Tensor.add` gives:
/// `Buf.new_f32_own` zeroes, and `scale_into` multiplies what is already
/// there, so a fresh destination would return all zeroes.
pub def Tensor.scale (k : F32) (t : Tensor) : Tensor := match t {
    { rows, cols, data } =>
        let dst := Buf.new_f32_own (rows * cols) in
        let copied : Pair (Buf F32) (Buf F32) := Buf.copy_into_own dst 0 data in
        match copied {
            Pair.pair dst2 _src =>
                let out := Tensor.scale_into k dst2 0 (rows * cols) in
                let r : Tensor := { rows := rows, cols := cols, data := out } in
                r,
        },
}

// ─── shape operations ────────────────────────────────────────────────

/// A `rows x cols` COPY of `t`, starting at flat index `off`.
///
/// `slice` is the operation a head-split needs: a `[seq, n_heads * head_dim]`
/// buffer becomes `n_heads` tensors of `[seq, head_dim]` by slicing at
/// `h * head_dim` with stride `n_heads * head_dim`. Expressed as
/// `(rows, cols, off, src_stride)` rather than a rectangle so the head case is
/// one call rather than an index-arithmetic exercise at every call site.
///
/// The length is checked, not trusted: a slice that would read past the
/// source is an `Err`, because the alternative is reading another tensor's
/// memory and returning a plausible number.
pub def Tensor.slice (t : Tensor) (rows : I64) (cols : I64) (off : I64) (stride : I64)
    : Result String Tensor :=
    match t {
        { rows := srows, cols := scols, data := src } =>
            if I64.lt rows 0 || I64.lt cols 0
            then Result.err "Tensor.slice: negative extent"
            else if I64.lt off 0
            then Result.err "Tensor.slice: negative offset"
            else
                let last : I64 := (rows - 1) * stride + (cols - 1) + off in
                let total : I64 := srows * scols in
                if I64.gt last (total - 1)
                then Result.err "Tensor.slice: reads past the source"
                else
                    let dst := Buf.new_f32_own (rows * cols) in
                    let out := slice_loop (Shared.of src) dst rows cols off stride 0 in
                    let r : Tensor := { rows := rows, cols := cols, data := out } in
                    Result.ok r,
    }

/// The copy loop: `r` walks the destination's ROWS, `slice_row` its columns.
///
/// `src` is indexed `r * stride + c + off`, which makes the source stride a
/// PARAMETER rather than `cols`: a contiguous slice has `stride = cols`, and
/// a head-split has `stride = n_heads * head_dim`.
#[terminating]
def slice_loop (src : Shared (Buf F32)) (dst : Buf F32)
    (rows : I64) (cols : I64) (off : I64) (stride : I64) (r : I64) : Buf F32 :=
    if I64.lt r rows
    then slice_loop src (slice_row src dst off stride r 0 cols) rows cols off stride (r + 1)
    else dst

#[terminating]
def slice_row (src : Shared (Buf F32)) (dst : Buf F32) (off : I64) (stride : I64)
    (r : I64) (c : I64) (cols : I64) : Buf F32 :=
    if I64.lt c cols
    then
        let v := Shared.read_with (fn b => Buf.get_f32 b (r * stride + c + off)) src in
        slice_row src (Buf.set_f32_own dst (r * cols + c) v) off stride r (c + 1) cols
    else dst

/// `t` reinterpreted as `rows x cols`, with no data movement.
///
/// Row-major means a reshape is legal exactly when the ELEMENT COUNT is
/// unchanged -- `[2, 6]` and `[4, 3]` are the same twelve values in the same
/// order. A reshape that would change the count is an `Err` rather than a
/// reallocation, because silently reallocating would hide a real shape bug at
/// the call site.
pub def Tensor.reshape (t : Tensor) (rows : I64) (cols : I64) : Result String Tensor :=
    match t {
        { rows := srows, cols := scols, data } =>
            if I64.beq (srows * scols) (rows * cols)
            then
                let r : Tensor := { rows := rows, cols := cols, data := data } in
                Result.ok r
            else Result.err "Tensor.reshape: element count changes",
    }

/// The transpose, as a `cols x rows` tensor. `a[i, j]` becomes `b[j, i]`.
///
/// Named `transpose2` because it is the RANK-2 transpose: the general one
/// needs a permutation argument, which is a different function rather than an
/// overload of this one.
pub def Tensor.transpose2 (t : Tensor) : Tensor := match t {
    { rows, cols, data } =>
        let dst := Buf.new_f32_own (rows * cols) in
        let out := transpose_loop (Shared.of data) dst rows cols 0 in
        let r : Tensor := { rows := cols, cols := rows, data := out } in
        r,
}

/// The transpose loop: `r` walks the SOURCE's rows, `transpose_row` its
/// columns. The destination is `cols x rows`, so a source `(r, c)` lands at
/// destination index `c * rows + r`.
#[terminating]
def transpose_loop (src : Shared (Buf F32)) (dst : Buf F32)
    (rows : I64) (cols : I64) (r : I64) : Buf F32 :=
    if I64.lt r rows
    then transpose_loop src (transpose_row src dst rows cols r 0 cols) rows cols (r + 1)
    else dst

#[terminating]
def transpose_row (src : Shared (Buf F32)) (dst : Buf F32)
    (rows : I64) (cols : I64) (r : I64) (c : I64) (cs : I64) : Buf F32 :=
    if I64.lt c cols
    then
        // Source is `rows x cols`, destination is `cols x rows`, so
        // `(r, c) -> (c, r)` and the destination index is `c * rows + r`.
        let v := Shared.read_with (fn b => Buf.get_f32 b (r * cols + c)) src in
        transpose_row src (Buf.set_f32_own dst (c * rows + r) v) rows cols r (c + 1) cs
    else dst

// ─── reductions along a row ──────────────────────────────────────────

/// The maximum of every row, as a `rows x 1` tensor.
///
/// A max needs a seeded accumulator, and the seed has to be the row's OWN
/// first element: seeding with `0` would report `0` for an all-negative row,
/// which is the classic silent-softmax bug. An empty row (`cols = 0`) has no
/// element to seed from and is an `Err`.
pub def Tensor.row_max (t : Tensor) : Result String Tensor := match t {
    { rows, cols, data } =>
        if I64.beq cols 0
        then Result.err "Tensor.row_max: zero-width row has no maximum"
        else
            let dst := Buf.new_f32_own rows in
            let out := row_max_loop (Shared.of data) dst rows cols 0 in
            let r : Tensor := { rows := rows, cols := 1, data := out } in
            Result.ok r,
}

#[terminating]
def row_max_loop (src : Shared (Buf F32)) (dst : Buf F32)
    (rows : I64) (cols : I64) (r : I64) : Buf F32 :=
    if I64.lt r rows
    then
        let seed := Shared.read_with (fn b => Buf.get_f32 b (r * cols)) src in
        let m := row_max_row src seed r 1 cols in
        row_max_loop src (Buf.set_f32_own dst r m) rows cols (r + 1)
    else dst

#[terminating]
def row_max_row (src : Shared (Buf F32)) (acc : F32) (r : I64) (c : I64) (cols : I64) : F32 :=
    if I64.lt c cols
    then
        let v := Shared.read_with (fn b => Buf.get_f32 b (r * cols + c)) src in
        row_max_row src (if F32.gt v acc then v else acc) r (c + 1) cols
    else acc

/// The sum of every row, as a `rows x 1` tensor.
///
/// Accumulated in `F64`, the same choice `nn.mo`'s `list_sum` makes: a
/// `softmax` over a wide row sums thousands of `F32`s, and an `F32`
/// accumulator loses the small terms first. The seed is `0.0` here, which is
/// correct for a sum (unlike a max) and needs no empty-row special case.
pub def Tensor.row_sum (t : Tensor) : Tensor := match t {
    { rows, cols, data } =>
        let dst := Buf.new_f32_own rows in
        let out := row_sum_loop (Shared.of data) dst rows cols 0 in
        let r : Tensor := { rows := rows, cols := 1, data := out } in
        r,
}

#[terminating]
def row_sum_loop (src : Shared (Buf F32)) (dst : Buf F32)
    (rows : I64) (cols : I64) (r : I64) : Buf F32 :=
    if I64.lt r rows
    then
        let s := row_sum_row src 0.0 r 0 cols in
        row_sum_loop src (Buf.set_f32_own dst r (F64.to_f32 s)) rows cols (r + 1)
    else dst

#[terminating]
def row_sum_row (src : Shared (Buf F32)) (acc : F64) (r : I64) (c : I64) (cols : I64) : F64 :=
    if I64.lt c cols
    then row_sum_row src
        (acc + F32.to_f64 (Shared.read_with (fn b => Buf.get_f32 b (r * cols + c)) src))
        r (c + 1) cols
    else acc

// ─── argmax ──────────────────────────────────────────────────────────

/// The flat index of the largest element.
///
/// Ties go to the FIRST maximum (strict `>`), which is what makes greedy
/// decoding deterministic: a `>=` here would return the last of several equal
/// logits, and two runs of the same model would pick different tokens.
///
/// An empty tensor has no maximum and is an `Err` rather than index `0`.
pub def Tensor.argmax (t : Tensor) : Result String I64 := match t {
    { rows, cols, data } =>
        let n : I64 := rows * cols in
        if I64.beq n 0
        then Result.err "Tensor.argmax: empty tensor has no maximum"
        else
            let src : Shared (Buf F32) := Shared.of data in
            let best := argmax_loop src (Shared.read_with (fn b => Buf.get_f32 b 0) src) 0 1 n in
            Result.ok best,
}

#[terminating]
def argmax_loop (src : Shared (Buf F32)) (best : F32) (best_i : I64) (i : I64) (n : I64) : I64 :=
    if I64.lt i n
    then
        let v := Shared.read_with (fn b => Buf.get_f32 b i) src in
        if F32.gt v best
        then argmax_loop src v i (i + 1) n
        else argmax_loop src best best_i (i + 1) n
    else best_i
