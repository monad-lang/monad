/// Tests for the forward-pass surface `tensor.mo` gained in B2:
/// `add`/`add_into`, `scale`/`scale_into`, `slice`, `reshape`, `transpose2`,
/// `row_max`, `row_sum` and `argmax`.
///
/// ## Why the expectations are written out LONGHAND
///
/// Every value below is computed by hand in the test, not by calling the
/// operation twice with different arguments. That is the only kind of check
/// that can catch a transposed index (`r * rows + c` instead of
/// `r * cols + c`), which is the single most likely defect in this file: a
/// transposing bug produces a tensor of exactly the right SHAPE holding
/// exactly the right ELEMENTS in the wrong order, so a length check passes, a
/// shape check passes, and the only witness is the individual value.
///
/// `transpose2`'s test is therefore written against a NON-SQUARE source
/// (`2 x 3`), because a square source makes the transposed index arithmetic
/// indistinguishable from the untransposed one.
///
/// ## Negative cases
///
/// Each refusal (`slice` past the end, `reshape` changing the count, `add` of
/// disagreeing shapes, `argmax`/`row_max` of nothing) has a test, because the
/// alternative -- silently clamping or reallocating -- is a wrong number that
/// looks like a right one. A positive test cannot distinguish "validates" from
/// "does not validate".
use lib::tensor {
    Tensor,
    Tensor.add,
    Tensor.argmax,
    Tensor.from_list,
    Tensor.reshape,
    Tensor.row_max,
    Tensor.row_sum,
    Tensor.scale,
    Tensor.slice,
    Tensor.to_list,
    Tensor.transpose2,
}

// ─── comparison helpers ──────────────────────────────────────────────

def abs_f64 (x : F64) : F64 := if F64.gt 0.0 x then 0.0 - x else x

/// A tolerance rather than `F32.beq`: these fixtures are exact, but a future
/// fractional case should not become a flaky test.
def close_enough (a b : F32) : Bool :=
    F64.gt 0.0001 (abs_f64 (F32.to_f64 a - F32.to_f64 b))

#[terminating]
def same_values (xs ys : List F32) : Bool := match xs {
    List.empty => match ys {
        List.empty => true,
        List.cons _ _ => false,
    },
    List.cons x rest => match ys {
        List.empty => false,
        List.cons y more => close_enough x y && same_values rest more,
    },
}

/// `xs` is `n` long, so a wrong-length result is reported rather than silently
/// compared against a prefix.
#[terminating]
def has_len (xs : List F32) (n : I64) : Bool := match xs {
    List.empty => I64.beq n 0,
    List.cons _ rest => if I64.lt n 1 then false else has_len rest (n - 1),
}

/// `Tensor.scale` and `Tensor.transpose2` cannot fail, so they return a bare
/// `Tensor`; this wraps one so they can use the same checker as the
/// `Result`-returning operations.
def values (t : Tensor) (want : List F32) : Bool := value_is (Result.ok t) want

/// Both the length AND every element. The one helper every success test uses,
/// so no test can accidentally check only one of the two.
def value_is (got : Result String Tensor) (want : List F32) : Bool :=
    match got {
        Result.err _ => false,
        Result.ok t =>
            let xs : List F32 := Tensor.to_list t in
            has_len (Shared.get (Shared.of xs)) (List.length (Shared.get (Shared.of want)))
                && same_values (Shared.get (Shared.of xs)) want,
    }

// ─── add / scale ─────────────────────────────────────────────────────

/// `[1,2,3,4] + [10,20,30,40] = [11,22,33,44]`, hand-added.
#[test]
def test_add_elementwise : Bool :=
    let a : Tensor := Tensor.from_list 2 2 [1.0f32, 2.0f32, 3.0f32, 4.0f32] in
    let b : Tensor := Tensor.from_list 2 2 [10.0f32, 20.0f32, 30.0f32, 40.0f32] in
    value_is (Tensor.add a b) [11.0f32, 22.0f32, 33.0f32, 44.0f32]

/// Disagreeing shapes are REFUSED. `[2,2]` against `[4,1]` has the same
/// element count, so a length-only check would accept it -- which is exactly
/// the bug this test exists for.
#[test]
def test_add_refuses_disagreeing_shapes : Bool :=
    let a : Tensor := Tensor.from_list 2 2 [1.0f32, 2.0f32, 3.0f32, 4.0f32] in
    let b : Tensor := Tensor.from_list 4 1 [1.0f32, 2.0f32, 3.0f32, 4.0f32] in
    match Tensor.add a b {
        Result.err _ => true,
        Result.ok _ => false,
    }

/// `0.5 * [2, 4, -6] = [1, 2, -3]`, hand-multiplied, with a NEGATIVE value
/// so a sign-dropping bug is visible.
#[test]
def test_scale : Bool :=
    let a : Tensor := Tensor.from_list 1 3 [2.0f32, 4.0f32, 0.0f32 - 6.0f32] in
    values (Tensor.scale 0.5f32 a) [1.0f32, 2.0f32, 0.0f32 - 3.0f32]

// ─── transpose2: the index-arithmetic test ───────────────────────────

/// A `2 x 3` source, so the transpose is `3 x 2` and the index arithmetic
/// cannot be accidentally right.
///
///   source (2 rows, 3 cols):        transposed (3 rows, 2 cols):
///     [ 1  2  3 ]                     [ 1  4 ]
///     [ 4  5  6 ]                     [ 2  5 ]
///                                     [ 3  6 ]
///
/// Longhand: `1,4,2,5,3,6`. A `r * cols + c` in the DESTINATION index would
/// give `1,2,3,4,5,6` (unchanged) and still be a 3x2 tensor of the right
/// length, which is why the shape is checked by `value_is` via the round trip
/// AND the order is checked here element by element.
#[test]
def test_transpose2_nonsquare : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    values (Tensor.transpose2 a) [1.0f32, 4.0f32, 2.0f32, 5.0f32, 3.0f32, 6.0f32]

/// The transposed SHAPE is `cols x rows`, not `rows x cols`.
///
/// Slicing one 2-wide row out of the product only works when the product's
/// `cols` is 2, which is the transposed width -- so this fails against a
/// transpose that copied the data but forgot to swap the dimensions.
#[test]
def test_transpose2_swaps_the_dimensions : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    let t : Tensor := Tensor.transpose2 a in
    // `slice t 1 2 0 2` asks for one 2-wide row from the START with the row
    // stride the product's own width gives. On a `3 x 2` product that is the
    // first row `[1, 4]`; on a mis-shaped `2 x 3` product it would either be
    // refused (extent past the width) or give `[1, 2]`.
    match Tensor.slice t 1 2 0 2 {
        Result.err _ => false,
        Result.ok row => values row [1.0f32, 4.0f32],
    }

/// Transposing twice restores the original, which is a cheap end-to-end
/// consistency check on both loops.
#[test]
def test_transpose2_is_an_involution : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    values (Tensor.transpose2 (Tensor.transpose2 a))
        [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32]

// ─── slice: the head-split shape ─────────────────────────────────────

/// A contiguous slice: `[2,3]` source, second row (`off = 3`, `stride = 3`).
#[test]
def test_slice_contiguous_rows : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    match Tensor.slice a 1 3 3 3 {
        Result.err _ => false,
        Result.ok t => values t [4.0f32, 5.0f32, 6.0f32],
    }

/// **The head-split case.** A `[2, 4]` buffer holding TWO 2-wide heads per
/// row, sliced to its SECOND head with `stride = 4`:
///
///   source: [ h0a h0b h1a h1b ]      second head (off = 2, stride = 4)
///           [ h0c h0d h1c h1d ]   =  [ h1a h1b ]
///                                    [ h1c h1d ]
///
/// With `1,2,3,4 / 5,6,7,8` that is `3,4 / 7,8`.
#[test]
def test_slice_a_head_out_of_a_packed_row : Bool :=
    let a : Tensor := Tensor.from_list 2 4 [1.0f32, 2.0f32, 3.0f32, 4.0f32,
        5.0f32, 6.0f32, 7.0f32, 8.0f32] in
    match Tensor.slice a 2 2 2 4 {
        Result.err _ => false,
        Result.ok t => values t [3.0f32, 4.0f32, 7.0f32, 8.0f32],
    }

/// A slice that would read past the source is REFUSED rather than returning
/// whatever the allocator had next.
#[test]
def test_slice_past_the_end_is_refused : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    match Tensor.slice a 2 3 3 3 {
        Result.err _ => true,
        Result.ok _ => false,
    }

/// A negative extent is refused: it is not a clamp.
#[test]
def test_slice_negative_extent_is_refused : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    match Tensor.slice a (0 - 1) 3 0 3 {
        Result.err _ => true,
        Result.ok _ => false,
    }

// ─── reshape ─────────────────────────────────────────────────────────

/// `[2,3]` -> `[3,2]` keeps all six values in their original order.
#[test]
def test_reshape_same_count_keeps_the_order : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    match Tensor.reshape a 3 2 {
        Result.err _ => false,
        Result.ok t => values t [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32],
    }

/// A reshape that would change the element count is REFUSED, not reallocated.
#[test]
def test_reshape_refuses_a_count_change : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    match Tensor.reshape a 4 2 {
        Result.err _ => true,
        Result.ok _ => false,
    }

// ─── row_max: the all-negative case is the point ─────────────────────

/// `[1,5,3] / [-1,-2,-9]` -> maxima `5` and `-1`.
///
/// The second row is why `row_max` seeds from the row's own first element:
/// seeded with `0` it would report `0`, which is the classic silent-softmax
/// bug and produces a softmax that is close to uniform instead of peaked.
#[test]
def test_row_max_seeds_from_the_row : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 5.0f32, 3.0f32,
        0.0f32 - 1.0f32, 0.0f32 - 2.0f32, 0.0f32 - 9.0f32] in
    value_is (Tensor.row_max a) [5.0f32, 0.0f32 - 1.0f32]

/// A single-row tensor is the degenerate case, and an all-zero row must report
/// `0` rather than failing.
#[test]
def test_row_max_single_row : Bool :=
    let a : Tensor := Tensor.from_list 1 2 [0.0f32, 0.0f32] in
    value_is (Tensor.row_max a) [0.0f32]

/// A zero-width row has no maximum and is REFUSED rather than seeded.
#[test]
def test_row_max_refuses_a_zero_width_row : Bool :=
    let a : Tensor := Tensor.from_list 2 0 List.empty in
    match Tensor.row_max a {
        Result.err _ => true,
        Result.ok _ => false,
    }

// ─── row_sum ─────────────────────────────────────────────────────────

/// `[1,2,3] / [4,5,6]` -> `6` and `15`, hand-added.
#[test]
def test_row_sum : Bool :=
    let a : Tensor := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    let xs : List F32 := Tensor.to_list (Tensor.row_sum a) in
    has_len (Shared.get (Shared.of xs)) 2
        && close_enough (List.get 0 (Shared.get (Shared.of xs)) |> Option.get_or_default 0.0f32) 6.0f32
        && close_enough (List.get 1 (Shared.get (Shared.of xs)) |> Option.get_or_default 0.0f32) 15.0f32

/// A row summing to zero must report `0`, not fail -- the mirror of `row_max`'s
/// empty-extent refusal, and the reason it needs no special case.
#[test]
def test_row_sum_of_a_cancelling_row : Bool :=
    let a : Tensor := Tensor.from_list 1 2 [3.0f32, 0.0f32 - 3.0f32] in
    values (Tensor.row_sum a) [0.0f32]

// ─── argmax: ties go to the FIRST maximum ────────────────────────────

/// `[1, 9, 9, 2]` -> index `1`. The tie is the whole test: a `>=` comparison
/// would answer `2`, and greedy decoding would then pick a different token on
/// a rerun while every individual step looked right.
#[test]
def test_argmax_ties_go_to_the_first : Bool :=
    let a : Tensor := Tensor.from_list 1 4 [1.0f32, 9.0f32, 9.0f32, 2.0f32] in
    match Tensor.argmax a {
        Result.err _ => false,
        Result.ok i => I64.beq i 1,
    }

/// A maximum at the LAST index, so an off-by-one in the loop bound shows up
/// (`i < n` rather than `i < n - 1`).
#[test]
def test_argmax_finds_the_last_element : Bool :=
    let a : Tensor := Tensor.from_list 1 3 [1.0f32, 2.0f32, 3.0f32] in
    match Tensor.argmax a {
        Result.err _ => false,
        Result.ok i => I64.beq i 2,
    }

/// An all-negative tensor's argmax is its LEAST negative element, seeded from
/// element 0 rather than from zero.
#[test]
def test_argmax_all_negative : Bool :=
    let a : Tensor := Tensor.from_list 1 3 [0.0f32 - 5.0f32, 0.0f32 - 1.0f32, 0.0f32 - 3.0f32] in
    match Tensor.argmax a {
        Result.err _ => false,
        Result.ok i => I64.beq i 1,
    }

/// An empty tensor has no maximum and is REFUSED rather than answering `0`,
/// which would make `sample` return the token id `0` forever.
#[test]
def test_argmax_refuses_an_empty_tensor : Bool :=
    let a : Tensor := Tensor.from_list 0 0 List.empty in
    match Tensor.argmax a {
        Result.err _ => true,
        Result.ok _ => false,
    }
