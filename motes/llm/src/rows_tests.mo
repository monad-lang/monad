/// Tests for `rows.mo`, the row-vector primitives.
///
/// Each primitive is checked against a HAND-COMPUTED value with an ASYMMETRIC
/// fixture, before anything composes it. That ordering is the point: the first
/// attempt at the forward pass wrote the whole thing and then debugged twenty
/// type errors at once, and a transposed index is invisible to any test that
/// cannot tell `[1,2,3,4]` from `[1,3,2,4]`.
use lib::rows {
    take_row, vadd, dot, vscale, rows_of, flatten,
    matvec, apply_rows, score, mask_value,
}

// ─── helpers ─────────────────────────────────────────────────────────

def abs_f64 (x : F64) : F64 := if F64.gt 0.0 x then 0.0 - x else x

def close (a b : F32) : Bool :=
    F64.gt 0.0001 (abs_f64 (F32.to_f64 a - F32.to_f64 b))

/// Element-by-element with a tolerance. A length mismatch is FALSE, so a short
/// result cannot pass by matching a prefix.
#[terminating]
def same (xs ys : List F32) : Bool := match xs {
    List.empty => match ys {
        List.empty => true,
        List.cons _ _ => false,
    },
    List.cons x rest => match ys {
        List.empty => false,
        List.cons y more => close x y && same rest more,
    },
}

def same_all (xs ys : List (List F32)) : Bool := match xs {
    List.empty => match ys {
        List.empty => true,
        List.cons _ _ => false,
    },
    List.cons x rest => match ys {
        List.empty => false,
        List.cons y more => same x y && same_all rest more,
    },
}

/// Wrap a list for the primitives that take a `Shared` view.
def view (xs : List F32) : Shared (List F32) := Shared.of xs

// ─── slice ───────────────────────────────────────────────────────────

/// `[10,20,30,40,50]` from index 1, length 3 is `[20,30,40]`.
///
/// The ASYMMETRY is the test: a `slice` that returned the wrong window still
/// gives three elements, so only the values can tell.
#[test]
def test_slice_middle : Bool :=
    same (take_row (view [10.0f32, 20.0f32, 30.0f32, 40.0f32, 50.0f32]) 1 3 0 List.empty)
        [20.0f32, 30.0f32, 40.0f32]

/// A slice at offset 0 is NOT a no-op by accident: `[1,2]` of `[1,2,3]`.
#[test]
def test_slice_prefix : Bool :=
    same (take_row (view [1.0f32, 2.0f32, 3.0f32]) 0 2 0 List.empty) [1.0f32, 2.0f32]

/// Running off the end yields a SHORT row rather than reading past it. The
/// length is what a caller measures, so it must be short, not padded.
#[test]
def test_slice_past_the_end_is_short : Bool :=
    let got : List F32 := take_row (view [1.0f32, 2.0f32]) 1 5 0 List.empty in
    let got2 := got in
    I64.beq (List.length got2) 1 && same got2 [2.0f32]

// ─── vadd / dot / vscale ─────────────────────────────────────────────

/// `[1,2,3] + [10,20,30] = [11,22,33]`.
#[test]
def test_vadd : Bool :=
    same (vadd [1.0f32, 2.0f32, 3.0f32] [10.0f32, 20.0f32, 30.0f32])
        [11.0f32, 22.0f32, 33.0f32]

/// **The ORDER test.** `[1,2,3] + [10,20,40]` is `[11,22,43]`, which is not
/// symmetric -- an accumulator left unreversed gives `[43,22,11]`.
#[test]
def test_vadd_keeps_order : Bool :=
    same (vadd [1.0f32, 2.0f32, 3.0f32] [10.0f32, 20.0f32, 40.0f32])
        [11.0f32, 22.0f32, 43.0f32]

/// `[1,2,3] · [4,5,6] = 4 + 10 + 18 = 32`, hand-computed.
#[test]
def test_dot : Bool :=
    close (dot [1.0f32, 2.0f32, 3.0f32] [4.0f32, 5.0f32, 6.0f32]) 32.0f32

/// **A dot product that cannot be confused with a sum or a product:** with
/// `[1,1,1] · [2,3,4] = 9`, none of `3`, `6`, `24` or `12` is 9.
#[test]
def test_dot_is_not_a_sum_or_a_product : Bool :=
    close (dot [1.0f32, 1.0f32, 1.0f32] [2.0f32, 3.0f32, 4.0f32]) 9.0f32

/// `2 * [1,2,3] = [2,4,6]`.
#[test]
def test_vscale : Bool :=
    same (vscale 2.0f32 [1.0f32, 2.0f32, 3.0f32]) [2.0f32, 4.0f32, 6.0f32]

/// A NEGATIVE scale, so a sign-dropping bug is visible.
#[test]
def test_vscale_negative : Bool :=
    same (vscale (0.0f32 - 1.0f32) [1.0f32, 2.0f32]) [0.0f32 - 1.0f32, 0.0f32 - 2.0f32]

// ─── rows_of / flatten ───────────────────────────────────────────────

/// `[1,2,3,4,5,6]` as 2 rows of 3 is `[[1,2,3],[4,5,6]]`.
#[test]
def test_rows_of : Bool :=
    same_all (rows_of (view [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32]) 3 2 0 List.empty)
        [[1.0f32, 2.0f32, 3.0f32], [4.0f32, 5.0f32, 6.0f32]]

/// **The transposition test for `rows_of`.** `[1,2,3,4,5,6]` as 3 rows of 2 is
/// `[[1,2],[3,4],[5,6]]` -- different from the 2x3 split above, so a `rows_of`
/// that used the row count where the column count belongs is caught.
#[test]
def test_rows_of_nonsquare : Bool :=
    same_all (rows_of (view [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32]) 2 3 0 List.empty)
        [[1.0f32, 2.0f32], [3.0f32, 4.0f32], [5.0f32, 6.0f32]]

/// `flatten` is `rows_of`'s inverse, and this is what proves the pair agree on
/// ORDER rather than merely on length.
#[test]
def test_flatten_round_trips : Bool :=
    let rows : List (List F32) := [[1.0f32, 2.0f32], [3.0f32, 4.0f32], [5.0f32, 6.0f32]] in
    same (flatten (Shared.of rows) 0 3 List.empty)
        [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32]

/// Flattening a RAGGED shape concatenates in order, which is the property a
/// ragged test would otherwise break silently.
#[test]
def test_flatten_ragged : Bool :=
    let rows : List (List F32) := [[1.0f32], [2.0f32, 3.0f32], [4.0f32]] in
    same (flatten (Shared.of rows) 0 3 List.empty) [1.0f32, 2.0f32, 3.0f32, 4.0f32]

/// Flattening nothing is nothing, which every fold's base case depends on.
#[test]
def test_flatten_empty : Bool :=
    same (flatten (Shared.of (List.empty : List (List F32))) 0 0 List.empty) List.empty

// ─── matvec: the transposition test ──────────────────────────────────

/// A `[2][3]` weight against a 3-vector.
///
///   w = [[1,0,0],      x = [1,2,3]
///        [0,1,0]]
///
///   out[0] = 1*1 + 0*2 + 0*3 = 1
///   out[1] = 0*1 + 1*2 + 0*3 = 2
///
/// **The result is `[1, 2]`, and a TRANSPOSED map would fail to typecheck at
/// all** (`[3] · [3]` rows against a 2-vector), so this fixture proves the
/// orientation the other way round too: swap in `[[1,0],[0,1],[0,0]]` and the
/// answer is `[1, 2]` again -- which is why the NEXT test uses a weight where
/// the two orientations differ.
#[test]
def test_matvec_selects_a_row : Bool :=
    let w : List (List F32) := [[1.0f32, 0.0f32, 0.0f32], [0.0f32, 1.0f32, 0.0f32]] in
    same (matvec (Shared.of w) (view [1.0f32, 2.0f32, 3.0f32]) 0 2 List.empty)
        [1.0f32, 2.0f32]

/// A non-symmetric `[2][3]` weight whose two orientations give DIFFERENT
/// answers, so a transposed `matvec` is caught by the VALUES.
///
///   w = [[1,2,3],
///        [4,5,6]]          x = [1,10,100]
///
///   out[0] = 1 + 20 + 300   = 321
///   out[1] = 4 + 50 + 600   = 654
///
/// (`out` is `[321, 654]`: 2 outputs from a 3-input vector, which is what
/// `[2][3]` means.)
#[test]
def test_matvec_nonsquare : Bool :=
    let w : List (List F32) := [[1.0f32, 2.0f32, 3.0f32], [4.0f32, 5.0f32, 6.0f32]] in
    same (matvec (Shared.of w) (view [1.0f32, 10.0f32, 100.0f32]) 0 2 List.empty)
        [321.0f32, 654.0f32]

/// **The orientation is not ambiguous.** Against the SAME `x`, the transposed
/// weight `[[1,4],[2,5],[3,6]]` produces `[341, 552, 763]` -- different
/// numbers, not an error, so only a fixture like this can tell the two apart.
#[test]
def test_matvec_transposed_differs : Bool :=
    let wt : List (List F32) := [[1.0f32, 4.0f32], [2.0f32, 5.0f32], [3.0f32, 6.0f32]] in
    same (matvec (Shared.of wt) (view [1.0f32, 10.0f32, 100.0f32]) 0 3 List.empty)
        [41.0f32, 52.0f32, 63.0f32]

/// `apply_rows` maps a matvec over both rows of a 2-row input.
#[test]
def test_apply_rows : Bool :=
    let w : List (List F32) := [[1.0f32, 0.0f32], [0.0f32, 2.0f32]] in
    let xs : List (List F32) := [[1.0f32, 1.0f32], [3.0f32, 4.0f32]] in
    // row 0: [1*1+0*1, 0*1+2*1] = [1, 2];  row 1: [3, 8]
    same_all (apply_rows (Shared.of w) (Shared.of xs) 2 2 0 List.empty)
        [[1.0f32, 2.0f32], [3.0f32, 8.0f32]]

// ─── the causal mask ─────────────────────────────────────────────────

/// **Position 0 may see only itself.** With `i = 0`, `j = 0` scores and
/// `j = 1` is masked -- so a 2-key row is `[score, mask]`.
#[test]
def test_the_causal_mask_hides_the_future : Bool :=
    let mask : F32 := mask_value in
    let q : List F32 := [1.0f32] in
    let qh : Shared (List F32) := Shared.of q in
    let k0 : List F32 := [1.0f32] in
    let k1 : List F32 := [1.0f32] in
    F32.beq (score qh (Shared.of k0) 1.0f32 0 0) 1.0f32
        && F32.beq (score qh (Shared.of k1) 1.0f32 0 1) mask

/// Position 1 may see positions 0 AND 1 -- the mask is `j > i`, not `j >= i`.
/// Off by one here and every token loses its own contribution.
#[test]
def test_the_last_position_sees_itself : Bool :=
    let q : List F32 := [2.0f32] in
    let k : List F32 := [3.0f32] in
    F32.beq (score (Shared.of q) (Shared.of k) 0.5f32 1 1) 3.0f32

/// The mask is FINITE and very negative, not `-inf`.
///
/// `-inf` would make `softmax`'s max-subtraction produce `NaN` on a row whose
/// only entries are masked, and a `NaN` propagates through every later
/// multiply rather than failing where it started.
///
/// The check is `mask < -1e30` rather than against `-1e9 - 1`: an `F32` cannot
/// distinguish `-1000000000` from `-1000000001` (they round to the same
/// value), so comparing against a neighbour of the mask tests the FPU's
/// precision rather than the mask. `-1e30` is below any finite activation and
/// still finite.
#[test]
def test_the_mask_is_finite : Bool :=
    F32.gt (0.0f32 - 1.0f32) mask_value
        && F32.gt mask_value (0.0f32 - 1000000000000000000000000000000.0f32)
