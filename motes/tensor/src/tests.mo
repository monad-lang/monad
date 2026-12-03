/// Tests for the provisional tensor surface.
///
/// Separate from `tensor.mo` on purpose: a `#[test]` in a module re-exported
/// by `lib.mo` is undiscoverable (the test sweep only finds tests in files it
/// walks, and `lib.mo`'s re-export makes the defining module look like
/// library code).
///
/// The comparisons use a tolerance rather than `F32.beq`, the plan's F32
/// criterion from Phase 5: the values here are exact, but a future
/// non-integer fixture should not turn into a flaky test.
///
/// The tests are pure `Bool` because the library is: `init/src/buf_linear_tests.mo`
/// is the same shape.
use lib::tensor {
    Tensor,
    Tensor.fill,
    Tensor.from_list,
    Tensor.map,
    Tensor.matmul,
    Tensor.matmul_into,
    Tensor.reduce,
    Tensor.to_list,
    Tensor.zip_with,
}
use init::buf {Buf, Buf.get_f32}

def abs_f64 (x : F64) : F64 := if F64.gt 0.0 x then 0.0 - x else x

def close_enough (a b : F32) : Bool :=
    F64.gt 0.001 (abs_f64 (F32.to_f64 a - F32.to_f64 b))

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

def add_one (x : F32) : F32 := x + 1.0f32
def add_two (a : F32) (b : F32) : F32 := a + b

#[test]
def test_fill : Bool :=
    let t := Tensor.fill 2 2 3.0f32 in
    same_values (Tensor.to_list t) [3.0f32, 3.0f32, 3.0f32, 3.0f32]

#[test]
def test_map : Bool :=
    let t := Tensor.from_list 2 2 [1.0f32, 2.0f32, 3.0f32, 4.0f32] in
    let u := Tensor.map add_one t in
    same_values (Tensor.to_list u) [2.0f32, 3.0f32, 4.0f32, 5.0f32]

#[test]
def test_zip_with : Bool :=
    let a := Tensor.from_list 1 4 [1.0f32, 2.0f32, 3.0f32, 4.0f32] in
    let b := Tensor.from_list 1 4 [10.0f32, 20.0f32, 30.0f32, 40.0f32] in
    let c := Tensor.zip_with add_two a b in
    same_values (Tensor.to_list c) [11.0f32, 22.0f32, 33.0f32, 44.0f32]

#[test]
def test_reduce : Bool :=
    let t := Tensor.from_list 2 2 [1.0f32, 2.0f32, 3.0f32, 4.0f32] in
    close_enough (Tensor.reduce add_two 0.0f32 t) 10.0f32

/// `[[1, 2], [3, 4]] * [[5, 6], [7, 8]] = [[19, 22], [43, 50]]`.
#[test]
def test_matmul : Bool :=
    let a := Tensor.from_list 2 2 [1.0f32, 2.0f32, 3.0f32, 4.0f32] in
    let b := Tensor.from_list 2 2 [5.0f32, 6.0f32, 7.0f32, 8.0f32] in
    match Tensor.matmul a b {
        Result.ok c => same_values (Tensor.to_list c) [19.0f32, 22.0f32, 43.0f32, 50.0f32],
        Result.err _ => false,
    }

/// A dimension mismatch is an error, not a heap walk.
#[test]
def test_matmul_rejects_bad_inner_dimensions : Bool :=
    let a := Tensor.from_list 2 3 [1.0f32, 2.0f32, 3.0f32, 4.0f32, 5.0f32, 6.0f32] in
    let b := Tensor.from_list 2 2 [1.0f32, 2.0f32, 3.0f32, 4.0f32] in
    match Tensor.matmul a b {
        Result.ok c => reject_product c,
        Result.err _ => true,
    }

def reject_product (c : Tensor) : Bool :=
    let _ := Tensor.to_list c in
    false

/// The destination form accumulates into the caller's buffer, row-major:
/// `c[i*n+j] += sum_p a[i*k+p] * b[p*n+j]`.
#[test]
def test_matmul_into_accumulates : Bool :=
    let a := Tensor.from_list 2 2 [1.0f32, 2.0f32, 3.0f32, 4.0f32] in
    let b := Tensor.from_list 2 2 [5.0f32, 6.0f32, 7.0f32, 8.0f32] in
    let c := Tensor.from_list 2 2 [100.0f32, 100.0f32, 100.0f32, 100.0f32] in
    let u := accumulate a b c in
    same_values (Tensor.to_list u) [119.0f32, 122.0f32, 143.0f32, 150.0f32]

/// Extract the buffers, run the destination form on `c`, and put the tensor
/// back together. A separate def because a `let` inside a match arm is the
/// checker shape this repo records as a trap.
def accumulate (a : Tensor) (b : Tensor) (c : Tensor) : Tensor :=
    match a {
        { data, .. } => accumulate_with data b c,
    }

def accumulate_with (adata : Buf F32) (b : Tensor) (c : Tensor) : Tensor :=
    match b {
        { data, .. } => accumulate_into adata data c,
    }

def accumulate_into (adata : Buf F32) (bdata : Buf F32) (c : Tensor) : Tensor :=
    match c {
        { rows, cols, data } =>
            let out := Tensor.matmul_into adata bdata data rows rows cols in
            let r : Tensor := { rows := rows, cols := cols, data := out } in
            r,
    }

/// A read-only check that `Buf.get_f32` sees what `to_list` sees; keeps the
/// `Buf` import used and pins the row-major layout at index 0.
#[test]
def test_the_layout_is_row_major : Bool :=
    let t := Tensor.from_list 1 4 [7.0f32, 8.0f32, 9.0f32, 10.0f32] in
    match t {
        { data, .. } => close_enough (Buf.get_f32 (Shared.of data) 2) 9.0f32,
    }
