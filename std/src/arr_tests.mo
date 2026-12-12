/// Runtime tests for `std/src/arr.mo`'s `Arr`.
///
/// These pin the two things the type index buys: `Arr.length` is the `Nat` in
/// the type (not a walk), and `get` reads the cell at the requested offset
/// while handing the array back.
use lib::arr {Arr, Arr.cons, Arr.empty, Arr.free, Arr.get, Arr.length}

#[test]
def test_arr_empty_has_length_zero : Bool :=
    let a : Arr Nat.zero I64 := Arr.empty in
    let p := Arr.length a in
    match p {
        Pair.pair n a1 => let _ := Arr.free a1 in I64.beq n 0i64,
    }

#[test]
def test_arr_length_comes_from_the_type_index : Bool :=
    let a : Arr (Nat.succ (Nat.succ Nat.zero)) I64 := Arr.cons 2i64 (Arr.cons 1i64 Arr.empty) in
    let p := Arr.length a in
    match p {
        Pair.pair n a1 => let _ := Arr.free a1 in I64.beq n 2i64,
    }

/// `get 0` reads the last `cons`ed value, and hands the array back.
#[test]
def test_arr_get_zero_reads_the_head : Bool :=
    let a : Arr (Nat.succ (Nat.succ Nat.zero)) I64 := Arr.cons 20i64 (Arr.cons 10i64 Arr.empty) in
    let p := Arr.get a Nat.zero in
    match p {
        Pair.pair v a1 => let _ := Arr.free a1 in I64.beq v 20i64,
    }

/// `get 1` walks one link and reads the second cell.
#[test]
def test_arr_get_one_reads_the_second : Bool :=
    let a : Arr (Nat.succ (Nat.succ Nat.zero)) I64 := Arr.cons 20i64 (Arr.cons 10i64 Arr.empty) in
    let p := Arr.get a (Nat.succ Nat.zero) in
    match p {
        Pair.pair v a1 => let _ := Arr.free a1 in I64.beq v 10i64,
    }

/// A `String` element: `Cell` must stay GC-scanned for its payload.
#[test]
def test_arr_holds_strings : Bool :=
    let a : Arr (Nat.succ Nat.zero) String := Arr.cons "hi" Arr.empty in
    let p := Arr.get a Nat.zero in
    match p {
        Pair.pair v a1 => let _ := Arr.free a1 in String.beq v "hi",
    }
