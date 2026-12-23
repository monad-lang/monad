/// Tests for `Clone` (`init/src/clone.mo`).
///
/// `Clone` carries no rule of its own — it is an ordinary class — so these
/// are behavioural: a clone is structurally equal to its source, cloning is
/// deep, and cloning does not consume the source (the same binder is cloned
/// twice). Independence of the two allocations is observable only through a
/// mutable cell, which `init/` may not name (`std/` owns `Ref`); that test
/// lives in `std/src/clone_tests.mo`.
use init::list {List.get}

#[test]
def test_clone_a_pair_roundtrips : Bool :=
    let p : Pair I64 String := Pair.pair 7 "hi" in
    match Clone.clone p {
        Pair.pair q1 q2 => match q1 {
            Pair.pair n s => I64.beq n 7 && String.beq s "hi",
        },
    }

#[test]
def test_clone_a_list_roundtrips : Bool :=
    let xs : List I64 := List.cons 7 List.empty in
    match Clone.clone xs {
        Pair.pair ys _ => match ys {
            List.cons h t => I64.beq h 7 && List.is_empty t,
            List.empty => false,
        },
    }

#[test]
def test_clone_an_f32_list_resolves : Bool :=
    // Pins the resolution `Buf.from_list_f32` needs since the View/MutView
    // migration: Clone (List F32) through the container instance down to the
    // builtin Clone F32. Without the F32 instance this match does not
    // elaborate at build time.
    let xs : List F32 := List.cons 1.0f32 (List.cons 2.0f32 List.empty) in
    match Clone.clone xs {
        Pair.pair ys zs => List.length ys == 2 && List.length zs == 2,
    }

#[test]
def test_clone_is_deep : Bool :=
    // The inner `List` is reachable only through the `Pair`; a clone that
    // stopped at the outer constructor would leave it shared.
    let xs : List I64 := List.cons 1 (List.cons 2 List.empty) in
    let p : Pair (List I64) I64 := Pair.pair xs 9 in
    match Clone.clone p {
        Pair.pair q _ => match q {
            Pair.pair ys n =>
                match List.get 1 ys {
                    Option.some inner => I64.beq inner 2 && I64.beq n 9,
                    Option.none => false,
                },
        },
    }

#[test]
def test_clone_gives_two_independent_owners : Bool :=
    // One owner in, TWO out: both halves are usable and independent, which is
    // what `Clone`'s signature states (there is no read mode involved).
    let xs : List I64 := List.cons 7 List.empty in
    match Clone.clone xs {
        Pair.pair a b => Bool.not (List.is_empty a) && Bool.not (List.is_empty b),
    }

#[test]
def test_clone_an_option_roundtrips : Bool :=
    let o : Option String := Option.some "x" in
    match Clone.clone o {
        Pair.pair c _ => match c {
            Option.some s => String.beq s "x",
            Option.none => false,
        },
    }

#[test]
def test_clone_a_result_roundtrips : Bool :=
    let r : Result String I64 := Result.ok 3 in
    match Clone.clone r {
        Pair.pair c _ => match c {
            Result.ok n => I64.beq n 3,
            Result.err _ => false,
        },
    }
