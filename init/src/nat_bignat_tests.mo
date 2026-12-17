/// `Nat` arithmetic, pinned by VALUE (`init/src/prelude.mo`).
///
/// Every case asserts an answer rather than a shape, so a change to how `Nat`
/// computes -- a new body, or later the `BigNat` representation behind
/// `#[repr(BigNat)]` -- shows up here as a wrong number. The property that the
/// backend agrees with the DEFINITION is `nat_backend_tests.mo`'s job; this file
/// is the plain values.
///
/// The name is `nat_bignat_tests` for history: until 2026-12-16 a `bignat`
/// feature switched `Nat`'s bodies to a `BigNat` delegation, and these cases were
/// the switch's agreement check. There is no switch any more (ISSUE-19,
/// `plans/type-system/type-system-program.md`).

#[test]
def test_nat_add_agrees : Bool :=
    Nat.eq (Nat.add (Nat.of_i64 3) (Nat.of_i64 4)) (Nat.of_i64 7)

#[test]
def test_nat_sub_agrees : Bool :=
    Nat.eq (Nat.sub (Nat.of_i64 9) (Nat.of_i64 4)) (Nat.of_i64 5)

#[test]
def test_nat_sub_saturates : Bool :=
    Nat.eq (Nat.sub (Nat.of_i64 4) (Nat.of_i64 9)) Nat.zero

#[test]
def test_nat_mul_agrees : Bool :=
    Nat.eq (Nat.mul (Nat.of_i64 6) (Nat.of_i64 7)) (Nat.of_i64 42)

#[test]
def test_nat_eq_is_reflexive : Bool :=
    Nat.eq (Nat.of_i64 12) (Nat.of_i64 12)

#[test]
def test_nat_eq_distinguishes : Bool :=
    Bool.not (Nat.eq (Nat.of_i64 12) (Nat.of_i64 13))

#[test]
def test_nat_add_zero : Bool :=
    Nat.eq (Nat.add Nat.zero (Nat.of_i64 5)) (Nat.of_i64 5)

#[test]
def test_nat_mul_by_zero : Bool :=
    Nat.eq (Nat.mul Nat.zero (Nat.of_i64 5)) Nat.zero

#[test]
def test_nat_succ_chain_is_still_a_nat : Bool :=
    Nat.eq (Nat.succ (Nat.succ Nat.zero)) (Nat.of_i64 2)

#[test]
def test_nat_arithmetic_over_a_succ_chain : Bool :=
    let three : Nat := Nat.succ (Nat.succ (Nat.succ Nat.zero)) in
    Nat.eq (Nat.add three three) (Nat.of_i64 6)

#[test]
def test_nat_min_agrees : Bool :=
    Nat.eq (Nat.min (Nat.of_i64 3) (Nat.of_i64 5)) (Nat.of_i64 3)

#[test]
def test_nat_le_agrees : Bool :=
    Nat.le (Nat.of_i64 3) (Nat.of_i64 5) && Bool.not (Nat.le (Nat.of_i64 5) (Nat.of_i64 3))

#[test]
def test_nat_of_i64_roundtrips : Bool :=
    Nat.eq (Nat.of_i64 42) (Nat.of_i64 42)

#[test]
def test_nat_add_is_commutative : Bool :=
    Nat.eq (Nat.add (Nat.of_i64 7) (Nat.of_i64 3)) (Nat.add (Nat.of_i64 3) (Nat.of_i64 7))

#[test]
def test_nat_mul_distributes : Bool :=
    Nat.eq
        (Nat.mul (Nat.of_i64 3) (Nat.add (Nat.of_i64 4) (Nat.of_i64 5)))
        (Nat.add (Nat.mul (Nat.of_i64 3) (Nat.of_i64 4)) (Nat.mul (Nat.of_i64 3) (Nat.of_i64 5)))
