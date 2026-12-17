/// The RUN-time half of `nat_reduction_props.mo`'s pins, split out for the
/// reason that file's header gives: a `#[test]` is code-built, a code build
/// elaborates every reachable dependency, and `proofs::paths::refl`/`ap` do not
/// elaborate (ISSUE-18). So this file names NO `Path` and imports NOTHING from
/// `proofs::paths`, which is what lets it actually run.
///
/// What it can detect that the check-time pins cannot: a change to `Nat`'s
/// arithmetic that is wrong only at the VALUE level (a limb or native shortcut
/// that computes a different answer) still type-checks. These cases evaluate.
///
/// They are deliberately not tautologies: each asserts a value, so a `Nat.add`
/// that returned something else for a concrete argument fails here. The
/// definitional half -- that these equations hold at `refl` for a VARIABLE -- is
/// `nat_reduction_props.mo`, and `monad check proofs` is its gate.
#[test]
def test_zero_add_holds : Bool :=
    let n : Nat := Nat.of_i64 4 in
    Nat.eq (Nat.add Nat.zero n) n

/// `n + 0 = n` holds by COMPUTATION on a concrete `n`, but is NOT definitional
/// for a variable -- it is `proofs::nat::add_zero`, a theorem by induction. Both
/// halves matter and are asserted in their own places.
#[test]
def test_add_zero_holds_by_computation : Bool :=
    let n : Nat := Nat.of_i64 4 in
    Nat.eq (Nat.add n Nat.zero) n

#[test]
def test_succ_add_holds : Bool :=
    Nat.eq (Nat.add (Nat.succ (Nat.of_i64 4)) (Nat.of_i64 3))
        (Nat.succ (Nat.add (Nat.of_i64 4) (Nat.of_i64 3)))

/// `0 - n = 0` is STUCK on `n` at the definitional level (that is why
/// `Nat.sub`'s recursive arm is the `succ b` one), but computes to zero for any
/// concrete `n`.
#[test]
def test_sub_saturates : Bool :=
    let n : Nat := Nat.of_i64 4 in
    Nat.eq (Nat.sub Nat.zero n) Nat.zero

#[test]
def test_mul_equations_hold : Bool :=
    let a : Nat := Nat.of_i64 3 in
    let b : Nat := Nat.of_i64 4 in
    Nat.eq (Nat.mul Nat.zero b) Nat.zero
        && (Nat.eq (Nat.mul (Nat.succ a) b) (Nat.add b (Nat.mul a b))
            && Nat.eq (Nat.mul a Nat.zero) Nat.zero)
