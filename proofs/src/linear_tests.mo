/// Tests for `proofs/src/linear.mo`: the connectives survive a round trip.
///
/// A separate file because `#[test]`s inside a module re-exported from
/// `lib.mo` are undiscoverable (AGENTS.md, *Testing*), and `linear` IS
/// re-exported. The LAWS are already exercised by type-checking (they are
/// `pub def`s returning dependent types, so `monad check proofs` fails if a
/// law stops holding); these tests cover the parts a type cannot state --
/// that the eliminators compute.
use proofs::linear {
    One, Plus, Ten, one_elim, plus_comm, plus_elim, ten_assoc, ten_comm,
    ten_elim, ten_one_left,
}

/// `ten_elim` really applies the continuation to both components.
#[test]
def test_ten_elim_applies_both : Bool :=
    I64.beq (ten_elim (Ten.ten 20 22) (fn a b => I64.add a b)) 42

/// `ten_comm` swaps the payloads, so elimination order is observable.
#[test]
def test_ten_comm_swaps : Bool :=
    I64.beq (ten_elim (ten_comm (Ten.ten 1 2)) (fn a b => I64.sub (I64.mul a 10) b)) 19

/// `(A ⊗ B) ⊗ C` re-associates without losing a component.
#[test]
def test_ten_assoc_keeps_all_three : Bool :=
    let p : Ten (Ten I64 I64) I64 := Ten.ten (Ten.ten 1 2) 3 in
    I64.beq (ten_elim (ten_assoc p) (fn a bc => ten_elim bc (fn b c => I64.add a (I64.add b c)))) 6

/// The unit is consumed by `ten_one_left`, not dropped beside it.
#[test]
def test_ten_one_left_yields_the_payload : Bool :=
    I64.beq (ten_one_left (Ten.ten One.one 7)) 7

/// `one_elim` yields its payload too, so `One` has a real eliminator even
/// though `Zero` does not (see `checker/linear_props.mo`).
#[test]
def test_one_elim_yields_the_payload : Bool :=
    I64.beq (one_elim One.one 9) 9

/// `plus_elim` runs the branch that matches, and only that branch.
#[test]
def test_plus_elim_selects_the_branch : Bool :=
    I64.beq (plus_elim (Plus.inl 5) (fn a => I64.mul a 2) (fn b => I64.mul b 100)) 10

/// `plus_comm` moves an `inl` to an `inr`, so the branch is preserved as a
/// payload rather than flattened.
#[test]
def test_plus_comm_moves_the_branch : Bool :=
    I64.beq (plus_elim (plus_comm (Plus.inl 4)) (fn b => I64.mul b 100) (fn a => I64.mul a 2)) 8

// NOTE: there is no runtime test for `ten_comm_invol`. Evaluating it means
// applying a `Path` at a dimension (`h Cubical.i0`), which needs
// `proofs::paths::refl`'s body at CODEGEN, and that body currently fails to
// elaborate in a build (`expected (Path A a a), found (Cubical.I -> A)`)
// while `monad check` accepts it. Pre-existing and independent of this
// module; recorded as L6 in `plans/type-system/linear-logic.md`. The law
// itself is still checked -- it is a `pub def` in `linear.mo`, so
// `monad check proofs` fails if it stops holding.
