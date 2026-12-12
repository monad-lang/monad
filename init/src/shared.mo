/// `Shared A` — a wrapper whose payload may be read many times.
///
/// It is a plain inductive: **not** `#[opaque]`, **not** `#[linear]`, and its
/// `Copy` instance carries no `[Copy A]`. That combination is sound because a
/// `Shared` never hands its payload out as an owner: `Shared.get` is gone, and
/// the only in-language way to reach the payload is to *bind it as a view* by
/// matching. A view may be read but not stored, returned, or passed to an
/// owning parameter, so the wrapper's copies never duplicate the payload —
/// which is exactly why `A` needs no `Copy` (memory-rules M1–M6 and C6).
///
/// To obtain an OWNER from one, use `Clone`: that is the explicit, cost-bearing
/// escape (`Clone.clone` is being retyped to `A -> Pair A A`).
use init::copy {Copy}

pub type Shared A {
    of (value : A)
}

/// `Shared A` is `Copy` REGARDLESS of `A` — duplicating a wrapper copies the
/// pointer to the SAME payload, never the payload. The type is deliberately
/// neither `#[linear]` nor `#[opaque]`, so it is a normal value: pattern
/// matching it yields a view of the payload (C6), not an owner.
pub instance {A : Type} Copy (Shared A) {
    def copy (b : Shared A) : Pair (Shared A) (Shared A) := Pair.pair b b
}

#[test]
def test_shared_holds_a_payload : Bool :=
    match Shared.of 7 { Shared.of v => I64.beq v 7 }

#[test]
def test_shared_of_a_string : Bool :=
    match Shared.of "hi" { Shared.of v => String.beq v "hi" }

#[test]
def test_copy_shared_duplicates_the_wrapper : Bool :=
    let b : Shared I64 := Shared.of 9 in
    match Copy.copy b {
        Pair.pair b1 b2 =>
            match b1 {
                Shared.of v1 => match b2 { Shared.of v2 => I64.beq v1 v2 },
            },
    }
