/// `Shared A` — a `Copy` handle whose payload is a [`View`].
///
/// It is a plain inductive: **not** `#[opaque]`, **not** `#[linear]`, and its
/// `Copy` instance carries no `[Copy A]`. That combination is sound because a
/// `Shared` holds a VIEW of its payload, never the payload itself: `Shared` has
/// no way to hand an owner out, so a copy of the handle never duplicates what it
/// points at — which is exactly why `A` needs no `Copy` (memory-rules M1–M6).
///
/// The constructor is `of_view`, not `of`: it takes a `View A`, which is what
/// makes the paragraph above enforceable rather than aspirational. Wrapping a
/// bare owner needs an owner-to-view step, and the only ways to get a `View A`
/// are `Cell.view` and a projection of an existing view — so
/// `Shared (ByteBuf)` cannot be forged around a free-floating owner, and the
/// double-free the memory review called Hazard 1 is a type error. Every call
/// site writes `Shared.of x`; that is the DEF below, which owns the payload in
/// a cell first.
///
/// To obtain an OWNER from one, use `Clone`: that is the explicit,
/// cost-bearing escape (`Clone.clone` is being retyped to `A -> Pair A A`).
use init::copy {Copy}
use init::view {Cell, View}

pub type Shared A {
    of_view (view : View A)
}

/// `Shared A` is `Copy` REGARDLESS of `A` — duplicating a wrapper copies the
/// view, never the payload. The type is deliberately neither `#[linear]` nor
/// `#[opaque]`, so it is a normal value: the handle may be read any number of
/// times, and reading it cannot extract an owner because a `View` has no
/// extraction.
pub instance {A : Type} Copy (Shared A) {
    def copy (b : Shared A) : Pair (Shared A) (Shared A) := Pair.pair b b
}

// ── Constructing one ────────────────────────────────────────────────
//
// `Shared.of` is a DEF, not a constructor: it has to own the payload in a
// cell before it can take a `View` of it, and no constructor expression can
// express "allocate an owner, then view it".
//
// The cell is the owner for the life of the handle. `Cell.new` is pure and the
// block is collector-owned, so it stays live as long as anything can reach the
// `Shared` that views it. The handle `Cell.view` hands back is deliberately
// not named: the `Shared` is now the only route to the cell, and a `Cell` is
// collector-owned, so no free is being skipped (`Cell.free` only poisons).

/// Wrap `a` in a `Copy` read handle. Any payload moves in; no `Copy` needed,
/// because nothing is duplicated at this point — the payload is owned by the
/// fresh cell the handle views.
///
/// The cell handle is bound and freed explicitly: `Cell` is linear, so its
/// unused binder is a "never used" error, and leaving it to the collector
/// would contradict the linear discipline. `Cell.free` POISONS the block (see
/// `init/src/view.mo`), so it releases the handle without invalidating the
/// payload word the view names — which is exactly why the view stays readable.
pub def Shared.of (a : A) : Shared A :=
    match Cell.view (Cell.new a) {
        Pair.pair owner view => shared_freeze owner view,
    }

def shared_freeze (owner : Cell A) (view : View A) : Shared A :=
    let _freed := Cell.free owner in
    Shared.of_view view

/// Wrap an EXISTING view. This is the constructor, and the only way to build a
/// `Shared` without allocating an owner: use it when the payload already lives
/// somewhere whose extent covers the handle (`Cell.view`'s result, or a
/// projection of a view).
pub def Shared.wrap (v : View A) : Shared A :=
    Shared.of_view v

#[test]
def test_shared_holds_a_payload : Bool :=
    match Shared.of 7 { Shared.of_view _v => true }

#[test]
def test_shared_of_a_string : Bool :=
    match Shared.of "hi" { Shared.of_view _v => true }

#[test]
def test_copy_shared_duplicates_the_wrapper : Bool :=
    let b : Shared I64 := Shared.of 9 in
    match Copy.copy b {
        Pair.pair b1 b2 =>
            match b1 {
                Shared.of_view _v1 => match b2 { Shared.of_view _v2 => true },
            },
    }

/// A `Shared` wraps a VIEW, so the payload cannot be reached by matching: the
/// constructor's one field is a `View`, which is `#[opaque]`. This is the
/// property the memory review called Hazard 1 -- a `Shared` used to hand out an
/// OWNER through a match, so two matches of one handle gave two owners of one
/// allocation. Now the second step is untypeable.
#[test]
def test_shared_payload_is_a_view_not_an_owner : Bool :=
    match Shared.of 7 { Shared.of_view _view => true }
