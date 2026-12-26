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
///
/// Reading it: `Shared.with_view s (fn v => …)` hands out the `View`, which is
/// the general read and is sound for any payload. `Shared.read_with [Copy B]`
/// reads a bare `Copy` value out, and `Shared.map` transforms while keeping the
/// result wrapped. There is deliberately NO bare-`B` read: the old
/// `Shared.read (s : Shared A) (f : A -> B) : B` was an elimination, and
/// `Shared.read s (fn xs => xs)` twice gave two owners of one value. It is
/// deleted, not deprecated (see `plans/type-system/view-read-map.md` §9).
use init::copy {Copy}
use init::view {Cell, View, View.clone, View.map, View.read_with}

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
// `Shared` that views it: the view WORD *is* the cell handle (`view_split_impl`,
// `runtime/src/runtime_core.c`, returns the same word twice), and the `Shared`
// constructor's field is a scanned slot, so Boehm sees the cell through it.
//
// The owner handle must therefore NOT be freed here. `Cell.free` zeroes the
// cell (`view_free_impl`) — both `tag` and `payload` — so freeing it after
// taking the view left every `Shared.of x` reading a payload of 0: `View.clone`
// answered 0 and `View.call2` on a `Shared`-carried comparator called a null
// closure. The handle is bound as `_owner`, the `_` prefix that says "deliberately
// not used" and that the linear rule accepts, because the cell's lifetime is the
// view's: releasing it would be exactly the invalidation the view forbids.

/// Wrap `a` in a `Copy` read handle. Any payload moves in; no `Copy` needed,
/// because nothing is duplicated at this point — the payload is owned by the
/// fresh cell the handle views.
pub def Shared.of (a : A) : Shared A :=
    match Cell.view (Cell.new a) {
        Pair.pair _owner view => Shared.of_view view,
    }

/// Wrap an EXISTING view. This is the constructor, and the only way to build a
/// `Shared` without allocating an owner: use it when the payload already lives
/// somewhere whose extent covers the handle (`Cell.view`'s result, or a
/// projection of a view).
pub def Shared.wrap (v : View A) : Shared A :=
    Shared.of_view v

/// Reach the payload's VIEW without extracting it: hand `f` the `View A` the
/// handle carries and return `f`'s result.
///
/// This replaces the old `Shared.read (s : Shared A) (f : A -> B) : B`, which
/// returned a bare `B` and was therefore an ELIMINATION. With `B = A` and
/// `f = fn x => x` it produced an owning alias of the payload, and since
/// `Shared A` is `Copy` that could be repeated: two owners of one value
/// (measured: `Shared.read s (fn xs => xs)` twice on a `Shared (List I64)`
/// type-checks with 0 errors). The re-readable-container rule
/// (`view_rules.mo`) only rejects a `Shared` over a *linear* payload, so a
/// `List`, a map or a struct payload reached the hole.
///
/// Handing out the `View` instead is sound in every case: a `View` is
/// `#[opaque]` and its only readers are gated (`View.clone [Copy A]`,
/// `View.read_with [Copy B]`) or keep the result wrapped (`View.map`,
/// `View.scope_with`). The payload can never appear as a bare owner, so a
/// `Shared (List I64)` is as safe as a `Shared (Cell I64)`.
///
/// A caller that wants a `Copy` value reads it out with `View.read_with`:
///
/// ```monad,ignore
/// Shared.with_view s (fn v => View.read_with (fn xs => List.length xs) v)
/// ```
///
/// A caller whose result is NOT `Copy` must stay in `View` land
/// (`View.map`) or restructure — there is deliberately no bare-`B` escape.
pub def Shared.with_view (s : Shared A) (f : View A -> B) : B :=
    match s {
        Shared.of_view view => f view,
    }

// ── Shared.map / Shared.read_with: the sound API ────────────────────
//
// `Shared.with_view` above hands out the `View`, which keeps the payload
// wrapped at every step. The two below are the conveniences built on it.
//
// See plans/type-system/view-read-map.md.

/// Transform the payload of a `Shared A` while keeping it wrapped. Apply `f`
/// to the payload; the result lives in a fresh cell owned by the new
/// `Shared B`. Sound for any `A` and `B`.
pub def Shared.map (f : A -> B) (s : Shared A) : Shared B :=
    match s {
        Shared.of_view view => Shared.of_view (View.map f view),
    }

/// Controlled elimination: apply `f` to the payload and return the bare
/// result, but only when `B` is `Copy`. The `[Copy B]` gate prevents the
/// identity escape for linear payloads. This is the workhorse for reading
/// `Copy` scalars out of non-`Copy` payloads.
pub def Shared.read_with [Copy B] (f : A -> B) (s : Shared A) : B :=
    match s {
        Shared.of_view view => View.read_with f view,
    }

/// `Shared` is a `Functor`: `map` transforms the payload while keeping it
/// wrapped in a `Shared`. Sound because the result type is `Shared B`, never
/// a bare `B`.
pub instance Functor Shared {
    def map (f : A -> B) (s : Shared A) : Shared B := Shared.map f s
}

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

/// The payload must still be READABLE through the view the handle carries.
///
/// This is the test the three above could not be: every one of them only
/// asserted that a `Shared` HAS a view, so none noticed that `Shared.of` used
/// to free the cell it had just viewed. `Cell.free` zeroes both the tag and the
/// payload word (`view_free_impl`, `runtime/src/runtime_core.c`), so reading a
/// `Shared.of` payload answered 0 — `View.clone` returned 0 for every scalar and
/// `View.call2` called a null closure for every `Shared`-carried comparator.
#[test]
def test_shared_of_payload_is_readable : Bool :=
    match Shared.of 42 {
        Shared.of_view v => I64.beq (View.clone v) 42,
    }

/// The same read for a pointer payload: a `String` is one word, so a zeroed
/// payload would be a null pointer here rather than a wrong integer.
#[test]
def test_shared_of_string_payload_is_readable : Bool :=
    match Shared.of "hi" {
        Shared.of_view v => String.beq (View.clone v) "hi",
    }

// ── Tests: Shared.map / Shared.read_with ─────────────────────────────

#[test]
def test_shared_map_transforms_payload : Bool :=
    let s := Shared.of 41 in
    let mapped := Shared.map (fn x => x + 1) s in
    match mapped {
        Shared.of_view v => I64.beq (View.clone v) 42,
    }

#[test]
def test_shared_map_preserves_original : Bool :=
    let s := Shared.of 41 in
    let _mapped := Shared.map (fn x => x + 1) s in
    match s {
        Shared.of_view v => I64.beq (View.clone v) 41,
    }

#[test]
def test_shared_read_with_extracts_copy : Bool :=
    let s := Shared.of 42 in
    I64.beq (Shared.read_with (fn x => x) s) 42

#[test]
def test_shared_read_with_transforms : Bool :=
    let s := Shared.of 10 in
    I64.beq (Shared.read_with (fn x => x * 3) s) 30

#[test]
def test_functor_shared_map_works : Bool :=
    let s := Shared.of 7 in
    let mapped := Functor.map (fn x => x + 10) s in
    match mapped {
        Shared.of_view v => I64.beq (View.clone v) 17,
    }
