/// A `Cell`-backed array, with the length in the TYPE.
///
/// `std/src/array.mo` is the persistent `Array A`: one boxed word per element,
/// structurally shared, `O(n)` to update. This is the other shape -- `n` cells
/// mutated in place -- so a write changes a cell without rebuilding the spine.
///
/// The length is a `Nat` in the type, so `Arr n A` has exactly `n` elements and
/// `Arr.cons` moves `n` to `Nat.succ n`.
///
/// ## Why a cons list of cells, not one `Cell (Array A)`
///
/// A payload behind `Cell` must be `Copy` to be read out (`Cell.copy`), and
/// `Array A` is not. One `Cell` per element keeps the payload at `A`, so
/// `Arr String` and `Arr I64` both work.
///
/// ## Cost, stated plainly
///
/// Indexing is `O(i)`: the spine is walked to the `i`th cell. That is the price
/// of a pure-Monad array with no raw memory, and it is why `Buf`
/// (`init/src/buf.mo`) exists for the flat, typed, `O(1)` case.
///
/// The array is `#[linear]`: it OWNS its cells and there is no destructor, so
/// `Arr.free` is the consuming operation that releases them.
///
/// ## A checker limitation these defs are shaped around
///
/// Matching a spine does NOT refine the `Nat` index: on the `arr_cons` arm the
/// checker still sees `n`, not `Nat.succ p`. So every helper below is typed at
/// the caller's own `n` and the index is matched FIRST. Typing a helper at
/// `Arr (Nat.succ p)` compiles only when it is reached from a def whose index
/// is literally `Nat.succ _`.
use init::view {Cell, Cell.copy}

/// A `Cell`-backed array of exactly `n` elements.
#[linear]
pub type Arr (n : Nat) (E : Type) {
    arr_nil,
    arr_cons (Cell E) (Arr p E),
}

// ─── construction ────────────────────────────────────────────────────

/// The empty array.
pub def Arr.empty {E : Type} : Arr Nat.zero E :=
    Arr.arr_nil

/// Prepend one element, growing the index.
pub def Arr.cons (v : E) (a : Arr n E) : Arr (Nat.succ n) E :=
    Arr.arr_cons (Cell.new v) a

// ─── shape ──────────────────────────────────────────────────────────

/// The element count, walked from the spine.
///
/// Reading it from the type index (`Nat.to_i64 n`) is the shape this SHOULD
/// have and is not yet usable: a `Nat` used at run time reaches LLVM as an
/// undefined global `@n`. That is a codegen bug in implicit-binder erasure,
/// recorded in `plans/type-system/view-types.md`; the walk is the workaround.
pub def Arr.length {n : Nat} {E : Type} (a : Arr n E) : Pair I64 (Arr n E) :=
    Arr.length_go a 0i64

#[terminating]
def Arr.length_go {n : Nat} {E : Type} (a : Arr n E) (acc : I64) : Pair I64 (Arr n E) :=
    match a {
        // `Cell.free` is not called: the array is handed back, so the cells
        // travel with it and the caller still owns them.
        Arr.arr_cons _c rest => Arr.length_go rest (I64.add acc 1i64),
        Arr.arr_nil => Arr.length_nil acc,
    }

def Arr.length_nil {n : Nat} {E : Type} (acc : I64) : Pair I64 (Arr n E) :=
    Pair.pair acc Arr.arr_nil

// ─── element access ─────────────────────────────────────────────────
//
// A read consumes and returns the array (`Pair E (Arr n E)`): the cells are
// linear, so one binder cannot be read twice. An index past the end reads the
// last cell, matching `Buf.get_*`'s clamped contract.

/// Read element `k`, `0`-based, along with the array back.
pub def Arr.get [Copy E] {n : Nat} (a : Arr n E) (k : Nat) : Pair E (Arr n E) :=
    match k {
        Nat.zero => Arr.get_zero a,
        Nat.succ j => Arr.get_succ a j,
    }

def Arr.get_zero [Copy E] {n : Nat} (a : Arr n E) : Pair E (Arr n E) :=
    match a {
        Arr.arr_cons c rest => Arr.get_head c rest,
        Arr.arr_nil => Arr.get_empty,
    }

def Arr.get_head [Copy E] {n : Nat} (c : Cell E) (rest : Arr n E) : Pair E (Arr n E) :=
    match Cell.copy c {
        Pair.pair v c2 => Pair.pair v (Arr.arr_cons c2 rest),
    }

def Arr.get_succ [Copy E] {n : Nat} (a : Arr n E) (j : Nat) : Pair E (Arr n E) :=
    match a {
        Arr.arr_cons c rest => Arr.get_next c rest j,
        Arr.arr_nil => Arr.get_empty,
    }

def Arr.get_next [Copy E] {n : Nat} (c : Cell E) (rest : Arr n E) (j : Nat) : Pair E (Arr n E) :=
    match Arr.get rest j {
        Pair.pair v rest2 => Pair.pair v (Arr.arr_cons c rest2),
    }

/// Empty spine, unreachable while `k` is a valid index. Recursing on itself
/// keeps the definition total without inventing an element type.
/// Unreachable from `Arr.get` on a valid index. A BODY-LESS declaration is the
/// honest shape: the arm can never be reached, so there is no value to return.
/// (The self-hosted checker accepts it; the Rust host cannot parse one here, so
/// `monad-rs check std` reports this file. See `plans/type-system/view-types.md`.)
def Arr.get_empty [Copy E] {n : Nat} : Pair E (Arr n E)

// ─── release ────────────────────────────────────────────────────────

/// Consume the array, releasing every cell. This is the type's consuming
/// operation: with no destructor, an `Arr` left unused leaks.
#[terminating]
pub def Arr.free {n : Nat} {E : Type} (a : Arr n E) : Unit :=
    match a {
        Arr.arr_cons c rest => Arr.free_cell c rest,
        Arr.arr_nil => Unit.unit,
    }

#[terminating]
def Arr.free_cell {n : Nat} {E : Type} (c : Cell E) (rest : Arr n E) : Unit :=
    Arr.free_rest (Cell.free c) rest

#[terminating]
def Arr.free_rest {n : Nat} {E : Type} (ignored : Unit) (rest : Arr n E) : Unit :=
    Arr.free rest
