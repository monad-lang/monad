/// A shared, mutable slot: a `Cell` you may duplicate.
///
/// `Cell` (`init/src/view.mo`) is the linear handle: one owner, so a read may
/// MOVE the payload and a non-`Copy` payload is expressible. `Ref` trades
/// that for sharing -- it is `Copy`, so every holder names the same slot --
/// and pays for it with the two rules below. Both are the view-type rules;
/// `Ref` has no natives of its own.
///
/// Concurrency: native fibers are OS threads, so an unlocked read-modify-write
/// is a data race. `Ref.update` applies a PURE function atomically (a
/// compare-and-swap, retried) and is the only correct way to do one across
/// fibers. No lock is held while the function runs, so it may run more than
/// once if another fiber stores first.
///
/// Rules `Copy` sharing imposes:
///
/// - A read DUPLICATES the payload, so it is only lawful for a `Copy` `A`: a
///   `Copy` handle lets two holders read at once, and a copy leaving requires
///   duplicating `A`. A non-`Copy` payload needs a scoped observe instead
///   (not landed -- `plans/type-system/memory-rules.md`).
/// - There is no destructor. A `Copy` value has no single owner to run one
///   at, so anything that needs releasing is released by an explicit
///   consuming operation (AGENTS.md, "there is no implicit free for opaque
///   types").
use init::copy {Copy}
use init::io {IO}

/// An opaque `Copy` handle over one shared payload word. The witness is the
/// inhabitation proof and is unreferenceable (`#[opaque]`); values come only
/// from `Ref.new`.
#[opaque]
pub type Ref (A : Type) { ref_witness }

/// A `Ref` is a shared handle: duplicating it duplicates the REFERENCE, not
/// the payload, so every holder observes the same slot -- which is exactly
/// the point. Unconditional, like `Copy (Shared A)`.
pub instance {A : Type} Copy (Ref A) {
    def copy (r : Ref A) : Pair (Ref A) (Ref A) := Pair.pair r r
}

// The reads and writes are the VIEW natives, not private ones: a `Ref` is a
// `Cell` in the runtime (same block layout, same tag), so `view_new`,
// `view_copy` and `view_set` already do the work. Sharing differs only in
// the type system, which is where it belongs.

#[native view_new]
priv def ref_new_raw (init : A) : Ref A

/// Allocate a slot holding `init`. Pure: the fresh handle is the only route
/// to the new block.
pub def Ref.new (init : A) : IO (Ref A) :=
    IO.pure (ref_new_raw init)

#[native view_copy]
priv def ref_copy_raw (r : Ref A) : Pair A (Ref A)

/// Duplicate the payload out.
///
/// A `Copy` payload is the only LAWFUL case: the slot keeps a value and a copy
/// leaves, so `A` must be duplicable.
///
/// The `[Copy A]` constraint is not yet ON this declaration. The corpus has
/// non-`Copy` payloads (`Ref Session`, `Ref (List Session)`) whose accessors
/// return the payload (`SessionHandle.get : IO Session`), so constraining the
/// read needs those APIs reshaped around a scoped observe -- which in turn
/// needs the `view_scope` native to reach a published nightly (AGENTS.md's
/// two-step rollout, since `std/` is compiler-source surface).
/// `plans/type-system/memory-rules.md` tracks it.
pub def Ref.get (r : Ref A) : IO A := do {
    match ref_copy_raw r {
        Pair.pair v _ => IO.pure v,
    }
}

#[native view_set]
priv def ref_set_raw (r : Ref A) (v : A) : Ref A

/// Overwrite the payload. Any type moves in; no `Copy` needed.
pub def Ref.set (r : Ref A) (v : A) : IO Unit := do {
    let _r2 := ref_set_raw r v;
    IO.pure Unit.unit
}

// ── Atomic read-modify-write ────────────────────────────────────────
//
// These two keep natives because no `view_*` operation is atomic, and a `Ref`
// is shared across fibers.
#[native view_update]
priv def ref_update_raw (r : Ref A) (f : A -> A) : RawIO A

/// Apply a pure `f` to the current value and store the result atomically.
/// Returns the new value. `f` may run more than once under contention.
pub def Ref.update (r : Ref A) (f : A -> A) : IO A :=
    IO.mk (ref_update_raw r f)

#[native view_add_i64]
priv def ref_add_i64_raw (r : Ref I64) (delta : I64) : RawIO I64

/// An atomic integer add, for counters (rate limits, sequence numbers).
pub def Ref.add_i64 (r : Ref I64) (delta : I64) : IO I64 :=
    IO.mk (ref_add_i64_raw r delta)

/// `Ref.update` with the result discarded.
pub def Ref.modify (r : Ref A) (f : A -> A) : IO Unit := do {
    let _v <- Ref.update r f;
    IO.pure Unit.unit
}
