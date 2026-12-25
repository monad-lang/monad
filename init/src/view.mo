/// Safe pointers on quantitative types: `Cell` and its erased `At` proof.
///
/// First milestone of `plans/type-system/view-types.md`. A `Cell A` is an
/// opaque, LINEAR handle that owns one `Copy` payload. It has no
/// constructors and no `Copy`/`Clone` instance, so:
///
/// - duplicating it is untypable (`Copy` has no instance for it);
/// - dropping it is LEGAL: `#[linear]` means at most once, and `8ad91501`
///   retired the `linear_unused` diagnostic that used to refuse a dropped
///   binder (a value is consumed by its destructor, so weakening leaks
///   nothing). This bullet used to say the opposite;
/// - its operations take the handle as an ordinary affine binder and
///   return it, so a use-after-free or double-free requires two uses of
///   one binder, which the affine rule rejects.
///
/// Every operation is a PURE linear mutation: the native writes only the
/// handle it consumes and returns, so no other reference can witness the
/// change and there is nothing for `IO` to track (AGENTS.md, "a mutation
/// through a linearly-owned value is not an effect"). No `IO.mk` wrapper.
///
/// `Cell.copy` is the ONE operation that hands a payload out, and its
/// `[Copy A]` gate is the whole reason it is safe. Everything else either
/// moves a value (`set`, `take`, `fill`) or observes it in a scope.
///
/// ## Representation
///
/// One pointer-sized word: a GC-scanned block holding the payload word
/// (`runtime/src/runtime_core.c`'s `CellObj`). The block is scanned, not
/// atomic, because a `Copy` payload can still be a `String` pointer.
/// `Cell.free` POISONS the block (tag + payload cleared) rather than
/// freeing it: under Boehm the block is collector-owned, and a real free
/// arrives with `ownership-regions-memory` O3/O4. A use-after-free
/// therefore fails the handle's tag check instead of corrupting memory.
///
/// ## The proof component
///
/// `At A` is the view-types proof (an ATS `T @ L` without the address
/// index). In v1 it is a phantom: `Cell`'s typing pairs it with the
/// handle, but it is not a source-level field, and proofs have no
/// run-time representation. A proof type is `#[proof]`, so it is forced
/// linear, never `Copy`, and user defs may not bind or return one until
/// the erasure pass lands.
///
/// ## The fused `let`
///
/// See `plans/type-system/view-types.md` for the design; the fused `let`
/// (`try_compile_view_bind_db`) and its invariants are documented there.
use init::copy {Copy}

/// The availability fact: `A` is live at some location. Erased, `Σ = 0` — it
/// has no run-time representation, so it is not a value you can hold or move.
/// Only a `view`/`view_mut` primitive establishes one (rules M4–M6 of
/// `plans/type-system/memory-rules.md` §0).
#[proof]
#[opaque]
pub type At (A : Type) { at_witness }

/// A **shareable read view** of an `A`: a standing fact that the `A` it names
/// is live. `Copy` (M6) — many may exist at once, which is sound precisely
/// because none of them may write.
///
/// `#[opaque]`: the witness is unreferenceable, so there is no way to
/// construct, match, or *unpack* one from source. That is the point. A view is
/// one WORD — the owner's handle for a `Cell` payload, the field's word for a
/// projection, the value itself for a scalar — and the previous
/// `struct View A { view_of (ptr : Ptr) }` claimed a boxed one-field struct
/// that nothing ever built (`view_split_impl`, `runtime/src/runtime_core.c`,
/// returns `Pair(handle, handle)`). Opacity makes the declaration match the
/// representation.
///
/// The payload can never be extracted as an owner: there is no `take`, and the
/// only reads are `View.clone` (gated on `[Copy A]`) and `View.scope`. To
/// obtain an owner of a non-`Copy` payload, use the owning handle directly.
#[opaque]
pub type View (A : Type) { view_witness }

/// An **exclusive mutating view** of an `A`. `#[linear]` (M6): exactly one
/// exists per value, and `Copy` for it is rejected, because two mutators
/// could observe each other's writes. `#[opaque]` for the same reason `View`
/// is.
#[linear]
#[opaque]
pub type MutView (A : Type) { mutview_witness }

/// An opaque linear handle owning one `Copy` payload. The nullary witness
/// is the inhabitation proof; `#[opaque]` forbids constructing or matching
/// it (see `At`'s own comment).
#[linear]
#[opaque]
pub type Cell (A : Type) { cell_witness }

// ── Natives ─────────────────────────────────────────────────────────
//
// These are PURE, not `RawIO`: the write is confined to the linearly-owned
// handle they consume and return.
//
// `[Copy A]` is carried by exactly those natives that DUPLICATE a payload:
// `view_copy` reads a value out while leaving the cell holding one. The
// others (`view_new`, `view_set`, `view_free`) only MOVE the payload or
// drop it with the handle, so they take any `A` -- the same rule `Slot`'s
// natives already follow.

#[native view_new]
priv def view_new_raw (a : A) : Cell A

#[native view_copy]
priv def view_copy_raw [Copy A] (c : Cell A) : Pair A (Cell A)

#[native view_set]
priv def view_set_raw (c : Cell A) (a : A) : Cell A

#[native view_free]
priv def view_free_raw (c : Cell A) : Unit

// ── The user-facing operations ──────────────────────────────────────

/// Allocate a cell holding `a`. Allocation is pure: the fresh handle is the
/// only route to the new block. Any type moves in; no `Copy` needed.
pub def Cell.new (a : A) : Cell A :=
    view_new_raw a

#[native view_read_new]
priv def view_read_new_raw (c : Cell A) : Pair (Cell A) (View A)

#[native view_mut_new]
priv def view_mut_new_raw (c : Cell A) : Pair (Cell A) (MutView A)

/// Split a shareable read view off a cell (M4). Consumes and returns the
/// handle; the view names the same payload and may be copied.
///
/// Reading through the view needs no `Copy A`: a view never extracts the
/// payload, so nothing is duplicated.
pub def Cell.view (c : Cell A) : Pair (Cell A) (View A) :=
    view_read_new_raw c

/// Split an EXCLUSIVE mutating view off a cell (M6). Linear: the view may not
/// be copied, so two mutators can never exist at once.
pub def Cell.view_mut (c : Cell A) : Pair (Cell A) (MutView A) :=
    view_mut_new_raw c

/// Duplicate the payload out of a view. **The one expensive escape.**
///
/// `[Copy A]` is what makes it lawful rather than a hole: the owner keeps a
/// payload while a copy leaves, which is only sound if duplicating `A` is.
/// A non-`Copy` payload therefore has NO escape — read it through
/// `View.scope` (an owning `Cell`) instead.
///
/// The native is `monad_view_payload`, which the fused-`let` path already
/// emits directly; this def is what gives it a callable wrapper.
#[native view_payload]
priv def view_payload_raw (v : View A) : A

pub def View.clone [Copy A] (v : View A) : A :=
    view_payload_raw v

// ── Calling a view of a function ────────────────────────────────────
//
// A `View (A -> B)` is read by CALLING it, not by extracting the closure.
// Calling reads the code pointer and the captured environment; it neither
// moves nor duplicates the closure, so no `Copy` is needed and the affine
// rule is untouched. This is what replaced `Shared`-carried comparators:
// `List.sort_by` used to match a `Shared` to get a callable, and under an
// opaque `View` that would need `View.clone`, which a function type can
// never satisfy.

#[native view_call1]
priv def view_call1_raw (v : View (A -> B)) (a : A) : B

#[native view_call2]
priv def view_call2_raw (v : View (A -> B -> C)) (a : A) (b : B) : C

/// `view_call2` with the ARGUMENTS also as views: the extraction happens in
/// C, so a non-`Copy` argument can be compared against every element without
/// ever being duplicated in source.
#[native view_call2v]
priv def view_call2v_raw (v : View (A -> B -> C)) (a : View A) (b : B) : C

/// Apply a one-argument function held in a view.
pub def View.call1 (v : View (A -> B)) (a : A) : B :=
    view_call1_raw v a

/// Apply a two-argument (curried) function held in a view.
pub def View.call2 (v : View (A -> B -> C)) (a : A) (b : B) : C :=
    view_call2_raw v a b

/// `View.call2` with the first argument as a view. This is what lets a
/// comparator test the SAME non-`Copy` value against every element.
pub def View.call2v (v : View (A -> B -> C)) (a : View A) (b : B) : C :=
    view_call2v_raw v a b

// ── Reading a view of a non-`Copy` VALUE ────────────────────────────
//
// A `Shared` (`init/src/shared.mo`) is `Copy` regardless of `A`, which is
// exactly what lets a non-`Copy` payload such as a `BTreeMap` or a `HashMap`
// travel through a recursion that reads it at every level. But a `Shared`
// carries a `View`, and `View.clone` is `[Copy A]`-gated -- so without the
// operation below, a `Shared (BTreeMap String Toml.Value)` can be MATCHED and
// nothing more: the map inside it is unreachable.
//
// `View.read` is the read (`with` is a reserved keyword, so the name is
// `read`). It is `View.scope`'s shape (hand the payload to a
// continuation, return the continuation's result) minus the `Cell`, because a
// view DOES hold the payload's own word. The continuation's result is a `B`,
// so nothing of the payload escapes -- `A` appears only as the continuation's
// parameter, and a `B` that mentions `A` is the caller's business, not a hole
// this primitive opens.
//
// It is the same runtime function `View.scope` uses (`view_scope_impl`:
// `apply_closure1_impl(f, cell->payload)`), so this adds NO runtime symbol and
// no allocator path; the only difference is that the handle is a view, which is
// the same word.

#[native view_read]
priv def view_read_raw (v : View A) (f : A -> B) : B

/// Read a `View A` without extracting it: apply `f` to the payload and return
/// `f`'s result. No `Copy A` is needed, because the payload is never
/// duplicated or stored -- it is handed to `f` and dropped with the frame.
pub def View.read (v : View A) (f : A -> B) : B :=
    view_read_raw v f

// ── View.map: the sound transformation ──────────────────────────────
//
// `View.read` above is an ELIMINATION: it returns a bare `B`, and when `A`
// is linear, `View.read v (fn x => x)` extracts the payload as an owner
// (`B = A`). Since `View A` is `Copy`, this can be repeated -- two owners of
// one allocation, a double free. See plans/type-system/view-read-map.md and
// slow_tests/src/view_read_adversarial_tests.mo.
//
// `View.map` is the sound replacement: it applies `f` to the payload and
// wraps the result in a FRESH cell, returning a `View B`. The payload never
// escapes the View wrapper as an owner -- the result type is `View B`, not
// `B`. The original cell is untouched.
//
// `View.map` IS `Functor.map` for `View`; the instance is below.

#[native view_map]
priv def view_map_raw (v : View A) (f : A -> B) : View B

/// Transform the payload of a `View A` while keeping it wrapped. Apply `f`
/// to the payload; the result lives in a fresh cell and is returned as a
/// `View B`. Sound for any `A` and `B` -- linear payloads included -- because
/// the result never appears as a bare value.
///
/// Note: the public API takes `f` first (matching `Functor.map`), while the
/// native `view_map_raw` takes the view first (matching the C ABI's
/// `(handle, f)` convention). The wrapper swaps them.
pub def View.map (f : A -> B) (v : View A) : View B :=
    view_map_raw v f

/// Controlled elimination: apply `f` to the payload and return the bare
/// result, but only when `B` is `Copy`. The `[Copy B]` gate prevents
/// `B = A` when `A` is linear (linear types have no `Copy` instance), so the
/// identity escape `View.read_with (fn x => x) v` is untypeable for a linear
/// payload. This is the workhorse for reading `Copy` scalars out of non-`Copy`
/// payloads (e.g. `Buf.get_u8` from a `Shared (Buf U8)`).
pub def View.read_with [Copy B] (f : A -> B) (v : View A) : B :=
    View.clone (View.map f v)

/// `View` is a `Functor`: `map` transforms the payload while keeping it
/// wrapped in a `View`. Sound because the result type is `View B`, never a
/// bare `B`. (Note: `Monad View` would NOT be sound -- `bind` hands the
/// payload to the continuation as an owned `A`, which is the same hole as
/// `View.read`. See plans/type-system/view-read-map.md §3.7.)
pub instance Functor View {
    def map (f : A -> B) (v : View A) : View B := View.map f v
}

/// `View A` is `Copy` REGARDLESS of `A` (M6). Duplicating a read view copies
/// the word and the availability fact, never the payload -- which is sound
/// because a view cannot write and cannot extract.
pub instance {A : Type} Copy (View A) {
    def copy (v : View A) : Pair (View A) (View A) := Pair.pair v v
}

/// Duplicate the payload out, returning it with the same handle. Consumes
/// and returns the handle, so the old one is unusable after the call.
///
/// `[Copy A]` is what makes this safe: the cell keeps a payload and a copy
/// leaves, which is only lawful if duplicating `A` is.
pub def Cell.copy [Copy A] (c : Cell A) : Pair A (Cell A) :=
    view_copy_raw c

#[native view_scope]
priv def view_scope_raw (c : Cell A) (f : A -> RawIO B) : RawIO B

/// Observe the payload **inside a scope** without extracting it.
///
/// This is the only way to see a non-`Copy` payload: the value is handed to
/// `f` and never leaves, so no copy is made and none can be. `f` returns a
/// `RawIO` action so the continuation cannot escape the borrow by returning
/// the payload itself.
pub def View.scope (c : Cell A) (f : A -> RawIO B) : IO B :=
    IO.mk (view_scope_raw c f)

/// Overwrite the payload, leaving the cell intact. No `Copy` needed: the
/// new value moves in.
pub def Cell.set (c : Cell A) (a : A) : Cell A :=
    view_set_raw c a

/// Consume the cell and release its storage. In v1 this poisons the block
/// (the collector owns it; see this file's header).
pub def Cell.free (c : Cell A) : Unit :=
    view_free_raw c

// ── Slot: the empty/full view ───────────────────────────────────────
//
// The second view-types shape: a linear handle whose STATE is in the type,
// so a move is expressible without a `Copy` payload. `Slot Empty A` has no
// value; `Slot Full A` holds exactly one. `take` moves the value out and
// returns an empty slot; `fill` moves one in. A `Full` slot must be taken
// before it can be freed, so a linear payload is never silently dropped.
//
// `Empty`/`Full` are ordinary inhabited phantom tags (never constructed);
// they are deliberately not empty inductives — an inductive with no
// constructors is `False`, which AGENTS.md reserves for `Void`.

pub type Empty {
    empty_tag,
}

pub type Full {
    full_tag,
}

/// An opaque linear handle that is either empty or holds one value of any
/// type. The witness is the inhabitation proof and is unreferenceable
/// (`#[opaque]`); values come only from the natives below.
#[linear]
#[opaque]
pub type Slot (s : Type) (A : Type) { slot_witness }

#[native slot_new]
priv def slot_new_raw (a : A) : Slot Full A

#[native slot_empty]
priv def slot_empty_raw {A : Type} : Slot Empty A

#[native slot_take]
priv def slot_take_raw (s : Slot Full A) : Pair A (Slot Empty A)

#[native slot_fill]
priv def slot_fill_raw (s : Slot Empty A) (a : A) : Slot Full A

#[native slot_peek]
priv def slot_peek_raw [Copy A] (s : Slot Full A) : Pair A (Slot Full A)

#[native slot_free]
priv def slot_free_raw (s : Slot Empty A) : Unit

/// Allocate a full slot holding `a`. Any type moves in; no `Copy` needed.
pub def Slot.new (a : A) : Slot Full A :=
    slot_new_raw a

/// Allocate an empty slot. `A` is usually pinned by the annotation
/// (`let s : Slot Empty I64 := Slot.empty in ...`) because nothing else
/// mentions it.
pub def Slot.empty {A : Type} : Slot Empty A :=
    slot_empty_raw

/// Move the value out, leaving the slot empty. Consumes and returns the
/// handle (P2); the old `Slot Full A` is unusable after the call.
pub def Slot.take (s : Slot Full A) : Pair A (Slot Empty A) :=
    slot_take_raw s

/// Move a value in, leaving the slot full.
pub def Slot.fill (s : Slot Empty A) (a : A) : Slot Full A :=
    slot_fill_raw s a

/// Read a full slot of a `Copy` payload without emptying it. This is the
/// only `Slot` operation that duplicates the payload, so only a `Copy` one
/// is allowed; use `take`/`fill` for a linear value.
pub def Slot.peek [Copy A] (s : Slot Full A) : Pair A (Slot Full A) :=
    slot_peek_raw s

/// Consume an EMPTY slot. A full slot must be `take`n first, so a linear
/// payload is never silently dropped.
pub def Slot.free (s : Slot Empty A) : Unit :=
    slot_free_raw s

// ── Swap: two handles, one exchange ─────────────────────────────────
//
// A swap is the smallest operation that shows what the linear discipline
// buys: it needs BOTH handles at once, gives BOTH back, and neither payload
// is ever in two places. There is no way to write it with one handle
// duplicated (that is untypable), and no way to leave one behind (the
// emptied handle is refilled or freed on every path).
//
/// Exchange the payloads of two cells. Both handles are consumed and returned
/// (in the same order they were given), so `Cell.swap a b` leaves `a` holding
/// `b`'s old value and vice versa.
pub def Cell.swap [Copy A] (a : Cell A) (b : Cell A) : Pair (Cell A) (Cell A) :=
    let pa : Pair A (Cell A) := Cell.copy a in
    match pa {
        Pair.pair va ra => cell_swap_second va ra b,
    }

def cell_swap_second [Copy A] (va : A) (ra : Cell A) (b : Cell A) : Pair (Cell A) (Cell A) :=
    let pb : Pair A (Cell A) := Cell.copy b in
    match pb {
        Pair.pair vb rb => Pair.pair (view_set_raw ra vb) (view_set_raw rb va),
    }

/// Exchange the payloads of two full slots. No `Copy` is needed: the values
/// MOVE between the handles, and each handle is emptied and refilled exactly
/// once. This is the pointer swap — the cells stay where they are and only
/// what they point at changes.
pub def Slot.swap (a : Slot Full A) (b : Slot Full A) : Pair (Slot Full A) (Slot Full A) :=
    let pa : Pair A (Slot Empty A) := Slot.take a in
    match pa {
        Pair.pair va ea => slot_swap_second va ea b,
    }

def slot_swap_second (va : A) (ea : Slot Empty A) (b : Slot Full A) : Pair (Slot Full A) (Slot Full A) :=
    let pb : Pair A (Slot Empty A) := Slot.take b in
    match pb {
        Pair.pair vb eb => slot_swap_apply va ea vb eb,
    }

def slot_swap_apply (va : A) (ea : Slot Empty A) (vb : A) (eb : Slot Empty A) : Pair (Slot Full A) (Slot Full A) :=
    // `a`'s handle takes `b`'s value, `b`'s handle takes `a`'s.
    let fa := Slot.fill ea vb in
    let fb := Slot.fill eb va in
    Pair.pair fa fb

// ── Slice: the indexed contiguous view ──────────────────────────────
//
// The third view-types shape: a linear handle over `n` CONTIGUOUS
// elements, with the length in the TYPE (`Slice n A`). `n` is a
// `Nat`, so a computed length and a literal one are the same term
// (`Vec`'s discipline, and why `whnf` reduces literal indices).
//
// The index is a STATIC contract where the index is a literal, and a
// RUNTIME-checked one everywhere else. `Slice.of_list` compares the
// list's actual length with the `n` value argument it is given (the
// SAME binder that indexes the result), and `Slice.split_at` splits at
// its `Nat` argument and types the halves `Slice k A` /
// `Slice (Nat.sub n k) A`. So a `Slice n A` always really has `n`
// elements; an index that does not fit is an error, never a silent
// difference between the type and the data.
//
// `Slice.get`/`set`/`split` carry an implicit `Fits i n` proof (`Lt`), which
// the checker proves at the call site for a literal index (`Lt i n` is
// inhabited; `split`'s inclusive `i <= n` is `Fits i (Nat.succ n)`). They
// return the value and the handle DIRECTLY -- a proven index has no error
// to report -- and the
// natives behind them trap rather than read out of bounds if the proof
// were ever wrong. `Slice.get_at`/`set_at`/`split_at` take a runtime `I64`
// index and keep the check, returning the HANDLE in `Result.err` so a
// linear slice is never lost to a failed operation.
//
// A slice never owns its elements: `split_at`/`split` give two handles
// over one backing array with disjoint ranges, and the array is released
// by the collector once every handle over it is gone. Element access
// needs `[Copy A]` for the same reason `Cell.copy` does -- the element
// stays in the slice and a copy leaves -- and `set` requires it too, so a
// linear element is never silently overwritten.

/// The static bound proof a `Slice` index carries: `index` is a valid
/// index into a slice of length `bound` (`index < bound`).
///
/// An alias for the ordinary indexed proposition `Lt` (`init/src/prelude.mo`),
/// exactly as `Exists` aliases `Sigma`. An implicit `{pf : Fits i n}` binder
/// is proved at the call by building a constructor chain
/// (`lang/typecheck/proof.mo`): `Lt 2 4` is inhabited, `Lt 3 3` is not.
/// `Fits i n` is strict; the inclusive `i <= n` a split needs is spelled
/// `Fits i (Nat.succ n)`.
///
/// The convention that ties the proof to the argument: the INDEX
/// argument is the first explicit parameter declared `Nat`, and the
/// proof's LAST application argument is the bound. A def with a
/// `{pf : Fits i n}` binder whose index is not its first `Nat` parameter
/// cannot be discharged (and is rejected at the call).
pub def Fits (i n : Nat) : Prop := Lt i n

/// Why `Slice.of_list` refused a list -- it is the only thing that can go
/// wrong at construction, and `actual` is what the list really held, so a
/// caller can report the disagreement, not just that one exists. (Every
/// other `Slice` failure is a bounds miss, which returns the handle
/// instead; there is nothing left to describe.)
pub struct SliceError {
    actual : I64,
}

/// An opaque LINEAR handle over `n` contiguous elements of `A`. The
/// witness is the inhabitation proof and is unreferenceable
/// (`#[opaque]`); values come only from `Slice.of_list` and
/// `Slice.split_at`.
#[linear]
#[opaque]
pub type Slice (n : Nat) (A : Type) { slice_witness }

// ── Natives ─────────────────────────────────────────────────────────
//
// Pure for the same reason `Cell`'s are: the write is confined to the
// handle the native consumes and returns. The `{n : Nat}` / `{i : Nat}`
// binders are TYPE-ONLY -- an implicit binder is never passed to a
// native -- so each signature also carries the I64 offset the runtime
// actually uses. `Result` (10/11) and `Pair` (15) are the fixed
// builtin tags, which is what lets the C side build them.

#[native slice_of_list]
priv def slice_of_list_raw {n : Nat} (xs : List A) (len : I64) : Result I64 (Slice n A)

#[native slice_length]
priv def slice_length_raw {n : Nat} (s : Slice n A) : Pair I64 (Slice n A)

#[native slice_get]
priv def slice_get_raw [Copy A] {n : Nat} (s : Slice n A) (i : I64) : Result (Slice n A) (Pair A (Slice n A))

#[native slice_set]
priv def slice_set_raw [Copy A] {n : Nat} (s : Slice n A) (i : I64) (a : A) : Result (Slice n A) (Slice n A)

#[native slice_split]
priv def slice_split_raw {n : Nat} {k : Nat} (s : Slice n A) (ix : I64)
    : Result (Slice n A) (Pair (Slice k A) (Slice (Nat.sub n k) A))

#[native slice_free]
priv def slice_free_raw {n : Nat} (s : Slice n A) : Unit

// The statically-proven accessors. Same pure rule as the family above;
// no `Result`, because the checker discharged the index at the call. The
// C side still validates and TRAPS on a violated invariant -- a checker
// bug must never become an out-of-bounds read.

#[native slice_get_in_bounds]
priv def slice_get_in_bounds_raw [Copy A] {n : Nat} (s : Slice n A) (i : I64) : Pair A (Slice n A)

#[native slice_set_in_bounds]
priv def slice_set_in_bounds_raw [Copy A] {n : Nat} (s : Slice n A) (i : I64) (a : A) : Slice n A

#[native slice_split_in_bounds]
priv def slice_split_in_bounds_raw {n : Nat} {k : Nat} (s : Slice n A) (ix : I64)
    : Pair (Slice k A) (Slice (Nat.sub n k) A)

// ── The user-facing operations ──────────────────────────────────────

/// Allocate a slice of exactly `n` elements from `xs`. `n` indexes the
/// result AND is the length checked against the list, so the two cannot
/// disagree: a list of a different length comes back as `Result.err`
/// carrying its actual length. Construction is
/// pure -- the fresh handle is the only route to the new block.
pub def Slice.of_list (xs : List A) (n : Nat) : Result SliceError (Slice n A) :=
    match slice_of_list_raw xs (Nat.to_i64 n) {
        Result.ok s => Result.ok s,
        Result.err actual => Result.err (SliceError.mk actual),
    }

/// The runtime element count, with the handle returned. Equal to the
/// type index `n` by construction; the value is what a loop needs.
pub def Slice.length {n : Nat} (s : Slice n A) : Pair I64 (Slice n A) :=
    slice_length_raw s

/// Read element `i`, returning it with the same handle. Consumes and
/// returns the handle (view-types P2). `i` must be a LITERAL: the checker
/// proves `Fits i n` (`Lt i n`) by its constructors, so an out-of-range
/// index is a compile error and the call cannot fail. Use `get_at` for a
/// computed index.
pub def Slice.get [Copy A] {n : Nat} {i : Nat} {pf : Fits i n} (s : Slice n A) (idx : Nat) : Pair A (Slice n A) :=
    slice_get_in_bounds_raw s (Nat.to_i64 idx)

/// Overwrite element `i`, leaving the slice intact. `[Copy A]` because
/// the overwritten element is duplicated away (see this section's
/// header); like `get`, the literal index is proven at compile time.
pub def Slice.set [Copy A] {n : Nat} {i : Nat} {pf : Fits i n} (s : Slice n A) (idx : Nat) (a : A) : Slice n A :=
    slice_set_in_bounds_raw s (Nat.to_i64 idx) a

/// Read element `i`, returning it with the same handle. The RUNTIME form:
/// `i` may be computed, so an out-of-range index returns `Result.err`
/// carrying the handle -- reading never loses the slice.
pub def Slice.get_at [Copy A] {n : Nat} (s : Slice n A) (i : I64) : Result (Slice n A) (Pair A (Slice n A)) :=
    slice_get_raw s i

/// Overwrite the element at runtime index `i`, leaving the slice intact.
/// An out-of-range `i` returns the handle unchanged.
pub def Slice.set_at [Copy A] {n : Nat} (s : Slice n A) (i : I64) (a : A) : Result (Slice n A) (Slice n A) :=
    slice_set_raw s i a

/// Split at `k`, giving two handles with the left one's length in ITS
/// type and the right one's `Nat.sub n k`. `k` must be a LITERAL and
/// `k <= n` (the proof is `Fits k (Nat.succ n)`), so `k == n` is legal --
/// the left half is the whole slice and the right half is empty, exactly
/// like `split_at`. Both halves share the backing array: the ranges are
/// disjoint, and each half's type index is the length the runtime split
/// enforces.
pub def Slice.split {n : Nat} {i : Nat} {pf : Fits i (Nat.succ n)} (s : Slice n A) (k : Nat)
    : Pair (Slice i A) (Slice (Nat.sub n i) A) :=
    slice_split_in_bounds_raw s (Nat.to_i64 k)

/// Split at `k`, giving two handles with the left one's length in ITS
/// type and the right one's `Nat.sub n k`. `k` must satisfy `k <= n`;
/// a larger `k` is an error carrying the unsplit handle. Both halves
/// share the backing array -- the ranges are disjoint, and the type
/// index of each half is the runtime length `split_at` enforces.
pub def Slice.split_at {n : Nat} (s : Slice n A) (k : Nat)
    : Result (Slice n A) (Pair (Slice k A) (Slice (Nat.sub n k) A)) :=
    slice_split_raw s (Nat.to_i64 k)

/// Consume the slice and release its storage (the backing array is
/// collector-owned; this POISONS the handle, see `Cell.free`).
pub def Slice.free {n : Nat} (s : Slice n A) : Unit :=
    slice_free_raw s

// ── Tests: View.map / View.read_with ────────────────────────────────

#[test]
def test_view_map_transforms_payload : Bool :=
    match Cell.view (Cell.new 41) {
        Pair.pair _owner v =>
            let mapped := View.map (fn x => x + 1) v in
            I64.beq (View.clone mapped) 42,
    }

#[test]
def test_view_map_preserves_original : Bool :=
    match Cell.view (Cell.new 41) {
        Pair.pair owner v =>
            let _mapped := View.map (fn x => x + 1) v in
            match Cell.copy owner {
                Pair.pair original _rest => I64.beq original 41,
            },
    }

#[test]
def test_view_map_chain : Bool :=
    match Cell.view (Cell.new 5) {
        Pair.pair _owner v =>
            let doubled := View.map (fn x => x * 2) v in
            let incremented := View.map (fn x => x + 1) doubled in
            I64.beq (View.clone incremented) 11,
    }

#[test]
def test_view_read_with_extracts_copy : Bool :=
    match Cell.view (Cell.new 42) {
        Pair.pair _owner v =>
            I64.beq (View.read_with (fn x => x) v) 42,
    }

#[test]
def test_view_read_with_transforms : Bool :=
    match Cell.view (Cell.new 10) {
        Pair.pair _owner v =>
            I64.beq (View.read_with (fn x => x * 3) v) 30,
    }

#[test]
def test_functor_view_map_works : Bool :=
    match Cell.view (Cell.new 7) {
        Pair.pair _owner v =>
            let mapped := Functor.map (fn x => x + 10) v in
            I64.beq (View.clone mapped) 17,
    }

/// `View.map` works for non-`Copy` payloads -- the whole point of the new
/// API. A `List I64` has no `Copy` instance, but `View.map` transforms it
/// while keeping the result wrapped. The function returns a `Copy` `I64`
/// (the list length), which `View.clone` can extract.
#[test]
def test_view_map_non_copy_payload : Bool :=
    match Cell.view (Cell.new [1, 2, 3]) {
        Pair.pair _owner v =>
            let mapped := View.map (fn xs => List.length xs) v in
            I64.beq (View.clone mapped) 3,
    }

/// `View.map` with a non-`Copy` RESULT type: the result stays wrapped in
/// `View (List I64)` and cannot be extracted with `View.clone` (no `Copy`
/// instance for `List I64`). This is the soundness property in action.
#[test]
def test_view_map_non_copy_result_stays_wrapped : Bool :=
    match Cell.view (Cell.new [1, 2, 3]) {
        Pair.pair _owner v =>
            let mapped := View.map (fn xs => xs) v in
            // mapped : View (List I64). We can map over it again but cannot
            // View.clone it. Verify by mapping to a Copy type.
            let length := View.map (fn xs => List.length xs) mapped in
            I64.beq (View.clone length) 3,
    }
