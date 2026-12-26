# Memory Model

Monad aims for a memory-safe language with **no garbage collector and no
reference counting**: values that have a single owner are freed
deterministically, values that may be shared are reclaimed a region at a time,
and raw pointer access only happens through linear *view* handles.

That is the destination. This chapter describes the model as it is designed,
says plainly what is implemented today, and points at the limitations.

> [!IMPORTANT]
> **The default build still uses a garbage collector.** Native binaries link
> the Boehm conservative collector (the WASI and web profiles use allocators
> with no collector). A `MONAD_OWNERSHIP=1` build is the first
> real step away from it: it frees a narrow class of constructors with
> generated drop glue. The region allocator is designed but not yet
> implemented. See [Linear Types](./linear-types.md) and
> [Compiling and Running](./compiling.md#memory).

## The three allocation classes

Every run-time value belongs to one class.

| Class | What it is | Who frees it | Examples |
|---|---|---|---|
| **Owned** | An affine value with no aliases | Type-directed drop glue at the end of its definition (v1: unused binders only) | A monomorphic user inductive with no nullary constructor (e.g. the `OwnedBox` fixture type) |
| **Region** | A value that may be shared, copied, cyclic, or stored in a container | The region, all at once, at region exit | `String`, `ByteBuf`, `Ref`, `Array`, `Shared`, `List`, `Option`, `Result`, `IO`, and anything containing one |
| **Static** | A value that lives for the process | Never | String literals, nullary constructors, `argv` |

The class is decided from the **type**, not from an allocation site. It is a
whole-program property in both directions: a type that a Region value can
contain is Region, because the Region value is never freed individually and
must not point at something that was; and a type that can contain a Region
value is Region too, because an Owned cell is not scanned by the collector and
would hide the pointer.

## What a value looks like

At the backend boundary every Monad value is an `i64` word. A constructor is a
heap cell `{ header, tag, field_count, fields[] }`; a closure is
`{ header, entry, arity, env_size, env[] }`; a `String` is a bare
NUL-terminated `char*` (literals live in the compiled binary, computed strings
are heap buffers); a `ByteBuf` is a header plus a byte payload; `Ref`, `Cell`,
`Slot` and the other handles are raw structs with an allocation-kind tag.

Two consequences matter for safety:

- A constructor's fields mix scalars, string pointers, and heap objects, so
  **freeing is per-type**, never a generic recursion over raw words.
- Nullary constructors are shared singletons. Freeing one would corrupt every
  other user, so drop glue never frees them.

## Multiplicity and `Copy`

Binders are affine by default: an unannotated binder may be used **at most
once**, unless its type has a `Copy` instance. `Copy` is the only route to
unrestricted use. `Clone` is the explicit copy operation and is never inserted
by the compiler; each instance decides what a copy means (`Clone String`
shares its bytes).

```monad
def sum_twice (x : I64) : I64 := x + x      // ok: I64 is Copy

def first_char_twice (s : String) : String :=
    String.slice s 0 1 ++ String.slice s 0 1 // ok: String is Copy (a shared pointer)
```

`String` is `Copy` because it is an immutable shared pointer — copying it
duplicates the pointer, never the bytes. `ByteBuf` is deliberately **not**
`Copy`, because it is mutable: two owners could observe each other's writes.
Full rules, annotations and diagnostics are in [Linear Types](./linear-types.md).

## `Shared`: a `Copy` handle around a read view

`Shared A` (`init/src/shared.mo`) is a plain inductive with one constructor,
`Shared.of_view (view : View A)`, and an unconditional `Copy` instance:
duplicating the handle copies the view word, never the payload. `Shared.get`
is gone — the payload is never handed out as an owner, and a `Shared` cannot
be matched through (its one field is an opaque `View`). `Shared.of x` is a
def that moves `x` into a fresh `Cell` and wraps a view of it, so the cell
keeps the payload alive for as long as any handle can reach it. Reading is
`Shared.with_view s (fn v => …)`, which hands a continuation the VIEW and
returns its result; the two conveniences built on it are `Shared.read_with
[Copy B]` (reads a bare `Copy` value out) and `Shared.map` (transforms while
keeping the result wrapped). There is deliberately no bare-`B` read: `View.clone`
(gated on `[Copy A]`) duplicates a `Copy` payload outright, and nothing else
extracts one.

A `Shared` handle answers "how do many readers reach one value?" It does not
answer "how long does the value live?" Today the collector keeps the payload
alive; once the collector is gone, an escaping handle is the sharpest open
hazard in the model. The lifetime story is part of the planned region work.

## Views: safe pointers

A *view* pairs a pointer with a linear, compile-time proof that the pointer is
valid. The proof is erased, so a dereference is a plain load with no collector
or refcount traffic. The v1 handles are:

- `Cell A` — a linear handle that owns one `Copy` payload.
- `Slot Empty A` / `Slot Full A` — a linear handle whose *state is in the type*;
  `take` moves the value out and returns an empty slot, `fill` moves one in, and
  a full slot must be taken before it can be freed.
- `Slice n A` — a linear handle over `n` contiguous elements, with the length
  in the type. `of_list` takes the length as a `Nat` value that is also the
  result's index (a list of another length is `Result.err`, never a lie in the
  type), and `split`/`split_at` give two handles over one backing array with
  disjoint ranges, typed by the split point. A LITERAL index is proven at
  compile time by proving `Fits i n` (an alias for the indexed proposition
  `Lt i n`), so `get`/`set` return the value and the handle directly; a
  computed index uses `get_at`/`set_at`, which bounds-check and return the
  handle on a miss, so a slice is never lost to a failed operation.

None of the handles has a `Copy` or `Clone` instance. Every mutating operation
consumes the handle, and `get`/`set`/`take`/`fill` return the new one, so a
use-after-free or double-free would require duplicating a handle — which the
affine rule rejects. The operations are *pure*: the native mutates only the
handle it consumes and returns, so no other reference can witness the change
and there is no `IO`/`RawIO` wrapper (AGENTS.md, "a mutation through a
linearly-owned value is not an effect").

> [!WARNING]
> **Two gaps in that argument, measured 2026-12-13.** (1) An *unannotated*
> `let` is not attributed: `let d := c` gives a name the affine rule cannot
> type, so it fails open and the handle can be duplicated — `free d; free d`
> is accepted, while the same code with `let d : Cell I64 := c` is rejected.
> Annotate aliases of linear values. (2) A `Cell.view` splits a view off the
> handle, and nothing stops the owner being consumed afterwards, so reading
> through a view after `Cell.free` type-checks. Both are tracked in
> `plans/type-system/mutview-decision.md` §0 and are why `MutView` — a
> *mutating* view — is deferred rather than shipped.
>
> A third limit is worth knowing because it is easy to read a rejection as a
> proof: `{ a with f := … }` charges the base's whole affine budget, so the
> *nested* spelling — `{ a with f := { a.f with i := a.f.i + 1 } }` — reports
> "used 3 times" while the shallow form and the equivalent nested `match`
> both pass. A struct update is still functionally pure (it consumes the base
> and rebuilds), but it does not yet read like the mutation it stands in for.

```monad
use init::view {Cell}

def main (_args : List String) : IO Unit :=
    let c0 := Cell.new 41 in
    let p := Cell.copy c0 in
    match p {
        Pair.pair x c1 =>
            let c2 := Cell.set c1 (I64.add x 1) in
            let p2 := Cell.copy c2 in
            match p2 {
                Pair.pair y c3 =>
                    let _ := Cell.free c3 in
                    IO.println (I64.to_string y),
            },
    }
```

`Slice n A` is that indexed array view: the length is in the type, and a
`Fits i n` proof (an `Lt` constructor chain the checker builds at the call
from a literal index) makes a static element access total. `Slice.join` and a fully value-dependent
`Vec n A` remain designed, not implemented -- see
`plans/type-system/view-types.md`.

## Freeing today

A `MONAD_OWNERSHIP=1` build routes a narrow class of constructors through
`calloc`/`free` and emits a `drop_<T>` function for each Owned type: it
switches on the constructor tag, drops owned fields, skips `Copy` and region
values, and frees the cell. Drops are planned for unused binders only: a
parameter whose declared type resolves to an Owned type, or a `let` whose
initializer is a freshly allocated Owned constructor. A `let` bound to a call
or a variable is not dropped. This is deliberately fail-closed: an unprovable
definition emits no drop and leaks.

Everything else stays with the collector. A `MONAD_OWNERSHIP=poison` build
fills freed cells with `0xDE` instead of returning them, so a use-after-free
shows up deterministically during testing.

**Measured** (2026-12-13, release build, 300k iterations of an allocate-then-
hand-off loop whose owners all reach a drop point, peak RSS via
`fork`/`wait4` so only the child counts):

| mode | wall | peak RSS | owned allocs / frees |
|---|---|---|---|
| GC (default) | 92–119 ms | 8380–8432 KB | 0 / 0 |
| `MONAD_OWNERSHIP=1` | 105–130 ms | 8380–8460 KB | 300000 / 300000 |
| `MONAD_OWNERSHIP=poison` | 164–186 ms | 24468 KB | 300000 / 300000 |

So on a shape where every owner is dropped, ownership mode holds peak RSS
EQUAL to Boehm's at equal wall time, and `poison` tripling the RSS while the
counters stay balanced is the control proving the drops executed. The
predicate is narrow enough to mislead a measurement, though: an
allocate-and-**read** loop (the ordinary shape, `BinderUse.count == 1`)
allocates 300000 and frees **0**, so a benchmark written that way pays
`calloc` and frees nothing. Always assert
`call @monad_owned_drop_*` appears in the `.ll` and that
`owned-constructors == owned-frees > 0` before believing a no-GC number.

The mode refuses to build a mote that is still `[affine] mode = "warn"`,
because drop glue is only sound on code the checker accepts in error mode.

## The target: regions

The next step is a page arena. `monad_region_alloc` becomes a bump allocator
over pages, freed all at once when a region ends. Three regions are planned:

- one root region per thread, freed at thread exit;
- one region per fiber, adopted into the parent at join;
- explicit `Region.with`, which runs a computation in a child region and
  copies its result back out.

Copying out needs a compiler-generated `Transfer` dictionary, because the
runtime cannot deep-copy an untyped value. `Transfer String` copies the bytes
(unlike `Clone String`, which shares the pointer). A type with no `Transfer`
instance cannot be returned from `Region.with` — that compile-time rejection
is the escape gate. A write through a `Ref`, `Array` or `Channel` takes the
conservative route instead: the current region is adopted into its parent and
never freed, so the write cannot dangle.

```monad,ignore
// Planned surface (not implemented).
def render (model : Model) : IO String :=
    Region.with (fn _ => render_inner model)
```

## Known limitations

- The default build uses Boehm; `-lgc` is still linked.
- `MONAD_OWNERSHIP=1` frees only monomorphic, non-`Copy`, non-nullary
  constructors, and only for unused binders. Generic containers, closures and
  anything reachable from `Ref`/`Array`/`Shared` are region values and leak.
- Regions are designed, not implemented. `Cell.free`, `Slot.free` and
  `Slice.free` currently poison their block rather than freeing it.
- `Slice`'s index is a static proof only where `Lt i n` is inhabited by the
  constructors the call can build (a literal index; symbolically, e.g.
  `Lt 0 (Nat.succ n)`). A computed index goes through `get_at`/`set_at`,
  which still carry a runtime bounds check; the static natives trap rather
  than read out of bounds if a proof is ever wrong.
- A `Shared` handle that escapes its referent is not rejected yet; lifetime
  typing is open.
- Closure captures are counted but a capturing closure is not made linear.
- WASI uses `malloc` with no free. The web build collects at export
  boundaries (`runtime/src/gc_wasm.c`); its linear memory never shrinks.
- The Rust bootstrap host accepts this code but does not enforce the affine or
  view rules; `monad check` is the authority.

The design, the full hazard catalogue, and the verification obligations are
recorded in `plans/bootstrapping/memory-model-design.md`.
