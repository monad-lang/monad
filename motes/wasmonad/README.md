# wasmonad

A WebAssembly interpreter written in pure Monad. It is the inverse of
`plans/bootstrapping/wasm-target.md` (which emits wasm): this consumes a
`.wasm` and runs it inside the Monad runtime.

```
wasmonad run FILE [--fuel N] [--invoke NAME]
wasmonad validate FILE
```

Exit codes: `0` success, `1` usage, `2` decode error, `3` validation error,
`4` link error, `5` trap, `6` out of fuel.

## Why

A validated wasm module has no ambient authority: its memory is a disjoint
linear array, its control flow is structured, and its type system rules out
the undefined behaviour that makes native sandboxing unsound. `wasmonad`
validates before it executes, so "a validated module cannot escape" is the
claim, not a review promise. It also serves as a differential oracle for
Monad's own wasm backend.

## What it supports

- The full binary format (all sections), with strict LEB128.
- The static validator (the security gate).
- The integer core: i32/i64 arithmetic, comparisons, bitwise ops, shifts,
  rotates, `clz`/`ctz`/`popcnt`, sign extension; the full control flow;
  locals and globals; direct and indirect calls; linear memory (loads,
  stores, `size`, `grow`, `copy`, `fill`); tables and references; `select`.
- A default-deny host: a `wasi_snapshot_preview1` shim for stdio, args,
  environ, clock, random and exit, and the web profile's `monad` stdio
  imports. An import the chosen config does not name is a link error.

## What it does not support yet

- Float instructions: they decode and validate, but executing one traps
  `instruction not supported yet` (the int↔float conversions are still
  missing from `init`).
- Saturating truncation (`i32.trunc_sat_*`), `memory.init`/`data.drop`
  (passive segments), multiple memories/tables, and WASI beyond stdio.
- A JIT and threads: both are deliberate. This is a correct and safe
  interpreter. Measured 2026-12-02: ~2.0M steps/s on the reference machine
  (was ~60k), and `fib(30)` completes correctly in 2,087,988,735 steps
  (~17-21 minutes), so the cross-target differential is opt-in.

## Design notes

- Linear memory is one flat `Buf U8` (a packed native buffer) threaded
  through the executor as a linear handle, so every load and store is O(1).
  It replaced a paged persistent `Array (Array I64)`: `Array.set` copies, so
  each stored byte then copied a whole page plus the page table (an
  `i64.store` copied ~520 KB), which measured ~42 microseconds per executed
  instruction. `memory.grow` allocates a larger buffer and copies.
  The `Buf` API's pure consume-and-return `_own` surface is gated on
  `init/buf-linear` until a nightly carries its natives, so build wasmonad
  with a compiler from this tree (`MONAD_FEATURES=init/buf-linear`).
- Function bodies decode into a structured `WvNode` tree; execution walks
  it recursively and branches are depth signals, so there is no pc, no jump
  table, and decode is linear (`Array.from_list` is quadratic).
- Calls, block arities and `call_indirect` signature checks read arrays built
  once at instantiation (`WvCallCtx`), not the module's lists.
- Execution is pure: host output is buffered in `WvHostModel` and written
  once by the binary, so a run is deterministic and testable.

See `plans/library-ideas/wasmonad.md`.
