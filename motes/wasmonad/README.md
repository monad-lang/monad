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
  interpreter; speed is a later, measured question.

## Design notes

- Linear memory is a paged persistent `Array (Array I64)` (4 KiB pages).
  `Buf.set_*` consumes the buffer, `Array.set` on a flat byte array is
  O(n), and `Slice`'s unary `Nat` index would build ~8.45M `succ` cells for
  a real wasi module, so none of those fit.
- Function bodies decode into a structured `WvNode` tree; execution walks
  it recursively and branches are depth signals, so there is no pc, no jump
  table, and decode is linear (`Array.from_list` is quadratic).
- Execution is pure: host output is buffered in `WvHostModel` and written
  once by the binary, so a run is deterministic and testable.

See `plans/library-ideas/wasmonad.md`.
