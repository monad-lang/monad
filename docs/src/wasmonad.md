# wasmonad: Running WebAssembly

`wasmonad` is a WebAssembly interpreter written in pure Monad
(`motes/wasmonad/`). It is the inverse of the wasm compilation target: that
emits `.wasm` from Monad through LLVM, this consumes a `.wasm` and runs it
inside the Monad runtime. It depends on `init` and `std` only.

## Why

A validated wasm module has no ambient authority: its memory is a disjoint
linear array, its control flow is structured, and its static type system rules
out the undefined behaviour that makes native sandboxing unsound.
`wasmonad` validates before it executes, so "a validated module cannot
escape" is a checked property, not a review promise. That makes it the
sandbox for loading untrusted code, and a second, independent evaluator that
cross-checks Monad's own wasm backend.

## The binary

```bash
monad build motes/wasmonad -o wasmonad
wasmonad run program.wasm              # run _start, main, or the start section
wasmonad run program.wasm --invoke f   # call an exported function
wasmonad run program.wasm --fuel 1000000
wasmonad validate program.wasm
```

Exit codes distinguish the failure classes: `0` success, `1` usage, `2`
decode error, `3` validation error, `4` link error, `5` trap, `6` out of
fuel. The default fuel budget is finite (100M steps) because the binary is
the entry point for untrusted modules. An `--invoke` result is printed on
stderr; stdout carries only the module's own output.

## The library

The pipeline is decode, validate, instantiate, invoke — each stage a pure
function returning a `Result`:

```monad,ignore
-- Fragment: the full pipeline with error rendering lives in
-- motes/wasmonad/src/main.mo; this sketch names the stages only.
let m <- wv_decode_module bytes in
let _ <- wv_validate_module m in
let inst <- wv_instantiate cfg m in
wv_run_export inst "main" [] fuel
```

Validation is the security gate and runs before anything executes, so the
executor may assume well-typed input: a stack underflow at run time is an
interpreter bug, not a trap.

## The host is a capability list

A module's imports are its entire interface to the host, so the import table
is the security policy. The default config (`wv_host_deny`) resolves nothing:
a module that imports `wasi_snapshot_preview1.fd_write` fails to link rather
than silently writing to the process's stdout. The `wasi` and `web` configs
offer a buffered, deterministic shim (stdio, args, environ, a seeded
clock/random, `proc_exit`); output is buffered and written once at the end.
There is no filesystem, network or process capability.

## What it supports

- The full binary format with strict LEB128 (over-long encodings rejected).
- The static validator: operand/label stacks, branch arities, index ranges,
  limits, immutable globals, constant expressions.
- The integer core: i32/i64 arithmetic, bitwise ops, shifts, rotates,
  `clz`/`ctz`/`popcnt`, sign extension; the full structured control flow;
  locals, globals, direct and indirect calls; linear memory (loads, stores,
  `size`, `grow`, `copy`, `fill`); tables and references; `select`.

Not yet: float instructions decode and validate but trap `unsupported` when
executed (the int-to-float conversions are still missing from `init`), and so
do saturating truncation and passive segments. Multiple memories/tables are
refused at instantiation.

## Testing and performance

`scripts/check-wasmonad.sh` is the gate: the mote's unit tests, the runner
build, a differential leg that runs every committed fixture in
`fixtures/wasmonad/` through both `wasmonad` and Node's built-in
`WebAssembly` (validate agreement, invoked values, trap and error classes),
and — opt-in via `WASMONAD_CROSS_TARGET=1`, about 20 minutes — the
cross-target leg that compiles `fixtures/wasm/fib.mo` to wasm and requires
`wasmonad` and `wasmtime` to agree on `832040`.

Measured 2026-12-02: about 2.0M steps/s compiled (was ~60k before the
linear-memory rewrite), and `fib(30)` completes correctly in 2,087,988,735
steps. `MONAD_BENCH=1 monad test bench/src/wasmonad_step.mo` times the step
loop on the committed `spin`/`fib` fixtures.
