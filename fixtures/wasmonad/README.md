# wasmonad fixtures

Committed `.wasm` modules paired with the Node oracle
(`motes/wasmonad/oracle/check.mjs`) by the differential leg of
`scripts/check-wasmonad.sh`.

`wat2wasm`/`wasm-tools` are absent in this environment, so the fixtures are
hand-assembled by `gen.mo` through wasmonad's own byte assembler
(`motes/wasmonad/src/asm.mo`). Regenerate from the repo root:

```
monad run fixtures/wasmonad/gen.mo
```

## Expectation table

| Fixture | Node oracle | `wasmonad` | Exercises |
|---|---|---|---|
| `const_i32.wasm` | valid; `main()` = 42 | validate 0; `--invoke main` prints 42 | decode, validate, invoke, `i32.const` |
| `add.wasm` | valid; `main()` = 42 | validate 0; prints 42 | `i32.add` |
| `fib.wasm` | valid; `main()` = 55, `fib(10)` = 55 | validate 0; prints 55 | recursion, `call`, `local.get`, `if`/`else` result, `i32.lt_s`/`sub`/`add`; also exports `fib (i32) -> i32` for the bench |
| `memory_data.wasm` | valid; `main()` = 42 | validate 0; prints 42 | memory section, active data segment, `i32.load8_u` |
| `spin.wasm` | valid; `main()` = 0, `spin(500)` = 0 | validate 0; prints 0 | `block`/`loop`, `br`/`br_if` with branch arity, `local.set`; also exports `spin (i32) -> i32` for the bench |
| `div_zero.wasm` | valid; `main()` throws `RuntimeError` | validate 0; run exits 5 (trap) | `i32.div_s` divide-by-zero trap |
| `invalid_result.wasm` | invalid | validate exits 3 | validator: result type mismatch (body leaves `i64`, declared `i32`) |
| `truncated.wasm` | invalid | validate exits 2 | decoder: section size overruns the file |

An `--invoke` result is printed on **stderr** by the runner (stdout stays the
module's own output), so the differential compares the value there.
