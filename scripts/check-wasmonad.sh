#!/usr/bin/env bash
# usage: check-wasmonad.sh [path/to/monad]
#
# The wasmonad gate:
#   * the mote's unit/differential tests (`monad test motes/wasmonad`);
#   * the runner binary builds and its usage path exits nonzero;
#   * the Node oracle differential over the committed fixtures in
#     `fixtures/wasmonad/` (regenerate with `monad run fixtures/wasmonad/gen.mo`):
#     validate agreement, invoked-export values, the trap class, and the
#     decode/validation error classes;
#   * the cross-target leg: `fixtures/wasm/fib.mo` compiled to
#     wasm32-unknown-wasip1 runs under both wasmtime and `wasmonad run`,
#     and their stdout and exit code agree (`832040`);
#   * `wasmonad validate fib.wasm` accepts a real wasi-libc module.
#
# Requires WASI_SDK_PATH (the dev shell sets it) for the wasi build and
# wasmtime for the oracle; the cross-target leg is skipped (not failed)
# when either is absent.
#
# See plans/library-ideas/wasmonad.md.

set -euo pipefail

MONAD="${1:-monad}"

# The linear-memory backend's pure consume-and-return `Buf` natives are wired
# in this tree but not in a published nightly yet, so use a compiler built
# from the tree (e.g. `MONAD_HOST_BIN=monad scripts/build-self-hosted.sh OUT`)
# while the nightly catches up. No feature flag is needed: the mote declares
# the `_own` targets itself.

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo_root"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/monad-wasmonad-check.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail() {
    echo "FAIL: $*" >&2
    exit 1
}

echo "== wasmonad: unit tests =="
"$MONAD" test motes/wasmonad

echo "== wasmonad: build the runner =="
"$MONAD" build motes/wasmonad -o "$tmp/wasmonad"

echo "== wasmonad: usage exits nonzero =="
if "$tmp/wasmonad" >"$tmp/usage.out" 2>"$tmp/usage.err"; then
    fail "an empty invocation should be a usage error"
fi

# The Node oracle differential over the committed fixtures. Required (not
# opt-in): the fixtures are tiny, so the leg costs a few node startups.
# Skipped, not failed, when node is absent -- the same posture
# scripts/check-canebrake.sh takes for its node leg.
echo "== wasmonad: the Node oracle differential over committed fixtures =="
if ! command -v node >/dev/null 2>&1; then
    echo "SKIP wasmonad oracle differential (node is not installed)"
else
    oracle="motes/wasmonad/oracle/check.mjs"
    fx="fixtures/wasmonad"

    # Valid fixtures: the oracle validates them, wasmonad validates them, and
    # both agree on the invoked export's value. wasmonad prints an --invoke
    # result on STDERR (stdout stays the module's own output), so the value
    # is compared there.
    for spec in "const_i32 42" "add 42" "fib 55" "memory_data 42" "spin 0"; do
        read -r f want <<< "$spec"
        node "$oracle" validate "$fx/$f.wasm" valid \
            || fail "node rejects $f.wasm (expected valid)"
        "$tmp/wasmonad" validate "$fx/$f.wasm" >/dev/null 2>&1 \
            || fail "wasmonad rejected $f.wasm (expected valid)"
        node "$oracle" invoke "$fx/$f.wasm" main "$want" \
            || fail "node disagrees on $f.wasm main (expected $want)"
        "$tmp/wasmonad" run "$fx/$f.wasm" --invoke main \
            >"$tmp/$f.out" 2>"$tmp/$f.err" \
            || fail "wasmonad failed on $f.wasm: $(cat "$tmp/$f.err")"
        grep -qx "$want" "$tmp/$f.err" \
            || fail "wasmonad $f.wasm main printed '$(cat "$tmp/$f.err")', expected $want"
    done

    # The trapping fixture: node throws a RuntimeError, wasmonad exits 5.
    node "$oracle" trap "$fx/div_zero.wasm" main \
        || fail "node did not trap on div_zero.wasm"
    if "$tmp/wasmonad" run "$fx/div_zero.wasm" --invoke main >/dev/null 2>&1; then
        fail "wasmonad ran div_zero.wasm without trapping"
    else
        rc=$?
        [ "$rc" -eq 5 ] || fail "wasmonad exited $rc on div_zero.wasm, expected 5 (trap)"
    fi

    # The invalid fixture: both reject it; wasmonad names the validation class.
    node "$oracle" validate "$fx/invalid_result.wasm" invalid \
        || fail "node accepts invalid_result.wasm (expected invalid)"
    if "$tmp/wasmonad" validate "$fx/invalid_result.wasm" >/dev/null 2>&1; then
        fail "wasmonad accepted invalid_result.wasm"
    else
        rc=$?
        [ "$rc" -eq 3 ] || fail "wasmonad exited $rc on invalid_result.wasm, expected 3 (validation)"
    fi

    # The truncated fixture: both reject it; wasmonad names the decode class.
    node "$oracle" validate "$fx/truncated.wasm" invalid \
        || fail "node accepts truncated.wasm (expected invalid)"
    if "$tmp/wasmonad" validate "$fx/truncated.wasm" >/dev/null 2>&1; then
        fail "wasmonad accepted truncated.wasm"
    else
        rc=$?
        [ "$rc" -eq 2 ] || fail "wasmonad exited $rc on truncated.wasm, expected 2 (decode)"
    fi
fi

# The cross-target leg is OPT-IN. Measured 2026-12-02 after the linear-memory
# rewrite: ~2.0M steps/s (was ~60k), and rebuild `fib.wasm` needs
# 2,087,988,735 steps, so the leg is ~20 minutes rather than a CI-shaped
# gate. Set WASMONAD_CROSS_TARGET=1 to run it.
if [ "${WASMONAD_CROSS_TARGET:-0}" != "1" ]; then
    echo "SKIP wasmonad cross-target (set WASMONAD_CROSS_TARGET=1 to run fib; it is very slow)"
    echo "== wasmonad: OK (partial) =="
    exit 0
fi

if ! command -v wasmtime >/dev/null 2>&1 || [ -z "${WASI_SDK_PATH:-}" ]; then
    echo "SKIP wasmonad cross-target (needs wasmtime and WASI_SDK_PATH)"
    echo "== wasmonad: OK (partial) =="
    exit 0
fi

echo "== wasmonad: cross-target fib.mo -> fib.wasm -> wasmonad =="
"$MONAD" build --target wasm32-unknown-wasip1 fixtures/wasm/fib.mo \
    -o "$tmp/fib.wasm" --no-cache
wasmtime "$tmp/fib.wasm" >"$tmp/fib.wasmtime.out" 2>"$tmp/fib.wasmtime.err" \
    || fail "wasmtime failed: $(cat "$tmp/fib.wasmtime.err")"
"$tmp/wasmonad" run "$tmp/fib.wasm" --fuel 2500000000 \
    >"$tmp/fib.wasmonad.out" 2>"$tmp/fib.wasmonad.err" \
    || fail "wasmonad failed: $(cat "$tmp/fib.wasmonad.err")"

diff -u "$tmp/fib.wasmtime.out" "$tmp/fib.wasmonad.out" \
    || fail "wasmonad and wasmtime stdout differ"
grep -qx '832040' "$tmp/fib.wasmonad.out" \
    || fail "unexpected wasmonad stdout: $(cat "$tmp/fib.wasmonad.out")"

echo "== wasmonad: validate a real wasi module =="
"$tmp/wasmonad" validate "$tmp/fib.wasm" >/dev/null \
    || fail "wasmonad rejected fib.wasm"

echo "== wasmonad: OK =="
