#!/usr/bin/env bash
# usage: bench-wasmonad.sh [path/to/monad] [fuel]
#
# Times the interpreter on `fib.wasm` at a bounded fuel budget and prints
# steps/second. Fuel is an exact instruction count (`wv_step` decrements once
# per instruction), so steps/sec = fuel / wall-seconds; a bounded run does not
# need fib(30) to finish.
#
# Baseline, 2026-12-02 (paged persistent memory, before the performance pass):
#   fuel 20,000,000 -> 5m30s wall, 546s user, ~60.5k steps/s wall.
#   Extrapolated: 300M fuel ~ 80 min, which is why fib(30) never finished.
#
# Requires WASI_SDK_PATH to build the fixture. Set BENCH_CALLGRIND=1 to add a
# callgrind profile at CALLGRIND_FUEL (default 100000; expect ~50x slowdown and
# Boehm GC thread noise -- pass --fair-sched=yes does not silence it).
#
# The default budget is deliberately small (2M, ~30s baseline) so a before/
# after comparison is quick; pass a larger fuel for the final number.

set -euo pipefail

MONAD="${1:-monad}"
FUEL="${2:-2000000}"

# The linear-memory backend needs `init/buf-linear`; see check-wasmonad.sh.
export MONAD_FEATURES="${MONAD_FEATURES:-init/buf-linear}"

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo_root"

: "${WASI_SDK_PATH:?WASI_SDK_PATH must name a wasi-sdk installation}"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/monad-wasmonad-bench.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

echo "== wasmonad bench: build =="
"$MONAD" build motes/wasmonad -o "$tmp/wasmonad"
"$MONAD" build --target wasm32-unknown-wasip1 fixtures/wasm/fib.mo \
    -o "$tmp/fib.wasm" --no-cache

run_once() {
    local fuel="$1" out="$2"
    local start end
    start=$(date +%s%N)
    "$tmp/wasmonad" run "$tmp/fib.wasm" --fuel "$fuel" \
        >"$out.stdout" 2>"$out.stderr" || true
    end=$(date +%s%N)
    echo $(( (end - start) / 1000000 ))
}

echo "== wasmonad bench: fuel $FUEL =="
ms=$(run_once "$FUEL" "$tmp/run1")
# A second run catches warm-up effects; report the faster one.
ms2=$(run_once "$FUEL" "$tmp/run2")
if [ "$ms2" -lt "$ms" ]; then ms="$ms2"; fi

if grep -q 'out of fuel' "$tmp/run2.stderr"; then
    status="out of fuel (expected for a bounded budget)"
elif grep -qx '832040' "$tmp/run2.stdout"; then
    status="completed fib(30)"
else
    status="stopped: $(cat "$tmp/run2.stderr")"
fi

if [ "$ms" -le 0 ]; then ms=1; fi
echo "fuel=$FUEL wall_ms=$ms steps_per_sec=$(( FUEL * 1000 / ms ))"
echo "status=$status"

if [ "${BENCH_CALLGRIND:-0}" = "1" ]; then
    cg_fuel="${CALLGRIND_FUEL:-100000}"
    echo "== wasmonad bench: callgrind, fuel $cg_fuel =="
    valgrind --tool=callgrind --fair-sched=yes \
        --callgrind-out-file="$tmp/callgrind.out" \
        "$tmp/wasmonad" run "$tmp/fib.wasm" --fuel "$cg_fuel" \
        >/dev/null 2>"$tmp/cg.stderr" || true
    callgrind_annotate --auto=yes "$tmp/callgrind.out" | head -40
fi
