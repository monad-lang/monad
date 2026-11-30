#!/usr/bin/env bash
# usage: check-mlir-bench.sh [--require] [path/to/monad]
#
# Phase 3's kill-gate of plans/bootstrapping/mlir-codegen.md: MLIR-CPU must
# beat the same source compiled by the ordinary LLVM backend (boxed `i64`
# words) by MORE THAN 5x on saxpy and matmul. If it does not, the plan's
# premise is false and the work stops -- so this script is a MEASUREMENT, not
# a per-commit test. It is deliberately not wired into CI: a shared runner's
# timing must not decide a merge, and the number belongs in the plan's
# changelog either way.
#
# `bench/src/kernel_bench.mo` is built twice -- normally (kernels through
# MLIR) and with `MONAD_KERNEL=off` (reference bodies) -- and each binary is
# run three times, taking the minimum to damp scheduler noise. Both builds'
# call sites pass LITERAL dimensions; the build-log assertions below are what
# stop a silent fallback from making the "MLIR" arm an ordinary build.
#
# Exit status is 1 when a ratio is <= 5 or a measurement is too coarse
# (< 10 ms, i.e. below `Bench.now`'s resolution). A failing gate is a result,
# not a broken test.

set -euo pipefail

require=false
monad="monad"
while [ $# -gt 0 ]; do
    case "$1" in
        --require) require=true; shift ;;
        -h|--help) awk 'NR>1 && /^#/ { print; next } NR>1 { exit }' "${BASH_SOURCE[0]}" \
                       | sed 's/^# \{0,1\}//'; exit 0 ;;
        -*) echo "error: unknown flag $1" >&2; exit 2 ;;
        *) monad="$1"; shift ;;
    esac
done

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo_root"

fail() {
    echo "FAIL: $*" >&2
    exit 1
}

skip() {
    if $require; then
        echo "FAIL: $* (this run requires the MLIR toolchain)" >&2
        exit 1
    fi
    echo "SKIP: $*"
    echo "SKIP: not a pass -- no kernel was built in this run"
    exit 0
}

command -v mlir-opt >/dev/null 2>&1 || skip "mlir-opt is not on PATH"
command -v llc >/dev/null 2>&1 || skip "llc is not on PATH"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/monad-mlir-bench.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

src=bench/src/kernel_bench.mo
[ -f "$src" ] || fail "missing $src"

build() {
    local out="$1" log="$2" mode="$3"
    if [ "$mode" = off ]; then
        MONAD_KERNEL=off "$monad" build "$src" -o "$out" --no-cache --no-kernel-cache -v \
            >"$log" 2>&1 || fail "$mode build failed:
$(cat "$log")"
    else
        "$monad" build "$src" -o "$out" --no-cache --no-kernel-cache -v \
            >"$log" 2>&1 || fail "$mode build failed:
$(cat "$log")"
    fi
}

echo "== building both arms =="
build "$tmp/bench_on" "$tmp/bench_on.log" on
build "$tmp/bench_off" "$tmp/bench_off.log" off

if grep -Fq 'compiles as its ordinary body' "$tmp/bench_on.log"; then
    fail "the MLIR arm fell back to an ordinary body -- the ratio would be a self-comparison:
$(cat "$tmp/bench_on.log")"
fi
on_kernels=$(grep -Fc '  kernel: ' "$tmp/bench_on.log" || true)
[ "$on_kernels" -ge 2 ] \
    || fail "the MLIR arm planned $on_kernels kernel(s), expected saxpy and matmul:
$(cat "$tmp/bench_on.log")"
if grep -Fq '  kernel: ' "$tmp/bench_off.log"; then
    fail "MONAD_KERNEL=off still planned a kernel:
$(cat "$tmp/bench_off.log")"
fi

# run <binary> <label>: three runs, print "<min_ms> <check>", keep the output.
run_timed() {
    local bin="$1" label="$2"
    : >"$tmp/$label.runs"
    local i
    for i in 1 2 3; do
        "$bin" >"$tmp/$label.$i.out" 2>&1 || fail "$label run $i crashed:
$(cat "$tmp/$label.$i.out")"
        cat "$tmp/$label.$i.out" >>"$tmp/$label.runs"
    done
    local ms check
    ms=$(sed -n "s/^${label}_ms \([0-9][0-9]*\)$/\1/p" "$tmp/$label.runs" | sort -n | sed -n '1p')
    check=$(sed -n "s/^${label}_check \(.*\)$/\1/p" "$tmp/$label.runs" | sed -n '1p')
    [ -n "$ms" ] || fail "$label printed no ${label}_ms line:
$(cat "$tmp/$label.runs")"
    echo "$ms $check"
}

echo "== measuring (3 runs each, minimum) =="
read -r saxpy_on saxpy_on_check <<<"$(run_timed "$tmp/bench_on" saxpy)"
read -r saxpy_off saxpy_off_check <<<"$(run_timed "$tmp/bench_off" saxpy)"
read -r matmul_on matmul_on_check <<<"$(run_timed "$tmp/bench_on" matmul)"
read -r matmul_off matmul_off_check <<<"$(run_timed "$tmp/bench_off" matmul)"

# `run_timed` runs in a command substitution, so its own `fail` would only
# exit the subshell; an empty field here means it failed (or printed nothing)
# and the ratio below would otherwise die in `[ -ge ]` with a confusing
# "integer expression expected".
[ -n "$saxpy_on" ] && [ -n "$saxpy_off" ] && [ -n "$matmul_on" ] && [ -n "$matmul_off" ] \
    || fail "a measurement produced no result (see the run output above)"

[ "$saxpy_on" -ge 10 ] || fail "saxpy MLIR measurement is too coarse (${saxpy_on} ms < 10): raise the iteration count"
[ "$matmul_on" -ge 10 ] || fail "matmul MLIR measurement is too coarse (${matmul_on} ms < 10): raise the iteration count"
[ "$saxpy_on_check" = "$saxpy_off_check" ] \
    || fail "saxpy result differs between arms: mlir=$saxpy_on_check reference=$saxpy_off_check"
[ "$matmul_on_check" = "$matmul_off_check" ] \
    || fail "matmul result differs between arms: mlir=$matmul_on_check reference=$matmul_off_check"

ratio() {
    awk -v off="$1" -v on="$2" 'BEGIN { printf "%.2f", off / on }'
}
saxpy_ratio=$(ratio "$saxpy_off" "$saxpy_on")
matmul_ratio=$(ratio "$matmul_off" "$matmul_on")

printf '\n%-8s %10s %10s %10s\n' kernel mlir_ms ref_ms speedup
printf '%-8s %10s %10s %10s\n' saxpy "$saxpy_on" "$saxpy_off" "${saxpy_ratio}x"
printf '%-8s %10s %10s %10s\n' matmul "$matmul_on" "$matmul_off" "${matmul_ratio}x"
printf '\n%s\n' "input: $(uname -m), mlir-opt $(mlir-opt --version | sed -n 's/^ *LLVM version //p' | sed -n '1p'), llc $(llc --version | sed -n 's/^ *LLVM version //p' | sed -n '1p')"

status=0
awk -v r="$saxpy_ratio" 'BEGIN { exit !(r > 5) }' \
    || { echo "FAIL: saxpy speedup ${saxpy_ratio}x is not > 5x" >&2; status=1; }
awk -v r="$matmul_ratio" 'BEGIN { exit !(r > 5) }' \
    || { echo "FAIL: matmul speedup ${matmul_ratio}x is not > 5x" >&2; status=1; }

[ "$status" -eq 0 ] || exit 1
echo "ok: both kernels beat the boxed path by more than 5x"
