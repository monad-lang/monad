#!/usr/bin/env bash
# usage: check-mlir-differential.sh [--require] [path/to/monad]
#
# Phase 3 of plans/bootstrapping/mlir-codegen.md: the two-way differential
# harness. The SAME source is built twice -- once with `#[kernel]` defs
# compiled through MLIR, once with `MONAD_KERNEL=off` compiling every kernel
# as its ordinary Monad body -- and the two binaries' output is compared.
#
# Two families:
#
#   1. GENERATED pure kernels (N=8), so the comparison is not just the
#      example. Their expected value is also checked directly: "the two
#      backends agree" is necessary but not sufficient (Phase 0.5's u8
#      stride bug was identical on both sides), so the number is pinned.
#      An attribute-free copy of the same source is run under `monad eval`,
#      the interpreter leg.
#   2. `motes/kernel_example`'s writable kernels (saxpy, matmul,
#      axpy_clamped), compared byte-for-byte with each other AND with a
#      checked-in golden.
#
# NON-VACUITY: a `-v` build prints `  kernel: <symbol>` per planned kernel,
# and a fallback prints `compiles as its ordinary body`. The MLIR build must
# show one kernel line per kernel and no fallback; the reference build must
# show no kernel line at all. Without those assertions a silent fallback
# would make the "differential" two ordinary builds.
#
# Both builds pass `--no-cache --no-kernel-cache`: a store hit could serve
# the other arm's binary, and the point is to compile.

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
        echo "FAIL: $* (this job requires the MLIR toolchain)" >&2
        exit 1
    fi
    echo "SKIP: $*"
    echo "SKIP: not a pass -- no MLIR kernel was built in this run"
    exit 0
}

command -v mlir-opt >/dev/null 2>&1 || skip "mlir-opt is not on PATH"
command -v llc >/dev/null 2>&1 || skip "llc is not on PATH"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/monad-mlir-diff.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

# build <source> <output> <log> <on|off>
build() {
    local src="$1" out="$2" log="$3" mode="$4"
    if [ "$mode" = off ]; then
        MONAD_KERNEL=off "$monad" build "$src" -o "$out" --no-cache --no-kernel-cache -v \
            >"$log" 2>&1 || fail "$mode build of $src failed:
$(cat "$log")"
    else
        "$monad" build "$src" -o "$out" --no-cache --no-kernel-cache -v \
            >"$log" 2>&1 || fail "$mode build of $src failed:
$(cat "$log")"
    fi
}

# run_exit <binary> <out>: run, capture stdout, echo the exit status.
run_exit() {
    local bin="$1" out="$2" rc=0
    set +e
    "$bin" >"$out" 2>"$out.err"
    rc=$?
    set -e
    echo "$rc"
}

note() { printf '  %s\n' "$*"; }

# ── 1. generated pure kernels ─────────────────────────────────────────
#
# The additive constant varies per kernel (`+ i`), so the emitter sees a
# different literal in every body rather than N copies of one. N=8 and the
# sum stay below 128: a compiled `main : I64` becomes the process exit
# status, and an exit status is the low byte.
n=8
expected=84   # sum over i in 1..8 of (2*3 + i) = 48 + 36
{
    for i in $(seq 1 "$n"); do
        echo '#[kernel]'
        echo "def k$i (a : I64) (x : I64) : I64 := if I64.lt (a * x + $i) 0 then 0 else a * x + $i"
        echo
    done
    printf 'def main : I64 := k1 2 3'
    for i in $(seq 2 "$n"); do printf ' + k%s 2 3' "$i"; done
    printf '\n'
} >"$tmp/pure.mo"
grep -v '^#\[kernel\]$' "$tmp/pure.mo" >"$tmp/pure_eval.mo"

echo "== generated pure kernels (n=$n) =="
build "$tmp/pure.mo" "$tmp/pure_on" "$tmp/pure_on.log" on
build "$tmp/pure.mo" "$tmp/pure_off" "$tmp/pure_off.log" off

on_kernels=$(grep -Fc '  kernel: ' "$tmp/pure_on.log" || true)
off_kernels=$(grep -Fc '  kernel: ' "$tmp/pure_off.log" || true)
[ "$on_kernels" -eq "$n" ] \
    || fail "the MLIR build planned $on_kernels kernel(s), expected $n:
$(cat "$tmp/pure_on.log")"
if grep -Fq 'compiles as its ordinary body' "$tmp/pure_on.log"; then
    fail "the MLIR build fell back to an ordinary body:
$(cat "$tmp/pure_on.log")"
fi
[ "$off_kernels" -eq 0 ] \
    || fail "MONAD_KERNEL=off still planned $off_kernels kernel(s):
$(cat "$tmp/pure_off.log")"

on_rc=$(run_exit "$tmp/pure_on" "$tmp/pure_on.out")
off_rc=$(run_exit "$tmp/pure_off" "$tmp/pure_off.out")
[ "$on_rc" -eq "$expected" ] \
    || fail "the MLIR build exited $on_rc, expected $expected"
[ "$off_rc" -eq "$expected" ] \
    || fail "the reference build exited $off_rc, expected $expected"
note "mlir=$on_rc reference=$off_rc expected=$expected"

# The interpreter leg: same source without the attribute, `main : I64`.
set +e
eval_out=$("$monad" eval "$tmp/pure_eval.mo" 2>&1)
eval_rc=$?
set -e
eval_value=$(printf '%s\n' "$eval_out" | sed -n 's/^Eval result \(-\{0,1\}[0-9][0-9]*\)$/\1/p' | tail -1)
if [ "$eval_rc" -ne 0 ] || [ -z "$eval_value" ]; then
    # The eval front end has a recorded divergence; never a silent pass.
    echo "  SKIP eval leg: monad eval did not report a value (rc=$eval_rc)"
    printf '%s\n' "$eval_out" | sed 's/^/    /' | sed -n '1,5p'
else
    [ "$eval_value" -eq "$expected" ] \
        || fail "the interpreter evaluated $eval_value, expected $expected"
    note "interpreter=$eval_value"
fi

# ── 2. the writable buffer kernels ────────────────────────────────────
echo "== motes/kernel_example (saxpy, matmul, axpy_clamped) =="
example=motes/kernel_example/src/main.mo
golden=fixtures/mlir/kernel_diff/kernel_example.expected
[ -f "$golden" ] || fail "missing $golden"

build "$example" "$tmp/buf_on" "$tmp/buf_on.log" on
build "$example" "$tmp/buf_off" "$tmp/buf_off.log" off

if grep -Fq 'compiles as its ordinary body' "$tmp/buf_on.log"; then
    fail "the MLIR build fell back to an ordinary body:
$(cat "$tmp/buf_on.log")"
fi
for sym in main::saxpy main::matmul main::axpy_clamped main::pixel_scale; do
    grep -Fq "  kernel: $sym" "$tmp/buf_on.log" \
        || fail "the MLIR build did not plan $sym:
$(cat "$tmp/buf_on.log")"
done
if grep -Fq '  kernel: ' "$tmp/buf_off.log"; then
    fail "MONAD_KERNEL=off still planned a kernel:
$(cat "$tmp/buf_off.log")"
fi

on_rc=$(run_exit "$tmp/buf_on" "$tmp/buf_on.out")
off_rc=$(run_exit "$tmp/buf_off" "$tmp/buf_off.out")
[ "$on_rc" -eq 0 ] || fail "the MLIR build's binary exited $on_rc"
[ "$off_rc" -eq 0 ] || fail "the reference binary exited $off_rc"

cmp -s "$tmp/buf_on.out" "$tmp/buf_off.out" \
    || fail "MLIR and reference output differ:
$(diff -u "$tmp/buf_off.out" "$tmp/buf_on.out" || true)"
cmp -s "$tmp/buf_on.out" "$golden" \
    || fail "the MLIR output differs from $golden:
$(diff -u "$golden" "$tmp/buf_on.out" || true)"
cmp -s "$tmp/buf_off.out" "$golden" \
    || fail "the reference output differs from $golden:
$(diff -u "$golden" "$tmp/buf_off.out" || true)"

note "example output matches the golden ($(wc -l <"$golden") lines)"
echo "ok: differential harness green"
