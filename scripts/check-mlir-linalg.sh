#!/usr/bin/env bash
# usage: check-mlir-linalg.sh [--require] [--require-win] [path/to/monad]
#
# Phase 6 of plans/bootstrapping/mlir-codegen.md: the `linalg` front door.
#
# `motes/tensor` builds ONE binary with the same 192x192 matmul written two
# ways: `matmul_naive` is Phase 2's three counted walks, `matmul_structured`
# is a `Tensor.matmul_kernel` call the compiler recognises and lowers as a
# rank-2 `linalg.matmul` plus the tiling schedule. This script proves the
# structured arm really took the structured path (a silent scalar fallback
# would compare the naive kernel with itself), checks both arms' results,
# and -- only under `--require-win` -- measures the win the phase's
# acceptance asks for.
#
# The non-vacuity markers are the build log's `[structured]` tag and the
# kernel artifacts: the structured `.mlir` must carry `linalg.matmul` and the
# private transform sequence, while the naive one must not. The lowered
# module is checked for the bare-pointer ABI (`!llvm.ptr`, no
# `!llvm.struct`), which is also what keeps the C stub unchanged.
#
# Timing is deliberately NOT a CI gate: a shared runner is too noisy for a
# millisecond comparison. CI runs this with `--require` (correctness and
# artifacts); `--require-win` is the manual acceptance measurement.

set -euo pipefail

require=false
require_win=false
monad="monad"
while [ $# -gt 0 ]; do
    case "$1" in
        --require) require=true; shift ;;
        --require-win) require=true; require_win=true; shift ;;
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
    echo "SKIP: not a pass -- no linalg kernel was built in this run"
    exit 0
}

command -v mlir-opt >/dev/null 2>&1 || skip "mlir-opt is not on PATH"
command -v mlir-translate >/dev/null 2>&1 || skip "mlir-translate is not on PATH"
command -v llc >/dev/null 2>&1 || skip "llc is not on PATH"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/monad-mlir-linalg.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

log="$tmp/build.log"
echo "== motes/tensor (naive vs structured matmul) =="
if ! "$monad" build motes/tensor --bin tensor-bench \
    --no-cache --no-kernel-cache -v --target-dir "$tmp/target" \
    -o "$tmp/tensor-bench" >"$log" 2>&1; then
    cat "$log"
    fail "building motes/tensor failed"
fi

# ── non-vacuity: the structured arm took the structured path ──────────
grep -Fq "  kernel: main::matmul_naive" "$log" \
    || { cat "$log"; fail "matmul_naive was not planned"; }
if grep -Fq "main::matmul_naive [structured]" "$log"; then
    cat "$log"
    fail "the naive kernel was unexpectedly structured"
fi
grep -Fq "  kernel: main::matmul_structured [structured]" "$log" \
    || { cat "$log"; fail "matmul_structured did not take the linalg path"; }
if grep -Fq "compiles as its ordinary body" "$log"; then
    cat "$log"
    fail "a kernel fell back to its ordinary body"
fi
if grep -Fq "uses the scalar kernel object" "$log"; then
    cat "$log"
    fail "the structured lowering failed and fell back to the scalar object"
fi

# ── the artifacts ─────────────────────────────────────────────────────
kdir="$tmp/target/debug/kernels"
structured="$kdir/main__matmul_structured.mlir"
lowered="$kdir/main__matmul_structured.llvm.mlir"
naive="$kdir/main__matmul_naive.mlir"
[ -f "$structured" ] || fail "no structured module at $structured"
[ -f "$lowered" ] || fail "no lowered module at $lowered"
[ -f "$naive" ] || fail "no naive module at $naive"

grep -Fq 'transform.with_named_sequence' "$structured" \
    || fail "the structured module carries no schedule attribute"
grep -Fq 'transform.named_sequence private @__transform_main' "$structured" \
    || fail "the structured module carries no private schedule"
grep -Fq 'linalg.matmul ins(' "$structured" \
    || fail "the structured module carries no linalg.matmul"
grep -Fq 'tile_sizes [16, 16, 16]' "$structured" \
    || fail "the structured module does not tile"
grep -Fq 'memref<192x192xf32>' "$structured" \
    || fail "the structured module does not use rank-2 memrefs"

if grep -Fq 'linalg.matmul' "$naive"; then
    fail "the naive kernel unexpectedly contains a linalg op"
fi

# The schedule's OPS are deleted (`symbol-dce`) and linalg is lowered before
# translation. The `transform.with_named_sequence` module attribute survives
# -- it is inert, and `mlir-translate` accepts it -- so the check names the
# ops, not the dialect prefix.
if grep -Fq 'transform.named_sequence' "$lowered"; then
    fail "the transform schedule survived into the lowered module"
fi
if grep -Fq 'transform.structured' "$lowered"; then
    fail "the transform schedule's ops survived into the lowered module"
fi
if grep -Fq 'linalg.' "$lowered"; then
    fail "linalg ops survived into the lowered module"
fi
grep -Fq '!llvm.ptr' "$lowered" || fail "the lowered module has no bare pointers"
# The C ABI: one bare pointer per buffer. The lowering rebuilds a memref
# descriptor INSIDE the body (subview strides need it), which is fine; what
# matters is that no descriptor crosses the function boundary.
grep -Fq 'define void @"main::matmul_structured"(ptr %0, ptr %1, ptr %2)' "$kdir/main__matmul_structured.ll" \
    || fail "the lowered kernel does not have the bare-pointer C signature"

# ── correctness ───────────────────────────────────────────────────────
out=$("$tmp/tensor-bench") || {
    echo "$out"
    fail "the tensor benchmark binary exited nonzero"
}
echo "$out"

naive_check=$(grep '^matmul_naive_check ' <<<"$out" | awk '{print $2}' || true)
structured_check=$(grep '^matmul_structured_check ' <<<"$out" | awk '{print $2}' || true)
[ -n "$naive_check" ] || fail "no matmul_naive_check in the output"
[ -n "$structured_check" ] || fail "no matmul_structured_check in the output"
[ "$naive_check" = "$structured_check" ] \
    || fail "the two arms disagree: naive=$naive_check structured=$structured_check"
# 192 terms of 1*2, so every cell is exactly representable.
[ "$structured_check" = "384" ] \
    || fail "the structured product is $structured_check, expected 384"
echo "  checks agree: $structured_check"

# ── the acceptance measurement (manual only) ─────────────────────────
if $require_win; then
    naive_ms=$(grep '^matmul_naive_ms ' <<<"$out" | awk '{print $2}' || true)
    structured_ms=$(grep '^matmul_structured_ms ' <<<"$out" | awk '{print $2}' || true)
    [ -n "$naive_ms" ] || fail "no matmul_naive_ms in the output"
    [ -n "$structured_ms" ] || fail "no matmul_structured_ms in the output"
    awk -v n="$naive_ms" -v s="$structured_ms" 'BEGIN { exit !(s < n) }' \
        || fail "no measured win: naive=${naive_ms}ms structured=${structured_ms}ms"
    echo "  win: naive=${naive_ms}ms structured=${structured_ms}ms"
fi

echo "ok: linalg front door green"
