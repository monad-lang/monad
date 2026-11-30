#!/usr/bin/env bash
# usage: check-mlir-probes.sh [--require] [path/to/monad]
#
# Phase 3 of plans/bootstrapping/mlir-codegen.md: per-kernel numeric
# assertions through `mlir-runner`, with NO linking.
#
# `monad kernels --probe-dir` renders, for each ready kernel, the kernel's
# own function plus a zero-argument `<stem>__probe` that allocates and fills
# its buffers, calls the kernel, and returns one scalar (the fill convention
# lives in `codegen/src/kernel/probe.mo`'s header). This script lowers each
# probe module through the pinned CPU pipeline -- `mlir-runner` does not
# register the `func`/`memref`/`scf` dialects, so the source-dialect file
# cannot be run directly -- executes the probe, and compares the printed
# value with `fixtures/mlir/probes/kernel_example.expected`.
#
# NO SHARED LIBRARIES: a probe that allocates, fills, calls and loads needs
# no `-shared-libs`. `memref.alloc` lowers to `malloc`, which the JIT
# resolves from the host process. That was measured against 21.1.8 before
# this script was written.
#
# SKIP semantics match the sibling scripts: a shell without the MLIR
# toolchain prints SKIP and exits 0, and `--require` turns that into a
# failure for the CI job that is supposed to have the toolchain.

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
    echo "SKIP: not a pass -- no kernel probe was executed in this run"
    exit 0
}

command -v mlir-opt >/dev/null 2>&1 || skip "mlir-opt is not on PATH"
command -v mlir-runner >/dev/null 2>&1 || skip "mlir-runner is not on PATH"

# Byte-identical to `mlir/src/pipeline.mo`'s `cpu_pipeline_string`, which
# `test_cpu_pipeline_string_matches_the_measured_one` pins. Drift risk is
# real (this is the third copy); if the pipeline changes, the other two
# scripts and that test move with it.
pipeline='builtin.module(convert-scf-to-cf,expand-strided-metadata,convert-arith-to-llvm,convert-cf-to-llvm,finalize-memref-to-llvm,convert-func-to-llvm{use-bare-ptr-memref-call-conv=1},reconcile-unrealized-casts)'

tmp=$(mktemp -d "${TMPDIR:-/tmp}/monad-mlir-probes.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

expected_file="fixtures/mlir/probes/kernel_example.expected"
[ -f "$expected_file" ] || fail "missing $expected_file"

"$monad" kernels motes/kernel_example --probe-dir "$tmp/probes" >"$tmp/kernels.txt" 2>&1 \
    || fail "monad kernels failed:
$(cat "$tmp/kernels.txt")"

count=0
while read -r stem kind expected loaded; do
    case "$stem" in ''|'#'*) continue ;; esac

    probe="$tmp/probes/$stem.probe.mlir"
    [ -f "$probe" ] || fail "no probe written for $stem:
$(cat "$tmp/kernels.txt")"

    # Non-vacuity: the probe really is in the module, and it reads back the
    # buffer the kernel returns (not the last buffer -- saxpy's `y` would
    # make the assertion pass no matter what the kernel wrote).
    grep -Fq "func.func @${stem}__probe(" "$probe" \
        || fail "$stem.probe.mlir has no @${stem}__probe function"
    if [ "$loaded" != "-" ]; then
        grep -Fq "memref.load ${loaded}[" "$probe" \
            || fail "$stem.probe.mlir does not load ${loaded}; the probe is reading the wrong buffer"
    fi

    mlir-opt --verify-each "--pass-pipeline=$pipeline" "$probe" -o "$tmp/$stem.llvm.mlir" \
        || fail "mlir-opt rejected $stem.probe.mlir"
    out=$(mlir-runner "$tmp/$stem.llvm.mlir" -e "${stem}__probe" --entry-point-result="$kind") \
        || fail "mlir-runner failed for $stem:
$out"
    [ "$out" = "$expected" ] \
        || fail "probe $stem: expected $expected, got '$out'"

    printf '  %-22s %s\n' "$stem" "$out"
    count=$((count + 1))
done <"$expected_file"

[ "$count" -gt 0 ] || fail "$expected_file named no probes"
echo "ok: $count per-kernel probe(s)"
