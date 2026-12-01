#!/usr/bin/env bash
# usage: check-mlir-ptx.sh [--require] [path/to/monad]
#
# Phase 4 of plans/bootstrapping/mlir-codegen.md: GPU codegen with NO ptxas,
# NO CUDA toolkit and NO GPU. `monad kernels --gpu-dir` renders, per GPU-ready
# kernel, a `module attributes {gpu.container_module}` holding the device
# `gpu.module`/`gpu.func` and the host `<stem>__launch` function. This script
# lowers each through the pinned NVVM pipeline; `gpu-module-to-binary{format=isa}`
# emits the PTX TEXT inside the module's `gpu.binary` op. The script extracts
# that assembly string, asserts the shapes the entry point must have, and
# compares it byte for byte with `fixtures/mlir/ptx/<stem>.ptx`.
#
# Entry-point names are SANITIZED (`main::saxpy` -> `main__saxpy`): the NVPTX
# printer aborts with `LLVM ERROR: Symbol name with unsupported characters` on
# a `::`, which is why `codegen/src/kernel/symbol.mo` owns the spelling.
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
    echo "SKIP: not a pass -- no GPU module was lowered in this run"
    exit 0
}

command -v mlir-opt >/dev/null 2>&1 || skip "mlir-opt is not on PATH"

# Byte-identical to `mlir/src/pipeline.mo`'s `gpu_pipeline_string` at
# `MlirTarget.golden_nvptx`/`O=3`, which
# `test_gpu_pipeline_string_is_pinned` pins. Drift risk is real (this is a
# second copy); if the pipeline changes, `pipeline.mo` and this script move
# together. `gpu-kernel-outlining` is a no-op on a hand-built `gpu.module` and
# stays for upstream parity; `convert-scf-to-cf`/`convert-arith-to-llvm` are
# LOAD-BEARING (the guard is an `scf.if` inside the kernel).
pipeline='builtin.module(gpu-kernel-outlining,convert-scf-to-cf,convert-arith-to-llvm,nvvm-attach-target{chip=sm_80 O=3},gpu.module(convert-gpu-to-nvvm{use-bare-ptr-memref-call-conv=true},reconcile-unrealized-casts),gpu-module-to-binary{format=isa},gpu-to-llvm{use-bare-pointers-for-host=true use-bare-pointers-for-kernels=true},convert-func-to-llvm{use-bare-ptr-memref-call-conv=1},expand-strided-metadata,finalize-memref-to-llvm,reconcile-unrealized-casts)'

tmp=$(mktemp -d "${TMPDIR:-/tmp}/monad-mlir-ptx.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

expected_file="fixtures/mlir/ptx/kernel_example.expected"
[ -f "$expected_file" ] || fail "missing $expected_file"

"$monad" kernels motes/kernel_example --gpu-dir "$tmp/gpu" >"$tmp/kernels.txt" 2>&1 \
    || fail "monad kernels failed:
$(cat "$tmp/kernels.txt")"

# Non-vacuity on the OTHER side: a scalar-returning kernel must be reported as
# a skip, not silently emitted as a module the script never compares.
grep -Fq "gpu skipped for 'main::axpy_clamped'" "$tmp/kernels.txt" \
    || fail "monad kernels did not report main::axpy_clamped as a GPU skip:
$(cat "$tmp/kernels.txt")"

count=0
while read -r stem entry; do
    case "$stem" in ''|'#'*) continue ;; esac

    source="$tmp/gpu/$stem.gpu.mlir"
    [ -f "$source" ] || fail "no GPU module written for $stem:
$(cat "$tmp/kernels.txt")"

    grep -Fq 'module attributes {gpu.container_module}' "$source" \
        || fail "$stem.gpu.mlir has no gpu.container_module wrapper"
    grep -Fq "gpu.module @kernels" "$source" \
        || fail "$stem.gpu.mlir has no gpu.module @kernels"
    grep -Fq "gpu.func @$entry(" "$source" \
        || fail "$stem.gpu.mlir has no gpu.func @$entry"
    grep -Fq "gpu.launch_func @kernels::@$entry" "$source" \
        || fail "$stem.gpu.mlir does not launch @kernels::@$entry"

    mlir-opt --verify-each "--pass-pipeline=$pipeline" "$source" -o "$tmp/$stem.llvm.mlir" \
        || fail "mlir-opt rejected $stem.gpu.mlir"

    # The bare-pointer ABI and the absence of a rebuilt memref descriptor.
    # Both are measured: without expand-strided-metadata +
    # finalize-memref-to-llvm the host body carries poison + insertvalue
    # chains even though its signature is already `!llvm.ptr`.
    grep -Fq "llvm.func @${stem}__launch(%arg0: !llvm.ptr" "$tmp/$stem.llvm.mlir" \
        || fail "$stem: host launch is not the bare-pointer ABI"
    if grep -Fq 'llvm.insertvalue' "$tmp/$stem.llvm.mlir"; then
        fail "$stem: the lowered host rebuilds a memref descriptor"
    fi
    grep -Fq "gpu.binary @kernels" "$tmp/$stem.llvm.mlir" \
        || fail "$stem: no gpu.binary @kernels in the lowered module"

    # The PTX lives in the gpu.binary op's `assembly = "..."` attribute, with
    # `\0A`/`\09` escapes and a non-deterministic
    # `properties.LLVMIRToISATimeInMs` beside it. Extract ONLY the assembly,
    # unescaping the backslash LAST so an earlier replacement cannot create a
    # new escape.
    awk '
        /assembly = "/ {
            line = $0
            sub(/^.*assembly = "/, "", line)
            sub(/">\]$/, "", line)
            gsub(/\\0A/, "\n", line)
            gsub(/\\09/, "\t", line)
            gsub(/\\22/, "\"", line)
            gsub(/\\5C/, "\\", line)
            printf "%s", line
        }' "$tmp/$stem.llvm.mlir" >"$tmp/$stem.ptx"
    [ -s "$tmp/$stem.ptx" ] || fail "$stem: the gpu.binary carries no assembly"

    grep -Fq ".visible .entry $entry(" "$tmp/$stem.ptx" \
        || fail "$stem: PTX has no .visible .entry $entry"
    grep -Fq '.target sm_80' "$tmp/$stem.ptx" \
        || fail "$stem: PTX does not target sm_80"
    grep -Fq 'ld.global' "$tmp/$stem.ptx" \
        || fail "$stem: PTX has no global load"
    grep -Fq 'st.global' "$tmp/$stem.ptx" \
        || fail "$stem: PTX has no global store"
    if grep -Fq ".visible .entry ${entry}__launch" "$tmp/$stem.ptx"; then
        fail "$stem: the host launch symbol leaked into the PTX"
    fi

    cmp -s "$tmp/$stem.ptx" "fixtures/mlir/ptx/$stem.ptx" \
        || fail "$stem: PTX differs from fixtures/mlir/ptx/$stem.ptx:
$(diff -u "fixtures/mlir/ptx/$stem.ptx" "$tmp/$stem.ptx" | head -40)"

    printf '  %-22s %s\n' "$stem" "$entry"
    count=$((count + 1))
done <"$expected_file"

[ "$count" -gt 0 ] || fail "$expected_file named no kernels"
echo "ok: $count GPU kernel(s) -> PTX (no ptxas, no CUDA toolkit)"
