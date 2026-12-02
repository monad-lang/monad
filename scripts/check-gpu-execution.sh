#!/usr/bin/env bash
# Phase 5: run device saxpy and matmul on a real NVIDIA GPU.
#
# Opt-in and skip-clean, like the other check-mlir-* scripts: a machine with
# no driver or no device prints SKIP and exits 0. `--require` turns a missing
# MLIR toolchain into a failure; `--require-gpu` turns a missing device into
# one (for a run that is supposed to prove execution).
#
# The build is `--no-cache --no-kernel-cache` on purpose: this test is about
# the codegen path, not the store, and a warm entry would make the artifact
# assertions vacuous. The chip comes from the device (compute capability 7.5
# -> sm_75) because Phase 4's PTX goldens pin sm_80, which a Turing device
# cannot load.
#
# Usage: check-gpu-execution.sh [--require] [--require-gpu] [path/to/monad]
set -euo pipefail

require=0
require_gpu=0
monad=monad

for arg in "$@"; do
    case "$arg" in
        --require) require=1 ;;
        --require-gpu) require_gpu=1 ;;
        -h|--help)
            echo "usage: $0 [--require] [--require-gpu] [path/to/monad]"
            exit 0
            ;;
        -*)
            echo "unknown option: $arg" >&2
            exit 2
            ;;
        *) monad="$arg" ;;
    esac
done

repo_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repo_root"

fail() {
    echo "FAIL: $*" >&2
    exit 1
}

skip() {
    if [ "$require" = 1 ]; then
        fail "$* (this job requires the MLIR toolchain)"
    fi
    echo "SKIP: $*"
    exit 0
}

skip_gpu() {
    if [ "$require_gpu" = 1 ]; then
        fail "$* (this job requires a CUDA device)"
    fi
    echo "SKIP: $*"
    exit 0
}

command -v mlir-opt >/dev/null 2>&1 || skip "mlir-opt is not on PATH"
command -v llc >/dev/null 2>&1 || skip "llc is not on PATH"

# A device is required, not just a driver: `cuInit` succeeds on a machine
# whose driver is installed but whose GPU is absent, and the launch would
# then fail with a driver error rather than a SKIP.
if ! ls /dev/nvidia[0-9]* >/dev/null 2>&1; then
    skip_gpu "no /dev/nvidia* device node"
fi
# `nix develop` does not always inherit the system PATH, so the NixOS and
# distro locations are probed after `command -v`.
smi=""
for candidate in "$(command -v nvidia-smi 2>/dev/null || true)" \
    /run/current-system/sw/bin/nvidia-smi /usr/bin/nvidia-smi; do
    if [ -n "$candidate" ] && [ -x "$candidate" ]; then
        smi="$candidate"
        break
    fi
done
if [ -z "$smi" ]; then
    if [ -n "${MONAD_GPU_CHIP:-}" ]; then
        # An explicit chip is enough: the caller has decided which device
        # this run targets.
        chip="$MONAD_GPU_CHIP"
        echo "device: chip $chip (nvidia-smi unavailable)"
    else
        skip_gpu "nvidia-smi is not on PATH and MONAD_GPU_CHIP is unset"
    fi
else
    cap=$("$smi" --query-gpu=compute_cap --format=csv,noheader 2>/dev/null \
        | head -n 1 | tr -d ' .' || true)
    if [ -z "$cap" ]; then
        skip_gpu "nvidia-smi did not report a compute capability"
    fi
    chip="sm_$cap"
    echo "device: $("$smi" --query-gpu=name --format=csv,noheader | head -n 1) ($chip)"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

log="$tmp/build.log"
if ! MONAD_GPU_CHIP="$chip" "$monad" build motes/kernel_gpu_example \
    --no-cache --no-kernel-cache -v --target-dir "$tmp/target" \
    -o "$tmp/gpu_example" >"$log" 2>&1; then
    cat "$log"
    fail "building motes/kernel_gpu_example with MONAD_GPU_CHIP=$chip failed"
fi

# Non-vacuity: both kernels must have gone through the GPU path, and no
# kernel may have fallen back to the CPU object or the ordinary body.
grep -Fq "  kernel: main::saxpy" "$log" || { cat "$log"; fail "saxpy was not compiled"; }
grep -Fq "  kernel: main::matmul" "$log" || { cat "$log"; fail "matmul was not compiled"; }
if grep -Fq "compiles as its ordinary body" "$log"; then
    cat "$log"
    fail "a kernel fell back to its ordinary body"
fi
if grep -Fq "uses the CPU kernel object" "$log"; then
    cat "$log"
    fail "a kernel fell back to the CPU kernel object"
fi

# The artifacts: the wrapper object is the one that calls the shim, and the
# lowered module must carry PTX for the device's own chip.
wrapper="$tmp/target/debug/kernels/main__saxpy.ll"
lowered="$tmp/target/debug/kernels/main__saxpy.llvm.mlir"
[ -f "$wrapper" ] || fail "no launch wrapper at $wrapper"
[ -f "$lowered" ] || fail "no lowered module at $lowered"
grep -Fq '@monad_cuda_launch' "$wrapper" || fail "the wrapper does not call the shim"
grep -Fq '@"main::saxpy"' "$wrapper" || fail "the wrapper does not define the kernel symbol"
grep -Fq ".target $chip" "$lowered" || fail "the PTX was not built for $chip"
grep -Fq 'gpu.binary' "$lowered" || fail "the lowered module carries no gpu.binary"

out=$("$tmp/gpu_example") || {
    echo "$out"
    fail "the GPU binary exited nonzero"
}
echo "$out"
grep -Fq "saxpy ok" <<<"$out" || fail "saxpy did not match the reference"
grep -Fq "matmul ok" <<<"$out" || fail "matmul did not match the reference"

# Proves the shim is what ran, not a silent CPU fallback: a definitive
# MONAD_CUDA_LIB points the loader at one path and no fallbacks.
err_log="$tmp/driver-error.log"
if MONAD_CUDA_LIB=/nonexistent/libcuda.so.1 "$tmp/gpu_example" \
    >/dev/null 2>"$err_log"; then
    fail "the program succeeded with an unusable MONAD_CUDA_LIB"
fi
grep -Fq "cannot load the CUDA driver" "$err_log" \
    || { cat "$err_log"; fail "the shim did not report the missing driver"; }

echo "PASS: device saxpy and matmul match their reference loops ($chip)"
