#!/usr/bin/env bash
# usage: check-mlir-rocdl.sh [--inventory] [--require] [path/to/monad]
#
# Phase 7 of plans/bootstrapping/mlir-codegen.md: the ROCDL measurement gate.
# NO EMITTER is involved -- this script exists to answer, against the pinned
# MLIR 21.1.8, the questions Phase 7 cannot be designed without:
#
#   1. THE PASS VOCABULARY. `rocdl-attach-target` exists and takes the same
#      `chip=`/`O=` options `nvvm-attach-target` does; `convert-gpu-to-rocdl`
#      exists and takes `use-bare-ptr-memref-call-conv`, the spelling
#      `convert-gpu-to-nvvm` uses. Measured, not assumed: the NVVM/ROCDL
#      pipelines are then structurally the same list, which is what makes
#      Phase 7 a target swap rather than a second backend.
#
#   2. **THE HSACO ROUTE, AND THIS IS THE PHASE'S CENTRAL FINDING.**
#      Phase 4/5's cheapness rests on `gpu-module-to-binary{format=isa}`
#      emitting PTX TEXT, which `cuModuleLoadData` JITs at launch. There is
#      NO such driver-side JIT for AMD: the HSA/HIP loaders take a HSACO ELF
#      code object. So two routes were measured:
#
#        format=bin   -> FAILS. `lld invocation failed` (the pass's in-process
#                        lld invocation does not work in this nixpkgs output);
#                        MLIR then reports "An error happened while serializing
#                        the module". NOT USABLE.
#        format=isa   -> WORKS. AMDGPU assembly text, with the bare-pointer
#                        ABI intact (`.amdhsa_kernarg_size 24` = 3 pointers
#                        for a 3-memref kernel). That text is assembled here by
#                        `llvm-mc --triple=amdgcn-amd-amdhsa -mcpu=<chip>
#                        -filetype=obj` into an AMDGPU ELF relocatable, and
#                        linked by `ld.lld -shared` into a HSACO whose
#                        `.note` section carries the kernel descriptor
#                        (`<kernel>.kd`). Both tools ship in the same pinned
#                        LLVM, so Decision 4 holds: no ROCm toolchain, no
#                        libMLIR, no CUDA-style driver JIT.
#
#      This is a BUILD-TIME route rather than a driver-time one, and that has
#      a consequence the plan records: a PTX kernel's artifact is portable
#      text the driver re-JITs, while a HSACO's is chip-specific machine code
#      fixed at build time. That is a real capability difference, not a detail.
#
#   3. **THE BYTES CANNOT RIDE IN A `String`.** Phase 5 embeds PTX text as an
#      `LLVMGlobal` constant, which works because PTX is ASCII. A HSACO is
#      4128 bytes here of which **2326 are NUL** and 420 are above 0x7F.
#      MEASURED: `String.length (String.from_list [65u8, 0u8, 67u8])` is **1**,
#      so a Monad `String` truncates at the first NUL and a HSACO cannot be
#      carried in one. The route that does work is
#      `llvm-objcopy -I binary -O elf64-x86-64 -B i386:x86-64`, which emits a
#      linkable ELF defining `_binary_<file>_start` / `_end` / `_size`; the
#      shim then reads those symbols. Zero bytes are lost, and the binary
#      stays self-contained the way Phase 5's PTX does.
#
# SKIP semantics match the sibling scripts: no MLIR toolchain prints SKIP and
# exits 0, and `--require` turns that into a failure for the CI job that is
# supposed to have it. `--inventory` prints the measurements and needs no
# fixtures.

set -euo pipefail

inventory_only=false
require=false
monad="monad"
while [ $# -gt 0 ]; do
    case "$1" in
        --inventory) inventory_only=true; shift ;;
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
    echo "SKIP: not a pass -- nothing about ROCDL was verified in this run"
    exit 0
}

command -v mlir-opt >/dev/null 2>&1 || skip "mlir-opt is not on PATH"

# The three tools this phase adds to the chain, all from the pinned LLVM.
missing=""
for tool in llvm-mc ld.lld llvm-objcopy; do
    command -v "$tool" >/dev/null 2>&1 || missing="$missing $tool"
done
[ -z "$missing" ] || skip "missing tool(s):$missing -- rebuild the dev shell (nix/packages.nix pins llvmPackages_21)"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/monad-mlir-rocdl.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

# ── 1. the pass vocabulary ─────────────────────────────────────────────
echo "== the ROCDL pass vocabulary (21.1.8) =="
# Captured to a FILE rather than piped: this script runs under
# `set -o pipefail`, and `mlir-opt --help | grep -q` makes grep exit on the
# first match, close the pipe, and mlir-opt die of SIGPIPE (141) -- so the
# pipeline reports FAILURE on a match it actually found. A file has no such
# interaction, and the help text is read once instead of once per pass.
mlir-opt --help >"$tmp/help.txt" 2>&1 || fail "mlir-opt --help failed"
for pass in rocdl-attach-target convert-gpu-to-rocdl gpu-module-to-binary; do
    grep -qE -- "^[[:space:]]+--$pass([[:space:]]|$)" "$tmp/help.txt" \
        || fail "mlir-opt has no --$pass (Phase 7's whole pipeline depends on it)"
    printf '  %-24s present\n' "$pass"
done
# The bare-pointer option, which is the ABI decision. Asserted by name
# because a rename is an `unknown option` at pipeline construction.
# `convert-gpu-to-rocdl`'s flag is a PLAIN LIST option (`--use-bare-ptr-...`),
# with no `=value` -- unlike `convert-gpu-to-nvvm`'s, which is a bool taking
# `=true`. Asserted separately from the NVVM spelling because getting that
# backwards is an `unknown option` at pipeline construction, and the
# near-miss is exactly what a copy-paste between the two pipelines produces.
grep -A 12 -- '--convert-gpu-to-rocdl' "$tmp/help.txt" \
    | grep -q -- '--use-bare-ptr-memref-call-conv' \
    || fail "convert-gpu-to-rocdl has no --use-bare-ptr-memref-call-conv option"
echo "  bare-ptr option          --use-bare-ptr-memref-call-conv (list flag)"

# ── 2. the pipeline, on a hand-written module ──────────────────────────
#
# A 128-element saxpy over three memrefs -- the same shape Phase 0's NVPTX
# spike used, so the ROCDL result is directly comparable. Three memref
# arguments mean `.amdhsa_kernarg_size 24` (three 8-byte pointers): that
# number IS the bare-pointer ABI assertion, and a descriptor left
# un-collapsed would make it 120.
cat > "$tmp/gpu_saxpy.mlir" <<'MLIR'
module attributes {gpu.container_module} {
  gpu.module @kernels {
    gpu.func @main__saxpy(%dst : memref<128xf32>, %x : memref<128xf32>, %y : memref<128xf32>) kernel {
      %tid = gpu.thread_id x
      %bid = gpu.block_id x
      %bs = arith.constant 128 : index
      %boff = arith.muli %bid, %bs : index
      %gid = arith.addi %boff, %tid : index
      %n = arith.constant 128 : index
      %inb = arith.cmpi ult, %gid, %n : index
      scf.if %inb {
        %vx = memref.load %x[%gid] : memref<128xf32>
        %vy = memref.load %y[%gid] : memref<128xf32>
        %a = arith.constant 2.000000e+00 : f32
        %ax = arith.mulf %a, %vx : f32
        %s = arith.addf %ax, %vy : f32
        memref.store %s, %dst[%gid] : memref<128xf32>
      }
      gpu.return
    }
  }
}
MLIR

# Byte-identical to `mlir/src/pipeline.mo`'s `rocdl_pipeline_string` at
# `MlirTarget.golden_rocdl`/`O=3`, which `test_rocdl_pipeline_string_is_pinned`
# holds. The order is the NVVM pipeline's (`pipeline.mo`'s comment records
# why each step is where it is); only the attach and the device conversion
# change.
pipeline='builtin.module(gpu-kernel-outlining,convert-scf-to-cf,convert-arith-to-llvm,rocdl-attach-target{chip=gfx1100 O=3},gpu.module(convert-gpu-to-rocdl{use-bare-ptr-memref-call-conv},reconcile-unrealized-casts),gpu-module-to-binary{format=isa},gpu-to-llvm{use-bare-pointers-for-host=true use-bare-pointers-for-kernels=true},convert-func-to-llvm{use-bare-ptr-memref-call-conv=1},expand-strided-metadata,finalize-memref-to-llvm,reconcile-unrealized-casts)'

echo "== mlir-opt --verify-each (ROCDL) =="
mlir-opt --verify-each "--pass-pipeline=$pipeline" "$tmp/gpu_saxpy.mlir" -o "$tmp/lowered.mlir" \
    || fail "mlir-opt rejected the module through the ROCDL pipeline"
[ -s "$tmp/lowered.mlir" ] || fail "mlir-opt produced no output"

# The round-trip half of Decision 2's drift defence, same as the CPU path.
mlir-opt "$tmp/lowered.mlir" -o "$tmp/lowered.rt.mlir"
cmp -s "$tmp/lowered.mlir" "$tmp/lowered.rt.mlir" \
    || fail "the ROCDL-lowered module does not round-trip byte-identically"
echo "  round-trip               byte-identical"

grep -Fq 'gpu.binary @kernels' "$tmp/lowered.mlir" \
    || fail "no gpu.binary in the lowered module"
# The host half rebuilds no memref descriptor -- Decision 3's ABI, same as NVVM.
if grep -Fq 'llvm.insertvalue' "$tmp/lowered.mlir"; then
    fail "the lowered host rebuilds a memref descriptor (expand-strided-metadata/finalize-memref-to-llvm missing)"
fi
echo "  host ABI                 bare pointers, no descriptor rebuild"

# ── 3. format=bin is NOT usable, and the script records why ────────────
#
# Measured, and it is the finding that shapes the phase: the in-process lld
# invocation inside `gpu-module-to-binary{format=bin}` fails in this nixpkgs
# output. Asserting it FAILS is deliberate -- if a future nixpkgs fixes it,
# this check goes red and the plan's build-time route is worth revisiting.
echo "== gpu-module-to-binary{format=bin} (expected to FAIL) =="
bin_pipeline="${pipeline/format=isa/format=bin}"
if mlir-opt "--pass-pipeline=$bin_pipeline" "$tmp/gpu_saxpy.mlir" -o "$tmp/bin.mlir" 2>"$tmp/bin.log"; then
    fail "format=bin now SUCCEEDS -- Phase 7's llvm-mc/ld.lld route can be simplified; revisit the plan"
fi
grep -qi 'lld invocation failed\|serializing the module' "$tmp/bin.log" \
    || fail "format=bin failed for an unexpected reason: $(cat "$tmp/bin.log")"
echo "  format=bin               fails (lld invocation), as recorded"

# ── 4. format=isa -> llvm-mc -> ld.lld: the route that works ───────────
echo "== format=isa -> llvm-mc -> ld.lld (the HSACO route) =="
# The assembly lives in `assembly = "…"` with MLIR's `\XX` escapes. Decoding
# it here mirrors `mlir/src/assembly.mo`'s `extract_assembly`, which is what
# the compiler uses -- two implementations of one decode, held together by
# this script and that module's tests agreeing on the same bytes.
python3 - "$tmp/lowered.mlir" > "$tmp/kernel.s" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
i = text.index('assembly = "') + len('assembly = "')
j = text.index('"', i)
s = text[i:j]
out = bytearray()
k = 0
while k < len(s):
    if s[k] == '\\' and k + 2 < len(s) and re.match(r'[0-9A-Fa-f]{2}', s[k+1:k+3]):
        out.append(int(s[k+1:k+3], 16)); k += 3
    else:
        out.append(ord(s[k])); k += 1
sys.stdout.buffer.write(bytes(out))
PY
[ -s "$tmp/kernel.s" ] || fail "the gpu.binary carried no assembly"

grep -Fq '.amdgcn_target "amdgcn-amd-amdhsa--gfx1100"' "$tmp/kernel.s" \
    || fail "the assembly does not target amdgcn-amd-amdhsa--gfx1100"
grep -Fq '.globl	main__saxpy' "$tmp/kernel.s" \
    || fail "the assembly has no main__saxpy entry point"
grep -Fq '.amdhsa_kernel main__saxpy' "$tmp/kernel.s" \
    || fail "the assembly carries no kernel descriptor"
# THE ABI assertion, in the number the assembler will emit: three memref
# arguments collapse to three bare pointers, so 24 bytes of kernarg. A
# descriptor left un-collapsed would be 120.
grep -Fq '.amdhsa_kernarg_size 24' "$tmp/kernel.s" \
    || fail "the kernarg size is not 24 -- the bare-pointer ABI did not apply:
$(grep 'amdhsa_kernarg_size' "$tmp/kernel.s" || echo '(none)')"
echo "  bare-pointer ABI         .amdhsa_kernarg_size 24 (3 pointers)"

llvm-mc --triple=amdgcn-amd-amdhsa -mcpu=gfx1100 -filetype=obj \
    "$tmp/kernel.s" -o "$tmp/kernel.o" \
    || fail "llvm-mc could not assemble the AMDGPU text"
llvm-nm "$tmp/kernel.o" 2>/dev/null | grep -q ' T main__saxpy' \
    || fail "llvm-mc's object has no main__saxpy text symbol"
echo "  llvm-mc                  AMDGPU ELF relocatable, main__saxpy defined"

ld.lld -shared "$tmp/kernel.o" -o "$tmp/kernel.hsaco" \
    || fail "ld.lld could not link the HSACO"
# The HSA metadata note is what a loader reads to find the kernel's
# descriptor; without it the code object loads and no kernel is discoverable.
llvm-objdump -h "$tmp/kernel.hsaco" 2>/dev/null | grep -q '\.note' \
    || fail "the HSACO carries no .note (HSA metadata) section"
llvm-nm "$tmp/kernel.hsaco" 2>/dev/null | grep -q 'main__saxpy.kd' \
    || fail "the HSACO carries no kernel descriptor symbol"
echo "  ld.lld                   HSACO with .note and main__saxpy.kd"

# ── 5. the bytes: a String cannot hold them, an object can ─────────────
echo "== embedding the HSACO bytes =="
hsaco_bytes=$(wc -c < "$tmp/kernel.hsaco")
nul_bytes=$(tr -dc '\000' < "$tmp/kernel.hsaco" | wc -c)
printf '  hsaco                    %s bytes, %s of them NUL\n' "$hsaco_bytes" "$nul_bytes"
[ "$nul_bytes" -gt 0 ] || fail "the HSACO unexpectedly has no NUL bytes; the String route may be viable after all"

# The negative half: a Monad String truncates at the first NUL, so the
# String route is impossible rather than merely awkward. Kept as a live
# check because it is the fact the design rests on.
cat > "$tmp/nul.mo" <<'MO'
open IO {println}
def main : IO Unit := do {
    println (I64.to_string (String.length (String.from_list [65u8, 0u8, 67u8])))
}
MO
if command -v "$monad" >/dev/null 2>&1; then
    got=$("$monad" run "$tmp/nul.mo" 2>/dev/null | tail -1)
    case "$got" in
        1) ;;
        *) fail "String.from_list [65,0,67] has length '$got', expected 1 -- if a String can now hold a NUL, the objcopy route can be simplified" ;;
    esac
    echo "  Monad String             truncates at NUL (length 1), as recorded"
fi

# The positive half: objcopy turns the blob into a linkable object whose
# `_binary_*_start` / `_end` / `_size` symbols the shim reads.
llvm-objcopy -I binary -O elf64-x86-64 -B i386:x86-64 \
    "$tmp/kernel.hsaco" "$tmp/kernel_blob.o" \
    || fail "llvm-objcopy could not turn the HSACO into a linkable object"
# objcopy derives the symbol from the BASENAME with `.` and `-` folded to
# `_`, so `kernel.hsaco` gives `_binary_kernel_hsaco_*` only when the file is
# exactly that name -- the temp dir prefix is stripped, the extension is not.
# Read what objcopy actually emitted rather than hard-coding a guess.
blob_syms=$(llvm-nm "$tmp/kernel_blob.o" 2>/dev/null | awk '{print $NF}')
for suffix in _start _end _size; do
    printf '%s\n' "$blob_syms" | grep -q "_binary_.*${suffix}\$" \
        || fail "the blob object has no _binary_*${suffix} symbol (got: $(printf '%s ' "$blob_syms"))"
done
# And the size symbol carries the byte count, which is what the shim passes
# as the code object's length.
blob_size_sym=$(printf '%s\n' "$blob_syms" | grep '_binary_.*_size$' | head -1)
blob_size=$(llvm-nm "$tmp/kernel_blob.o" 2>/dev/null | grep " ${blob_size_sym}\$" | awk '{print $1}')
# objcopy emits the size as an absolute symbol whose VALUE is the length.
blob_size_dec=$(printf '%d' "0x$blob_size" 2>/dev/null || echo 0)
[ "$blob_size_dec" = "$hsaco_bytes" ] \
    || fail "$blob_size_sym is $blob_size_dec, expected the HSACO's $hsaco_bytes bytes"
echo "  llvm-objcopy             _binary_*_start/_end/_size, size = $blob_size_dec"

if $inventory_only; then
    echo "ok: ROCDL inventory (route: format=isa -> llvm-mc -> ld.lld -> objcopy)"
    exit 0
fi

echo "ok: ROCDL measurement gate passed (no ROCm toolchain, no GPU)"
