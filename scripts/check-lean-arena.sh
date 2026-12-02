#!/usr/bin/env bash
# Replay a Lean4 module's declarations through the Monad kernel.
#
# This is the "arena" gate from plans/library-ideas/lean4-kernel.md: the Lean
# toolchain exports a module's fully elaborated declarations, and the Monad
# kernel re-checks every one. A disagreement means one of the two kernels is
# wrong, which is the entire point of having a second one.
#
# Usage:
#   scripts/check-lean-arena.sh [module...]      # default: Init
#   MODULES="Init Std" scripts/check-lean-arena.sh
#
# Requirements:
#   * a Lean 4 toolchain on PATH (elan's `lean`; `motes/lean/lean/lean-toolchain`
#     pins the version the exporter is written against);
#   * `monad`, to build motes/lean (or set MONAD_HOST_BIN);
#   * about 100 MB of scratch space for Init's export.
#
# Exit status: 0 when every declaration is verified, 1 when the kernel rejects
# one, 2 when the harness itself cannot run (no toolchain, build failed).
#
# Why this is a script and not part of `monad test`: it needs a Lean toolchain
# and downloads nothing, so it cannot be part of the every-commit sweep. It is
# the gate a kernel change is measured against, run deliberately.
set -uo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
mote="$root/motes/lean"
mods="${MODULES:-Init}"
out_dir="${ARENA_OUT:-$(mktemp -d)}"
keep="${ARENA_KEEP:-}"

# shellcheck disable=SC2329  # invoked by the trap below, which shellcheck cannot see
cleanup() {
    if [ -z "$keep" ]; then rm -rf "$out_dir"; fi
}
trap cleanup EXIT

fail() { echo "check-lean-arena: $*" >&2; exit 2; }

command -v lean >/dev/null 2>&1 || fail "no \`lean\` on PATH (try: monadup env, or elan)"
[ -f "$mote/lean/Export.lean" ] || fail "missing $mote/lean/Export.lean"

# Build the kernel binary. `monad build` refuses when a mote has more than one
# target, and this one declares both a lib and a bin, so the binary is named.
binary="$root/target-monad/release/monad-lean"
[ -x "$binary" ] || binary="$root/target-monad/debug/monad-lean"
if [ ! -x "$binary" ]; then
    echo "check-lean-arena: building motes/lean (no binary yet)" >&2
    ( cd "$root" && "${MONAD_HOST_BIN:-monad}" build motes/lean ) || fail "build failed"
fi
[ -x "$binary" ] || fail "no monad-lean binary at $binary"

status=0
for m in $mods; do
    export_file="$out_dir/$m.sexpr"
    echo "check-lean-arena: exporting $m" >&2
    # `--run` compiles nothing; the exporter is interpreted by the toolchain, so
    # `lean-toolchain` in that directory decides the version.
    ( cd "$mote/lean" && lean --run Export.lean "$m" ) > "$export_file" 2> "$out_dir/$m.err" \
        || fail "export of $m failed (see $out_dir/$m.err)"

    decls=$(wc -l < "$export_file")
    bytes=$(wc -c < "$export_file")
    echo "check-lean-arena: $m -> $decls declarations, $bytes bytes" >&2

    # `check` exits 1 on the first rejection and prints it to stderr.
    if ! "$binary" check "$export_file"; then
        echo "check-lean-arena: $m REJECTED" >&2
        status=1
    fi
done

exit $status
