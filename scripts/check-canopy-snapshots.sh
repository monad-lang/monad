#!/usr/bin/env bash
# The visual gate: render deterministic Canopy scenes and compare them with the
# committed PPM goldens, or rewrite the goldens with `--write`.
#
# Why PPM and not PNG: a golden must be the renderer's bytes with no encoder in
# between, so a diff names the exact pixels that changed. `--png` additionally
# converts the frames for a human (or an agent) to look at, with
# `scripts/ppm-to-png.py` (stdlib only).
#
# The goldens live in Git LFS (see `.gitattributes`), so a clone without LFS
# holds pointer files. `--check` names that case instead of reporting a byte
# mismatch; run `git lfs pull` first.
#
# Usage:
#   scripts/check-canopy-snapshots.sh [--write|--check] [--png] [monad-binary]
#
# `--write` copies `target/canopy-visual/*.ppm` into `fixtures/canopy/`.
# `--check` (default) compares them byte for byte and exits 1 on any mismatch.
set -euo pipefail

WRITE=0
PNG=0
MONAD=""
for arg in "$@"; do
    case "$arg" in
        --write) WRITE=1 ;;
        --check) WRITE=0 ;;
        --png) PNG=1 ;;
        *) MONAD="$arg" ;;
    esac
done

if [ -z "$MONAD" ]; then
    for candidate in target-monad/release/monad target-monad/fmt-build/monad monad; do
        if command -v "$candidate" >/dev/null 2>&1; then MONAD="$candidate"; break; fi
    done
fi
if [ -z "$MONAD" ]; then
    echo "check-canopy-snapshots: no monad binary found; pass one as an argument" >&2
    exit 1
fi

root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"

outdir="target/canopy-visual"
goldendir="fixtures/canopy"
mkdir -p "$outdir"

workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT

binary="$workdir/canopy_snapshots"
echo "check-canopy-snapshots: building examples/canopy_snapshots.mo"
"$MONAD" build examples/canopy_snapshots.mo -o "$binary" >/dev/null

echo "check-canopy-snapshots: rendering"
"$binary"

if [ "$PNG" -eq 1 ]; then
    python3 -I scripts/ppm-to-png.py "$outdir"/*.ppm
fi

if [ "$WRITE" -eq 1 ]; then
    mkdir -p "$goldendir"
    cp "$outdir"/*.ppm "$goldendir"/
    echo "check-canopy-snapshots: wrote $(find "$outdir" -maxdepth 1 -name '*.ppm' | wc -l) goldens to $goldendir"
    exit 0
fi

if [ ! -d "$goldendir" ]; then
    echo "check-canopy-snapshots: no goldens at $goldendir; run with --write" >&2
    exit 1
fi

status=0
for golden in "$goldendir"/*.ppm; do
    name="$(basename "$golden")"
    actual="$outdir/$name"
    if [ ! -f "$actual" ]; then
        echo "FAIL $name (not rendered)" >&2
        status=1
    elif [ "$(head -c 43 "$golden" 2>/dev/null || true)" = "version https://git-lfs.github.com/spec/v1" ]; then
        echo "FAIL $name (un-smudged Git LFS pointer; run 'git lfs pull')" >&2
        status=1
    elif ! cmp -s "$golden" "$actual"; then
        bytes="$(cmp -l "$golden" "$actual" 2>/dev/null | wc -l)"
        echo "FAIL $name ($bytes byte(s) differ)" >&2
        status=1
    else
        echo "ok   $name"
    fi
done

if [ "$status" -ne 0 ]; then
    echo "check-canopy-snapshots: golden mismatch; inspect $outdir and update only" >&2
    echo "  the scenes whose pixels changed for a REASON, then run --write." >&2
fi
exit "$status"
