#!/usr/bin/env bash
# The Understory demo's gate: run the M1-M5 pipeline over a real page and check it.
#
# `examples/understory_page.mo` is not a fixture -- it parses an HTML document, cascades a
# stylesheet, lays the page out, paints a display list and rasterises it -- and it ASSERTS its own
# pixels (a cream page, a navy-on-blue heading, a cream lead band, a green note band, ink inside
# the heading). So running it is the test: a non-zero exit means a stage did not produce what the
# stylesheet described.
#
# The picture is written to `target/understory-visual/page.ppm` for a human to look at, the same
# `target/<name>-visual/` convention `check-canopy-snapshots.sh` uses. `--png` converts it with
# `scripts/ppm-to-png.py` (stdlib only).
#
# This is a SMOKE gate, not a golden gate: there is no committed PPM to diff against, because the
# demo's value is the assertions rather than the bytes (a golden would pin the rasteriser's
# antialiasing, which is not this engine's contract). `check-canopy-snapshots.sh` is where the
# byte-exact goldens live.
#
# Usage:
#   scripts/check-understory-demo.sh [--png] [monad-binary]
set -euo pipefail

PNG=0
MONAD=""
for arg in "$@"; do
    case "$arg" in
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
    echo "check-understory-demo: no monad binary found; pass one as an argument" >&2
    exit 1
fi

root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"

outdir="target/understory-visual"
mkdir -p "$outdir"

workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT

binary="$workdir/understory_page"
echo "check-understory-demo: building examples/understory_page.mo"
"$MONAD" build examples/understory_page.mo -o "$binary" >/dev/null

echo "check-understory-demo: running the pipeline"
# Run from the repository root so the demo's relative output path lands in `target/`.
if ! "$binary"; then
    echo "check-understory-demo: the demo's pixel assertions FAILED (see above)" >&2
    exit 1
fi

if [ ! -f "$outdir/page.ppm" ]; then
    echo "check-understory-demo: no page.ppm was written" >&2
    exit 1
fi

if [ "$PNG" -eq 1 ]; then
    python3 -I scripts/ppm-to-png.py "$outdir/page.ppm"
fi

echo "check-understory-demo: ok (page at $outdir/page.ppm)"
