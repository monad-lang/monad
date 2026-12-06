#!/usr/bin/env bash
# The Phase 21 gate: does HarfBuzz actually shape, and does `canopy_shape` expose it?
#
# `plans/library-ideas/canopy.md` recorded HarfBuzz as "needs an FFI dependency"
# for four phases and left it unbuilt. Phase 19 finally TESTED that claim and found
# it false -- the library links and runs; it was only unpackaged. This gate is the
# packaging's proof.
#
# What it asserts, in the order the failures would otherwise hide each other:
#
#   1. `pkg-config --exists harfbuzz` -- the dev output is on the search path, so
#      `[link] pkg-config = ["harfbuzz"]` resolves a `-L` and the build can link.
#   2. The shaping suite passes (23 rows). Those rows are NOT self-referential:
#      every expected number came from `hb-shape` on the checked-in fixture font,
#      so a binding bug cannot make them agree with themselves.
#   3. The DIFFERENTIAL: the same strings, shaped through `canopy_text` and through
#      `canopy_shape`, come back DIFFERENT -- and different in the specific way
#      that matters (one glyph where `canopy_text` gives two). This is the step the
#      suite alone cannot make, because a suite can pass while both shapers are
#      broken in the same direction.
#
# Step 3 is why this script exists separately. A gate that only ran the suite could
# be satisfied by an implementation that never called HarfBuzz and re-implemented
# `canopy_text`'s walk; the differential makes that impossible, because it asserts
# an INEQUALITY.
#
# Usage: scripts/check-canopy-shape.sh [path-to-monad]
set -euo pipefail

MONAD="${1:-${MONAD_HOST_BIN:-monad}}"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if ! command -v "$MONAD" >/dev/null 2>&1; then
    echo "check-canopy-shape: no '$MONAD' binary; pass one as \$1" >&2
    exit 1
fi

echo "== 1. HarfBuzz on the pkg-config search path"
if ! pkg-config --exists harfbuzz; then
    echo "check-canopy-shape: 'pkg-config --exists harfbuzz' failed." >&2
    echo "  The gate needs HarfBuzz's dev output; enter the devshell (devenv shell)." >&2
    exit 1
fi
echo "   harfbuzz $(pkg-config --modversion harfbuzz)"

# The library itself, for the dynamic loader. `pkg-config --variable=libdir` is
# where harfbuzz.pc says it lives; the build passes the `-L` for LINKING but the
# loader needs the directory too.
HB_LIBDIR="$(pkg-config --variable=libdir harfbuzz)"
if [ -n "$HB_LIBDIR" ]; then
    export LD_LIBRARY_PATH="${HB_LIBDIR}${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
fi

echo "== 2. the shaping suite (goldens from hb-shape, not from this code)"
# The suite is the compile step too: `monad test` builds the mote, so a broken
# `[link]` shows up here as a link error rather than as a runtime surprise.
if ! "$MONAD" test motes/canopy_shape/src/tests/shape_tests.mo 2>&1 | tee /tmp/canopy-shape-suite.log | tail -5; then
    echo "check-canopy-shape: FAILED -- the shaping suite did not pass" >&2
    exit 1
fi
if ! grep -qE "^.*23/23 tests passed" /tmp/canopy-shape-suite.log; then
    echo "check-canopy-shape: FAILED -- expected 23 passing rows, got:" >&2
    grep -E "tests passed" /tmp/canopy-shape-suite.log >&2 || true
    exit 1
fi
echo "   23/23"

echo "== 3. the differential: canopy_shape must DISAGREE with canopy_text"
# `fixtures/canopy_shaping/differential.mo` shapes "fi" and "AVATAR" through BOTH
# shapers and prints the two glyph counts. The script asserts they DIFFER, in the
# direction that means a ligature was applied.
out="$(mktemp -d)"
trap 'rm -rf "$out" /tmp/canopy-shape-suite.log' EXIT

"$MONAD" build fixtures/canopy_shaping/differential.mo -o "$out/differential"
log="$out/differential.log"
"$out/differential" >"$log" 2>&1 || true

# Fail CLOSED, on a printed verdict: there is no `IO.exit` in the stdlib, so the
# process status cannot carry the answer -- the same trap `check-canopy-windows.sh`
# documents from its own first version, which printed "ok" over a probe that had
# printed FAIL.
if ! grep -q "canopy-shape: PASS" "$log"; then
    echo "check-canopy-shape: FAILED" >&2
    grep "canopy-shape:" "$log" >&2 || echo "  the differential printed no verdict at all" >&2
    exit 1
fi

grep "canopy-shape:" "$log" | sed 's/^/   /'
echo "check-canopy-shape: ok -- HarfBuzz shapes, and it disagrees with canopy_text where it must"
