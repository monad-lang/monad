#!/usr/bin/env bash
# The performance gate: a frame's cost, measured, with a budget.
#
# `plans/library-ideas/canopy.md`'s performance phase. "Make canopy faster" is not
# a claim anyone can check, so this runs `examples/canopy_bench.mo` -- which times
# each stage of one 720x560 frame and prints the milliseconds -- and fails when a
# stage goes over budget.
#
# ## What the numbers meant when this was written
#
# Machine: this workstation, `--release`, `SDL_VIDEO_DRIVER=offscreen`.
#
#   stage        before    after
#   font parse   300/call  ~265 total   (parsed once per process now)
#   layout       1.1/frame 1.4/frame    (already cheap)
#   raster       68/frame ~26/frame     (caches + the mask as a Buf)
#   upload       0.4/frame 0.5/frame    (already cheap)
#
# The budgets below are roughly 3x the measured values, so they catch a
# REGRESSION (someone dropping a cache, or reintroducing a per-pixel list walk)
# without failing on a slower CI machine. They are not a performance target.
#
# ## Why there are two frames in the report
#
# `raster_ms` and `warm_ms` are both 20-call totals but they do not measure the same
# thing: `time_raster_go` threads the glyph cache between iterations, so it is ONE
# cold frame plus NINETEEN warm ones, while `warm_ms` reuses the first pass's caches
# and is twenty warm frames. Reading either as "a frame costs N/20 ms" is wrong.
#
# The attributed stages make the split explicit, and that split is the whole point:
#
#   cold frame  = mask1_ms + shape_ms   (one rasterization of each DISTINCT glyph)
#   warm frame  = blit_ms / iterations  (cached masks, no shaping, no coverage at all)
#
# A WARM frame never calls `coverage.pixel_coverage`. Only a COLD one does, and a cold
# frame is what an app pays when its text changes -- a counter, a clock, a keystroke.
# So `mask1_ms` is the coverage integrator's cost and `blit_ms` is the composite that a
# redrawing window pays instead. Both get a budget, because a regression in either is
# invisible in the other.
#
# ## What moved, and what is left
#
# Phase 12 halved the COLD frame (238 -> 123 ms) by clipping each contour row once
# instead of four times per pixel. Phase 13 took the WARM frame from 33.5 to 4.4 ms by
# moving the glyph composite into a native (`Buf.blend_mask`): the per-pixel loop was
# interpreter overhead, not arithmetic, which is why the arithmetic did not change and
# the goldens stayed byte-identical.
#
# So the remaining cost is now the COLD frame's coverage walk (`mask1_ms`), which runs
# when text CHANGES. The next lever there is the active-edge span accumulator, which
# walks each edge once per row instead of re-clipping every contour against each pixel.
#
# Usage: scripts/check-canopy-bench.sh [monad-binary]
set -euo pipefail

cd "$(dirname "$0")/.."

# Budgets in milliseconds, for the whole run of each stage (see the bench's
# `iterations` constant: 20 calls per stage except the font parse and the probe).
readonly FONT_BUDGET_MS=1200
readonly LAYOUT_BUDGET_MS=300
readonly WARM_BUDGET_MS=1000
readonly UPLOAD_BUDGET_MS=300
# The attributed stages (see the note above). `MASK1` is a single cold pass and is
# the coverage integrator; `BLIT` is twenty warm passes and is the per-pixel composite.
#
# `WARM` fell from 4000 to 1000 when the blit became one `Buf.blend_mask` native call
# per glyph instead of a Monad loop per pixel -- measured 671 ms -> 88 ms for the same
# 20 frames (33.5 -> 4.4 ms per warm frame), with all ten goldens byte-identical.
# Keeping the old budget would have let a 7x regression through, which is the failure
# mode a budget exists to prevent; 1000 is still ~11x the measured value, so a slower
# CI machine has room.
# `MASK1` is the cold frame's coverage stage. Phase 14 took it 131 -> 92 ms by flattening
# a glyph's outline ONCE for both the rings and the bounds (it had been doing it twice,
# discarding one result), and Phase 15 took it to 97 by skipping the contours a row cannot
# reach -- with the extents HOISTED per glyph, because the per-row form measures 14%
# SLOWER. 400 is ~4x the measured value.
readonly MASK1_BUDGET_MS=400
readonly BLIT_BUDGET_MS=400
readonly SHAPE_BUDGET_MS=300
readonly CLIP_BUDGET_MS=600
readonly LOOKUP_BUDGET_MS=600

MONAD="${1:-}"
if [ -z "$MONAD" ]; then
    for candidate in "${MONAD_BIN:-}" monad target/monad-nightly/bin/monad; do
        if [ -n "$candidate" ] && [ -x "$candidate" ]; then
            MONAD="$candidate"
            break
        fi
        if command -v "$candidate" >/dev/null 2>&1; then
            MONAD="$(command -v "$candidate")"
            break
        fi
    done
fi
if [ -z "$MONAD" ]; then
    echo "check-canopy-bench: no monad binary found; pass one as \$1" >&2
    exit 1
fi

if ! pkg-config --exists sdl3; then
    echo "check-canopy-bench: 'pkg-config --exists sdl3' failed." >&2
    echo "                   install SDL3 or run inside the devenv shell." >&2
    exit 1
fi

workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT

binary="$workdir/canopy_bench"
echo "check-canopy-bench: building examples/canopy_bench.mo"
"$MONAD" build examples/canopy_bench.mo -o "$binary" >/dev/null

echo "check-canopy-bench: running under SDL_VIDEO_DRIVER=offscreen"
set +e
output="$(SDL_VIDEO_DRIVER=offscreen timeout 300 "$binary" 2>&1)"
status=$?
set -e
echo "$output"

if [ "$status" -ne 0 ]; then
    echo "check-canopy-bench: the benchmark exited $status" >&2
    exit 1
fi

case "$output" in
    *"canopy-bench: done"*) ;;
    *)
        echo "check-canopy-bench: the benchmark did not finish" >&2
        exit 1
        ;;
esac

# Pull `canopy-bench: <name>_ms = <number>` out of the report.
#
# Matched by FIELD, not by substring. The report line is
# `canopy-bench: metrics_ms =266 (1 call)` -- a space before the `=`, none after,
# because the bench's `line` helper concatenates `label` and `value` directly. A
# pattern written as `" = "` therefore never matches, and `grep -o` on this machine
# answers nothing for a pattern `grep -c` finds in the same file. Splitting on
# whitespace and comparing field 2 is exact and needs no escaping.
value_of() {
    printf '%s\n' "$output" \
        | awk -v field="$1_ms" '$2 == field { sub("=", "", $3); print $3; exit }'
}

failed=0
check() {
    local name="$1" budget="$2" got
    got="$(value_of "$name")"
    if [ -z "$got" ]; then
        echo "check-canopy-bench: no '$name' line in the report" >&2
        failed=1
        return
    fi
    if [ "$got" -gt "$budget" ]; then
        echo "check-canopy-bench: ${name} took ${got}ms, budget ${budget}ms" >&2
        failed=1
    else
        echo "check-canopy-bench: ${name} ${got}ms (budget ${budget}ms)"
    fi
}

check metrics "$FONT_BUDGET_MS"
check layout "$LAYOUT_BUDGET_MS"
check warm "$WARM_BUDGET_MS"
check upload "$UPLOAD_BUDGET_MS"
check mask1 "$MASK1_BUDGET_MS"
check blit "$BLIT_BUDGET_MS"
check shape "$SHAPE_BUDGET_MS"
check clip "$CLIP_BUDGET_MS"
check lookup "$LOOKUP_BUDGET_MS"

if [ "$failed" -ne 0 ]; then
    echo "check-canopy-bench: FAILED -- a stage went over budget" >&2
    exit 1
fi

echo "check-canopy-bench: OK -- every stage within budget."
