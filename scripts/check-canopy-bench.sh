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
#   layout       1.1/frame 1.2/frame    (already cheap)
#   raster       68/frame ~26/frame     (caches + the mask as a Buf)
#   upload       0.4/frame 0.5/frame    (already cheap)
#
# The budgets below are roughly 3x the measured "after" values, so they catch a
# REGRESSION (someone dropping a cache, or reintroducing a per-pixel list walk)
# without failing on a slower CI machine. They are not a performance target: a
# frame that meets them is still slow enough to notice, and the plan's remaining
# work -- the scanline coverage accumulator -- is what would move them down.
#
# Usage: scripts/check-canopy-bench.sh [monad-binary]
set -euo pipefail

cd "$(dirname "$0")/.."

# Budgets in milliseconds, for the whole run of each stage (see the bench's
# `iterations` constant: 20 calls per stage except the font parse and the probe).
readonly FONT_BUDGET_MS=1200
readonly LAYOUT_BUDGET_MS=300
readonly WARM_BUDGET_MS=4000
readonly UPLOAD_BUDGET_MS=300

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

if [ "$failed" -ne 0 ]; then
    echo "check-canopy-bench: FAILED -- a stage went over budget" >&2
    exit 1
fi

echo "check-canopy-bench: OK -- every stage within budget."
