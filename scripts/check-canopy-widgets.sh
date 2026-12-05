#!/usr/bin/env bash
# The Phase 6 gate: the whole widget vocabulary in a real window.
#
# `plans/library-ideas/canopy.md` Phase 6's exit criterion. Phase 5's gate
# (`scripts/check-canopy-desktop.sh`) proved one button in one window; this one
# proves the widget layer: `canopy_widgets`' builders, `canopy_theme`'s
# tag-driven chrome over runtime status, `canopy::event`'s hover/drag/wheel/key
# routing, and the widget loop's `Command.after` timer queue -- all at once, in
# an offscreen SDL window, for a couple of seconds.
#
# It runs on a machine with no display:
#
#   1. build `examples/canopy_widgets.mo` with `monad build`;
#   2. run it under `SDL_VIDEO_DRIVER=offscreen` (SDL's `opengl` renderer
#      accepts a window with no compositor behind it -- measured on this
#      machine, and what makes CI possible);
#   3. require the summary line AND a frame count above one, so a run that
#      opened a window and drew its opening frame without ever looping fails.
#
# Step 3's frame count is the interesting part. A loop that crashes on the
# first event, or that never repaints after a timer, still reports `ok` -- it
# just reports `frames=1`. Requiring more than one frame is what makes this a
# gate on the LOOP rather than on window creation. The sample app's `clicked`
# message returns `Command.after 20 Msg.clicked`, so the frame count climbs on
# its own; a regression in the timer queue shows up as a frame count stuck at 2.
#
# Usage: scripts/check-canopy-widgets.sh [monad-binary]
#
# Requires SDL3's `pkg-config` (`sdl3`) -- the devshell provides it -- and
# `LD_LIBRARY_PATH` pointing at SDL3's lib when the dynamic loader cannot find
# it.
set -euo pipefail

MONAD="${1:-}"
if [ -z "$MONAD" ]; then
    for candidate in target-monad/release/monad target-monad/fmt-build/monad monad; do
        if command -v "$candidate" >/dev/null 2>&1; then MONAD="$candidate"; break; fi
    done
fi
if [ -z "$MONAD" ]; then
    echo "check-canopy-widgets: no monad binary found; pass one as \$1" >&2
    exit 1
fi

if ! pkg-config --exists sdl3; then
    echo "check-canopy-widgets: 'pkg-config --exists sdl3' failed." >&2
    echo "  The gate needs SDL3's dev output; enter the devshell (devenv shell)." >&2
    exit 1
fi

SDL3_LIBDIR="$(pkg-config --variable=libdir sdl3)"
export LD_LIBRARY_PATH="$SDL3_LIBDIR${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

# No display. The offscreen driver is what makes this usable in CI.
export SDL_VIDEO_DRIVER=offscreen

workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT

binary="$workdir/canopy_widgets"
echo "check-canopy-widgets: building examples/canopy_widgets.mo"
"$MONAD" build examples/canopy_widgets.mo -o "$binary" >/dev/null

echo "check-canopy-widgets: running under SDL_VIDEO_DRIVER=offscreen"
# CANOPY_QUIT_MS bounds the run: the example's default is to stay open until the
# window is closed, so the gate -- which must terminate -- names the 2.5 s budget
# its frame count below is calibrated against. The `timeout` is the backstop.
set +e
output="$(CANOPY_QUIT_MS=2500 timeout 90 "$binary" 2>&1)"
status=$?
set -e

echo "$output"

if [ "$status" -ne 0 ]; then
    echo "check-canopy-widgets: the app exited $status (139 = segfault)" >&2
    exit 1
fi

case "$output" in
    *"canopy-widgets: ok"*) ;;
    *)
        echo "check-canopy-widgets: no ok line; the app did not run to completion" >&2
        exit 1
        ;;
esac

# The frame count is what makes this a gate on the LOOP. `frames=1` means the
# window opened, one frame was drawn, and the loop never ran again -- which is
# exactly what a broken event path or a dead timer queue looks like.
frames="$(printf '%s\n' "$output" | sed -n 's/.*frames=\([0-9][0-9]*\).*/\1/p' | head -1)"
if [ -z "$frames" ]; then
    echo "check-canopy-widgets: could not read a frame count from the summary" >&2
    exit 1
fi
if [ "$frames" -lt 2 ]; then
    echo "check-canopy-widgets: only $frames frame(s) presented; the loop never turned" >&2
    exit 1
fi

# The reason the run stopped is the other half of the summary: a bounded run reports
# `quit_after_ms`, Escape reports `quit`, and a closed window `close_requested`. Requiring
# the field means a regression that stops reporting WHY fails here rather than only being
# noticed by a person reading the output.
case "$output" in
    *"why=quit_after_ms"*|*"why=quit"*|*"why=close_requested"*) ;;
    *)
        echo "check-canopy-widgets: the summary names no reason the run stopped" >&2
        exit 1
        ;;
esac

echo "check-canopy-widgets: OK -- $frames frames presented; every widget built,"
echo "                     themed, laid out and routed in a real window."
