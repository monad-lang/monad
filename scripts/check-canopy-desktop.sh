#!/usr/bin/env bash
# The Phase 5 gate: a Canopy app in a real window, rendered and read back.
#
# `plans/library-ideas/canopy.md` Phase 5's exit criterion. Everything below
# this line has been unit-tested for three phases against a headless frame
# buffer; what has never been shown is that the SAME `Element Msg` tree ends up
# as pixels in a window. This script shows it, on a machine with no display:
#
#   1. build `examples/canopy_counter.mo` (a real app: bundled font, layout,
#      routing, an event loop) with `monad build`;
#   2. run it under `SDL_VIDEO_DRIVER=offscreen`, which brings up an offscreen
#      window with SDL's `opengl` renderer -- measured on this machine, and the
#      reason no X server or compositor is involved;
#   3. read pixels back out of the PRESENTED frame with
#      `SDL_RenderReadPixels` + `SDL_ReadSurfacePixel` and compare them against
#      the colours the app asked for.
#
# Step 3 is the interesting one. A renderer can accept every call and draw
# nothing; the only way to tell that from a correct frame is to look. The
# program therefore exits non-zero when a sampled pixel is not what
# `canopy_raster` was told to paint, so this script's exit status IS the gate.
#
# Usage: scripts/check-canopy-desktop.sh [monad-binary]
#
# Requires SDL3's `pkg-config` (`sdl3`) -- the devshell provides it -- and
# `LD_LIBRARY_PATH` pointing at SDL3's lib when the dynamic loader cannot find
# it. Both are set up in `devenv.nix`/`nix/packages.nix`.
set -euo pipefail

MONAD="${1:-}"
if [ -z "$MONAD" ]; then
    for candidate in target-monad/release/monad target-monad/fmt-build/monad monad; do
        if command -v "$candidate" >/dev/null 2>&1; then MONAD="$candidate"; break; fi
    done
fi
if [ -z "$MONAD" ]; then
    echo "check-canopy-desktop: no monad binary found; pass one as \$1" >&2
    exit 1
fi

if ! pkg-config --exists sdl3; then
    echo "check-canopy-desktop: 'pkg-config --exists sdl3' failed." >&2
    echo "  The gate needs SDL3's dev output; enter the devshell (devenv shell)." >&2
    exit 1
fi

# SDL3's shared library, for the dynamic loader. `pkg-config --variable=libdir`
# is where the `sdl3.pc` says it lives, which is the store path in this repo's
# devshell and `/usr/lib` elsewhere.
SDL3_LIBDIR="$(pkg-config --variable=libdir sdl3)"
export LD_LIBRARY_PATH="$SDL3_LIBDIR${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

# No display. The offscreen driver is what makes this usable in CI.
export SDL_VIDEO_DRIVER=offscreen

workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT

binary="$workdir/canopy_counter"
echo "check-canopy-desktop: building examples/canopy_counter.mo"
"$MONAD" build examples/canopy_counter.mo -o "$binary" >/dev/null

echo "check-canopy-desktop: running under SDL_VIDEO_DRIVER=offscreen"
# CANOPY_QUIT_MS bounds the run: the example's own default is to stay open until
# the window is closed, which is what a person running it wants and what CI
# cannot have. The `timeout` is the backstop -- a windowed program that hangs
# must fail the gate rather than hang CI -- so it sits well beyond the budget.
set +e
output="$(CANOPY_QUIT_MS=10000 timeout 90 "$binary" 2>&1)"
status=$?
set -e

echo "$output"

if [ "$status" -ne 0 ]; then
    echo "check-canopy-desktop: the app exited $status (139 = segfault)" >&2
    exit 1
fi

# The app prints a summary line; require it, so a run that produced no output
# (a silently skipped main) cannot pass.
case "$output" in
    *"stopped by"*) ;;
    *)
        echo "check-canopy-desktop: no summary line; the app did not run to completion" >&2
        exit 1
        ;;
esac

echo "check-canopy-desktop: OK -- a window opened, a frame was presented, and"
echo "                     every sampled pixel matched what was painted."
