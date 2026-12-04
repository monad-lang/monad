#!/usr/bin/env bash
# The resize gate: a window's texture, frame buffer and layout all follow it.
#
# `plans/library-ideas/canopy.md`'s resize phase. The other three gates all
# assert something about a frame drawn at the size the window was CREATED at,
# which is precisely the size that used to be the only one that worked:
#
#   * `sdl3` decoded `WINDOW_RESIZED`, `canopy_desktop`'s shell translated it to
#     `canopy::Event.resized`, and `canopy::event` dropped it in a catch-all --
#     so no loop ever saw a resize;
#   * `sdl3::Window.width`/`height` held the CREATE-time size, so even a loop
#     that handled the event would have laid the tree out at the old extent;
#   * the streaming texture was built once, at the LOGICAL size, and never
#     rebuilt -- so a shrunk window drew the top-left corner of an old frame and
#     a grown one left the new band untouched.
#
# Everything here is driven under `SDL_VIDEO_DRIVER=offscreen`, so it needs no
# display. The example (`examples/canopy_resize.mo`) does the asserting and
# exits non-zero on a mismatch; this script only has to build it, run it, and
# insist on the OK line -- a run that produced no output must not pass.
#
# Usage: scripts/check-canopy-resize.sh [monad-binary]
set -euo pipefail

cd "$(dirname "$0")/.."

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
    echo "check-canopy-resize: no monad binary found; pass one as \$1" >&2
    exit 1
fi

if ! pkg-config --exists sdl3; then
    echo "check-canopy-resize: 'pkg-config --exists sdl3' failed." >&2
    echo "                    install SDL3 or run inside the devenv shell." >&2
    exit 1
fi

workdir="$(mktemp -d)"
trap 'rm -rf "$workdir"' EXIT

binary="$workdir/canopy_resize"
echo "check-canopy-resize: building examples/canopy_resize.mo"
"$MONAD" build examples/canopy_resize.mo -o "$binary" >/dev/null

echo "check-canopy-resize: running under SDL_VIDEO_DRIVER=offscreen"
# A resize is a handful of frames, so 120 s is generous: the font parse alone is
# a few hundred ms and CI machines are slow. A hang fails the gate rather than
# hanging CI.
set +e
output="$(SDL_VIDEO_DRIVER=offscreen timeout 120 "$binary" 2>&1)"
status=$?
set -e

echo "$output"

if [ "$status" -ne 0 ]; then
    echo "check-canopy-resize: the app exited $status (139 = segfault)" >&2
    exit 1
fi

case "$output" in
    *"canopy-resize: OK"*) ;;
    *)
        echo "check-canopy-resize: no OK line; a resize did not reach the frame" >&2
        exit 1
        ;;
esac

echo "check-canopy-resize: OK -- the texture, the frame buffer and the layout"
echo "                     all followed the window through a resize."
