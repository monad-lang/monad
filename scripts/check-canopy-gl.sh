#!/usr/bin/env bash
# Canopy on a GPU: build the frame fixture for wasm and drive it against a stub WebGL
# context.
#
# What this proves, and what it leaves to other gates:
#
#   * the fixture BUILDS for `wasm32-unknown-unknown`, so `canopy_gl` links no `sdl3`,
#     no rasterizer and no host-only native -- the whole point of a GPU backend being
#     portable;
#   * the shaders COMPILE AND LINK against a GL context, and a frame uploads its buffer,
#     sets three attribute pointers and a projection uniform, uploads the atlas, and
#     issues exactly one draw call.
#
# The GEOMETRY -- clip stacks, rounded rects, fans, glyph quads, the projection matrix --
# is asserted vertex by vertex in `motes/canopy_gl/src/tests/geometry_tests.mo`, which
# is where a triangle count means something. The triangle count is NOT read back from
# wasm here because `Ref`, `Stats` and `Mesh` all miscompile on `wasm32-unknown-unknown`
# today (a field read whose record type arrived through an `IO` result answers garbage --
# the same family as the `Ref.get` defect `check-canopy-web.sh` documents).
#
# Usage: scripts/check-canopy-gl.sh [path-to-monad]
set -euo pipefail

MONAD="${1:-${MONAD_HOST_BIN:-monad}}"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT

echo "== building the wasm fixture"
"$MONAD" build --target wasm32-unknown-unknown fixtures/wasm/canopy_gl_frame.mo \
    -o "$out/canopy_gl_frame.wasm" --no-cache

if [ ! -f wasm/web/web.js ]; then
    MONAD="$MONAD" ./scripts/gen-web-js.sh
fi

echo "== driving it against the stub WebGL context"
node wasm/web/smoke/canopy_gl_smoke.mjs "$out/canopy_gl_frame.wasm"

echo "canopy-gl: ok"
