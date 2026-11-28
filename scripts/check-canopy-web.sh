#!/usr/bin/env bash
# Canopy in a browser: build the counter example for wasm and drive it against a
# stub DOM.
#
# Two assertions, and both are cheap to state because they are what could go wrong
# ONLY at this boundary -- the element tree, the router, the theme and the
# rasterizer are covered by `canopy`'s own 420 tests and by the two native window
# gates:
#
#   1. the fixture BUILDS for `wasm32-unknown-unknown`, so `canopy_web` and
#      everything it pulls in are wasm-clean (`no Ref`, no `sdl3`, no `IO` shape the
#      backend cannot lower);
#   2. it MOUNTS, PAINTS at least three frames through `putImageData`, and TURNS
#      with no user input -- the startup command queues a self-rescheduling tick.
#
# A mount that opened a canvas and never turned presents one frame and fails, which
# is the same `frames >= 2` rule `check-canopy-widgets.sh` uses.
#
# Usage: scripts/check-canopy-web.sh [path-to-monad]
set -euo pipefail

MONAD="${1:-${MONAD_HOST_BIN:-monad}}"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT

echo "== building the wasm fixture"
"$MONAD" build --target wasm32-unknown-unknown fixtures/wasm/canopy_web_counter.mo \
    -o "$out/canopy_web_counter.wasm" --no-cache

# `web.js` is generated from the runtime's import table; the smoke harness needs it
# and `gen-web-js.sh` is idempotent.
if [ ! -f wasm/web/web.js ]; then
    MONAD="$MONAD" ./scripts/gen-web-js.sh
fi

echo "== driving it against the stub DOM"
node wasm/web/smoke/canopy_web_smoke.mjs "$out/canopy_web_counter.wasm"

echo "canopy-web: ok"
