#!/usr/bin/env bash
# The multi-window capability gate: does this platform let a Canopy process own more
# than one window?
#
# `plans/library-ideas/canopy.md` recorded multi-window as BLOCKED for three phases on
# the claim that "`sdl3`'s offscreen driver presents one". That claim was inherited and
# never tested. This gate tests it, because a claim that a capability is ungateable
# should not be the reason a feature is not built.
#
# What it asserts: under `SDL_VIDEO_DRIVER=offscreen`, `Window.create` succeeds TWICE
# and both windows report a non-zero pixel extent. A driver that could only present one
# window would fail the second create, or answer a zero-sized one.
#
# What it does NOT assert, deliberately: that `canopy_desktop` routes per window. The
# framework still keeps one `Session` per app and has no window registry, so
# multi-window is unblocked WORK rather than finished work -- this gate is what keeps
# the unblocking honest, and `fixtures/sdl3/two_windows.mo` says so in its header.
#
# Usage: scripts/check-canopy-windows.sh [path-to-monad]
set -euo pipefail

MONAD="${1:-${MONAD_HOST_BIN:-monad}}"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if ! pkg-config --exists sdl3; then
    echo "check-canopy-windows: skipped (sdl3 pkg-config not found)"
    exit 0
fi

out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT

echo "== building the two-window fixture"
"$MONAD" build fixtures/sdl3/two_windows.mo -o "$out/two_windows"

# No display: the offscreen driver is the point.
export SDL_VIDEO_DRIVER=offscreen
# SDL3's lib is not on the default loader path in the devshell.
if SDL_LIB="$(pkg-config --variable=libdir sdl3 2>/dev/null)" && [ -n "$SDL_LIB" ]; then
    export LD_LIBRARY_PATH="${SDL_LIB}${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
fi

echo "== creating two windows under SDL_VIDEO_DRIVER=offscreen"
log="$out/probe.log"
"$out/two_windows" 2>&1 | tee "$log" | grep -vE "libEGL|pci id|driver \(null\)|^\s*$" || true

# The probe's own verdict, and NOT this script's last command: there is no `IO.exit` in
# the stdlib, so the process status cannot carry the answer and the marker has to. This
# fails CLOSED -- a crash before printing and a printed FAIL both fail.
if ! grep -q "multi-window: PASS" "$log"; then
    echo "check-canopy-windows: FAILED" >&2
    grep "multi-window:" "$log" >&2 || echo "  the probe printed no verdict at all" >&2
    exit 1
fi

# ── The FRAMEWORK side ──
#
# The probe above proves the PLATFORM allows two windows. This proves `canopy_desktop`'s
# registry can DRIVE them: two windows opened, both painted, one event stream demultiplexed
# by window id. The frame count is the assertion -- a loop that opened the second window and
# never painted it reports 1.
echo "== driving two windows through canopy_desktop::multi"
"$MONAD" build fixtures/sdl3/two_window_app.mo -o "$out/two_window_app"

app_log="$out/app.log"
"$out/two_window_app" 2>&1 | tee "$app_log" | grep -vE "libEGL|pci id|driver \(null\)|^\s*$" || true

# At least 2: the opening draw paints EVERY open window, so two windows means two frames
# before a single event arrives.
if ! grep -qE "canopy-two: [2-9][0-9]* frames" "$app_log"; then
    echo "check-canopy-windows: FAILED -- the app did not paint both windows" >&2
    grep "canopy-two:" "$app_log" >&2 || echo "  the app printed no frame report at all" >&2
    exit 1
fi

echo "check-canopy-windows: ok -- two windows created AND painted"
