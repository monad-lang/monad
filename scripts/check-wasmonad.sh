#!/usr/bin/env bash
# usage: check-wasmonad.sh [path/to/monad]
#
# The wasmonad gate. Phase 0 skeleton: the mote's own unit tests (the byte
# cursor and strict LEB128). Later phases add the Node `WebAssembly` oracle
# pairs and the cross-target leg (fib.mo -> wasm32-unknown-wasip1 ->
# `wasmonad run` -> 832040).
#
# See plans/library-ideas/wasmonad.md.

set -euo pipefail

MONAD="${1:-monad}"

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo_root"

echo "== wasmonad: unit tests =="
"$MONAD" test motes/wasmonad

echo "== wasmonad: OK =="
