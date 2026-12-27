#!/usr/bin/env bash
# Build ply's tree-sitter shim (`motes/ply/csrc/ply_ts_shim.c`).
#
# WHY THIS IS A SCRIPT AND NOT PART OF `monad build ply`: the shim is a PLUGIN,
# loaded at run time through `motes/dl`. `llvm/src/link.mo` compiles
# `runtime/src/*.c` plus the vendor shims and nothing else, so a mote cannot carry
# a linked `.c` -- and a link-time dependency on libtree-sitter would make every
# `ply` build (and every `ply` test run) require the library. A `dlopen`ed plugin
# keeps the default build dependency-free and lets a user drop a grammar in
# without rebuilding the editor.
#
# USAGE
#   scripts/build-ply-ts-shim.sh [out.so]
#
# Output defaults to the path `languages.toml` should name:
#   $XDG_DATA_HOME/ply/ply_ts_shim.so   (or ~/.local/share/ply/ply_ts_shim.so)
#
# PREREQUISITES: libtree-sitter headers and library. On NixOS this repo's dev
# shell exports them (see nix/devshell.nix); elsewhere install the distribution
# package (tree-sitter-devel / libtree-sitter-dev).
#
# The shim does NOT bundle a grammar. `languages.toml` names each language's
# grammar `.so` separately, and ply `dlopen`s that too -- so one shim serves every
# language and adding a language is a config edit.
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
src="$repo_root/motes/ply/csrc/ply_ts_shim.c"

out="${1:-}"
if [ -z "$out" ]; then
    data_home="${XDG_DATA_HOME:-$HOME/.local/share}"
    out="$data_home/ply/ply_ts_shim.so"
fi

if [ ! -f "$src" ]; then
    echo "build-ply-ts-shim: missing $src" >&2
    exit 1
fi

# The headers are what makes this buildable; the LIBRARY is linked in so the
# shim's own imports are already satisfied when ply dlopen()s it.
if ! printf '#include <tree_sitter/api.h>\nint main(void){return 0;}\n' \
        | "${CC:-cc}" -x c -fsyntax-only - 2>/dev/null; then
    echo "build-ply-ts-shim: cannot find tree_sitter/api.h" >&2
    echo "  install libtree-sitter's development package, or enter the dev shell" >&2
    echo "  (the shim is only needed for tree-sitter highlighting; ply falls back" >&2
    echo "   to its lexical table without it)" >&2
    exit 1
fi

mkdir -p "$(dirname "$out")"

# -fPIC -shared: a plugin, not an executable.
# -Wall -Wextra: the shim is read by C programmers debugging an ABI; a new unused
#   parameter should be visible.
# -Wl,--no-undefined with the library on the link line: a shim that failed to
#   satisfy one of its own libtree-sitter references must not build, because the
#   failure would otherwise appear as a `dlsym` miss inside a keystroke.
# -O2: this sits under a per-byte classification loop.
#
# ABI NOTE: bump `PLY_TS_ABI` in the .c when a slot's SEMANTICS change. The value
# is reported through `ply_ts_abi_version`, and `treesitter.mo` refuses a shim
# whose value it does not expect -- so a stale `.so` is a sentence, not a
# mis-highlighted buffer.
"${CC:-cc}" -O2 -fPIC -shared -Wall -Wextra \
    -Wl,--no-undefined \
    "$src" \
    -ltree-sitter \
    -o "$out"

echo "built $out"
echo
echo "Add this to your languages.toml to use it:"
echo
echo "  [tree-sitter]"
echo "  shim = \"$out\""
