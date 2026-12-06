#!/usr/bin/env bash
# The tiny-model inference gate: does `motes/llm` actually run a transformer?
#
#   scripts/check-llm-inference.sh [--require] [bin]
#
# Loads `fixtures/llm/tiny/` (a committed checkpoint plus its expected logits),
# runs the forward pass, and compares the last row's logits and the argmax
# against `expected.txt`.
#
# ## Why this gate does not skip
#
# Every other mlir-kernel gate can be skip-clean, because their subject (an
# `mlir-opt`, a GPU) may genuinely be absent. THIS gate has no such excuse: the
# fixture is committed, `motes/llm` is Monad source in this tree, and the whole
# computation is pure. So `--require` here means "the tree must be able to run
# its own model", and a skip would be a lie rather than a courtesy.
#
# ## Why the verdict is on stdout
#
# This tree has no `IO.exit` (or equivalent), so the command cannot set a
# non-zero status for a mismatch. It prints `PASS` or `FAIL <detail>` and this
# script greps for it -- the same convention `check-mlir-linalg.sh` uses for its
# `[structured]` markers. A mismatch that still exited 0 without the marker
# being checked would be decoration.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
require=0
bin=""

for arg in "$@"; do
    case "$arg" in
        --require) require=1 ;;
        -*) echo "unknown flag: $arg" >&2; exit 2 ;;
        *) bin="$arg" ;;
    esac
done

if [ -z "$bin" ]; then
    bin="monad"
fi

fixture="$here/fixtures/llm/tiny"

if [ ! -f "$fixture/model.safetensors" ] || [ ! -f "$fixture/config.json" ]; then
    if [ "$require" -eq 1 ]; then
        echo "FAIL: the tiny fixture is missing from $fixture" >&2
        exit 1
    fi
    echo "SKIP: no tiny fixture"
    exit 0
fi

if ! command -v "$bin" >/dev/null 2>&1; then
    if [ "$require" -eq 1 ]; then
        echo "FAIL: '$bin' is not on PATH" >&2
        exit 1
    fi
    echo "SKIP: no '$bin'"
    exit 0
fi

echo "== tiny-model inference: $fixture =="

# `|| true` because the compiler's own exit status reflects the BUILD, not the
# verdict -- the verdict is the `PASS`/`FAIL` line. Captured, then checked.
out="$("$bin" run "$here/motes/llm" -- --check "$fixture" 2>&1 || true)"

if printf '%s' "$out" | grep -q '^PASS '; then
    printf '%s\n' "$out" | grep '^PASS ' | sed 's/^PASS //'
    echo
    echo "OK: the forward pass reproduces the fixture's logits"
    exit 0
fi

printf '%s\n' "$out" | tail -20 >&2
echo >&2
echo "FAIL: motes/llm did not reproduce the fixture's logits" >&2
echo "      (the logits above are the first disagreement, not a summary)" >&2
exit 1
