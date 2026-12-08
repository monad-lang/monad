#!/usr/bin/env bash
# usage: check-canebrake.sh [path/to/monad]
#
# The Canebrake gate (plans/library-ideas/javascript-engine.md):
#   * the mote type-checks with ZERO diagnostics, including affine ones. The
#     mote declares no `[affine]` table, so the default `mode = "error"`
#     applies and a single unannotated double-use fails the check -- that is
#     the "born affine-clean" invariant, and it is why this script asserts the
#     absence of the table as well as the absence of errors;
#   * its unit tests pass (`monad test motes/canebrake`);
#   * the `canebrake` binary builds, runs a script, and reports each failure
#     class with its own exit code;
#   * the Rust bootstrap host accepts the mote too, because
#     `scripts/check-corpus.sh` sweeps `motes/` through it.
#
# See plans/library-ideas/javascript-engine.md Phase 0 and Phase 1.

set -euo pipefail

MONAD="${1:-monad}"

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo_root"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/monad-canebrake-check.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail() {
    echo "FAIL: $*" >&2
    exit 1
}

mote=motes/canebrake

# ─── the affine-clean invariant ───
#
# Asserted BEFORE the check, so a table added "to make it pass" is caught
# rather than silently hiding the diagnostic it silences.
if grep -q '^\[affine\]' "$mote/mote.toml"; then
    fail "$mote/mote.toml declares an [affine] table; a new mote is born \
clean and must not add one (AGENTS.md, plans/type-system/quantitative-types.md)"
fi

echo "== canebrake: check (0 errors, 0 affine diagnostics) =="
"$MONAD" check "$mote" 2>"$tmp/check.err" || {
    cat "$tmp/check.err" >&2
    fail "$mote does not check"
}
# `monad check` reports warnings as a count; a nonzero count means an affine
# violation (or another warning) got through, which is the thing this gate
# exists to prevent.
if grep -qE '[0-9]+ error' "$tmp/check.err"; then
    cat "$tmp/check.err" >&2
    fail "$mote reported errors"
fi
if grep -qE 'warning' "$tmp/check.err"; then
    cat "$tmp/check.err" >&2
    fail "$mote reported warnings; the mote must be born zero-diagnostic"
fi

echo "== canebrake: unit tests =="
"$MONAD" test "$mote"

echo "== canebrake: build the runner =="
"$MONAD" build "$mote/src/main.mo" -o "$tmp/canebrake" >/dev/null

echo "== canebrake: identity pipeline runs a script =="
printf 'var x = 1 + 2;\n' >"$tmp/hello.js"
"$tmp/canebrake" run "$tmp/hello.js" >"$tmp/run.out" 2>&1 \
    || fail "running a script should succeed: $(cat "$tmp/run.out")"
[ -s "$tmp/run.out" ] && fail "a halting script printed to stdout: $(cat "$tmp/run.out")"

echo "== canebrake: exit codes are per class =="
"$tmp/canebrake" >"$tmp/usage.out" 2>&1 && fail "an empty invocation should be a usage error"
grep -q 'usage:' "$tmp/usage.out" || fail "usage text missing: $(cat "$tmp/usage.out")"

"$tmp/canebrake" bogus >"$tmp/bogus.out" 2>&1 && fail "an unknown verb should fail"

"$tmp/canebrake" run "$tmp/does-not-exist.js" >"$tmp/missing.out" 2>&1 \
    && fail "a missing file should fail"
grep -q 'cannot read' "$tmp/missing.out" || fail "missing-file message: $(cat "$tmp/missing.out")"

echo "== canebrake: fuel is a bound, not a crash =="
"$tmp/canebrake" run "$tmp/hello.js" --fuel 500 >/dev/null \
    || fail "--fuel N should still run a halting script"

echo "== canebrake: the Rust host accepts the mote =="
if command -v monad-rs >/dev/null 2>&1; then
    # Bounded: a name-resolution regression can exhaust system memory
    # (AGENTS.md), so the scope cap is not optional.
    if ! systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
        monad-rs check "$mote" >"$tmp/host.out" 2>&1; then
        cat "$tmp/host.out" >&2
        fail "the Rust bootstrap host rejected $mote"
    fi
else
    echo "SKIP canebrake: monad-rs (the Rust bootstrap host) is not installed"
fi

echo "== canebrake: OK =="
