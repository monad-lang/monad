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
#   * the STREAMS are split the way a differential needs: a program's output on
#     stdout, every diagnostic on stderr;
#   * the differential leg (`scripts/canebrake-diff.sh`) agrees with `node` on
#     `fixtures/canebrake/*.js`, byte for byte, recording the Node version;
#   * the Test262 harness leg (Phase 2.5) runs a bounded slice of the pinned
#     corpus and asserts per-directory pass-count floors;
#   * the Rust bootstrap host accepts the mote too, because
#     `scripts/check-corpus.sh` sweeps `motes/` through it.
#
# See plans/library-ideas/javascript-engine.md Phase 0, Phase 1 and Phase 3.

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

# Assert a RESULT line's pass count (field 3) is at least the floor. The
# floors are the measured counts at the pinned test262 commit; the plan
# records them and they may only rise.
t262_floor() {
    local out="$1" dir="$2" floor="$3"
    local line pass
    line=$(grep -E "^RESULT $dir " "$out" | head -1)
    [ -n "$line" ] || fail "no RESULT line for test262 directory $dir"
    pass=$(echo "$line" | awk '{print $3}')
    [ "$pass" -ge "$floor" ] \
        || fail "test262 $dir: pass count $pass is below the floor $floor (a regression, or the floor needs raising in the plan)"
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
# `|| code=$?` rather than `cmd; code=$?`: the script runs under `set -e`, so a bare
# non-zero invocation would abort the run before the code could be read -- and every
# invocation below is DELIBERATELY non-zero. `1` is the usage/trap class, and `2` is
# reserved for LEX, so a typo must not read as a bad program (`main.mo`'s `refuse`).
code=0
"$tmp/canebrake" >"$tmp/usage.out" 2>&1 || code=$?
[ "$code" -eq 1 ] || fail "an empty invocation should exit 1, got $code"
grep -q 'usage:' "$tmp/usage.out" || fail "usage text missing: $(cat "$tmp/usage.out")"

code=0
"$tmp/canebrake" bogus >"$tmp/bogus.out" 2>&1 || code=$?
[ "$code" -eq 1 ] || fail "an unknown verb should exit 1, got $code"

code=0
"$tmp/canebrake" run "$tmp/does-not-exist.js" >"$tmp/missing.out" 2>&1 || code=$?
[ "$code" -eq 1 ] || fail "a missing file should exit 1, got $code"
grep -q 'cannot read' "$tmp/missing.out" || fail "missing-file message: $(cat "$tmp/missing.out")"

# The DIAGNOSTIC classes, which is the distinction the codes exist for: "your program
# is wrong" (parse, 3) must not be reported as "this engine cannot run it" (unsupported,
# 7). Both verbs that compile must agree on the code, and neither may answer 2 (lex) or
# 1 (usage).
printf 'var x = ;\n' >"$tmp/parse-error.js"
for verb in parse run; do
    code=0
    "$tmp/canebrake" "$verb" "$tmp/parse-error.js" >"$tmp/pe.out" 2>&1 || code=$?
    [ "$code" -eq 3 ] || fail "$verb: a parse error should exit 3, got $code: $(cat "$tmp/pe.out")"
    grep -q 'parse error' "$tmp/pe.out" || fail "$verb: parse-error message: $(cat "$tmp/pe.out")"
done

# A construct a later phase owns, still refused BY NAME now that plain classes
# have landed: `extends` needs the prototype parent chain and `super`.
printf 'class A extends B {}\n' >"$tmp/deferred.js"
for verb in parse run; do
    code=0
    "$tmp/canebrake" "$verb" "$tmp/deferred.js" >"$tmp/df.out" 2>&1 || code=$?
    [ "$code" -eq 7 ] || fail "$verb: an unsupported construct should exit 7, got $code: $(cat "$tmp/df.out")"
    grep -q 'not supported yet' "$tmp/df.out" || fail "$verb: deferred message: $(cat "$tmp/df.out")"
done

# A LEX error is 2, and must not be reachable from the classes above -- the point of the
# distinct codes.
printf 'var x = "unterminated\n' >"$tmp/lex-error.js"
for verb in lex parse; do
    code=0
    "$tmp/canebrake" "$verb" "$tmp/lex-error.js" >"$tmp/lx.out" 2>&1 || code=$?
    [ "$code" -eq 2 ] || fail "$verb: a lex error should exit 2, got $code: $(cat "$tmp/lx.out")"
done

echo "== canebrake: fuel is a bound, not a crash =="
"$tmp/canebrake" run "$tmp/hello.js" --fuel 500 >/dev/null \
    || fail "--fuel N should still run a halting script"

echo "== canebrake: diagnostics are on stderr, so stdout is the program's =="
# The differential leg below compares STDOUT against node's, and node keeps its own
# complaints on stderr. An engine that put `uncaught number` on stdout would make a
# throwing program look like one that printed that word, so the split is asserted here
# rather than trusted.
printf 'throw 1;\n' >"$tmp/throws.js"
"$tmp/canebrake" run "$tmp/throws.js" >"$tmp/throws.out" 2>"$tmp/throws.err" || true
[ -s "$tmp/throws.out" ] && fail "a throwing program wrote to stdout: $(cat "$tmp/throws.out")"
[ -s "$tmp/throws.err" ] || fail "a throwing program wrote no diagnostic to stderr"
printf 'console.log("x");\n' >"$tmp/prints.js"
err=$("$tmp/canebrake" run "$tmp/prints.js" 2>&1 >/dev/null)
[ -z "$err" ] || fail "a printing program wrote to stderr: $err"

echo "== canebrake: the differential leg against node =="
# A skipped leg is not a passed leg, so the skip is loud (wasmonad's cross-target leg
# is skipped the same way when wasmtime is absent).
if command -v node >/dev/null 2>&1; then
    bash scripts/canebrake-diff.sh "$tmp/canebrake" \
        || fail "the differential leg disagreed with node"
else
    echo "SKIP canebrake: node is not installed, so the differential leg cannot run"
fi

echo "== canebrake: the Test262 harness leg (Phase 2.5) =="
# The corpus is a pinned submodule (fixtures/canebrake/test262, upstream commit
# recorded in plans/library-ideas/javascript-engine.md); a checkout without it
# skips LOUDLY, the same way the node leg skips when node is absent. The leg is
# BOUNDED: --limit caps the cases run per top-level directory, because the tree
# interpreter is far too slow for the full ~54k-file corpus in a gate. The
# floors below are the measured pass counts at the pinned commit; the plan
# records them and they may only RISE -- a regression that drops a directory
# below its floor fails the gate.
if [ -d fixtures/canebrake/test262/test ]; then
    "$tmp/canebrake" test262 fixtures/canebrake/test262/test/language \
        --harness fixtures/canebrake/test262/harness --limit 15 --fuel 200000 \
        >"$tmp/t262.out" 2>&1 \
        || fail "the test262 runner failed: $(tail -5 "$tmp/t262.out")"
    grep -qE '^RESULT TOTAL ' "$tmp/t262.out" \
        || fail "the test262 runner printed no TOTAL line: $(tail -5 "$tmp/t262.out")"
    grep -E '^RESULT ' "$tmp/t262.out"
    t262_floor "$tmp/t262.out" comments 11
    t262_floor "$tmp/t262.out" punctuators 10
    t262_floor "$tmp/t262.out" keywords 15
    t262_floor "$tmp/t262.out" asi 15
else
    echo "SKIP canebrake: the test262 submodule is not checked out (run: git submodule update --init fixtures/canebrake/test262)"
fi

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
