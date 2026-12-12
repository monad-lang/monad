#!/usr/bin/env bash
# usage: canebrake-diff.sh <path/to/canebrake-binary>
#
# The differential leg of Phase 3's gate (plans/library-ideas/javascript-engine.md §8):
# run every fixture through BOTH engines and require the same bytes.
#
# What is compared, and why each part matters:
#
#   * STDOUT, byte for byte. Not "the lines", not "trimmed": a missing trailing newline
#     and a doubled one are both real bugs this leg caught, and a lenient comparison
#     would have hidden both.
#   * The EXIT CLASS. Node answers 0 for a program that ran and 1 for one that threw,
#     so canebrake's finer codes are mapped onto that yes/no before comparing (5 -> 1).
#     A fixture is never allowed to be "close": an engine that throws where Node does not
#     has failed the fixture even if its partial output matched.
#
# The Node version is recorded, not assumed: a semantics test against a moving oracle is
# not reproducible. `oracle/run.mjs` reports it, and this script writes it into the
# report so a future Node upgrade shows up as a diff in the report rather than as a
# mystery.
#
# A fixture may declare that canebrake must REFUSE it rather than run it. That is not a
# loophole for a failing test: the marker is `// canebrake: unsupported`, it is checked
# against exit code 7 (the "this engine cannot run it" class), and the fixture documents
# why. It exists so a construct Phase 2b still owes is a COUNTED exclusion rather than a
# silently skipped file -- the same discipline §8 uses for the Test262 skip list.

# A fixture may declare one of two things about canebrake, and they mean different
# things:
#
#   `// canebrake: unsupported`  canebrake must REFUSE it by name (exit 7), because a
#                               later phase owns the construct. Not a loophole: the exit
#                               class is checked.
#   `// canebrake: xfail`       canebrake RUNS it and gives a WRONG answer, and the
#                               fixture records the known divergence. This counts as
#                               neither a pass nor a silent skip: it is reported as an
#                               expected failure, and it FAILS if the output starts
#                               matching -- so the marker cannot outlive the bug.
#
# Both are counted in the summary, so the gap is visible rather than assumed to be zero.
set -uo pipefail

cb="${1:-}"
if [ -z "$cb" ] || [ ! -x "$cb" ]; then
    echo "usage: canebrake-diff.sh <path/to/canebrake-binary>" >&2
    exit 2
fi

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
# The guard is spelled out because this script deliberately does NOT use `set -e` (it
# counts failures and reports a summary), so a failed `cd` would otherwise leave every
# relative path below pointing at the wrong tree -- and the diff would report a wall of
# failures that look like engine bugs.
cd "$repo_root" || exit 2

oracle="motes/canebrake/oracle/run.mjs"
fixtures_dir="fixtures/canebrake"

if [ ! -f "$oracle" ]; then
    echo "FAIL: the oracle is missing: $oracle" >&2
    exit 1
fi
if [ ! -d "$fixtures_dir" ]; then
    echo "FAIL: no fixtures at $fixtures_dir" >&2
    exit 1
fi
if ! command -v node >/dev/null 2>&1; then
    echo "SKIP: node is not installed, so the differential leg cannot run" >&2
    exit 0
fi

tmp=$(mktemp -d "${TMPDIR:-/tmp}/canebrake-diff.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

fail=0
ran=0
skipped=0
xfailed=0

# `ls` rather than a glob so an empty directory is a clear failure rather than a
# literal `fixtures/canebrake/*.js` being passed to both engines.
fixtures=$(find "$fixtures_dir" -maxdepth 1 -name '*.js' | sort)
if [ -z "$fixtures" ]; then
    echo "FAIL: $fixtures_dir holds no fixtures" >&2
    exit 1
fi

for fixture in $fixtures; do
    name=$(basename "$fixture")

    # The oracle first: its failure is a harness bug, not an engine disagreement.
    if ! node "$oracle" "$fixture" >"$tmp/oracle.json" 2>"$tmp/oracle.err"; then
        echo "FAIL $name: the oracle could not run it: $(head -2 "$tmp/oracle.err")" >&2
        fail=$((fail + 1))
        continue
    fi
    # Split the JSON into the two files the comparison needs. `node` is used rather than
    # `jq` so the leg adds no dependency beyond the oracle's own.
    # Split the JSON into the two files the comparison needs. `node` is used rather than
    # `jq` so the leg adds no dependency beyond the oracle's own. The paths arrive through
    # the ENVIRONMENT: `node -e`'s `process.argv` layout depends on whether a `--`
    # separator is present, which is exactly the kind of off-by-one this leg exists to
    # catch in other people's output.
    if ! ORACLE_JSON="$tmp/oracle.json" WANT_OUT="$tmp/want.out" WANT_CODE="$tmp/want.code" \
        node -e '
        const fs = require("node:fs");
        const j = JSON.parse(fs.readFileSync(process.env.ORACLE_JSON, "utf8"));
        fs.writeFileSync(process.env.WANT_OUT, j.stdout);
        fs.writeFileSync(process.env.WANT_CODE, String(j.exit));
    '; then
        echo "FAIL $name: the oracle produced unreadable JSON" >&2
        fail=$((fail + 1))
        continue
    fi

    "$cb" run "$fixture" >"$tmp/got.out" 2>"$tmp/got.err"
    got_code=$?

    # A fixture that declares itself unsupported must be refused BY NAME (7), and it is
    # then excluded from the byte comparison rather than counted as a pass.
    if grep -q '^// canebrake: unsupported' "$fixture"; then
        if [ "$got_code" -eq 7 ]; then
            echo "SKIP $name: declared unsupported, and refused by name (exit 7)"
            skipped=$((skipped + 1))
            continue
        fi
        echo "FAIL $name: declares itself unsupported but exited $got_code (want 7)" >&2
        fail=$((fail + 1))
        continue
    fi

    # A known-wrong answer: the fixture runs, and its output is EXPECTED to differ. It
    # fails the leg if the outputs start agreeing, so the marker cannot outlive the bug it
    # records -- otherwise a "fixed" engine would leave a stale annotation behind.
    if grep -q '^// canebrake: xfail' "$fixture"; then
        if cmp -s "$tmp/want.out" "$tmp/got.out"; then
            echo "FAIL $name: marked xfail but now MATCHES node -- remove the xfail marker" >&2
            fail=$((fail + 1))
            continue
        fi
        if [ "$got_code" -eq 7 ]; then
            echo "FAIL $name: marked xfail but is now REFUSED (exit 7) -- it should be unsupported" >&2
            fail=$((fail + 1))
            continue
        fi
        echo "XFAIL $name: known divergence, still present"
        xfailed=$((xfailed + 1))
        continue
    fi

    # Map canebrake's exit class onto Node's yes/no BEFORE comparing. 0 is a clean
    # finish; EVERY diagnostic class is a program that did not finish, which is Node's 1.
    case "$got_code" in
        0) got_finished=0 ;;
        *) got_finished=1 ;;
    esac
    want_finished=$(cat "$tmp/want.code")

    if ! cmp -s "$tmp/want.out" "$tmp/got.out"; then
        echo "FAIL $name: stdout differs from node" >&2
        diff <(od -c "$tmp/want.out") <(od -c "$tmp/got.out") | head -20 >&2
        echo "  canebrake stderr: $(head -3 "$tmp/got.err" | tr '\n' ' ')" >&2
        fail=$((fail + 1))
        continue
    fi
    if [ "$got_finished" != "$want_finished" ]; then
        echo "FAIL $name: node finished=$want_finished, canebrake finished=$got_finished (exit $got_code)" >&2
        echo "  canebrake stderr: $(head -3 "$tmp/got.err" | tr '\n' ' ')" >&2
        fail=$((fail + 1))
        continue
    fi

    echo "ok   $name"
    ran=$((ran + 1))
done

echo
echo "differential: $ran agreed, $xfailed known-divergent (xfail), $skipped declared-unsupported, $fail failed"
node --version | sed 's/^/oracle node /'

if [ "$fail" -ne 0 ]; then
    exit 1
fi
# Zero fixtures RUNNING is a failure even with zero failures: a corpus that is empty or
# entirely skipped proves nothing, and would let this leg pass while testing nothing.
if [ "$ran" -eq 0 ]; then
    echo "FAIL: no fixture actually ran" >&2
    exit 1
fi
exit 0
