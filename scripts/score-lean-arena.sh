#!/usr/bin/env bash
# Score `motes/lean` against the Lean Kernel Arena's expectations.
#
# ## Why this exists
#
# The plan's corpus figures were produced by an ad-hoc shell loop that did
#
#     [ -f "$f" ] || continue
#
# for each `tests/**/*.yaml`. The arena has **33** tests with a declared
# `outcome`, and five of them ship no `.ndjson` — they use the `leanfile:` key, so
# the official harness compiles a `.lean` source and exports it at run time. The
# loop skipped all five without a word, and the plan reported "N/28" as though that
# were the whole corpus. Five silently-excluded tests is exactly the kind of error
# that makes a pass rate meaningless, so the counting lives in a script now and a
# test that cannot be scored is REPORTED as such rather than dropped.
#
# ## What it can and cannot score
#
#   * `file:` tests — a committed `.ndjson`. Scored directly.
#   * `leanfile:` tests — need `lean4export`, which the arena's `lka.py` builds.
#     Not installed here, so they are reported as SKIPPED with the reason. Using
#     this repo's own exporter instead would change the format under test
#     (`codec/` rather than `wire/`), so it is opt-in via `MONAD_LEAN_SCORE_OWN=1`
#     and clearly labelled when used.
#   * `dir:` / `module:` tests — whole projects, out of scope.
#
# ## Usage
#
#     scripts/score-lean-arena.sh [arena-checkout]
#     LEAN4EXPORT=$(elan which leanexport) scripts/score-lean-arena.sh  # score all 137
#
# `leanfile:` tests are exported with the toolchain pinned by the arena; that
# toolchain ships `leanexport` itself from Lean v4.35 on, so nothing is built.
#
# Exit status: 0 when every SCORED test matches its declared `outcome`,
# 1 when one disagrees, 2 when the harness cannot run or finds no tests at all
# (a scorer that silently scores nothing must not report success).
set -uo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
arena="${1:-${LEAN_ARENA:-$root/../lean-kernel-arena}}"
binary="$root/target-monad/release/monad-lean"
[ -x "$binary" ] || binary="$root/target-monad/debug/monad-lean"

fail() { echo "score-lean-arena: $*" >&2; exit 2; }

[ -d "$arena/tests" ] || fail "no arena checkout at $arena (pass one as \$1)"
[ -x "$binary" ] || fail "no monad-lean binary; run: monad build motes/lean --bin monad-lean --release"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# A test's declared expectation, from its `.yaml`. `accept`/`reject`/`either`.
outcome_of() {
    sed -n 's/^outcome:[[:space:]]*//p' "$1" | head -1
}

# The exit status monad-lean gives for a file. 0 = every declaration verified,
# 1 = rejected, 2 = the export could not be decoded (DECLINED -- not a verdict).
status_of() {
    "$binary" replay "$1" > "$tmp/out" 2>&1
    echo $?
}

scored=0 matched=0 mismatched=0 skipped=0

printf '%-42s %-7s %-7s %s\n' TEST EXPECTED GOT RESULT
for yaml in $(find "$arena/tests" -name '*.yaml' | sort); do
    want="$(outcome_of "$yaml")"
    [ -n "$want" ] || continue

    base="$(basename "$yaml" .yaml)"
    dir="$(dirname "$yaml")"
    rel="${yaml#"$arena"/tests/}"
    rel="${rel%.yaml}"

    ndjson="$dir/$base.ndjson"
    if [ -f "$ndjson" ]; then
        got_status="$(status_of "$ndjson")"
        case "$got_status" in
            0) got=accept ;;
            1) got=reject ;;
            2) got=declined ;;
            *) got="crash($got_status)" ;;
        esac
        scored=$((scored + 1))
        if [ "$want" = "either" ] && [ "$got" != "declined" ] && [ "$got" != crash* ]; then
            matched=$((matched + 1)); result=ok
        elif [ "$want" = "$got" ]; then
            matched=$((matched + 1)); result=ok
        else
            mismatched=$((mismatched + 1)); result=MISMATCH
        fi
        printf '%-42s %-7s %-7s %s\n' "$rel" "$want" "$got" "$result"
        continue
    fi

    # No committed .ndjson: the test builds its export at run time. The arena
    # compiles the `leanfile:` source and exports it with `lean4export`; the
    # toolchain pin (tests/lean-toolchain) ships that binary from v4.35 on, so no
    # build is needed. Without the binary the test is SKIPPED and COUNTED as
    # skipped -- never silently dropped.
    if grep -q '^leanfile:' "$yaml"; then
        leanfile="$(sed -n 's/^leanfile:[[:space:]]*//p' "$yaml" | head -1)"
        # `export-decls: ["a", "b"]` -> a b
        decls="$(sed -n 's/^export-decls:[[:space:]]*\[//p' "$yaml" | head -1 \
                 | sed 's/\][[:space:]]*$//' | tr ',' '\n' \
                 | tr -d ' "' | grep -v '^$' | tr '\n' ' ')"
        if [ -z "${LEAN4EXPORT:-}" ] || [ ! -x "${LEAN4EXPORT:-/nonexistent}" ]; then
            skipped=$((skipped + 1))
            printf '%-42s %-7s %-7s %s\n' "$rel" "$want" "-" \
                "SKIPPED (set LEAN4EXPORT to the toolchain's leanexport)"
            continue
        fi
        # shellcheck disable=SC2086  # decls is a deliberate word-split list
        if "$root/scripts/export-leanfile-test.sh" "$arena/$leanfile" $decls \
                > "$tmp/export.ndjson" 2> "$tmp/export.err"; then
            got_status="$(status_of "$tmp/export.ndjson")"
            case "$got_status" in
                0) got=accept ;;
                1) got=reject ;;
                2) got=declined ;;
                *) got="crash($got_status)" ;;
            esac
            scored=$((scored + 1))
            if [ "$want" = "either" ] && [ "$got" != "declined" ] && [ "$got" != crash* ]; then
                matched=$((matched + 1)); result=ok
            elif [ "$want" = "$got" ]; then
                matched=$((matched + 1)); result=ok
            else
                mismatched=$((mismatched + 1)); result=MISMATCH
            fi
            printf '%-42s %-7s %-7s %s\n' "$rel" "$want" "$got" "$result"
        else
            # The EXPORT failed, so no verdict was formed: not a kernel failure.
            skipped=$((skipped + 1))
            printf '%-42s %-7s %-7s %s\n' "$rel" "$want" "-" \
                "SKIPPED (export failed: $(head -1 "$tmp/export.err" 2>/dev/null | cut -c1-40))"
        fi
        continue
    fi

    # Anything else with an outcome and no export is a corpus problem, not ours.
    skipped=$((skipped + 1))
    printf '%-42s %-7s %-7s %s\n' "$rel" "$want" "-" "SKIPPED (no ndjson, no leanfile)"
done

echo
echo "scored $scored: $matched matched, $mismatched mismatched; $skipped skipped"
[ "$scored" -gt 0 ] || fail "scored nothing -- the corpus layout changed"
[ "$mismatched" -eq 0 ] || exit 1
exit 0
