#!/usr/bin/env bash
# Export a `leanfile:` arena test exactly as the arena's `lka.py` does.
#
# ## Why
#
# 109 of the arena's 137 tests use the `leanfile:` key: the harness COMPILES the
# `.lean` source with the pinned toolchain and exports the result through
# `lean4export`. Those tests ship no committed `.ndjson`, so a scorer that only
# reads committed exports silently skips 80% of the corpus.
#
# The arena's recipe (`create_test` + `run_lean4export`, lka.py):
#
#   1. a work dir with the `.lean` file renamed to `Test.lean`;
#   2. a trivial `lakefile.toml` declaring `lean_lib Test`;
#   3. `tests/lean-toolchain` copied in;
#   4. `lake env lean4export Test [-- <export-decls>] > out.ndjson`.
#
# This script does exactly that, in a scratch directory, and prints the NDJSON on
# stdout. It does NOT decide a verdict -- that is `score-lean-arena.sh`'s job.
#
# ## Usage
#
#     scripts/export-leanfile-test.sh <leanfile> [decl ...] > out.ndjson
#
# Requirements: `lake`, a Lean toolchain matching the arena's pin, and
# `LEAN4EXPORT` pointing at a built `lean4export` binary.
set -uo pipefail

src="${1:?usage: export-leanfile-test.sh <leanfile> [decl ...]}"
shift || true
decls=("$@")

export_bin="${LEAN4EXPORT:-}"
[ -n "$export_bin" ] || { echo "export-leanfile-test: set LEAN4EXPORT to a built lean4export" >&2; exit 2; }
[ -x "$export_bin" ] || { echo "export-leanfile-test: $export_bin is not executable" >&2; exit 2; }
[ -f "$src" ] || { echo "export-leanfile-test: no such file $src" >&2; exit 2; }

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# Step 1-3: the module is always named `Test`, because the arena's lakefile
# declares exactly that. Renaming is required -- `lake env lean4export Test`
# resolves by module name, not by path.
cp "$src" "$work/Test.lean"
cat > "$work/lakefile.toml" <<'EOF'
name = "test"

[[lean_lib]]
name = "Test"
EOF

# The toolchain pin decides two things: which Lean elaborates the module, and
# therefore which `leanexport` ABI matches. An unconfigured scratch dir has NO
# default toolchain, so `lake` fails with "no default toolchain configured"
# before it ever looks at the source -- which is what the first run of this
# script hit. Resolve the pin from $LEAN_ARENA_TC, else from the source file's
# nearest `lean-toolchain`, else from the exporter's own toolchain.
tc="${LEAN_ARENA_TC:-}"
if [ -z "$tc" ] || [ ! -f "$tc" ]; then
    d="$(cd "$(dirname "$src")" && pwd)"
    while [ "$d" != "/" ]; do
        if [ -f "$d/lean-toolchain" ]; then tc="$d/lean-toolchain"; break; fi
        d="$(dirname "$d")"
    done
fi
if [ -n "$tc" ] && [ -f "$tc" ]; then
    cp "$tc" "$work/lean-toolchain"
elif [ -n "${LEAN4EXPORT:-}" ]; then
    # Infer the toolchain from the exporter's own path, which elan lays out as
    # .../toolchains/<toolchain-name>/bin/leanexport.
    inferred="$(basename "$(dirname "$(dirname "$export_bin")")")"
    if [ -n "$inferred" ] && [ "$inferred" != "." ]; then
        printf '%s\n' "$inferred" | sed 's/^leanprover--lean4---/leanprover\/lean4:/' > "$work/lean-toolchain"
    fi
fi
[ -s "$work/lean-toolchain" ] || {
    echo "export-leanfile-test: no lean-toolchain could be resolved for $src" >&2
    exit 2
}

cd "$work" || exit 2
# Step 4: build then export. `lake env` puts the toolchain on PATH so the
# exporter links against the same Lean the module was elaborated with.
lake build Test >/dev/null 2>"$work/build.err" || {
    echo "export-leanfile-test: build failed for $src" >&2
    sed -n '1,12p' "$work/build.err" >&2
    exit 2
}

if [ "${#decls[@]}" -gt 0 ]; then
    lake env "$export_bin" Test -- "${decls[@]}" || exit 2
else
    lake env "$export_bin" Test || exit 2
fi
