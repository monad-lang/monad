#!/usr/bin/env bash
# Verify `monadup new --template` end to end, from an INSTALLED toolchain.
#
# Why this exists: the templates' whole promise is that a scaffolded project
# builds with no checkout and no repository. That cannot be checked from the
# repository itself -- resolution there falls back to the tree's own motes, so
# a template that imports something the nightly does not ship would still
# pass. This stages the sources asset exactly as `monadup` installs it into a
# throwaway MONAD_HOME, scaffolds each template there, and builds it.
#
# What each template must produce:
#   bin        `monad check` (a command-line program)
#   oak        `monad check`, `monad script build`, a complete dist/, and a
#              wasm module exporting the three Oak thunks
#   moon       `monad check` (a server; not started, to keep CI quiet)
#   oak-moon   `monad check` on both halves, `monad script build`, a dist/,
#              and the same three exports
#
# The SPA is also driven through the existing stub-DOM harness
# (`wasm/web/smoke/spa_smoke.mjs`), which exercises the GENERATED web.js and
# web_runtime.js -- so a broken generator fails here, not in a browser.
#
# Usage: scripts/check-web-templates.sh [--keep]
#   MONAD selects the compiler; otherwise the same candidates gen-web-js.sh
#   tries. --keep leaves the scratch tree behind for inspection.
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
keep=0
[ "${1:-}" = "--keep" ] && keep=1

work="$(mktemp -d "${TMPDIR:-/tmp}/monad-web-templates.XXXXXX")"
cleanup() {
  if [ "$keep" = 1 ]; then
    echo "check-web-templates: keeping $work" >&2
  else
    rm -rf "$work"
  fi
}
trap cleanup EXIT

fail() {
  echo "check-web-templates: FAILED: $1" >&2
  exit 1
}

# ── pick a compiler ──────────────────────────────────────────────────────
# The self-hosted `monad` first: only it can run `monad script`, which the web
# templates need. `monad-rs` is the bootstrap host and has no `build`
# subcommand, so it is not a candidate at all -- accepting it here would make
# this script fail with a usage error instead of a real result.
candidates=()
[ -n "${MONAD:-}" ] && candidates+=("$MONAD")
for c in "$root/target-monad/release/monad" "$root/target-monad/debug/monad" \
         "$(command -v monad 2>/dev/null || true)" \
         "$(command -v monad-nightly-x86_64-linux 2>/dev/null || true)"; do
  [ -n "$c" ] && [ -x "$c" ] || continue
  case "$(basename "$c")" in
    monad-rs) continue ;;
  esac
  candidates+=("$c")
done
[ "${#candidates[@]}" -gt 0 ] || fail "no self-hosted compiler found (set MONAD=...)"

# ── build monadup ────────────────────────────────────────────────────────
monad_bin="${candidates[0]}"
echo "check-web-templates: building monadup with $monad_bin"
monadup="$work/monadup"
if ! "$monad_bin" build "$root/motes/monadup" --bin monadup --release -o "$monadup" \
        >"$work/monadup-build.log" 2>&1; then
  # `-o` is resolved against the target dir; find what it wrote.
  built="$(find "$root/target-monad" "$root/target" -name monadup -type f -newer "$root/motes/monadup/mote.toml" 2>/dev/null | head -1)"
  [ -n "$built" ] && cp "$built" "$monadup"
fi
[ -x "$monadup" ] || { cat "$work/monadup-build.log" >&2; fail "could not build monadup"; }

# ── stage an installed toolchain ─────────────────────────────────────────
# The archive `monadup` unpacks into <home>/downloads/<tag>, with `active`
# naming the tag. This is the layout `Mote.toolchain_root` reads.
echo "check-web-templates: staging the sources asset"
dist="$work/dist"
"$root/scripts/stage-mote-sources.sh" "$dist" >/dev/null
home="$work/home"
tag="nightly-templates"
mkdir -p "$home/downloads/$tag"
tar -xzf "$dist/monad-src.tar.gz" -C "$home/downloads/$tag"
printf '%s' "$tag" > "$home/active"

# The staged root must be a workspace the compiler accepts, or every project
# below fails for the same uninteresting reason.
if ! ( cd "$home/downloads/$tag" && MONAD_HOME="$home" "$monad_bin" check -w . >"$work/staged.log" 2>&1 ); then
  cat "$work/staged.log" >&2
  fail "the staged sources asset does not type-check as a workspace"
fi

export MONAD_HOME="$home"
proj="$work/proj"
mkdir -p "$proj"

# The web templates' `scripts/build.mo` compiles the SPA with
# `exec_cmd "monad"` -- the user's installed compiler, which is on PATH
# whenever `monad script build` is typed. CI has no `monad` on PATH (the
# compiler under test is a store path), so the child failed to spawn and the
# build exited nonzero with an empty log. Put the compiler under test on PATH
# under the name the templates use.
mkdir -p "$work/bin"
ln -sf "$(realpath "$monad_bin")" "$work/bin/monad"
export PATH="$work/bin:$PATH"

# ── the generated web JavaScript ────────────────────────────────────────
# `wasm/web/web.js` and `wasm/web/web_runtime.js` are in `.gitignore`: the
# generators in `motes/web_wasm/src/` are the only sources, and every
# consumer generates first. The oak template's stub-DOM harness imports
# them, so a fresh checkout (which is what CI has) needs them here -- the
# sibling harnesses `check-wasm-target.sh` and `check-try.sh` do the same.
echo "check-web-templates: generating wasm/web/*.js"
MONAD="$monad_bin" "$root/scripts/gen-web-js.sh" >"$work/gen-web-js.log" 2>&1 \
  || { cat "$work/gen-web-js.log" >&2; fail "could not generate wasm/web/*.js"; }

# ── the templates ───────────────────────────────────────────────────────

check_project() {   # <name> <path...>
  local name="$1"; shift
  for p in "$@"; do
    if ! ( cd "$proj/$name" && "$monad_bin" check "$p" >"$work/$name.check.log" 2>&1 ); then
      cat "$work/$name.check.log" >&2
      fail "monad check $p failed for the $name project"
    fi
  done
}

echo "check-web-templates: bin"
( cd "$proj" && "$monadup" new proj-bin --template bin >/dev/null )
check_project proj-bin .

echo "check-web-templates: moon"
( cd "$proj" && "$monadup" new proj-moon --template moon >/dev/null )
check_project proj-moon .

# Both web templates: scaffold, build, then verify the deployable set.
check_web_template() {   # <name>
  local name="$1"
  echo "check-web-templates: $name"
  ( cd "$proj" && "$monadup" new "proj-$name" --template "$name" >/dev/null )
  local dir="$proj/proj-$name"

  if ! ( cd "$dir" && "$monad_bin" script build >"$work/$name.build.log" 2>&1 ); then
    cat "$work/$name.build.log" >&2
    fail "monad script build failed for the $name project"
  fi

  # The deployable set, flat: the page plus the module the page loads.
  for f in index.html app.wasm; do
    [ -s "$dir/dist/$f" ] || fail "$name: dist/$f is missing or empty"
  done
  # The three generated JS files must be present, non-trivial, and carry the
  # banner their generator writes -- a stale hand-written copy would not.
  grep -q 'generated by web_wasm from WebAbi' "$dir/dist/web.js" \
    || fail "$name: dist/web.js is not the generated loader"
  grep -q 'generated by web_wasm from lib::runtime_js' "$dir/dist/web_runtime.js" \
    || fail "$name: dist/web_runtime.js is not the generated host"
  grep -q 'generated by web_wasm from lib::float_js' "$dir/dist/float_format.js" \
    || fail "$name: dist/float_format.js is not the generated helper"
  # The page names the module and the selector the loader expects.
  grep -q "from './web.js'" "$dir/dist/index.html" \
    || fail "$name: index.html does not load web.js"
  grep -q "start('./app.wasm'" "$dir/dist/index.html" \
    || fail "$name: index.html does not start app.wasm"

  # The module's half of the ABI: the three thunks the loader calls.
  node -e '
    const fs = require("fs");
    const m = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
    const names = WebAssembly.Module.exports(m).map((e) => e.name);
    for (const want of ["oak_mount", "oak_dispatch_event", "oak_tick"]) {
      if (!names.includes(want)) {
        console.error("missing export: " + want);
        process.exit(1);
      }
    }
  ' "$dir/dist/app.wasm" || fail "$name: the wasm module is missing an Oak export"

  # Drive it: mount, dispatch, tick, patch -- through the generated host.
  if ! node "$root/wasm/web/smoke/spa_smoke.mjs" "$dir/dist/app.wasm" >"$work/$name.smoke.log" 2>&1; then
    cat "$work/$name.smoke.log" >&2
    fail "$name: the scaffolded SPA failed the stub-DOM smoke test"
  fi
  cat "$work/$name.smoke.log"
}

check_web_template oak
check_web_template oak-moon

# oak-moon's server half must also compile as a native binary: it is the half
# that is NOT wasm, and a scaffold whose server does not link is not a
# full-stack project.
echo "check-web-templates: oak-moon server links"
if ! ( cd "$proj/proj-oak-moon" && "$monad_bin" build . -o srv >"$work/server-build.log" 2>&1 ); then
  cat "$work/server-build.log" >&2
  fail "the oak-moon server half does not build as a native binary"
fi

# ── the negative case ────────────────────────────────────────────────────
# An unknown template must fail BEFORE writing anything: a half-created
# directory would block the user's next attempt with "already exists".
echo "check-web-templates: unknown template is refused cleanly"
if ( cd "$proj" && "$monadup" new proj-bad --template nope >"$work/bad.log" 2>&1 ); then
  fail "an unknown --template was accepted"
fi
grep -q 'unknown template' "$work/bad.log" || fail "an unknown --template gave a confusing error"
[ ! -e "$proj/proj-bad" ] || fail "an unknown --template created a directory anyway"

echo "check-web-templates: all templates OK"
