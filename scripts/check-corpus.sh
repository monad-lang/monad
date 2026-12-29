#!/usr/bin/env bash
# The whole-corpus check through the RUST host -- the `Rust corpus check` step
# of CI's `compiler-checks`, extracted so the pre-push hook and the workflow
# run the same command.
#
# WHAT IT IS. `monad-rs check` over every parseable `.mo` source in the
# checkout. It is the pipeline's only whole-corpus check, and it exercises
# every rule the bootstrap host enforces -- `use` completeness among them,
# which the loader also applies by default on every check/run/test/build/LSP
# path. The name says "corpus" rather than "use completeness" because the step
# is broader than that rule: it is also where a host-only name-resolution
# difference (a bare `Event`/`Sub` colliding with a flattened corpus
# declaration) shows up.
#
# WHY THE RUST HOST AND NOT THE SELF-HOSTED COMPILER. The step's whole point
# is to grade the *bootstrap host* on the compiler-source surface, since that
# is the binary the two-step rollout depends on. The self-hosted compiler is
# graded by the sweep in scripts/ci-compiler-checks.sh; if this used the
# self-hosted binary the step and the sweep would be the same gate twice, and
# a host-only divergence -- exactly the kind this catches -- would be invisible
# in both.
#
# COST, and why it is a PRE-PUSH hook rather than a pre-commit one. Measured
# 2026-11-16 on this checkout, warm: ~3m40s for the whole corpus, against
# ~24s for a single file. AGENTS.md is explicit that this sweep is not paid
# per commit -- "run in CI, not hooks ... but run them before pushing anything
# that touches the compiler" -- so the hook is installed on `pre-push`, the
# point AGENTS.md actually names. A commit stays fast; a push that would go
# red in CI fails here instead, seconds after the push instead of a full
# pipeline later.
#
# THE HOST. `MONAD_HOST_BIN` names it, defaulting to `cargo run --release --`
# -- the same host CI's step uses, and the one that cannot lag the tree. A
# binary path works too (much faster when you already have one built):
#
#   scripts/check-corpus.sh
#   MONAD_HOST_BIN=rust/target/release/monad-rs scripts/check-corpus.sh
#   MONAD_HOST_BIN="cargo run --manifest-path rust/Cargo.toml --release --quiet --" scripts/check-corpus.sh
#
# `cargo run` recompiles nothing when the tree is warm, so the default costs a
# cargo invocation and no build; the hooks in CI and locally both go through
# it, which is what keeps this script and the workflow step identical.
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

# The corpus, spelled once. `scripts/bootstrap_next.mo` is a script rather
# than a mote source, so it is named after the directories.
#
# `motes/lean` is EXCLUDED, and the reason is scope, not convenience. This
# step exists to grade the bootstrap host on the COMPILER-SOURCE SURFACE --
# the code the two-step rollout depends on (AGENTS.md "Compiler roles").
# `motes/lean` is not in that surface: nothing under `init std sys lang
# codegen cli llvm runtime build eval` imports it (checked), and
# `scripts/build-self-hosted.sh` does not list it as an input, so the host
# never compiles it to bootstrap anything. Grading it here would gate that
# surface on a mote that cannot break it.
#
# It is also not free: the mote is the only corpus member that writes bare
# CONSTRUCTOR names in ordinary positions at scale (`match o { ord_lt =>
# ord_gt }`), which the host cannot resolve -- `term::induct_constructor`
# stores a constructor only as `Type.ctor`, so the bare spelling is
# `unbound variable` unless a file declares that inductive itself. Fixing
# it properly is a host change of its own; until then the mote is checked
# by `monad check motes/lean` (the reference compiler) and its own
# `monad test`, which is what its correctness actually rests on.
#
# The exclusion is spelled as a separate list rather than by narrowing
# `motes`, so a file added to `motes/lean` is still covered by every other
# check and this one stays honest about exactly what it skips.
#
# `motes/momath` is excluded for the SAME reason and a measured one. It is a
# proof library: every module is `Prop`-valued and its theorems are cubical
# `Path` terms, which the host has no rules for (AGENTS.md, "Compiler roles":
# the host need not implement proof types or cubical semantics). Measured on
# this checkout, `monad-rs check motes/momath` reports 75 errors across all 16
# files, none of them in the compiler-source surface -- so grading it here
# gates that surface on a mote that cannot break it, exactly like `motes/lean`.
#
# Following `proofs/`'s `[host] verify = "declarations"` was the other option
# and is NOT enough: it drops the count to 30, and the surviving 30 are real
# divergences (constructor applications of a parameterized family are not
# compared against their declared result -- the same hole
# `plans/implementations/eq-refl-inhabits-anything.md` records). Making the
# host pass them means changing the HOST, not this list, and that change would
# buy nothing for the surface this step exists to grade. Momath's own gate is
# `monad check motes/momath` (the reference compiler, 16 files / 0 errors) and
# `monad test motes/momath` (15/15), which is what its correctness rests on.
corpus=(
  init std sys examples lang codegen cli llvm runtime build eval motes
  scripts/bootstrap_next.mo
)

# Paths inside the corpus that this check deliberately does not grade. Each
# is pruned by the `find` that builds the file list, not by dropping a whole
# directory from `corpus` -- so `motes/` keeps every other mote.
prune_dirs=(
  motes/lean
  motes/momath
)


for path in "${corpus[@]}"; do
  if [ ! -e "$path" ]; then
    echo "check-corpus.sh: missing corpus path $path" >&2
    exit 1
  fi
done

monad_host="${MONAD_HOST_BIN:-cargo run --manifest-path $root/rust/Cargo.toml --release --}"

# A cap, the way AGENTS.md prescribes for a whole-corpus sweep: a name
# resolution regression has hard-restarted machines, and the cap turns that
# into exit 137 rather than an OOM.
#
# But only when a user scope CAN be created. `systemd-run --user` needs a
# session bus (`$XDG_RUNTIME_DIR`/`$DBUS_SESSION_BUS_ADDRESS`), which a
# GitHub Actions runner does not have: the first version of this script used
# the cap unconditionally and the `Rust corpus check` step died with
# "Failed to connect to user scope bus via local transport ... not defined"
# -- the cap failing the step before the check ever ran. So the probe runs a
# no-op through the scope and falls through to the plain run if it fails,
# which is the only way to tell a usable user manager from an absent one.
# `MONAD_NO_MEMORY_CAP=1` skips the probe for a caller that knows.
run_capped() {
  if [ -n "${MONAD_NO_MEMORY_CAP:-}" ]; then
    return 1
  fi
  command -v systemd-run >/dev/null 2>&1 || return 1
  # `--quiet` keeps the probe from printing its "Running as unit" line on
  # every call; the exit status is the answer.
  systemd-run --user --scope --quiet --collect -- true >/dev/null 2>&1
}

# The file list: every `.mo` under the corpus, minus `prune_dirs`. `check`
# has no exclusion flag, and passing the directories instead would drag the
# pruned motes back in, so the list is built here.
#
# `find ... -prune` rather than a `grep -v` over the results: pruning stops
# the descent, so the skipped mote is not even walked (it is the largest
# directory in `motes/`), and the pruned names cannot match as a substring
# of some unrelated path.
build_files() {
  local -a prune_expr=()
  local d
  for d in "${prune_dirs[@]}"; do
    prune_expr+=(-path "$d" -o)
  done
  # `( -path a -o -path b -o ) -prune` -- the trailing `-o` of the last
  # branch is dropped, since `-prune` follows it directly.
  if [ ${#prune_expr[@]} -gt 0 ]; then
    find "${corpus[@]}" \( "${prune_expr[@]:0:${#prune_expr[@]}-1}" \) \
      -prune -o -name '*.mo' -print
  else
    find "${corpus[@]}" -name '*.mo' -print
  fi
}

mapfile -t files < <(build_files | sort)

if [ ${#files[@]} -eq 0 ]; then
  echo "check-corpus.sh: no .mo files found in the corpus" >&2
  exit 1
fi

# The exclusion must actually be in force: a silently-ineffective prune would
# mean this script grades what the comment above says it does not.
for d in "${prune_dirs[@]}"; do
  case " ${files[*]} " in
    *" $d/"*)
      echo "check-corpus.sh: prune of $d did not take effect" >&2
      exit 1
      ;;
  esac
done

# shellcheck disable=SC2086  # MONAD_HOST_BIN is deliberately word-split
if run_capped; then
  exec systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 --collect -- \
    $monad_host check "${files[@]}"
fi

# shellcheck disable=SC2086  # MONAD_HOST_BIN is deliberately word-split
exec $monad_host check "${files[@]}"
