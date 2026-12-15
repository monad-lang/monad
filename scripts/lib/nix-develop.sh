#!/usr/bin/env bash
# `nix develop`, but BOUNDED. Sourced, never executed -- the shebang is there so
# the linter sees a `bash` file rather than each caller's interpretation.
#
# WHY THIS EXISTS. `nix develop` on this flake can spend an unbounded amount of
# time fetching and unpacking the `flakehub.com/f/DeterminateSystems/nixpkgs-
# weekly` tarball into the tarball cache, and it never times out. On a runner
# with a cold cache that is not a slow step, it is a step that does no work at
# all for the rest of the job's budget. MEASURED (2026-12-13, run 49107316174):
#
#   corpus-sweep        `unpacking ... into the tarball cache` at 15:11:02,
#                       cancelled at 17:10:11 -- 119 minutes, ZERO tests run,
#                       and the sweep step never even printed its `budget:` line.
#   affine-closure-gates  its three steps each re-entered `nix develop`; the
#                       static gate took 28 minutes (28 SECONDS locally) and the
#                       dynamic gate was still unpacking when the 60-minute cap
#                       killed it.
#
# The same jobs on a warm runner (main's 10:34 run) spend SIX SECONDS on the
# first `nix develop` and never print `unpacking` at all. So the difference
# between a green and a red run of these jobs is the tarball cache, not the
# code -- which is why the fix belongs here and not in a larger timeout: a
# larger timeout only buys more time to keep stalling, and it makes a real
# regression indistinguishable from a cache miss.
#
# THE CONTRACT. `monad_develop [--timeout S] <arg>...` runs
# `nix develop <arg>...` with `timeout S` (default $MONAD_DEVELOP_TIMEOUT, else
# 900s), and RETRIES it while the attempt looks like a cache stall:
#
#   * exit 124 (GNU timeout's own status) means the bound fired;
#   * output mentioning `unpacking` / `tarball cache` means nix was in the
#     fetch-and-unpack path when it happened.
#
# A retry is not politeness: a second attempt usually succeeds because the
# partial download is on disk. A run that stalls the full bound on EVERY
# attempt fails loudly, naming the tarball workaround, rather than sitting
# there until the job's own cap. A non-stall failure is returned immediately
# and not retried -- retrying a genuinely broken command is how a real failure
# gets three chances to look like a flake.
#
# Callers keep their existing shape: `monad_develop -c scripts/thing.sh` in
# place of `nix develop -c scripts/thing.sh`.
#
# THE SECOND MECHANISM, added after the first was measured insufficient.
# Bounding alone does not make progress when EVERY attempt lands inside the
# stall window, and run 49384853371 showed exactly that: the install step and
# the static gate both succeeded, then the first dynamic gate stalled on all
# three attempts (21:33, 21:48, 22:03) and the job died at 22:03 with exit 124.
#
# So `monad_develop_all` runs SEVERAL commands inside ONE `nix develop`. The
# flake is evaluated once per CALL rather than once per step, which is the
# quantity that was actually hurting: `affine-closure-gates` made four
# separate calls and so had four independent chances to land in a stall
# window. One call has one. It also means a stall is paid once, at a known
# point, instead of being rediscovered after each gate.
#
# The commands run under `bash -euo pipefail` so a failing gate stops the
# block exactly as a failing step would. Per-gate results are still legible in
# the log because each script prints its own `ok:`/diagnostics lines; what is
# lost is only the per-step pass/fail badge in the GitHub UI, which is worth
# trading for a job that can complete at all.

# Bounds. The default has to clear the SLOWEST legitimate block it wraps, or it
# fires mid-work and the retry re-runs a block that was making progress.
#
# MEASURED, twice, and the first number was wrong:
#   * the static affine gate is 28s warm, and `check-monad-tests.sh`'s first
#     `nix develop` is 6s warm -- so 900s looked like ~8x headroom;
#   * but the CONSOLIDATED affine block (three gates, one dev shell) takes
#     ~900s for real: run 49417252253 ran 23:20:15 -> 23:35:15 and printed
#     `ok:` for all three, and run 49426593543 then tripped the 900s bound at
#     exactly 00:48:45 having started at 00:33:45.
#
# A bound equal to the work is a race, not a detector -- but the number is NOT
# global, because the two consumers have different work and different job caps:
#
#   corpus-sweep        legitimate work ~46 min; job cap 120 min. The bound must
#                       be SMALL enough that a stalled attempt still leaves time
#                       to retry: at 900s (15 min) one stall costs 15 of 120 and
#                       the retry fits. MEASURED: this job was green twice at
#                       900s, then a run at 3600s (my error, below) spent 60 of
#                       its 120 minutes on a SINGLE stalled attempt and was
#                       cancelled at 02:29 -> 03:28 before it could retry.
#
#   affine-closure-gates  one consolidated block of ~15 min; job cap 120 min.
#                       Here 900s EQUALLED the block and fired mid-progress
#                       (run 49426593543, attempts at exactly 00:48:45). That
#                       job sets MONAD_DEVELOP_TIMEOUT=3600 for the block.
#
# So the default stays at 900s -- safe for any job whose cap is a few times its
# work -- and a caller that wraps a genuinely long block raises it explicitly.
MONAD_DEVELOP_TIMEOUT="${MONAD_DEVELOP_TIMEOUT:-900}"
MONAD_DEVELOP_ATTEMPTS="${MONAD_DEVELOP_ATTEMPTS:-3}"

# One `nix develop`, writing combined output to $1 so the caller can both
# print it and decide whether the attempt stalled.
_nix_develop_once() {
  local out="$1" bound="$2"
  shift 2
  if command -v timeout >/dev/null 2>&1; then
    timeout "$bound" nix develop "$@" >"$out" 2>&1
  else
    # No GNU timeout on this host: run unbounded rather than fail. The
    # retry loop above still applies to an explicit `unpacking` stall, so
    # the caller loses only the hard ceiling, not the recovery.
    nix develop "$@" >"$out" 2>&1
  fi
}

monad_develop() {
  local bound="$MONAD_DEVELOP_TIMEOUT"
  if [ "${1:-}" = "--timeout" ]; then
    bound="$2"
    shift 2
  fi

  local attempt=1 out rc
  out="$(mktemp)"
  # shellcheck disable=SC2064  # expand $out now: the trap must outlive the local
  trap "rm -f '$out'" EXIT

  while :; do
    rc=0
    _nix_develop_once "$out" "$bound" "$@" || rc=$?
    cat "$out"

    if [ "$rc" -eq 0 ]; then
      trap - EXIT
      rm -f "$out"
      return 0
    fi

    # Only a stall is worth another attempt. `124` is the bound firing; the
    # grep catches a nix that gave up on the tarball by itself.
    #
    # The message PREFIX is stripped before the grep. Without that, this
    # function matches its OWN retry line ("... stalled on the flake tarball
    # cache ...") on the next attempt, so a block that ran to completion with a
    # genuine failure inside it is re-run as if it had stalled -- measured on
    # run 49417252253, where all three affine gates printed `ok:` and the loop
    # still retried twice on the strength of its own diagnostic.
    local stalled=0
    if [ "$rc" -eq 124 ] || sed -e 's/^monad_develop:.*$//' "$out" \
         | grep -qE 'unpacking|tarball cache'; then
      stalled=1
    fi
    if [ "$stalled" -eq 0 ]; then
      trap - EXIT
      rm -f "$out"
      return "$rc"
    fi

    if [ "$attempt" -ge "$MONAD_DEVELOP_ATTEMPTS" ]; then
      echo "monad_develop: 'nix develop $*' stalled on the flake tarball cache" >&2
      echo "  $attempt attempt(s), ${bound}s bound each, last status $rc." >&2
      echo "  The flake's tarball cache is cold and flakehub is not answering." >&2
      echo "  Warm it once on this host, or set MONAD_DEVELOP_TIMEOUT higher:" >&2
      echo "    nix develop --no-pure-eval --accept-flake-config -c true" >&2
      trap - EXIT
      rm -f "$out"
      return "$rc"
    fi

    echo "monad_develop: attempt $attempt stalled on the flake tarball cache (status $rc); retrying" >&2
    attempt=$((attempt + 1))
  done
}

# Run every argument as one command inside a SINGLE `nix develop`, under
# `bash -euo pipefail`. See "THE SECOND MECHANISM" above for why one call is
# the point rather than an optimisation.
monad_develop_all() {
  # The dev-shell REFERENCE is not optional: `nix develop -c ...` with no flake
  # ref makes devenv try to work out the shell from the current directory and
  # fail with "devenv was not able to determine the current directory" (hit by
  # the first version of this helper, run 49405153825). Callers get the same
  # profile every other step uses.
  local devshell="${MONAD_DEVSHELL:-$HOME/.monad-ci-devshell}"
  if [ "${1:-}" = "--devshell" ]; then
    devshell="$2"
    shift 2
  fi
  local args=()
  local cmd
  for cmd in "$@"; do
    args+=("$cmd")
  done
  # The two `-c`s are different: the OUTER one is `monad_develop`'s (nix
  # develop's `-c`), the INNER one is bash's. `-euo pipefail` inside makes the
  # first failing command abort the block, which is the property the step
  # split used to give us.
  monad_develop "$devshell" -c bash -euo pipefail -c "$(printf '%s\n' "${args[@]}")"
}
