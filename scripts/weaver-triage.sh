#!/usr/bin/env bash
# weaver-triage.sh -- one command, on the machine where weaver segfaults.
#
#   bash weaver-triage.sh [path-to-weaver]
#
# Answers four questions in order, and prints a VERDICT:
#   1. Is this actually the build I think it is? (sha256 + mtime + size)
#   2. Can this machine load it at all? (loader path, missing libs, glibc)
#   3. What signal does it die on? (weaver's own crash marker)
#   4. Does the loading box appear before it dies? (splits link-time from runtime)
#
# Nothing here needs root, network, or a build. It starts weaver for ~6s and
# kills it; no session is written.

set -u

BIN="${1:-$(command -v weaver || echo "$HOME/.monad/bin/weaver")}"
BOX_SEEN="unknown"
SIGNAL="none"

say() { printf '\n\033[1m== %s\033[0m\n' "$1"; }

say "1. which weaver is this"
if [ ! -x "$BIN" ]; then
    echo "NOT EXECUTABLE / MISSING: $BIN"
    echo "-> nothing else can be diagnosed. Install it first."
    exit 1
fi
echo "path   : $BIN"
echo "sha256 : $(sha256sum "$BIN" 2>/dev/null | cut -d' ' -f1)"
echo "built  : $(stat -c '%y' "$BIN" 2>/dev/null)"
echo "size   : $(stat -c '%s' "$BIN" 2>/dev/null) bytes"
echo "file   : $(file -b "$BIN" 2>/dev/null | cut -c1-100)"
case "$(sha256sum "$BIN" 2>/dev/null | cut -c1-16)" in
    ec4863b51aabad96) echo "NOTE   : this is the 2026-11-28 build (predates the boot-fiber change)" ;;
    170eb49e65092882) echo "NOTE   : this is the 2026-11-29 build (contains the boot-fiber change)" ;;
    *)                echo "NOTE   : some other build -- report the sha256 above" ;;
esac

say "2. can this machine load it"
INTERP=$(readelf -l "$BIN" 2>/dev/null \
    | sed -n 's|.*Requesting program interpreter: \(.*\)]|\1|p' | head -1)
# Fall back for older readelf output that has no such line.
if [ -z "$INTERP" ]; then
    INTERP=$(readelf -l "$BIN" 2>/dev/null \
        | sed -n 's|.*interpreter \(/[^ ]*\).*|\1|p' | head -1)
fi
if [ -n "$INTERP" ]; then
    if [ -e "$INTERP" ]; then
        echo "loader : $INTERP  (present)"
    else
        echo "loader : $INTERP  *** MISSING ***"
        echo "-> the binary is bound to a nix store path this machine does not have."
    fi
else
    echo "loader : (no PT_INTERP -- statically linked, or not ELF)"
fi
echo "--- ldd ---"
ldd "$BIN" 2>&1 | sed 's/^/    /'
echo "--- glibc required vs available ---"
NEED=$(readelf -V "$BIN" 2>/dev/null | grep -oE 'GLIBC_[0-9]+\.[0-9]+' | sort -uV | tail -1)
HAVE=$(ldd --version 2>/dev/null | head -1)
echo "requires: ${NEED:-unknown}"
echo "system  : ${HAVE:-unknown}"

say "3. what signal does it die on"
# The EXIT STATUS is the primary evidence, the marker only corroborates.
# It has to be: the marker is written by weaver's own runtime, so it will not
# appear if $HOME/.weaver is unwritable, if /tmp is full, or if the crash is
# one the handler cannot run for. Trusting the marker alone would report a
# dead binary as healthy.
#
# `script -e` makes script(1) exit with the CHILD's status, so a SIGSEGV shows
# up as 139 (128+11). `timeout` returning 124 means it was still alive.
CRASH_DIR=$(mktemp -d)
BEFORE=$(find "$HOME/.weaver" /tmp -maxdepth 1 \
    \( -name 'crash-*.log' -o -name 'monad-crash-*.log' \) 2>/dev/null | wc -l)

WEAVER_CRASH_FILE="$CRASH_DIR/crash.log" WEAVER_TRUST=1 NO_COLOR=1 \
    timeout 6 script -qec "$BIN --provider mock --model mock" /dev/null \
    >"$CRASH_DIR/out" 2>&1
RC=$?

case "$RC" in
    124) echo "status : still running after 6s (healthy)"; SIGNAL="none" ;;
    139) echo "status : 139 = SIGSEGV"; SIGNAL="11" ;;
    134) echo "status : 134 = SIGABRT"; SIGNAL="6" ;;
    135) echo "status : 135 = SIGBUS";  SIGNAL="7" ;;
    132) echo "status : 132 = SIGILL";  SIGNAL="4" ;;
    0)   echo "status : exited 0" ;;
    *)   echo "status : exited $RC"
         # 128+N is a fatal signal; anything else is an ordinary exit.
         if [ "$RC" -gt 128 ]; then SIGNAL=$((RC - 128)); fi ;;
esac

if [ -f "$CRASH_DIR/crash.log" ]; then
    echo "marker : $(cat "$CRASH_DIR/crash.log")"
    M=$(sed -n 's/.*signal=\([0-9]*\).*/\1/p' "$CRASH_DIR/crash.log")
    if [ "$M" = "15" ]; then
        echo "         signal=15 is a SIGTERM from outside, not a crash."
    elif [ "$SIGNAL" = "none" ]; then
        # The marker knows better than the exit status when we timed the run out.
        SIGNAL="$M"
    fi
else
    echo "marker : (none)"
fi

AFTER=$(find "$HOME/.weaver" /tmp -maxdepth 1 \
    \( -name 'crash-*.log' -o -name 'monad-crash-*.log' \) 2>/dev/null | wc -l)
if [ "$AFTER" -gt "$BEFORE" ]; then
    echo "--- NEW markers left in \$HOME/.weaver or /tmp ---"
    find "$HOME/.weaver" /tmp -maxdepth 1 \
        \( -name 'crash-*.log' -o -name 'monad-crash-*.log' \) -printf '%T@ %p\n' 2>/dev/null \
        | sort -rn | head -n $((AFTER - BEFORE)) | cut -d' ' -f2- \
        | while read -r f; do echo "    $f: $(cat "$f")"; done
fi

say "4. did the loading box appear before it died"
# The box prints "Starting weaver"; ANSI escapes sit BETWEEN the words, so
# strip them, then spaces, and look for the squashed needle. Drop NULs first
# (`grep -a`): a stray \0 otherwise makes grep call the file binary and the
# match is lost.
BYTES=$(wc -c <"$CRASH_DIR/out" 2>/dev/null || echo 0)
if tr -d '\000' <"$CRASH_DIR/out" \
    | sed 's/\x1b\[[0-9;?]*[a-zA-Z]//g' \
    | tr -d ' \r\n' | grep -aq 'Startingweaver'; then
    BOX_SEEN="yes"
else
    BOX_SEEN="no"
fi
echo "output : $BYTES bytes from the pty"
echo "box    : $BOX_SEEN"
if [ "$BYTES" -gt 0 ]; then
    echo "--- first 300 bytes (escaped) ---"
    head -c 300 "$CRASH_DIR/out" | cat -v | head -5 | sed 's/^/    /'
else
    echo "NOTHING AT ALL reached the terminal."
fi

say "VERDICT"
case "$SIGNAL" in
    11) echo "SIGSEGV. Split on the box:"
        if [ "$BOX_SEEN" = "yes" ]; then
            echo "  box appeared -> it linked, started and drew, then crashed at"
            echo "  RUNTIME. Suspect the boot fiber / startup scan, not the linker."
        else
            echo "  box never appeared -> it died in startup, before any frame."
            echo "  Check section 2 above: a missing loader or lib is the cause."
        fi ;;
    7)  echo "SIGBUS. Almost always a mapped file that changed or is truncated"
        echo "  under us -- or a bad page-aligned mapping, not bad code." ;;
    6)  echo "SIGABRT. An abort, not a bad pointer: heap/GC corruption or a"
        echo "  failed assertion. Run with libgc in debug mode if available." ;;
    4)  echo "SIGILL. An ILLEGAL INSTRUCTION: the binary was built for a CPU"
        echo "  this machine is not. Check /proc/cpuinfo flags against the build"
        echo "  host. Rebuild on the target machine." ;;
    *)  echo "no fatal signal in 6s: weaver ran. If it still 'segfaults' for you,"
        echo "  the crash is triggered by something this script does not set up --"
        echo "  capture the exact command you run and re-run it under 'strace -f'." ;;
esac
rm -rf "$CRASH_DIR"
