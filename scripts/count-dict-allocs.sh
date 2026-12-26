#!/usr/bin/env bash
# count-dict-allocs.sh -- IR-level counter for the allocation-free primitives
# plan (plans/implementations/2026-12-26-inline-primitives-and-static-dispatch.md M0).
#
# Counts, per emitted function, the call sites that materialize dictionaries
# and closures or dispatch through them:
#   dict    call to a __Dict_* constructor (dictionary materialization)
#   classop call to a H<Class>_* method shim (homogeneous class dispatch)
#   closure call to alloc_closure
#   ctor    call to alloc_constructor
#   apply   call to apply_closure* (indirect application)
#
# Usage:
#   count-dict-allocs.sh <file.ll> [filter]     count an existing IR file
#   count-dict-allocs.sh <file.mo> [filter]     build first (monad build -o
#                                               <tmp>/out), count the .ll the
#                                               build leaves beside the binary
# [filter] is a substring matched against function names; with no filter
# every function with a nonzero count is listed, hottest first.
#
# Exit status: 0 unless the input is missing or the build fails; the count
# itself is data, not a gate. The plan's M2 verification is "zero dict /
# classop / closure / apply in the raster inner function", i.e. an empty
# row for that function under the positional name filter.
set -euo pipefail

if [ "$#" -lt 1 ]; then
    sed -n '2,28p' "$0" >&2
    exit 2
fi

input="$1"
filter="${2:-}"

if [ ! -f "$input" ]; then
    echo "count-dict-allocs: no such file: $input" >&2
    exit 2
fi

ll="$input"
tmp=""
case "$input" in
    *.ll) ;;
    *)
        tmp="$(mktemp -d)"
        trap 'rm -rf "$tmp"' EXIT
        monad build "$input" -o "$tmp/out" >&2
        ll="$tmp/out.ll"
        ;;
esac

awk -v filter="$filter" '
    /^define .*@"/ {
        line = $0
        sub(/^define .*@"/, "", line)
        sub(/"\(.*$/, "", line)
        fn = line
        next
    }
    {
        if (fn == "") next
        if (filter != "" && index(fn, filter) == 0) next
        hit = 0
        if ($0 ~ /call .*::__Dict_/)             { d[fn]++; hit = 1 }
        if ($0 ~ /call .*::H[A-Z][A-Za-z0-9]*_/) { c[fn]++; hit = 1 }
        if ($0 ~ /call .*@alloc_closure\(/)      { l[fn]++; hit = 1 }
        if ($0 ~ /call .*@alloc_constructor\(/)   { k[fn]++; hit = 1 }
        if ($0 ~ /call .*@apply_closure/)         { a[fn]++; hit = 1 }
        if (hit) seen[fn] = 1
    }
    END {
        for (f in seen)
            printf "%d\t%s\t%d\t%d\t%d\t%d\t%d\n", \
                d[f] + c[f] + l[f] + a[f], f, d[f], c[f], l[f], k[f], a[f]
    }
' "$ll" | sort -t "$(printf '\t')" -k1,1nr -k2,2 | awk -F '\t' '
    BEGIN { printf "%-58s %6s %6s %6s %6s %6s\n", "function", "dict", "classop", "closure", "ctor", "apply" }
    { td += $3; tc += $4; tl += $5; tk += $6; ta += $7
      printf "%-58s %6d %6d %6d %6d %6d\n", $2, $3, $4, $5, $6, $7 }
    END { printf "%-58s %6d %6d %6d %6d %6d\n", "TOTAL", td, tc, tl, tk, ta }
'
