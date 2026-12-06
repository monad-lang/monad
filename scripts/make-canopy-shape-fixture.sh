#!/usr/bin/env bash
# Build `motes/canopy_shape/src/fixtures/free_serif.mo`: the shaping fixture font.
#
# Not run by CI -- the bytes are checked in, for the reasons
# `scripts/subset-ui-font.py` gives for the bundled UI font: a golden must not
# depend on which fonts a machine has installed. This script exists to make the
# fixture REPRODUCIBLE and to record exactly what was subset and why.
#
#     scripts/make-canopy-shape-fixture.sh
#
# What it keeps is the point. `--layout-features='*'` preserves the `GSUB`/`GPOS`
# tables WHOLE, because the ligatures and the joining forms ARE the test: a
# subset that dropped `GSUB` would still parse and would quietly turn every
# assertion in `../src/tests/` into "HarfBuzz behaves like canopy_text".
#
# FreeSerif, from `freefont_ttf` (GNU FreeFont: GPL-3-or-later WITH the Font
# Embedding Exception, which is what makes embedding a subset lawful; the licence
# text is checked in beside the bytes).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT="$ROOT/motes/canopy_shape/src/fixtures/free_serif.mo"

# The source face and the subsetter both come from the devshell's nixpkgs, so the
# input is a store path rather than whatever the host happens to have.
SRC="${1:-}"
HB_SUBSET="${2:-}"
if [ -z "$SRC" ]; then
    # A GLOB, not a `find /nix/store`: a store walk is minutes on this machine and
    # this is one known file in a known place. `freefont_ttf` is a declared
    # devshell package (`nix/packages.nix`), so it is always present here.
    for c in /nix/store/*-freefont-ttf-*/share/fonts/truetype/FreeSerif.ttf; do
        [ -f "$c" ] && SRC="$c" && break
    done
fi
if [ -z "$HB_SUBSET" ]; then
    HB_SUBSET="$(command -v hb-subset || true)"
    if [ -z "$HB_SUBSET" ]; then
        for c in /nix/store/*harfbuzz*-dev/bin/hb-subset; do
            [ -x "$c" ] && HB_SUBSET="$c" && break
        done
    fi
fi
if [ -z "$SRC" ] || [ ! -f "$SRC" ]; then
    echo "make-canopy-shape-fixture: no FreeSerif.ttf; pass one as \$1" >&2
    exit 1
fi
if [ -z "$HB_SUBSET" ] || [ ! -x "$HB_SUBSET" ]; then
    echo "make-canopy-shape-fixture: no hb-subset; pass one as \$2" >&2
    exit 1
fi

# The exact characters the goldens shape, and nothing else. Narrow on purpose:
# every extra code point is glyph bytes in a checked-in file, and the four
# capabilities are already covered by these runs --
#
#   "fi"/"ffl"  a ligature  -> ONE glyph from two/three code points
#   "Hello"     plain Latin -> LTR, no ligature, one glyph per code point
#   "AVATAR"    GPOS kerning -> A-V tightens, which canopy_text cannot see
#   "\u0633\u0644\u0627\u0645" (salam)  Arabic joining + a lam-alef ligature
#   "\u0627\u0644\u0639\u0631\u0628\u064a\u0629" (alarabiya)  more joins, RTL reorder
#
# `--layout-features='*'` keeps the GSUB/GPOS tables WHOLE, which is what makes
# the ligatures survive the subset at all.
TEXT=$'fi ffl Hello AVATAR '
TEXT+=$'\u0633\u0644\u0627\u0645 \u0627\u0644\u0639\u0631\u0628\u064a\u0629'

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

echo "== subsetting $SRC"
# HarfBuzz's own runtime library, for `hb-subset` itself.
hb_dev="$(dirname "$(dirname "$HB_SUBSET")")"
LD_LIBRARY_PATH="$hb_dev/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
    "$HB_SUBSET" --text="$TEXT" --layout-features='*' --output-file="$tmp/subset.ttf" "$SRC"

size="$(wc -c < "$tmp/subset.ttf")"
echo "== subset is $size bytes; writing $OUT"

python3 - "$tmp/subset.ttf" "$OUT" "$size" <<'PY'
import sys

src, out, size = sys.argv[1], sys.argv[2], sys.argv[3]
data = open(src, 'rb').read()

header = '''/// The shaping fixture font, as bytes: a FreeSerif subset.
///
/// `scripts/make-canopy-shape-fixture.sh` regenerates this file. The bytes are
/// checked in so the gate needs no font installed and no `hb-subset`, and so the
/// glyph ids it pins are the same on every machine -- the argument
/// `canopy_text/src/fixtures/fixture_font.mo` makes for its synthetic face.
///
/// ## Why FreeSerif
///
/// GNU FreeFont is GPL-3-or-later WITH the Font Embedding Exception, which is
/// what makes embedding a subset lawful (the licence text sits beside these
/// bytes as `GPL.txt`). DejaVu Sans was the obvious alternative and it is
/// Bitstream Vera derived, so it is not OFL and `canopy_text`'s bundled-face
/// note already rejected it on exactly that ground. FreeSerif carries what this
/// mote exists to read:
///
///   * `GSUB` with a `liga` feature, so `"fi"` and `"ffl"` collapse to ONE glyph
///     each. `canopy_text` answers two and three.
///   * `GSUB` with Arabic joining forms plus a lam-alef ligature, so `"سلام"` is
///     an initial seen, a lam-alef and a final meem. `canopy_text` gives four
///     nominal glyphs with no contextual forms.
///   * `GPOS` kerning, so `"AVATAR"` tightens. `canopy_text` reads only a
///     legacy format-0 `kern` table; FreeSerif has both, and the point is that
///     HarfBuzz prefers `GPOS`, so the two shapers disagree measurably.
///   * RTL script data, so `Direction.rtl` reorders the run and the clusters
///     come back descending.
///
/// ## What is in the subset
///
/// Printable ASCII plus the Arabic letters of `"سلام"` and `"العربية"`. The
/// source face is ~2 MB; this is __SIZE__ bytes. Layout features are kept WHOLE
/// (`--layout-features='*'`) because the ligatures ARE the test.
///
/// ## The goldens
///
/// Every number in `../tests/shape_tests.mo` is what `hb-shape <this file>`
/// printed, so a mismatch means the BINDING is wrong rather than that the font
/// drifted -- and the script regenerates the fixture and those rows together.
'''

body = ["pub def fixture : List U8 := [\n"]
row = []
for b in data:
    row.append("0x%02Xu8," % b)
    if len(row) == 12:
        body.append("    " + " ".join(row) + "\n")
        row = []
if row:
    body.append("    " + " ".join(row) + "\n")
body.append("]\n")

open(out, 'w').write(header.replace("__SIZE__", size) + "".join(body))
PY

echo "make-canopy-shape-fixture: wrote $OUT ($size bytes)"
