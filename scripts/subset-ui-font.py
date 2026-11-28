"""Build `motes/canopy_text/src/fixtures/ui_font.mo`: the bundled UI font.

Run with a Python that has `fonttools` (`pip install fonttools`). The output is
checked in, so this script exists to make the font REPRODUCIBLE and to record
where it came from -- not to run in CI.

    python3 scripts/subset-ui-font.py

## Why this face

Nunito Regular. The plan asks for an OFL font, and Nunito is SIL Open Font
License 1.1 (nameID 13 in its own `name` table says so; the licence text is
checked in beside the bytes as `OFL.txt`). DejaVu Sans, the obvious choice on
any Linux box, is Bitstream Vera derived and is NOT OFL, which is why it is not
what ships.

## Why a subset

The full face is 172 KB; a `List U8` literal for it would be a half-megabyte of
Monad source. The subset keeps printable ASCII plus the typographic characters
a UI actually uses, which is 12.7 KB -- readable in a diff, greppable, and
enough for the windowed example's labels.

## What is dropped

`GSUB`/`GPOS`/`GDEF`/`MATH` and the TrueType hinting programs. `canopy_text`
has no layout engine, so it reads `cmap`, `glyf`, `hmtx`, `head`, `hhea`,
`maxp`, `loca` and a format-0 `kern` table and nothing else. Nunito's kerning
lives in `GPOS` and is therefore absent from the subset: `canopy_text/src/
kern.mo` and its synthetic fixture are what pin kerning, and a proportional
face lays out fine without it.
"""
import os

from fontTools import subset
from fontTools.ttLib import TTFont

# The source face, as it sits in this repo's development shell (nixpkgs'
# `element-web`, which vendors the Google Fonts build of Nunito).
SRC = ("/nix/store/7ambcv6sny4nkpra0371rm8r545vzi60-element-web-1.11.89"
       "/fonts/Nunito/Nunito-Regular.d3e2991.ttf")

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_TTF = os.path.join(HERE, "..", "motes", "canopy_text", "src", "fixtures", "ui_font.ttf")
OUT_MO = os.path.join(HERE, "..", "motes", "canopy_text", "src", "fixtures", "ui_font.mo")

# ASCII 0x20..0x7E plus curly quotes, en/em dash, ellipsis, bullet, middle dot
# and the four arrows.
EXTRA = "\u2018\u2019\u201c\u201d\u2013\u2014\u2026\u2022\u00b7\u2190\u2192\u2191\u2193"
TEXT = "".join(chr(c) for c in range(0x20, 0x7F)) + EXTRA


def subset_font() -> bytes:
    subset.main([
        SRC,
        "--output-file=" + OUT_TTF,
        "--text=" + TEXT,
        "--layout-features=kern",
        "--no-hinting",
        "--drop-tables+=DSIG,GSUB,GPOS,GDEF,MATH,prep,fpgm,cvt ,gasp,VORG",
        "--recalc-bounds",
    ])
    return open(OUT_TTF, "rb").read()


def monad_module(data: bytes, font: TTFont) -> str:
    cmap = font.getBestCmap()
    hmtx = font["hmtx"]

    def adv(ch: str) -> int:
        return hmtx[cmap[ord(ch)]][0]

    # The bytes are emitted as a BALANCED TREE of `List U8` chunks, not one
    # long literal. The Rust bootstrap host's checker is quadratic in how many
    # byte literals a single def carries: measured 2026-11-28 with
    # `systemd-run -p MemoryMax=2G`, one def of 1450 `0x..u8` elements checks
    # in a second and one of 1500 is killed at the cap, and 12688 in one def
    # (the size this face needs) exhausts 12G. So `CHUNK` is the largest
    # per-def count that is comfortably inside the ceiling, and the defs are
    # joined by a balanced `++` tree -- a LEFT fold `p0 ++ p1 ++ ...` is just
    # as bad at the top of the spine (two defs of 1200 already OOM), while a
    # 7-deep balanced tree over 127 chunks checks at 2G.
    #
    # Why this matters, and why it is not cosmetic: `scripts/check-corpus.sh`
    # (CI's `Rust corpus check`, under an 8G cap) sweeps `examples/`, and
    # `examples/canopy_counter.mo` reaches these bytes through
    # `canopy_text::bundled`. A single-literal `ui_font` made that step die
    # with exit 137 before it had checked a single file.
    CHUNK = 100
    chunks = [data[i:i + CHUNK] for i in range(0, len(data), CHUNK)]
    parts = []
    names = []
    for idx, c in enumerate(chunks):
        name = "ui_font_part_%d" % idx if idx else "ui_font_part"
        rows = ["def %s : List U8 := [" % name]
        for i in range(0, len(c), 12):
            rows.append("    " + " ".join("0x%02Xu8," % b for b in c[i:i + 12]))
        rows.append("]")
        parts.append("\n".join(rows))
        names.append(name)

    level = 0
    while len(names) > 1:
        nxt = []
        for i in range(0, len(names), 2):
            if i + 1 < len(names):
                name = "ui_font_join_%d_%d" % (level, i // 2)
                parts.append(
                    "def %s : List U8 := List.append %s %s" % (name, names[i], names[i + 1])
                )
                nxt.append(name)
            else:
                nxt.append(names[i])
        names = nxt
        level += 1

    body = "\n\n".join(parts)

    head = font["head"]
    hhea = font["hhea"]
    n_glyphs = font["maxp"].numGlyphs
    formats = sorted({t.format for t in font["cmap"].tables})
    platforms = sorted({t.platformID for t in font["cmap"].tables})

    header = '''/// The bundled UI font: Nunito Regular, subset to what a Canopy UI uses.
///
/// Checked in as bytes for the reasons `fixtures/fixture_font.mo` gives -- a
/// golden test must not depend on which fonts a machine has, both hosts must be
/// able to read it, and a font's every byte matters. Unlike the fixture, this
/// one is a face people can READ: `canopy_desktop`'s windowed example draws its
/// labels with it, so what the gate compares is real glyphs rather than boxes.
///
/// ## Provenance and licence
///
/// Copyright 2014 The Nunito Project Authors
/// (https://github.com/googlefonts/NunitoFont). Licensed under the SIL Open
/// Font License, Version 1.1 -- the face's own `name` table (nameID 13) says so.
/// `OFL.txt` beside this file is the licence text, and it travels with any
/// redistribution of these bytes.
///
/// DejaVu Sans was the other candidate and is NOT used: it descends from
/// Bitstream Vera, whose licence is not the OFL the plan asks for. Nunito also
/// has far fewer glyphs for an OFL sans, and its rounded terminals make a
/// rasterizer's off-by-one visible rather than merely plausible.
///
/// ## What is in the file
///
/// `upem` {upem}, {n_glyphs} glyphs, `cmap` format(s) {formats} on platform(s)
/// {platforms}, `numberOfHMetrics` {n_hmetrics} (every advance written out --
/// the `hmtx` TAIL rule is pinned by `fixtures/fixture_font.mo` instead, which
/// has `numberOfHMetrics = 1` precisely to force it).
///
/// `hhea`: ascender {asc}, descender {desc}, lineGap {gap}. At 16 px the line
/// height is {lh} and the ascent is {ascent16} -- real numbers from a real face,
/// and the ones a windowed label lays out at.
///
/// Real advances, in units. Proportional, which is the point: the Phase 3
/// placeholder advanced every character equally.
///
/// | char | advance |
/// |------|---------|
/// | ` `  | {sp:>7} |
/// | `.`  | {dot:>7} |
/// | `i`  | {i:>7} |
/// | `H`  | {hh:>7} |
/// | `m`  | {m:>7} |
/// | `W`  | {ww:>7} |
///
/// ## What was dropped, and why
///
/// `GSUB`/`GPOS`/`GDEF`/`MATH` and the TrueType hinting programs: `canopy_text`
/// has no layout engine, so it reads `cmap`, `glyf`, `hmtx`, `head`, `hhea`,
/// `maxp`, `loca` and a format-0 `kern` table and nothing else. Nunito's
/// kerning lives in `GPOS` and is therefore absent here -- `kern.mo` and its
/// synthetic fixture are what pin kerning, and a proportional face does not need
/// it to lay out.
///
/// Generated by `scripts/subset-ui-font.py`; do not hand-edit.
///
/// The bytes are a chunked, balanced `List.append` tree rather than one
/// literal: see the generator's `CHUNK` note for the bootstrap host's per-def
/// ceiling and the corpus check that made it matter.
'''.format(
        upem=head.unitsPerEm, n_glyphs=n_glyphs, formats=formats, platforms=platforms,
        n_hmetrics=hhea.numberOfHMetrics, asc=hhea.ascent, desc=hhea.descent,
        gap=hhea.lineGap,
        lh=round((hhea.ascent - hhea.descent + hhea.lineGap) / head.unitsPerEm * 16, 3),
        ascent16=round(hhea.ascent / head.unitsPerEm * 16, 3),
        sp=adv(" "), dot=adv("."), i=adv("i"), hh=adv("H"), m=adv("m"), ww=adv("W"),
    )
    return header + body + "\n\npub def ui_font : List U8 := " + names[0] + "\n"


def main() -> None:
    data = subset_font()
    font = TTFont(OUT_TTF)
    open(OUT_MO, "w").write(monad_module(data, font))
    print("wrote %s (%d bytes of font, %d glyphs)" % (OUT_MO, len(data), font["maxp"].numGlyphs))


if __name__ == "__main__":
    main()
