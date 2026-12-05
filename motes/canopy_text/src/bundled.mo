/// The bundled UI font, parseable without a file on disk.
///
/// `fixtures/ui_font.mo` carries the bytes; this module is the seam the rest of
/// the crate (and `canopy_desktop`) uses, so no consumer has to know a fixture
/// module's name. The bytes are a SUBSET of Nunito Regular (SIL OFL 1.1 -- see
/// `fixtures/OFL.txt` and `scripts/subset-ui-font.py`), which is what makes a
/// windowed label readable rather than a row of placeholder boxes.
///
/// ## Why a bundled face at all
///
/// `plans/library-ideas/canopy.md` Phase 3 deferred this to Phase 5 as "a
/// packaging decision about which face and which licence file". The decision,
/// recorded here:
///
///   * **Nunito Regular**, because the plan asks for an OFL face and Nunito is
///     SIL OFL 1.1. Its `name` table says so (nameID 13), which is the evidence
///     a licence review wants.
///   * **Checked-in bytes, not a file read**, because `canopy_text`'s metrics
///     tests run on both hosts and neither has a reliable way to find a data
///     file relative to a mote -- the same reason `fixtures/fixture_font.mo`
///     exists. A windowed example therefore needs no font discovery and behaves
///     identically on a machine with no fonts installed.
///   * **A subset**, because the full face is 172 KB and a `List U8` literal for
///     it would be half a megabyte of source. The subset is 12.7 KB: printable
///     ASCII plus curly quotes, dashes, ellipsis, bullet and four arrows.
use canopy_layout {TextMetrics}
use lib::bytes {Bytes}
use lib::fixtures::ui_font {ui_font}
use lib::font {Font, Font.parse}
use lib::linebreak {Font.text_metrics}

/// The bundled font's bytes.
pub def bytes (u : Unit) : List U8 := ui_font

/// The bundled font's bytes, wrapped once for the whole process.
///
/// The wrap is `Array.from_list` over 12.7 KB -- cheap in isolation, but the old
/// `font`/`metrics` called it on EVERY invocation and a frame calls them for the
/// measurer and again for the face. Measured at 300-420 ms per call on this
/// machine, which is what made the first frame of every example take most of a
/// second.
///
/// This used to be a per-call `Bytes.of_list` because a top-level `def` that
/// CALLS another def was said to emit an undefined symbol self-hosted
/// (`canopy_raster`'s Phase 4 notes). That is no longer true -- a top-level
/// `def cached : Bytes := Bytes.of_list [...]` compiles and runs -- so the
/// comment outlived the bug it described.
def bundled_bytes : Bytes := Bytes.of_list ui_font

/// The bundled font, parsed ONCE per process.
///
/// `Font.parse` is offset arithmetic over `bundled_bytes`, so this is the whole
/// parse cost paid once rather than once per call. A `Font` is an immutable set
/// of table indices, so sharing one is safe.
def bundled_font : Font := Font.parse bundled_bytes

/// The bundled font, parsed.
pub def font (u : Unit) : Font := bundled_font

/// The bundled font as a layout measurer -- what a windowed app passes to
/// `canopy_desktop`'s `run`.
pub def metrics (u : Unit) : TextMetrics := Font.text_metrics bundled_font
