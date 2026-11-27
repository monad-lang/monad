// `canopy_text`'s parse and metric goldens: the Phase 3 gate, first half.
//
// Every expected number in this file was cross-checked against `fontTools`'
// reading of the same bytes (`fixtures/fixture_font.mo` documents the font table
// by table). That is what makes these goldens a check on the PARSER rather than a
// snapshot of whatever it happened to produce: an implementation bug and a
// golden written from its output would agree with each other and both be wrong.
//
// The font's own numbers are deliberately round (a 1000-unit em, six 500-unit
// advances) so an exact `F64.beq` is available at the sizes below -- 16 px and
// 10 px both divide 500 by 1000 into a dyadic value, and 32 px doubles it.
use lib::bytes {Bytes, Bytes.of_list}
use lib::sfnt {FontKind, Sfnt, Sfnt.find, Sfnt.has, Sfnt.parse, Sfnt.table_length}
use lib::metrics {Metrics, Metrics.advance, Metrics.lsb, Metrics.line_units, Metrics.parse}
use lib::cmap {Cmap, Cmap.lookup, Cmap.parse}
use lib::kern {Kern, Kern.lookup, Kern.pair_count, Kern.parse}
use lib::font {
    Font, Font.advance_units, Font.glyph, Font.line_height, Font.ascent, Font.descent,
    Font.num_glyphs, Font.parse, Font.units_per_em,
}
use lib::fixtures::fixture_font {fixture}
use canopy_layout {Rect, Size}

// ═══ Helpers ═══

def bytes : Bytes := Bytes.of_list fixture

def sfnt : Sfnt := Sfnt.parse bytes

def metrics : Metrics := Metrics.parse bytes sfnt

def cmap : Cmap := Cmap.parse bytes sfnt (num_glyphs_of metrics)

def kern : Kern := Kern.parse bytes sfnt

def font : Font := Font.parse bytes

/// `m`'s glyph count, through its own def: a record projection cannot be an
/// argument, so the count is bound first.
def num_glyphs_of (m : Metrics) : I64 := m.num_glyphs

/// `o`'s payload, or `-1`. A parse test wants to say "this tag is at this
/// offset", and an absence should read as a failure rather than as a crash.
def or_neg (o : Option I64) : I64 :=
    match o {
        Option.some v => v,
        Option.none => 0i64 - 1i64,
    }

def size_is (s : Size) (w : F64) (h : F64) : Bool :=
    Bool.and (F64.beq s.width w) (F64.beq s.height h)

// ═══ 1. The sfnt directory ═══

#[test]
def test_fixture_is_a_truetype_font : Bool :=
    let s : Sfnt := Sfnt.parse bytes in
    kind_is_truetype s.kind

/// Whether `k` is `truetype`. Its own def so the match is on a BINDER: matching on
/// `(Sfnt.parse bytes).kind`, a projection off a call result, is an infix `.` the
/// bootstrap host refuses.
def kind_is_truetype (k : FontKind) : Bool :=
    match k {
        FontKind.truetype => true,
        FontKind.cff => false,
        FontKind.unknown => false,
    }

#[test]
def test_directory_has_eleven_tables : Bool :=
    I64.beq (Sfnt.table_count sfnt) 11i64

#[test]
def test_directory_finds_every_required_table : Bool :=
    Bool.and (Sfnt.has sfnt "head")
        (Bool.and (Sfnt.has sfnt "hhea")
            (Bool.and (Sfnt.has sfnt "hmtx")
                (Bool.and (Sfnt.has sfnt "maxp")
                    (Bool.and (Sfnt.has sfnt "cmap")
                        (Bool.and (Sfnt.has sfnt "glyf")
                            (Bool.and (Sfnt.has sfnt "loca")
                                (Bool.and (Sfnt.has sfnt "kern") true)))))))

#[test]
def test_directory_reports_a_missing_table_as_absent : Bool :=
    if Sfnt.has sfnt "GPOS" then false else if Sfnt.has sfnt "gsub" then false else true

#[test]
def test_head_is_at_its_documented_offset : Bool :=
    I64.beq (or_neg (Sfnt.find sfnt "head")) 188i64

#[test]
def test_glyf_is_at_its_documented_offset : Bool :=
    I64.beq (or_neg (Sfnt.find sfnt "glyf")) 520i64

#[test]
def test_table_length_reads_the_directory_entry : Bool :=
    Bool.and (I64.beq (Sfnt.table_length bytes sfnt "head") 54i64)
        (I64.beq (Sfnt.table_length bytes sfnt "hmtx") 14i64)

#[test]
def test_a_truncated_file_has_no_tables : Bool :=
    let tiny : Sfnt := Sfnt.parse (Bytes.of_list [0u8, 1u8, 0u8, 0u8]) in
    Bool.and (Bool.not (Sfnt.has tiny "glyf")) (I64.beq (Sfnt.table_count tiny) 0i64)

// ═══ 2. head / hhea / maxp / hmtx ═══

#[test]
def test_units_per_em_is_1000 : Bool :=
    I64.beq (Metrics.upem metrics) 1000i64

#[test]
def test_num_glyphs_is_six : Bool :=
    I64.beq (Metrics.glyph_count metrics) 6i64

#[test]
def test_number_of_hmetrics_is_one : Bool :=
    // The tail rule's precondition: only glyph 0 has a longHorMetric record, so
    // every other glyph shares advance[0] and takes its side bearing from the tail.
    I64.beq (Metrics.h_metric_count metrics) 1i64

#[test]
def test_ascent_descent_and_line_gap : Bool :=
    Bool.and (I64.beq (Metrics.ascender metrics) 800i64)
        (Bool.and (I64.beq (Metrics.descender metrics) (0i64 - 200i64)) (I64.beq (Metrics.gap metrics) 120i64))

#[test]
def test_line_units_is_ascent_minus_descent_plus_gap : Bool :=
    // 800 - (-200) + 120 = 1120, in font units.
    I64.beq (Metrics.line_units metrics) 1120i64

#[test]
def test_loca_is_the_short_format : Bool :=
    I64.beq (Metrics.loca_format metrics) 0i64

#[test]
def test_every_glyph_advances_500_through_the_hmtx_tail : Bool :=
    // numberOfHMetrics is 1, so glyphs 1..5 come from the TAIL: advance[0] is
    // repeated and each glyph's lsb comes from the tail array. An implementation
    // that indexed hmtx by glyph id would read past the table (Bytes.at clamps to
    // 0), so this is the test that catches that bug.
    Bool.and (I64.beq (Metrics.advance metrics bytes 0i64) 500i64)
        (Bool.and (I64.beq (Metrics.advance metrics bytes 1i64) 500i64)
            (Bool.and (I64.beq (Metrics.advance metrics bytes 3i64) 500i64)
                (I64.beq (Metrics.advance metrics bytes 5i64) 500i64)))

#[test]
def test_side_bearings_come_from_the_hmtx_tail : Bool :=
    // gid 0's lsb is its longHorMetric's second word (50); 1..5 come from the tail
    // array. Reading the tail as if it were the long array would give 0 for all.
    Bool.and (I64.beq (Metrics.lsb metrics bytes 0i64) 50i64)
        (Bool.and (I64.beq (Metrics.lsb metrics bytes 1i64) 0i64)
            (Bool.and (I64.beq (Metrics.lsb metrics bytes 2i64) 100i64)
                (Bool.and (I64.beq (Metrics.lsb metrics bytes 3i64) 200i64)
                    (Bool.and (I64.beq (Metrics.lsb metrics bytes 4i64) 220i64)
                        (I64.beq (Metrics.lsb metrics bytes 5i64) 100i64)))))

#[test]
def test_a_negative_glyph_advances_nothing : Bool :=
    // An out-of-range INDEX is a caller bug, and the honest answer is 0 rather than
    // a neighbouring table's word. (A gid PAST numHMetrics is not out of range: the
    // hmtx tail repeats the last advance, which the test above pins.)
    Bool.and (I64.beq (Metrics.advance metrics bytes (0i64 - 1i64)) 0i64)
        (Bool.and (I64.beq (Metrics.advance metrics bytes 6i64) 500i64)
            (I64.beq (Metrics.advance metrics bytes 999i64) 500i64))

// ═══ 3. cmap ═══

#[test]
def test_cmap_maps_the_five_documented_code_points : Bool :=
    Bool.and (I64.beq (Cmap.lookup cmap bytes 0x20i64) 1i64)
        (Bool.and (I64.beq (Cmap.lookup cmap bytes 0x48i64) 2i64)
            (Bool.and (I64.beq (Cmap.lookup cmap bytes 0x49i64) 5i64)
                (Bool.and (I64.beq (Cmap.lookup cmap bytes 0x69i64) 3i64)
                    (I64.beq (Cmap.lookup cmap bytes 0x6Ci64) 4i64))))

#[test]
def test_an_unmapped_code_point_is_notdef : Bool :=
    Bool.and (I64.beq (Cmap.lookup cmap bytes 0x41i64) 0i64)
        (I64.beq (Cmap.lookup cmap bytes 0x1F600i64) 0i64)

#[test]
def test_the_fixture_cmap_is_a_single_format4_subtable : Bool :=
    // `Cmap.preferred` picks format 4 first; the fixture has one subtable, so the
    // whole lookup above went through format 4's segment arithmetic.
    match Cmap.first_subtable cmap {
        Option.some p =>
            match p {
                Pair.pair fmt _ => I64.beq fmt 4i64,
            },
        Option.none => false,
    }

#[test]
def test_format4_answers_through_the_segment_delta : Bool :=
    // Called at the subtable's own absolute offset, outside `Cmap.lookup`'s
    // preference loop: the font has no `idRangeOffset` segments, so every mapping
    // goes through idDelta, `gid = (cp + delta) mod 65536`.
    match Cmap.first_subtable cmap {
        Option.some p =>
            match p {
                Pair.pair fmt off => I64.beq (Cmap.format4 bytes off 0x48i64) 2i64,
            },
        Option.none => false,
    }

#[test]
def test_a_glyph_id_past_num_glyphs_is_rejected : Bool :=
    // A cmap that maps into the void is a broken font; `.notdef` is the honest
    // answer, and this pins the numGlyphs check rather than trusting the font.
    let m : Cmap := Cmap.parse bytes sfnt 2i64 in
    I64.beq (Cmap.lookup m bytes 0x49i64) 0i64

// ═══ 4. kern ═══

#[test]
def test_kern_has_two_pairs : Bool :=
    I64.beq (Kern.pair_count kern) 2i64

#[test]
def test_kern_lookup_is_a_no_op_without_a_table : Bool :=
    // The shape a font with GPOS-only kerning takes, and the reason a shell need
    // not check for the table: `Kern.empty` answers 0 for every pair.
    Bool.and (I64.beq (Kern.pair_count Kern.empty) 0i64)
        (I64.beq (Kern.lookup Kern.empty bytes 2i64 3i64) 0i64)

#[test]
def test_kern_reads_the_documented_pairs : Bool :=
    Bool.and (I64.beq (Kern.lookup kern bytes 2i64 3i64) (0i64 - 40i64))
        (I64.beq (Kern.lookup kern bytes 3i64 2i64) (0i64 - 40i64))

#[test]
def test_an_unpaired_pair_kerns_by_zero : Bool :=
    Bool.and (I64.beq (Kern.lookup kern bytes 2i64 2i64) 0i64)
        (I64.beq (Kern.lookup kern bytes 0i64 0i64) 0i64)

#[test]
def test_a_missing_kern_table_answers_zero : Bool :=
    I64.beq (Kern.lookup Kern.empty bytes 2i64 3i64) 0i64

#[test]
def test_kern_scan_still_reaches_the_pair_after_a_miss : Bool :=
    // (H, l) sorts between (H, i) and (i, H) and is absent, so the scan must walk
    // PAST it rather than stopping at the first non-match -- an early stop on
    // `l != left` would lose (i, H).
    Bool.and (I64.beq (Kern.lookup kern bytes 2i64 4i64) 0i64)
        (I64.beq (Kern.lookup kern bytes 3i64 2i64) (0i64 - 40i64))

#[test]
def test_kern_scan_stops_once_past_every_pair : Bool :=
    // A pair sorting after the whole table is a miss without a full walk.
    I64.beq (Kern.lookup kern bytes 4i64 4i64) 0i64

// ═══ 5. The Font façade's scaling ═══

#[test]
def test_font_reports_its_design_grid : Bool :=
    Bool.and (I64.beq (Font.units_per_em font) 1000i64)
        (I64.beq (Font.num_glyphs font) 6i64)

#[test]
def test_font_glyph_goes_through_cmap : Bool :=
    Bool.and (I64.beq (Font.glyph font 0x48i64) 2i64) (I64.beq (Font.glyph font 0x41i64) 0i64)

#[test]
def test_advance_units_is_exact : Bool :=
    I64.beq (Font.advance_units font 2i64) 500i64

#[test]
def test_line_height_scales_exactly_at_16px : Bool :=
    // 1120 units at 16 px on a 1000 em = 17.92 px.
    F64.beq (Font.line_height font 16.0) 17.92

#[test]
def test_ascent_and_descent_scale_exactly_at_16px : Bool :=
    // 800 -> 12.8; -200 -> 3.2 as a POSITIVE distance below the baseline.
    Bool.and (F64.beq (Font.ascent font 16.0) 12.8) (F64.beq (Font.descent font 16.0) 3.2)

#[test]
def test_ascent_plus_descent_plus_gap_is_the_line_height : Bool :=
    // The three pieces must add up, which is the invariant a line box relies on:
    // 12.8 + 3.2 + 1.92 = 17.92.
    let gap : F64 := I64.to_f64 (Metrics.gap metrics) * 16.0 / I64.to_f64 (Metrics.upem metrics) in
    F64.beq (Font.ascent font 16.0 + Font.descent font 16.0 + gap) (Font.line_height font 16.0)
