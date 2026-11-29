// `canopy_text`'s line-breaking goldens: the Phase 3 gate, third part.
//
// The fixture font advances every glyph 500 units on a 1000 em, so at 16 px every
// character is exactly 8 px wide. That makes each expected break a piece of
// arithmetic the reader can check: a 32 px limit is four characters, and a word
// that does not fit moves whole.
//
// Kerning is deliberately NOT part of these expectations: `wrap` measures per
// code point (a kern pair across a break does not apply), which is what every
// engine does, and it keeps the arithmetic exact.
use std::list {List.intercalate}
use lib::bytes {Bytes, Bytes.of_list}
use lib::font {Font, Font.parse}
use lib::linebreak {
    Line, Line.byte_offset, Line.text, Line.width, breaks, longest_line, text_height,
    wrap, wrap_count, wrap_widths, is_space,
}
use lib::shape {shape, Shaped, Shaped.line_height}
use lib::fixtures::fixture_font {fixture}

// ═══ Helpers ═══

def font : Font := Font.parse (Bytes.of_list fixture)

/// The texts of `ls`, joined by `|`, so a golden reads as a picture of the break:
/// `"Hl|Hi"` is two lines.
def texts (ls : List Line) : String :=
    List.intercalate "|" (map_text ls)

#[terminating]
def map_text (ls : List Line) : List String :=
    match ls {
        List.empty => List.empty,
        List.cons l rest => List.cons (Line.text l) (map_text rest),
    }

/// Every line's width, joined by `,`.
def widths (ls : List Line) : String :=
    List.intercalate "," (map_width (wrap_widths ls))

#[terminating]
def map_width (ws : List F64) : List String :=
    match ws {
        List.empty => List.empty,
        List.cons w rest => List.cons (F64.to_string w) (map_width rest),
    }

// ═══ 1. Space classification ═══

#[test]
def test_space_classification_covers_the_four_whitespace_bytes : Bool :=
    Bool.and (is_space 32i64)
        (Bool.and (is_space 9i64) (Bool.and (is_space 10i64) (is_space 13i64)))

#[test]
def test_letters_are_not_break_opportunities : Bool :=
    // A LETTER must not break, and a space must. Both halves matter: a classifier
    // that answered `true` for everything would pass the second alone.
    if is_space 0x48i64 then false else is_space 0x20i64

// ═══ 2. Greedy wrapping ═══

#[test]
def test_a_string_that_fits_is_one_line : Bool :=
    // 4 characters at 8 px = 32 px, which fits a 32 px limit exactly.
    let ls : List Line := wrap font "HHHH" 16.0 32.0 in
    String.beq (texts ls) "HHHH"

#[test]
def test_an_over_long_word_keeps_one_line : Bool :=
    // Five characters are 40 px against a 32 px limit with no whitespace to break at,
    // so the word keeps its own over-wide line. Splitting it would need a
    // per-character break rule, and the visible over-wide line is the honest failure.
    let ls : List Line := wrap font "HHHHH" 16.0 32.0 in
    Bool.and (String.beq (texts ls) "HHHHH") (F64.beq (longest_line font "HHHHH" 16.0 32.0) 40.0)

#[test]
def test_two_words_break_at_the_space : Bool :=
    // "HH HH": at 32 px the first word fills the line, so the space is the break and
    // the trailing space is DROPPED -- the second line is "HH", not " HH".
    let ls : List Line := wrap font "HH HH" 16.0 32.0 in
    String.beq (texts ls) "HH|HH"

#[test]
def test_three_words_make_three_lines_at_four_characters : Bool :=
    let ls : List Line := wrap font "HH HH HH" 16.0 32.0 in
    String.beq (texts ls) "HH|HH|HH"

#[test]
def test_a_wider_limit_fits_two_words_on_one_line : Bool :=
    // "HH HH" is 40 px of glyphs plus one space (8) = 40 px total... at 40 px the
    // whole string fits, spaces included.
    let ls : List Line := wrap font "HH HH" 16.0 40.0 in
    String.beq (texts ls) "HH HH"

#[test]
def test_words_are_never_split_mid_word : Bool :=
    // "HHH" is 24 px against a 20 px limit: it keeps its own over-wide line rather
    // than being broken, and the next word starts a new one.
    let ls : List Line := wrap font "HHH HH" 16.0 20.0 in
    Bool.and (String.beq (texts ls) "HHH|HH") (F64.beq (longest_line font "HHH HH" 16.0 20.0) 24.0)

#[test]
def test_a_whitespace_run_collapses_to_one_space : Bool :=
    // Three spaces between two words are normalized to one, so the measured line is
    // what is drawn: "HH HH" is 40 px, not 56.
    let ls : List Line := wrap font "HH   HH" 16.0 40.0 in
    Bool.and (String.beq (texts ls) "HH HH") (F64.beq (longest_line font "HH   HH" 16.0 40.0) 40.0)

#[test]
def test_an_empty_string_is_one_empty_line : Bool :=
    // Not zero lines: a text widget with an empty value still occupies a line box,
    // and every layout pass relies on that (a zero-height label would collapse).
    let ls : List Line := wrap font "" 16.0 100.0 in
    String.beq (texts ls) ""

#[test]
def test_an_empty_string_counts_as_one_line : Bool :=
    I64.beq (wrap_count font "" 16.0 100.0) 1i64

// ═══ 3. Line metrics ═══

#[test]
def test_each_line_is_measured_in_pixels : Bool :=
    let ls : List Line := wrap font "HH HH" 16.0 32.0 in
    String.beq (widths ls) "16,16"

#[test]
def test_a_line_records_its_byte_offset : Bool :=
    // The second line starts just past the space, at byte 3.
    let ls : List Line := wrap font "HH HH" 16.0 32.0 in
    match ls {
        List.cons first_ rest =>
            match rest {
                List.cons second _ => I64.beq (Line.byte_offset second) 3i64,
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_wrap_count_agrees_with_the_line_list : Bool :=
    I64.beq (wrap_count font "HH HH HH" 16.0 32.0) 3i64

#[test]
def test_longest_line_is_the_widest_of_the_breaks : Bool :=
    // "H" (8) then "HHH" (24): the container wants 24, not 32.
    F64.beq (longest_line font "H HHH" 16.0 32.0) 24.0

#[test]
def test_text_height_is_the_line_count_times_the_line_height : Bool :=
    // Three lines at 17.92 px. The product is NOT exactly 53.76 in binary (17.92 is
    // not a dyadic value), so the assertion is against the same expression the
    // implementation uses rather than against a decimal literal -- the exactness the
    // other goldens rely on needs a dyadic size, and 17.92 is not one.
    let lh : F64 := 17.92 in
    F64.beq (text_height font "HH HH HH" 16.0 32.0) (I64.to_f64 3i64 * lh)

// ═══ 4. Hard breaks ═══

#[test]
def test_hard_breaks_split_only_on_newlines : Bool :=
    // No re-flow: "HHHH HHHH" stays on one line however wide it is.
    let ls : List Line := breaks font "HHHH HHHH\nH" 16.0 in
    String.beq (texts ls) "HHHH HHHH|H"

#[test]
def test_a_trailing_newline_yields_an_empty_final_line : Bool :=
    // A text area showing "a\n" has two lines, the second empty, so a caret can sit
    // there. This is the difference from `wrap`, which would report one line.
    let ls : List Line := breaks font "H\n" 16.0 in
    String.beq (texts ls) "H|"

#[test]
def test_hard_break_lines_are_measured_too : Bool :=
    let ls : List Line := breaks font "HH\nHHHH" 16.0 in
    String.beq (widths ls) "16,32"

// ═══ 5. The shaping seam ═══

#[test]
def test_a_lines_width_matches_shaping_the_same_text : Bool :=
    // The invariant the two measurement paths must share: `wrap` measures per code
    // point, `shape` measures the whole run, and for text with no kern pair they
    // must agree to the bit.
    let ls : List Line := wrap font "Hl Hl" 16.0 40.0 in
    match ls {
        List.empty => false,
        List.cons l _ =>
            let s : Shaped := shape font (Line.text l) 16.0 in
            F64.beq (Line.width l) (Shaped.width s),
    }

#[test]
def test_a_wrapped_line_keeps_its_words_in_order : Bool :=
    // `place` builds the current line by consing, so `close_line` must reverse it.
    // A missing reverse gives a line whose words are backwards -- visible only when
    // the line is actually drawn.
    let ls : List Line := wrap font "hello world" 16.0 1000.0 in
    match ls {
        List.cons l _ => String.beq (Line.text l) "hello world",
        List.empty => false,
    }
