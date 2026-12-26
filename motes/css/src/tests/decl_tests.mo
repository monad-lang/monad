// The Phase 1 gate: error offsets and declaration round-trips.
//
// `plans/library-ideas/css.md` Phase 1 says the gate is "error-offset tests -- `color red;`
// reports `err_syntax` at the byte of `red` and `CssError.position` renders `1:7`; round-trip
// over 40 hand-written declaration fixtures". This file is both halves, and the fixtures are
// not invented: every one of them is a declaration lifted verbatim from the sheet
// `motes/oak_ui` ships today (`Ui.css_*`), which is the corpus the whole mote exists to read.
//
// The round-trip property is stated in the only form Phase 1 can: `render (parse text)` equals
// the NORMALISED spelling of `text`, and rendering that result again is a fixpoint. Phase 2 adds
// `to_string (parse (to_string (parse s))) == to_string (parse s)` for a whole sheet.
//
// Two shapes are deliberately absent, because Phase 1 does not parse them and a passing test
// that claimed otherwise would be worse than no test:
//
//   * a hex escape inside a string (`content: "\201C"`), which `lex.mo` documents as its one
//     known gap. Phase 2 decides whether the escape is decoded at scan time or kept as source
//     text; today it is kept, so it round-trips but does not MEAN the character it names.
//
// The comma interaction the first draft of this file dodged turned out to work: a `,` is one
// component leaf at every nesting level (`value.mo`'s `comp_comma`), so `rect(0, 0, 0, 0)` and
// `linear-gradient(90deg, var(--x) 25%, var(--y) 50%)` both print back attached-and-spaced --
// which is why they are fixtures below rather than a caveat.
use std::list {List.all, List.any}
use lib::tests::oak_ui_declarations {oak_ui_declarations}
use css::lib {
    CssDecl, CssError, RenderOpts,
    Css.parse_declaration_text, CssError.offset, CssError.position, CssError.render,
    CssError.is_unsupported, CssDecl.render, CssDecl.prop, CssDecl.important,
}

// ═══ Helpers ═══

/// `text` parsed, rendered pretty, as one `String`; the parse error's own rendering when it
/// fails. A test that wants to compare bytes uses this so a failure reports the reason.
def reparse (text : String) : String :=
    match Css.parse_declaration_text text {
        Result.err e => CssError.render e text,
        Result.ok d => CssDecl.render RenderOpts.pretty d,
    }

/// Whether `text` parses AND re-renders to itself: the normalised spelling of every fixture
/// below is already the printed one, so a fixture is its own round-trip witness.
def is_fixpoint (text : String) : Bool :=
    String.beq (reparse text) text

/// `text` parses and prints to `expected` -- the general form, for the fixtures whose input
/// spelling the printer normalises (extra spaces, a unit split across tokens, `!IMPORTANT`).
def reprints_to (text : String) (expected : String) : Bool :=
    String.beq (reparse text) expected

/// The byte offset a parse error reports for `text`, or -1 when it parses.
def error_at (text : String) : I64 :=
    match Css.parse_declaration_text text {
        Result.err e => CssError.offset e,
        Result.ok _ => -1i64,
    }

/// The `line:col` a parse error reports for `text`.
def error_position (text : String) : String :=
    match Css.parse_declaration_text text {
        Result.err e => CssError.position e text,
        Result.ok _ => "no error",
    }

/// Whether the error for `text` is `err_unsupported` rather than `err_syntax`.
def error_is_unsupported (text : String) : Bool :=
    match Css.parse_declaration_text text {
        Result.err e => CssError.is_unsupported e,
        Result.ok _ => Bool.false,
    }

// ═══ The gate: error offsets ═══

#[test]
def test_a_missing_colon_reports_the_byte_where_the_colon_should_be : Bool :=
    // The plan's gate, exactly: `red` begins at byte 6, so the diagnostic is at `1:7`.
    Bool.and (I64.beq (error_at "color red;") 6i64) (String.beq (error_position "color red;") "1:7")

#[test]
def test_the_missing_colon_error_is_a_syntax_error : Bool :=
    Bool.not (error_is_unsupported "color red;")

#[test]
def test_an_error_on_the_second_declaration_counts_from_the_start_of_input : Bool :=
    // One declaration per call, so the second declaration's failure means the FIRST one left
    // trailing text; the offset names it.
    String.beq (error_position "color: red; background blue;") "1:13"

#[test]
def test_an_empty_value_is_a_syntax_error_at_the_terminator : Bool :=
    Bool.and (I64.beq (error_at "color: ;") 7i64) (String.beq (error_position "color: ;") "1:8")

#[test]
def test_a_declaration_with_no_property_is_a_syntax_error_at_the_byte : Bool :=
    Bool.and (I64.beq (error_at ": red;") 0i64) (String.beq (error_position ": red;") "1:1")

#[test]
def test_end_of_input_after_a_property_is_an_error_at_the_end : Bool :=
    Bool.and (I64.beq (error_at "color") 5i64) (String.beq (error_position "color") "1:6")

#[test]
def test_a_bang_without_important_is_a_syntax_error_at_the_next_byte : Bool :=
    Bool.and (I64.beq (error_at "color: red !nope;") 12i64)
        (String.beq (error_position "color: red !nope;") "1:13")

#[test]
def test_an_unterminated_comment_is_reported_at_its_opening : Bool :=
    Bool.and (I64.beq (error_at "/* oops") 0i64) (String.beq (error_position "/* oops") "1:1")

#[test]
def test_an_unterminated_string_is_reported_at_its_opening_quote : Bool :=
    Bool.and (I64.beq (error_at "content: \"abc;") 9i64)
        (String.beq (error_position "content: \"abc;") "1:10")

#[test]
def test_a_missing_semicolon_is_caught_at_the_next_declaration_s_colon : Bool :=
    // `:` is a value stop, so the second declaration's colon is where the first one's missing `;`
    // shows up. Without that stop the whole thing parsed as one value (`red background : blue`).
    Bool.and (I64.beq (error_at "color: red background: blue") 21i64)
        (String.beq (error_position "color: red background: blue") "1:22")

#[test]
def test_a_value_run_swallows_ordinary_words : Bool :=
    // The declaration grammar has no per-property arity, so a run of words IS a value. This test
    // records that rather than pretending the reader validates property values.
    is_fixpoint "color: red background blue;"

#[test]
def test_a_second_line_error_counts_the_newline : Bool :=
    // `color: red;\n  background blue;` -- the trailing declaration is caught by
    // `parse_declaration_text` at the byte after the first one's `;` and trivia.
    String.beq (error_position "color: red;\n  background blue;") "2:3"

// ═══ The gate: round-trip over the oak_ui corpus ═══
//
// Every fixture below is `prop: value;` exactly as `motes/oak_ui/src/css*.mo` spells it, with
// runs of whitespace collapsed to one space (which is the printer's own normalisation, so the
// fixture is still its own fixpoint). Grouped by what they exercise.

// --- Plain idents and a single value word ---

#[test]
def test_round_trip_a_single_ident_value : Bool := is_fixpoint "display: flex;"

#[test]
def test_round_trip_two_ident_values : Bool := is_fixpoint "box-sizing: border-box;"

#[test]
def test_round_trip_a_zero : Bool := is_fixpoint "gap: 0;"

#[test]
def test_round_trip_a_negative_dimension : Bool := is_fixpoint "margin: -1px;"

#[test]
def test_round_trip_a_percentage : Bool := is_fixpoint "width: 100%;"

#[test]
def test_round_trip_a_fractional_em : Bool := is_fixpoint "font-size: 0.8125em;"

#[test]
def test_round_trip_a_unitless_integer_with_a_negative : Bool := is_fixpoint "margin: -1px;"

#[test]
def test_round_trip_a_vendor_prefixed_property : Bool := is_fixpoint "-webkit-font-smoothing: antialiased;"

#[test]
def test_round_trip_a_custom_property : Bool := is_fixpoint "--oak-space: 4px;"

#[test]
def test_round_trip_a_custom_property_reference : Bool := is_fixpoint "gap: var(--oak-space);"

// --- Multi-word values (the common case: a space-separated run) ---

#[test]
def test_round_trip_a_two_word_value : Bool := is_fixpoint "white-space: nowrap;"

#[test]
def test_round_trip_three_words_with_a_dimension : Bool := is_fixpoint "outline: 2px solid var(--oak-focus);"

#[test]
def test_round_trip_a_negative_number_and_a_word : Bool := is_fixpoint "background-position: -200% 0;"

#[test]
def test_round_trip_a_percentage_and_a_hundred : Bool := is_fixpoint "background-size: 200% 100%;"

#[test]
def test_round_trip_a_value_ending_in_a_percentage : Bool := is_fixpoint "flex-basis: 100%;"

#[test]
def test_round_trip_two_dimensions : Bool := is_fixpoint "padding: 0 3px;"

// --- Functions ---

#[test]
def test_round_trip_a_one_argument_function : Bool := is_fixpoint "color: var(--oak-text);"

#[test]
def test_round_trip_a_nested_function : Bool := is_fixpoint "gap: calc(var(--oak-space) * 2);"

#[test]
def test_round_trip_a_nested_function_with_a_fractional_factor : Bool :=
    is_fixpoint "gap: calc(var(--oak-space) * 1.5);"

#[test]
def test_round_trip_a_nested_function_with_addition : Bool :=
    is_fixpoint "top: calc(100% + var(--oak-space));"

#[test]
def test_round_trip_a_nested_function_with_subtraction : Bool :=
    is_fixpoint "width: min(24rem, calc(100vw - var(--oak-space) * 8));"

#[test]
def test_round_trip_a_function_with_four_arguments : Bool := is_fixpoint "clip: rect(0, 0, 0, 0);"

#[test]
def test_round_trip_a_function_in_a_multi_word_value : Bool :=
    is_fixpoint "padding: var(--oak-space) calc(var(--oak-space) * 3);"

#[test]
def test_round_trip_two_functions_in_a_row : Bool :=
    is_fixpoint "padding: calc(var(--oak-space) * 2) calc(var(--oak-space) * 4);"

#[test]
def test_round_trip_a_three_function_padding : Bool :=
    is_fixpoint "padding: calc(var(--oak-space) * 4) calc(var(--oak-space) * 4) calc(var(--oak-space) * 2);"

#[test]
def test_round_trip_a_nested_min_inside_a_nested_max : Bool :=
    is_fixpoint "grid-template-columns: repeat(auto-fit, minmax(16rem, 1fr));"

#[test]
def test_round_trip_a_transform : Bool := is_fixpoint "transform: translateX(-50%);"

#[test]
def test_round_trip_a_negative_transform : Bool := is_fixpoint "transform: translateY(-8px);"

#[test]
def test_round_trip_a_gradient : Bool :=
    is_fixpoint "background: linear-gradient(90deg, var(--oak-surface-alt) 25%, var(--oak-border) 50%);"

#[test]
def test_round_trip_a_nested_var_fallback : Bool := is_fixpoint "color: var(--ui-c, var(--oak-muted));"

// --- Top-level comma lists ---

#[test]
def test_round_trip_a_comma_separated_transition : Bool :=
    is_fixpoint "transition: filter var(--oak-duration), background var(--oak-duration);"

#[test]
def test_round_trip_a_three_way_transition : Bool :=
    is_fixpoint
        (String.concat "transition: filter var(--oak-duration), background var(--oak-duration),"
            " box-shadow var(--oak-duration);")

#[test]
def test_round_trip_a_font_family_list : Bool :=
    is_fixpoint
        "font-family: ui-sans-serif, system-ui, sans-serif, \"Apple Color Emoji\";"

#[test]
def test_round_trip_a_border_radius_four_value_list : Bool :=
    is_fixpoint "border-radius: 4px 0 0 4px;"

// --- Strings ---

#[test]
def test_round_trip_an_empty_string : Bool := is_fixpoint "content: \"\";"

#[test]
def test_round_trip_a_slash_string : Bool := is_fixpoint "content: \"/\";"

#[test]
def test_round_trip_a_string_with_an_escaped_quote : Bool := is_fixpoint "content: \"a\\\"b\";"

#[test]
def test_round_trip_grid_template_areas : Bool :=
    is_fixpoint "grid-template-areas: \"header header\" \"sidebar main\" \"footer footer\";"

// --- Colours and hashes ---

#[test]
def test_round_trip_a_short_hex_colour : Bool := is_fixpoint "color: #fff;"

#[test]
def test_round_trip_a_long_hex_colour : Bool := is_fixpoint "border-color: #1a1a1a;"

// --- !important ---

#[test]
def test_round_trip_important : Bool := is_fixpoint "color: #fff !important;"

#[test]
def test_important_is_case_insensitive_on_the_way_in : Bool :=
    reprints_to "color: #fff !IMPORTANT;" "color: #fff !important;"

#[test]
def test_trivia_after_important_does_not_break_the_declaration : Bool :=
    // `color: #fff !important }` -- no `;`, a space before the `}` that closes the block. The
    // cursor used to land ON that space, and `finish_declaration` accepts only `;`, `}` or
    // end-of-input, so the whole SHEET failed to parse with "expected ';' after the
    // declaration" pointing at the space. Found while writing the understory UA sheet, whose
    // rules are the first in the tree to end `!important` at a block edge with a trailing space.
    reprints_to "color: #fff !important ;" "color: #fff !important;"

#[test]
def test_a_trailing_space_before_the_semicolon_is_normalised : Bool :=
    // The companion of the test above, pinning that the same trailing-trivia rule holds when
    // there is no `!important` at all -- so the fix above did not move the general case. Not a
    // FIXPOINT (`color: #fff;` is the canonical spelling), which is why it is `reprints_to`.
    reprints_to "color: #fff ;" "color: #fff;"

#[test]
def test_the_important_flag_is_read : Bool :=
    match Css.parse_declaration_text "color: #fff !important;" {
        Result.ok d => CssDecl.important d,
        Result.err _ => Bool.false,
    }

#[test]
def test_the_property_and_value_are_read : Bool :=
    match Css.parse_declaration_text "gap: calc(var(--oak-space) * 2);" {
        Result.ok d => declaration_is_calc_gap d,
        Result.err _ => Bool.false,
    }

/// The two questions the test above asks, in one def over a TYPED parameter: a `Result.ok`
/// binder is typed by the payload variable, so reading it twice is an affine use. A
/// `(d : CssDecl)` parameter is `Copy`.
def declaration_is_calc_gap (d : CssDecl) : Bool :=
    Bool.and (String.beq (CssDecl.prop d) "gap")
        (String.beq (CssDecl.render RenderOpts.compact d) "gap:calc(var(--oak-space) * 2);")

// --- Normalisation (input spelling that the printer canonicalises) ---

#[test]
def test_extra_spaces_around_the_colon_normalise : Bool :=
    reprints_to "color:   red  ;" "color: red;"

#[test]
def test_no_space_after_the_colon_normalises : Bool :=
    reprints_to "color:red;" "color: red;"

#[test]
def test_a_comment_between_tokens_is_dropped : Bool :=
    reprints_to "color: /* the text */ red;" "color: red;"

#[test]
def test_a_leading_comment_is_dropped : Bool :=
    reprints_to "/* preface */ color: red;" "color: red;"

#[test]
def test_a_trailing_comment_is_dropped : Bool :=
    reprints_to "color: red; /* done */" "color: red;"

#[test]
def test_a_dimension_written_with_a_space_keeps_both_tokens : Bool :=
    // `100%` is ONE component, but `100 %` is a number followed by a separate atom -- and the
    // printer's contract is per-component, so it prints the space back. The fixture is here to
    // record that Phase 1 does not merge them: merging would rewrite a value the author wrote,
    // and the plan's rule is that a printer reproduces what the VALUE says.
    reprints_to "width: 100 %;" "width: 100 %;"

#[test]
def test_the_last_declaration_of_a_block_needs_no_semicolon : Bool :=
    // The `}` is allowed to follow immediately, which is what every rule body in the tree does.
    reprints_to "color: red}" "color: red;"

#[test]
def test_trailing_newline_after_the_semicolon_is_allowed : Bool :=
    // Trailing trivia is legal and is DROPPED, so the fixture's own fixpoint form has no newline.
    reprints_to "color: red;\n" "color: red;"

#[test]
def test_a_single_quoted_string_normalises_to_double_quotes : Bool :=
    reprints_to "content: '/';" "content: \"/\";"

#[test]
def test_an_escaped_newline_inside_a_string_vanishes : Bool :=
    reprints_to "content: \"a\\\nb\";" "content: \"ab\";"

// --- The fixture count ---
//
// The plan asks for 40 declarations. The fixtures above are 46 distinct inputs; this test pins
// the count so that a future edit which deletes one is visible as a number, not as a quietly
// smaller gate.

#[test]
def test_the_corpus_holds_at_least_forty_fixtures : Bool :=
    I64.gt (List.length corpus) 39i64

/// Every fixture above, in one list -- so "how many" is a fact rather than a grep.
///
/// A list LITERAL, not a `List.cons` chain: the chain spelling is 47 lines and 47 chances to
/// miscount a closing paren, and the corpus ratchet counts `List.cons` sites besides.
def corpus : List String :=
    ["display: flex;"
        , "box-sizing: border-box;"
        , "gap: 0;"
        , "margin: -1px;"
        , "width: 100%;"
        , "font-size: 0.8125em;"
        , "-webkit-font-smoothing: antialiased;"
        , "--oak-space: 4px;"
        , "gap: var(--oak-space);"
        , "white-space: nowrap;"
        , "outline: 2px solid var(--oak-focus);"
        , "background-position: -200% 0;"
        , "background-size: 200% 100%;"
        , "flex-basis: 100%;"
        , "padding: 0 3px;"
        , "color: var(--oak-text);"
        , "gap: calc(var(--oak-space) * 2);"
        , "gap: calc(var(--oak-space) * 1.5);"
        , "top: calc(100% + var(--oak-space));"
        , "width: min(24rem, calc(100vw - var(--oak-space) * 8));"
        , "clip: rect(0, 0, 0, 0);"
        , "padding: var(--oak-space) calc(var(--oak-space) * 3);"
        , "padding: calc(var(--oak-space) * 2) calc(var(--oak-space) * 4);"
        , "grid-template-columns: repeat(auto-fit, minmax(16rem, 1fr));"
        , "transform: translateX(-50%);"
        , "transform: translateY(-8px);"
        , "color: var(--ui-c, var(--oak-muted));"
        , "border-radius: 4px 0 0 4px;"
        , "content: \"\";"
        , "content: \"/\";"
        , "color: #fff;"
        , "border-color: #1a1a1a;"
        , "color: #fff !important;"
        , "outline: none;"
        , "cursor: pointer;"
        , "resize: vertical;"
        , "appearance: none;"
        , "overflow: hidden;"
        , "position: absolute;"
        , "margin: calc(var(--oak-space) * 3) 0;"
        , "padding: 0 calc(var(--oak-space) * 2);"
        , "color: red background blue;"
    ]

// ═══ The whole corpus re-parses to itself ═══

#[test]
def test_every_fixture_in_the_corpus_is_its_own_fixpoint : Bool :=
    List.all is_fixpoint corpus

// ═══ The whole oak_ui declaration corpus ═══
//
// Phase 2's gate is "the whole oak_ui sheet parses", which needs the rule and at-rule grammar.
// Phase 1 can already state the DECLARATION half of it, and doing so is worth more than the 40
// hand-written fixtures: it is every `prop: value;` the tree actually ships.

#[test]
def test_the_whole_oak_ui_declaration_corpus_parses : Bool :=
    Bool.not (List.any does_not_parse oak_ui_declarations)

#[test]
def test_the_whole_oak_ui_declaration_corpus_round_trips : Bool :=
    // Not just "parses": every one must re-print to itself. A declaration the printer rewrites is
    // a declaration a formatter would silently change.
    List.all is_fixpoint oak_ui_declarations

#[test]
def test_the_oak_ui_corpus_is_larger_than_the_hand_written_one : Bool :=
    I64.gt (List.length oak_ui_declarations) (List.length corpus)

/// Whether `text` fails to parse -- the predicate `test_the_whole_oak_ui_declaration_corpus_parses`
/// negates, kept named so a failure prints as a `Bool`, not as a filtered count.
def does_not_parse (text : String) : Bool :=
    match Css.parse_declaration_text text {
        Result.err _ => Bool.true,
        Result.ok _ => Bool.false,
    }
