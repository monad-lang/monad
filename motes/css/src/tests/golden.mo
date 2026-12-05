// The Phase 0 gate: build oak_ui's `.oak-btn` rule set as a `Css.Sheet` by hand and
// byte-compare both renderings.
//
// `plans/library-ideas/css.md` Phase 0 says the golden test is "a hand-built
// `Css.Sheet` for oak_ui's `.oak-btn` rule set, rendered pretty and minified,
// byte-compared". The declarations below are transcribed from
// `motes/oak_ui/src/css_controls.mo`'s `Ui.css_button` raw string -- the sheet Monad
// actually ships today and cannot read back. Three rules are enough to exercise every
// construct in the model: a selector list, `!important`, a nested function
// (`calc(var(--x) * 2)`), a hash colour, a quoted string, and a number in source
// spelling.
use std::list {List.intercalate}
use css::lib {
    Component, CssDecl, Item, Rule, Sheet, RenderOpts,
}
use css::lib {
    Sheet.to_string, Sheet.to_string_min, Sheet.render, Sheet.of, Sheet.empty,
    Sheet.items,
    RenderOpts.pretty, RenderOpts.compact,
    CssDecl.render, CssDecl.of, CssDecl.plain,
    Rule.of, Rule.one,
    Component.call, Component.ident, Component.number,
    Component.hash, Component.string,
    Item.rule, Item.at_rule, Item.at_block,
}
use css::lib {CssError, CssError.position, CssError.render, CssError.is_unsupported}

// ═══ The fixture: three rules from `.oak-btn` ═══

/// `gap: calc(var(--oak-space) * 2);` -- the nested-function case.
def gap_decl : CssDecl :=
    CssDecl.of "gap" (List.cons (Component.call "calc" (List.cons
        (Component.call "var" (List.cons (Component.ident "--oak-space") List.empty))
        (List.cons (Component.ident "*") (List.cons (Component.number "2") List.empty)))) List.empty)
        Bool.false

/// `.oak-btn { display: inline-flex; gap: calc(var(--oak-space) * 2); }`
def base_rule : Rule :=
    Rule.one ".oak-btn"
        (List.cons (CssDecl.plain "display" (List.cons (Component.ident "inline-flex") List.empty))
            (List.cons gap_decl List.empty))

/// `.oak-btn:disabled, .oak-btn[aria-disabled="true"] { opacity: 0.55; }`
/// The selector-list case, plus a quoted string inside a selector (kept verbatim) and
/// a number whose source spelling `0.55` must survive.
def disabled_rule : Rule :=
    Rule.of
        (List.cons ".oak-btn:disabled"
            (List.cons ".oak-btn[aria-disabled=\"true\"]" List.empty))
        (List.cons
            (CssDecl.plain "opacity" (List.cons (Component.number "0.55") List.empty))
            List.empty)

/// `.oak-btn { color: #fff !important; }` -- the `!important` and hash cases.
def important_rule : Rule :=
    Rule.one ".oak-btn"
        (List.cons
            (CssDecl.of "color" (List.cons (Component.hash "fff") List.empty) Bool.true)
            List.empty)

/// The fixture sheet, in source order.
def btn_sheet : Sheet :=
    Sheet.of
        (List.cons (Item.rule base_rule)
            (List.cons (Item.rule disabled_rule)
                (List.cons (Item.rule important_rule) List.empty)))

// ═══ Expected output ═══

/// What `Sheet.to_string btn_sheet` must be, byte for byte.
def expected_pretty : String :=
    String.concat_list
        [".oak-btn {\n"
            , "  display: inline-flex;\n"
            , "  gap: calc(var(--oak-space) * 2);\n"
            , "}\n"
            , ".oak-btn:disabled, .oak-btn[aria-disabled=\"true\"] {\n"
            , "  opacity: 0.55;\n"
            , "}\n"
            , ".oak-btn {\n"
            , "  color: #fff !important;\n"
            , "}\n"
        ]

/// What `Sheet.to_string_min btn_sheet` must be.
def expected_minified : String :=
    String.concat_list
        [".oak-btn{display:inline-flex;gap:calc(var(--oak-space) * 2);}"
            , ".oak-btn:disabled, .oak-btn[aria-disabled=\"true\"]{opacity:0.55;}"
            , ".oak-btn{color:#fff!important;}"
        ]

// ═══ The gate ═══

#[test]
def test_the_btn_sheet_renders_pretty_byte_for_byte : Bool :=
    // Exact equality, not "contains": the printer normalises, so the whole string is
    // the contract.
    String.beq (Sheet.to_string btn_sheet) expected_pretty

#[test]
def test_the_btn_sheet_renders_minified_byte_for_byte : Bool :=
    String.beq (Sheet.to_string_min btn_sheet) expected_minified

#[test]
def test_pretty_and_minified_differ_only_in_whitespace : Bool :=
    // The property that lets one golden value pin both renderings: strip every
    // whitespace byte from each and they coincide.
    String.beq (strip_spaces expected_pretty) (strip_spaces expected_minified)

#[test]
def test_rendering_is_a_fixpoint : Bool :=
    // The round-trip property in the only form Phase 0 can state it, since there is no
    // parser yet: rendering a value twice gives the same bytes. When `Css.parse` lands
    // at Phase 2 this becomes `to_string (parse (to_string s)) == to_string s`.
    String.beq (Sheet.to_string btn_sheet) (Sheet.to_string (Sheet.of (Sheet.items btn_sheet)))

#[test]
def test_indentation_is_the_option_not_a_constant : Bool :=
    // A four-space indent must change the output, or `RenderOpts.indent` is not read.
    // Built from the fixture rather than by rewriting `expected_pretty`, so the test
    // reads as "the same sheet at a different indent" and a trailing newline difference
    // cannot masquerade as a failure.
    let four : String := Sheet.render (RenderOpts.of "    " Bool.false Bool.false) btn_sheet in
    let expected : String :=
        String.concat_list
            [".oak-btn {\n"
                , "    display: inline-flex;\n"
                , "    gap: calc(var(--oak-space) * 2);\n"
                , "}\n"
                , ".oak-btn:disabled, .oak-btn[aria-disabled=\"true\"] {\n"
                , "    opacity: 0.55;\n"
                , "}\n"
                , ".oak-btn {\n"
                , "    color: #fff !important;\n"
                , "}"
            ] in
    String.beq four expected

#[test]
def test_a_sheet_with_no_items_renders_to_just_the_trailing_newline : Bool :=
    String.beq (Sheet.to_string Sheet.empty) "\n"

#[test]
def test_a_block_less_at_rule_renders_with_a_semicolon : Bool :=
    // `@import url(x);` -- the one at-rule form that is not a block.
    let sheet : Sheet := Sheet.of
        (List.cons (Item.at_rule "import" "url(a.css)") List.empty) in
    String.beq (Sheet.to_string sheet) "@import url(a.css);\n"

/// `.x { color: #000; }` -- the rule a nested at-rule wraps, named so the at-rule
/// literal stays one screen wide.
def nested_rule : Rule :=
    Rule.one ".x" (List.cons (CssDecl.plain "color" (List.cons (Component.hash "000") List.empty))
        List.empty)

#[test]
def test_a_nested_at_rule_indents_its_body : Bool :=
    let sheet : Sheet := Sheet.of
        (List.cons
            (Item.at_block "media" "(min-width: 40em)"
                (List.cons (Item.rule nested_rule) List.empty))
            List.empty) in
    // The prelude is kept verbatim, colon and all -- which is the property that makes
    // `@media (max-width: 640px)` round-trip at all. The pre-Phase-2 expectation here was
    // "@media (min-width 40em)", with the colon lost, because the prelude was a component list.
    String.beq (Sheet.to_string sheet)
        "@media (min-width: 40em) {\n  .x {\n    color: #000;\n  }\n}\n"

#[test]
def test_a_value_keeps_its_source_spelling_through_a_round_trip : Bool :=
    // `comp_number` is a `String` precisely so `0.55` does not become `0.550000`.
    let d : CssDecl := CssDecl.plain "width" (List.cons (Component.number "0.55") List.empty) in
    String.beq (CssDecl.render RenderOpts.compact d) "width:0.55;"

#[test]
def test_a_quoted_string_is_re_escaped : Bool :=
    let d : CssDecl :=
        CssDecl.plain "content" (List.cons (Component.string "a\"b") List.empty) in
    String.beq (CssDecl.render RenderOpts.compact d) "content:\"a\\\"b\";"

// ═══ The error type ═══

#[test]
def test_an_error_reports_a_one_based_line_and_column : Bool :=
    // `color red;` on its own line: `red` starts at byte 6, so column 7.
    let e : CssError := CssError.err_syntax "expected ':'" 6i64 in
    String.beq (CssError.position e "color red;") "1:7"

#[test]
def test_an_error_on_the_second_line_counts_the_newline : Bool :=
    let source : String := "a { color: red; }\nb { bad }" in
    // `bad` begins at byte 22.
    let e : CssError := CssError.err_syntax "expected ':'" 22i64 in
    String.beq (CssError.position e source) "2:5"

#[test]
def test_an_unsupported_error_is_distinguishable_from_a_syntax_one : Bool :=
    // The distinction a tolerating caller filters on: valid CSS this mote declines,
    // versus text that is not CSS.
    let unsupported : CssError := CssError.err_unsupported "@font-face" 0i64 in
    let syntax : CssError := CssError.err_syntax "unterminated" 0i64 in
    Bool.and (CssError.is_unsupported unsupported) (Bool.not (CssError.is_unsupported syntax))

#[test]
def test_an_error_renders_as_position_then_message : Bool :=
    let e : CssError := CssError.err_syntax "expected ':'" 6i64 in
    String.beq (CssError.render e "color red;") "1:7: expected ':'"

#[test]
def test_an_error_past_the_end_is_clamped_rather_than_crashing : Bool :=
    // A parser can only report an offset it saw, but a caller can build one, and the
    // `line:col` must still be total.
    let e : CssError := CssError.err_syntax "eof" 999i64 in
    String.beq (CssError.position e "abc") "1:4"

// ═══ Helpers ═══

/// `s` with every whitespace byte removed.
#[terminating]
def strip_spaces (s : String) : String :=
    if String.is_empty s then ""
    else
        match String.get s 0i64 {
            Option.some b =>
                let code : I64 := U8.to_i64 b in
                let rest : String := strip_spaces (String.drop 1i64 s) in
                if Bool.or (I64.beq code 32i64) (Bool.or (I64.beq code 10i64) (I64.beq code 9i64))
                then rest
                else String.concat (String.slice s 0i64 1i64) rest,
            Option.none => "",
        }

/// `s` with every occurrence of `from` replaced by `to`. Fixture-scale only.
#[terminating]
def replace_all (from : String) (to : String) (s : String) : String :=
    if String.is_empty s then ""
    else if String.starts_with from s
    then String.concat to (replace_all from to (String.drop (String.length from) s))
    else String.concat (String.slice s 0i64 1i64) (replace_all from to (String.drop 1i64 s))
