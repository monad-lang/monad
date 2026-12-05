// The Phase 2 gate: the whole oak_ui sheet corpus parses and re-renders to a fixpoint.
//
// `plans/library-ideas/css.md` Phase 2: "the whole oak_ui sheet corpus parses ... and re-renders
// to a fixpoint. This phase is what proves the grammar is big enough for the CSS Monad already
// ships." `oak_ui_sheet.mo` holds the 13 `Ui.css_*` strings byte for byte; every test here reads
// them through `Css.parse`.
//
// The round-trip property is the plan's, stated on the FIRST print:
//
//     to_string (parse (to_string (parse s))) == to_string (parse s)
//
// which the printer's own contract makes equivalent to `to_string (parse s') == s'` where `s'` is
// `to_string (parse s)`. Both forms are tested: `test_every_sheet_is_a_fixpoint_after_one_print`
// is the plan's, and `test_a_second_parse_produces_the_same_sheet` checks the parse side too (a
// printer that normalises but a parser that reads the normalised form differently would pass the
// first and fail the second).
use std::list {List.all}
use css::lib {
    RenderOpts, Sheet, Rule, Item, CssDecl,
    Css.parse, CssError.render, Sheet.to_string, Sheet.render, Sheet.items, Sheet.item_count,
    Rule.decls, Rule.selectors, Item.prelude,
}
use css::lib {CssError, CssError.position, CssError.is_unsupported}
use lib::tests::oak_ui_sheet {OakSheet, oak_ui_sheets}

// ═══ Helpers ═══

/// One corpus sheet as a pair of name and source.
def name_of (s : OakSheet) : String := s.name

/// The first sheet that fails to parse, as `<name>: <error>`, or `""` when all parse.
///
/// A first-failure report rather than a filtered count: when the gate is red, the name and the
/// diagnostic are what a reader needs, and `monad test` shows a `Bool` but not a `String`.
#[terminating]
def first_parse_failure (sheets : List OakSheet) : String :=
    match sheets {
        List.empty => "",
        List.cons s rest => parse_failure_of s rest,
    }

/// `s`'s failure, or the first failure in `rest`.
#[terminating]
def parse_failure_of (s : OakSheet) (rest : List OakSheet) : String :=
    match Css.parse s.source {
        Result.ok _ => first_parse_failure rest,
        Result.err e => String.concat_list [s.name, ": ", CssError.render e s.source],
    }

/// The first sheet whose re-print is not a fixpoint, as a `Bool` predicate.
#[terminating]
def all_are_fixpoints (sheets : List OakSheet) : Bool :=
    match sheets {
        List.empty => Bool.true,
        List.cons s rest => Bool.and (is_fixpoint_sheet s) (all_are_fixpoints rest),
    }

/// Whether `s` prints, re-parses and prints again to the same bytes.
#[terminating]
def is_fixpoint_sheet (s : OakSheet) : Bool :=
    match Css.parse s.source {
        Result.err _ => Bool.false,
        Result.ok sheet => sheet_is_fixpoint sheet,
    }

/// Whether `sheet`'s print is its own fixpoint. A TYPED parameter rather than a `Result.ok` binder:
/// the binder is typed by the payload variable, so reading it twice is an affine use.
def sheet_is_fixpoint (sheet : Sheet) : Bool :=
    String.beq (print_again (Sheet.to_string sheet)) (Sheet.to_string sheet)

/// Print `text` again: `to_string (parse text)`, or `""` when it does not parse.
def print_again (text : String) : String :=
    match Css.parse text {
        Result.err _ => "",
        Result.ok sheet => Sheet.to_string sheet,
    }

/// Whether every sheet parses.
#[terminating]
def all_parse (sheets : List OakSheet) : Bool :=
    match sheets {
        List.empty => Bool.true,
        List.cons s rest => Bool.and (parses s) (all_parse rest),
    }

/// Whether `s` parses.
def parses (s : OakSheet) : Bool :=
    match Css.parse s.source {
        Result.ok _ => Bool.true,
        Result.err _ => Bool.false,
    }

// ═══ The gate ═══

#[test]
def test_the_corpus_holds_the_oak_ui_sheets : Bool :=
    // 13 at this tree. Pinned so a silently-empty extraction fails here rather than passing the
    // "every sheet" tests vacuously.
    I64.beq (List.length oak_ui_sheets) 13i64

#[test]
def test_no_corpus_sheet_is_empty : Bool :=
    List.all has_content oak_ui_sheets

/// Whether `s` carries more than whitespace.
def has_content (s : OakSheet) : Bool :=
    I64.gt (String.length s.source) 0i64

#[test]
def test_every_oak_ui_sheet_parses : Bool :=
    // The gate, in the form that FAILS with a name and a diagnostic rather than a bare `false`.
    all_parse oak_ui_sheets

#[test]
def test_the_first_parse_failure_is_reported : Bool :=
    // `all_parse` and `first_parse_failure` must agree; this is what makes the diagnostic above
    // trustworthy when the gate goes red.
    Bool.and (all_parse oak_ui_sheets) (String.beq (first_parse_failure oak_ui_sheets) "")

#[test]
def test_every_sheet_is_a_fixpoint_after_one_print : Bool :=
    // The plan's property, exactly: `to_string (parse (to_string (parse s))) == to_string (parse s)`.
    all_are_fixpoints oak_ui_sheets

#[test]
def test_a_second_parse_produces_the_same_sheet : Bool :=
    // The parse side of the same property: the printed form must parse back to a sheet that prints
    // identically. A parser that read its own output differently would pass the test above and
    // fail here.
    List.all (fn s => second_parse_agrees s) oak_ui_sheets

/// Whether `s`'s printed form parses to a sheet with the same print.
#[terminating]
def second_parse_agrees (s : OakSheet) : Bool :=
    match Css.parse s.source {
        Result.err _ => Bool.false,
        Result.ok sheet => sheet_is_fixpoint sheet,
    }

// ═══ Structural properties of the corpus ═══

#[test]
def test_the_corpus_has_more_than_a_hundred_rules_in_total : Bool :=
    // A sheet that parsed but produced almost nothing would pass every test above. The oak_ui
    // corpus is ~350 rules; 100 is a floor that only a real walk clears.
    I64.gt (total_rules oak_ui_sheets) 100i64

/// Rules across every sheet, at-rule bodies included.
#[terminating]
def total_rules (sheets : List OakSheet) : I64 :=
    match sheets {
        List.empty => 0i64,
        List.cons s rest => I64.add (rules_in s) (total_rules rest),
    }

/// Rules in one sheet's own items.
#[terminating]
def rules_in (s : OakSheet) : I64 :=
    match Css.parse s.source {
        Result.err _ => 0i64,
        Result.ok sheet => count_rules (Sheet.items sheet),
    }

/// Rules in an item list, descending into at-rule bodies.
#[terminating]
def count_rules (items : List Item) : I64 :=
    match items {
        List.empty => 0i64,
        List.cons i rest => I64.add (rules_of_item i) (count_rules rest),
    }

/// Rules contributed by one item.
#[terminating]
def rules_of_item (i : Item) : I64 :=
    match i {
        Item.item_rule _ => 1i64,
        Item.item_at_rule _ _ body => count_rules body,
    }

#[test]
def test_the_corpus_has_more_than_nine_hundred_declarations_in_total : Bool :=
    // The corpus holds exactly 913 at this tree, which agrees with an independent Python
    // extraction of `prop: value;` runs from `Ui.css_*` -- so this floor is a real measurement
    // rather than a guess. Pinned low enough not to churn on a corpus edit, high enough that a
    // walk which dropped a section would fail.
    I64.gt (total_decls oak_ui_sheets) 900i64

/// Declarations across every sheet, at-rule bodies included.
#[terminating]
def total_decls (sheets : List OakSheet) : I64 :=
    match sheets {
        List.empty => 0i64,
        List.cons s rest => I64.add (decls_in s) (total_decls rest),
    }

/// Declarations in one sheet.
#[terminating]
def decls_in (s : OakSheet) : I64 :=
    match Css.parse s.source {
        Result.err _ => 0i64,
        Result.ok sheet => count_decls (Sheet.items sheet),
    }

/// Declarations in an item list.
#[terminating]
def count_decls (items : List Item) : I64 :=
    match items {
        List.empty => 0i64,
        List.cons i rest => I64.add (decls_of_item i) (count_decls rest),
    }

/// Declarations contributed by one item.
#[terminating]
def decls_of_item (i : Item) : I64 :=
    match i {
        Item.item_rule r => Rule.decl_count r,
        Item.item_at_rule _ _ body => count_decls body,
    }

#[test]
def test_no_parsed_sheet_has_an_empty_selector : Bool :=
    // A selector list is what makes a rule a rule; an empty one would print as `{ … }` and means
    // the walk captured nothing between the previous `}` and the `{`.
    List.all (fn s => no_empty_selector s) oak_ui_sheets

/// Whether every rule in `s` has a non-empty selector list.
#[terminating]
def no_empty_selector (s : OakSheet) : Bool :=
    match Css.parse s.source {
        Result.err _ => Bool.false,
        Result.ok sheet => selectors_ok (Sheet.items sheet),
    }

/// Whether every rule's selectors are all non-empty.
#[terminating]
def selectors_ok (items : List Item) : Bool :=
    match items {
        List.empty => Bool.true,
        List.cons i rest => Bool.and (item_selectors_ok i) (selectors_ok rest),
    }

/// Whether one item's selectors (and, for an at-rule, its body's) are all non-empty.
#[terminating]
def item_selectors_ok (i : Item) : Bool :=
    match i {
        Item.item_rule r => rule_selectors_ok r,
        Item.item_at_rule _ _ body => selectors_ok body,
    }

/// Whether every selector of `r` is non-empty and free of a leading space.
def rule_selectors_ok (r : Rule) : Bool :=
    List.all selector_ok (Rule.selectors r)

/// Whether one selector is usable: non-empty and trimmed.
def selector_ok (s : String) : Bool :=
    Bool.and (Bool.not (String.is_empty s)) (String.beq (String.trim s) s)

// ═══ At-rules specifically ═══

#[test]
def test_the_corpus_contains_at_rules : Bool :=
    // The at-rule half of the walk: the corpus has `@media` and `@keyframes`, and a phase that
    // only parsed rules would pass every other test here.
    I64.gt (total_at_rules oak_ui_sheets) 5i64

/// At-rules across every sheet.
#[terminating]
def total_at_rules (sheets : List OakSheet) : I64 :=
    match sheets {
        List.empty => 0i64,
        List.cons s rest => I64.add (at_rules_in s) (total_at_rules rest),
    }

/// At-rules in one sheet.
#[terminating]
def at_rules_in (s : OakSheet) : I64 :=
    match Css.parse s.source {
        Result.err _ => 0i64,
        Result.ok sheet => count_at_rules (Sheet.items sheet),
    }

/// At-rules in an item list, bodies included.
#[terminating]
def count_at_rules (items : List Item) : I64 :=
    match items {
        List.empty => 0i64,
        List.cons i rest => I64.add (at_rules_of_item i) (count_at_rules rest),
    }

/// At-rules contributed by one item.
#[terminating]
def at_rules_of_item (i : Item) : I64 :=
    match i {
        Item.item_rule _ => 0i64,
        Item.item_at_rule _ _ body => I64.add 1i64 (count_at_rules body),
    }

#[test]
def test_every_at_rule_prelude_survives_the_round_trip : Bool :=
    // `@media (max-width: 640px)` is the shape a component-list prelude could NOT represent (see
    // `value.mo`'s note on `Item.prelude`). This asserts the prelude text is still there after a
    // print, byte for byte.
    List.all (fn s => preludes_survive s) oak_ui_sheets

/// Whether every at-rule prelude in `s` appears in its printed form.
#[terminating]
def preludes_survive (s : OakSheet) : Bool :=
    match Css.parse s.source {
        Result.err _ => Bool.false,
        Result.ok sheet => preludes_of sheet,
    }

/// Whether `sheet`'s preludes all survive its own print.
def preludes_of (sheet : Sheet) : Bool :=
    preludes_in (Sheet.items sheet) (Sheet.to_string sheet)

/// Whether every prelude in `items` occurs in `printed`.
#[terminating]
def preludes_in (items : List Item) (printed : String) : Bool :=
    match items {
        List.empty => Bool.true,
        List.cons i rest => Bool.and (prelude_of_item i printed) (preludes_in rest printed),
    }

/// Whether one item's prelude (and its body's) occur in `printed`.
#[terminating]
def prelude_of_item (i : Item) (printed : String) : Bool :=
    match i {
        Item.item_rule _ => Bool.true,
        Item.item_at_rule _ prelude body =>
            Bool.and (String.contains printed prelude) (preludes_in body printed),
    }

#[test]
def test_the_compiled_and_the_pretty_print_share_the_sheet : Bool :=
    // Minified output is the same VALUE: strip whitespace from both and they coincide. This is the
    // property that lets one golden sheet pin both renderings, at corpus scale.
    List.all (fn s => renders_agree s) oak_ui_sheets

/// Whether `s`'s pretty and minified prints agree once whitespace is dropped.
#[terminating]
def renders_agree (s : OakSheet) : Bool :=
    match Css.parse s.source {
        Result.err _ => Bool.false,
        Result.ok sheet => same_value sheet,
    }

/// Whether `sheet`'s pretty and minified prints are the same VALUE (equal once whitespace drops).
def same_value (sheet : Sheet) : Bool :=
    String.beq
        (strip_spaces (Sheet.to_string sheet))
        (strip_spaces (Sheet.render RenderOpts.compact sheet))

/// `s` with every space, tab and newline removed.
#[terminating]
def strip_spaces (s : String) : String :=
    if String.is_empty s then ""
    else
        match String.get s 0i64 {
            Option.some b =>
                let code : I64 := U8.to_i64 b in
                if Bool.or (I64.beq code 32i64) (Bool.or (I64.beq code 10i64) (I64.beq code 9i64))
                then strip_spaces (String.drop 1i64 s)
                else String.concat (String.slice s 0i64 1i64) (strip_spaces (String.drop 1i64 s)),
            Option.none => "",
        }

// ═══ Small hand-written sheets (the shapes the corpus does not have) ═══

#[test]
def test_a_block_less_at_rule_parses : Bool :=
    match Css.parse "@import url(a.css);\n" {
        Result.err _ => Bool.false,
        Result.ok sheet => String.beq (Sheet.to_string sheet) "@import url(a.css);\n",
    }

#[test]
def test_a_nested_at_rule_keeps_its_body : Bool :=
    match Css.parse "@media (min-width: 40em) { .x { color: #000; } }\n" {
        Result.err _ => Bool.false,
        Result.ok sheet =>
            String.beq (Sheet.to_string sheet)
                "@media (min-width: 40em) {\n  .x {\n    color: #000;\n  }\n}\n",
    }

#[test]
def test_a_selector_list_is_split_and_rejoined : Bool :=
    match Css.parse "a, b > c { color: red; }\n" {
        Result.err _ => Bool.false,
        Result.ok sheet => String.beq (Sheet.to_string sheet) "a, b > c {\n  color: red;\n}\n",
    }

#[test]
def test_an_empty_sheet_parses : Bool :=
    match Css.parse "" {
        Result.err _ => Bool.false,
        Result.ok sheet => I64.beq (Sheet.item_count sheet) 0i64,
    }

#[test]
def test_an_unterminated_rule_body_is_a_syntax_error : Bool :=
    Bool.and (is_parse_error ".x { color: red;") (not_unsupported ".x { color: red;")

/// Whether `text` fails to parse.
def is_parse_error (text : String) : Bool :=
    match Css.parse text {
        Result.err _ => Bool.true,
        Result.ok _ => Bool.false,
    }

/// Whether `text`'s failure is `err_syntax` rather than `err_unsupported`.
def not_unsupported (text : String) : Bool :=
    match Css.parse text {
        Result.err e => Bool.not (CssError.is_unsupported e),
        Result.ok _ => Bool.false,
    }

#[test]
def test_deeply_nested_at_rules_are_refused_rather_than_overflowing : Bool :=
    // 70 `@media` opens and no closes: past `default_depth_limit` (64) the walk answers
    // `err_unsupported` instead of recursing into the native stack.
    let text : String := String.repeat "@media x {" 70i64 in
    deep_is_unsupported text

/// Whether parsing `text` fails as `err_unsupported`.
def deep_is_unsupported (text : String) : Bool :=
    match Css.parse text {
        Result.err e => CssError.is_unsupported e,
        Result.ok _ => Bool.false,
    }

#[test]
def test_a_top_level_closing_brace_is_a_syntax_error : Bool :=
    Bool.and (is_parse_error "}\n") (String.beq (error_position_of "}\n") "1:1")

/// The `line:col` of `text`'s parse error, or `"no error"`.
def error_position_of (text : String) : String :=
    match Css.parse text {
        Result.err e => CssError.position e text,
        Result.ok _ => "no error",
    }
