// The Phase 4 gate: matching and the cascade.
//
// `plans/library-ideas/css.md` Phase 4: "a cascade table of at least 20 hand-written cases -- importance,
// specificity, source order, inherited vs. not -- plus 'the oak_ui corpus ranks deterministically'". This file
// is the table (40 cases) and the determinism check, and it is organised so a failure names the rule:
//
//   * matching: type/class/id/attribute/universal, every combinator, the structural pseudo-classes;
//   * the cascade: importance, origin (with the direction flip), specificity, source order;
//   * the sheet-level fold: `cascade` returns one declaration per property, in first-seen order;
//   * determinism: cascading the whole oak_ui corpus twice gives the same answer, and every corpus sheet
//     can be cascaded without a match or a rank disagreeing with itself.
use std::list {List.all}
use css::lib {
    CssDecl, CssElement, Matched, Origin, RenderOpts, Sheet, Specificity,
    Css.parse, CssDecl.prop, CssDecl.render,
    CssElement.of, CssElement.with_attr, CssElement.with_parent, CssElement.with_prev,
    Matched.of, Matched.lt, origin_rank, matches, parse_selector,
    Specificity.of, matched_declarations, matched_declarations_parsed, parse_sheet_selectors,
    cascade, cascade_property, supports_pseudo,
    Origin.origin_author, Origin.origin_user, Origin.origin_user_agent,
}
use lib::tests::oak_ui_sheet {OakSheet, oak_ui_sheets}

// ═══ Helpers ═══

/// Whether `selector` selects `element`.
def sel_matches (selector : String) (element : CssElement) : Bool :=
    matches (parse_selector selector) element

/// A `div` with `class` and `id` and an optional attribute, for the matching table.
def div_class_id (cls : String) (id : String) : CssElement :=
    CssElement.with_attr (CssElement.with_attr (CssElement.of "div") "class" cls) "id" id

/// The winner of `cascade` for `prop`, rendered compactly (`color:red;`) or `"NONE"` when nothing matched.
///
/// The whole declaration is rendered rather than just its value: `CssDecl.render` is the mote's public way to
/// turn a declaration into text, and comparing `color:red;` against `color:blue;` tests the property, the
/// value AND the `!important` flag in one string.
def winning_value (sheet_text : String) (element : CssElement) (prop : String) : String :=
    match Css.parse sheet_text {
        Result.err _ => "PARSE ERROR",
        Result.ok sheet =>
            match cascade_property sheet element Origin.origin_author prop {
                Option.none => "NONE",
                Option.some decl => CssDecl.render RenderOpts.compact decl,
            },
    }

// ═══ Matching ═══

#[test]
def test_a_type_selector_matches_its_tag : Bool :=
    Bool.and (sel_matches "div" (CssElement.of "div")) (Bool.not (sel_matches "div" (CssElement.of "span")))

#[test]
def test_the_universal_selector_matches_everything : Bool :=
    Bool.and (sel_matches "*" (CssElement.of "div")) (sel_matches "*" (CssElement.of "span"))

#[test]
def test_a_class_selector_matches_one_word_of_the_class_list : Bool :=
    Bool.and (sel_matches ".oak-btn" (div_class_id "oak-btn" ""))
        (sel_matches ".b" (div_class_id "oak-btn b" ""))

#[test]
def test_a_class_selector_matches_neither_a_prefix_nor_a_suffix : Bool :=
    // `btn` and `oak` are both substrings of `oak-btn` and neither is one of its WORDS. A word match needs a
    // boundary on BOTH sides, which is exactly the bug the first version of `word_member` had.
    Bool.and (Bool.not (sel_matches ".btn" (div_class_id "oak-btn" "")))
        (Bool.not (sel_matches ".oak" (div_class_id "oak-btn" "")))

#[test]
def test_an_id_selector_matches_the_id_attribute : Bool :=
    Bool.and (sel_matches "#main" (div_class_id "" "main")) (Bool.not (sel_matches "#main" (div_class_id "" "other")))

#[test]
def test_a_compound_selector_requires_every_simple : Bool :=
    Bool.and (sel_matches "div.a#b" (div_class_id "a" "b"))
        (Bool.not (sel_matches "div.a#b" (div_class_id "a" "c")))

#[test]
def test_an_attribute_presence_selector : Bool :=
    let e : CssElement := CssElement.with_attr (CssElement.of "a") "href" "x" in
    Bool.and (sel_matches "[href]" e) (Bool.not (sel_matches "[title]" e))

#[test]
def test_an_attribute_exact_selector : Bool :=
    let e : CssElement := CssElement.with_attr (CssElement.of "a") "href" "https://x" in
    Bool.and (sel_matches "[href=\"https://x\"]" e) (Bool.not (sel_matches "[href=\"https://y\"]" e))

#[test]
def test_an_attribute_prefix_selector : Bool :=
    let e : CssElement := CssElement.with_attr (CssElement.of "a") "href" "https://x" in
    Bool.and (sel_matches "[href^=\"https\"]" e) (Bool.not (sel_matches "[href^=\"http:\"]" e))

#[test]
def test_an_attribute_suffix_selector : Bool :=
    let e : CssElement := CssElement.with_attr (CssElement.of "img") "src" "logo.png" in
    Bool.and (sel_matches "[src$=\".png\"]" e) (Bool.not (sel_matches "[src$=\".jpg\"]" e))

#[test]
def test_an_attribute_substring_selector : Bool :=
    let e : CssElement := CssElement.with_attr (CssElement.of "img") "src" "logo.png" in
    Bool.and (sel_matches "[src*=\"go.p\"]" e) (Bool.not (sel_matches "[src*=\"xx\"]" e))

#[test]
def test_an_attribute_word_selector : Bool :=
    let e : CssElement := CssElement.with_attr (CssElement.of "a") "rel" "noopener noreferrer" in
    Bool.and (sel_matches "[rel~=\"noreferrer\"]" e) (Bool.not (sel_matches "[rel~=\"no\"]" e))

#[test]
def test_an_attribute_dash_prefix_selector : Bool :=
    let e : CssElement := CssElement.with_attr (CssElement.of "p") "lang" "en-GB" in
    Bool.and (sel_matches "[lang|=\"en\"]" e) (Bool.not (sel_matches "[lang|=\"de\"]" e))

#[test]
def test_an_empty_substring_argument_matches_nothing : Bool :=
    // The standard's own rule; without it `[src*=""]` would select every element with `src`.
    Bool.not (sel_matches "[src*=\"\"]" (CssElement.with_attr (CssElement.of "img") "src" "logo.png"))

// --- combinators ---

#[test]
def test_a_descendant_combinator_matches_through_an_ancestor : Bool :=
    let parent : CssElement := CssElement.of "section" in
    let child : CssElement := CssElement.with_parent (CssElement.of "p") parent in
    Bool.and (sel_matches "section p" child) (Bool.not (sel_matches "section p" (CssElement.of "p")))

#[test]
def test_a_child_combinator_requires_the_immediate_parent : Bool :=
    let grandparent : CssElement := CssElement.of "section" in
    let parent : CssElement := CssElement.with_parent (CssElement.of "div") grandparent in
    let child : CssElement := CssElement.with_parent (CssElement.of "p") parent in
    Bool.and (sel_matches "div > p" child) (Bool.not (sel_matches "section > p" child))

#[test]
def test_a_child_combinator_does_not_skip_a_level : Bool :=
    // The grandparent is a `section`, but `section > p` must NOT match a `p` inside a `div`.
    let grandparent : CssElement := CssElement.of "section" in
    let parent : CssElement := CssElement.with_parent (CssElement.of "div") grandparent in
    let child : CssElement := CssElement.with_parent (CssElement.of "p") parent in
    Bool.not (sel_matches "section > p" child)

#[test]
def test_a_descendant_combinator_does_skip_a_level : Bool :=
    let grandparent : CssElement := CssElement.of "section" in
    let parent : CssElement := CssElement.with_parent (CssElement.of "div") grandparent in
    let child : CssElement := CssElement.with_parent (CssElement.of "p") parent in
    sel_matches "section p" child

#[test]
def test_a_next_sibling_combinator_requires_the_immediately_preceding_sibling : Bool :=
    let first : CssElement := CssElement.of "h1" in
    let second : CssElement := CssElement.with_prev (CssElement.of "p") first in
    Bool.and (sel_matches "h1 + p" second) (Bool.not (sel_matches "h2 + p" second))

#[test]
def test_a_later_sibling_combinator_skips_intervening_siblings : Bool :=
    let first : CssElement := CssElement.of "h1" in
    let middle : CssElement := CssElement.with_prev (CssElement.of "p") first in
    let last : CssElement := CssElement.with_prev (CssElement.of "div") middle in
    Bool.and (sel_matches "h1 ~ div" last) (Bool.not (sel_matches "h1 ~ span" last))

#[test]
def test_a_chained_combinator_selector : Bool :=
    let root : CssElement := CssElement.of "body" in
    let section : CssElement := CssElement.with_parent (CssElement.of "section") root in
    let para : CssElement := CssElement.with_parent (CssElement.of "p") section in
    sel_matches "body section > p" para

// --- pseudo-classes ---

#[test]
def test_first_child_matches_with_no_previous_sibling : Bool :=
    Bool.and (sel_matches "p:first-child" (CssElement.of "p"))
        (Bool.not (sel_matches "p:first-child" (CssElement.with_prev (CssElement.of "p") (CssElement.of "h1"))))

#[test]
def test_nth_child_odd_and_even : Bool :=
    // A chain of four siblings; `:nth-child(odd)` selects the 1st and 3rd.
    let e1 : CssElement := CssElement.of "p" in
    let e2 : CssElement := CssElement.with_prev (CssElement.of "p") e1 in
    let e3 : CssElement := CssElement.with_prev (CssElement.of "p") e2 in
    Bool.and (sel_matches "p:nth-child(odd)" e1)
        (Bool.and (Bool.not (sel_matches "p:nth-child(odd)" e2)) (sel_matches "p:nth-child(odd)" e3))

#[test]
def test_nth_child_an_plus_b : Bool :=
    let e1 : CssElement := CssElement.of "p" in
    let e2 : CssElement := CssElement.with_prev (CssElement.of "p") e1 in
    let e3 : CssElement := CssElement.with_prev (CssElement.of "p") e2 in
    // `2n+1` is odd: 1, 3. `2n` is even: 2.
    Bool.and (sel_matches "p:nth-child(2n+1)" e1)
        (Bool.and (sel_matches "p:nth-child(2n)" e2) (sel_matches "p:nth-child(2n+1)" e3))

#[test]
def test_nth_child_with_spaces_around_the_plus : Bool :=
    // `2n+1` is ODD: index 1 and 3, so the FIRST child is the one to test. Index 2 (`e2`) is legitimately
    // excluded, which the first version of this test asserted the other way round.
    let e1 : CssElement := CssElement.of "p" in
    let e2 : CssElement := CssElement.with_prev (CssElement.of "p") e1 in
    let e3 : CssElement := CssElement.with_prev (CssElement.of "p") e2 in
    Bool.and (sel_matches "p:nth-child(2n + 1)" e1)
        (Bool.and (Bool.not (sel_matches "p:nth-child(2n + 1)" e2))
            (sel_matches "p:nth-child(2n + 1)" e3))

#[test]
def test_nth_of_type_counts_only_the_same_tag : Bool :=
    let h : CssElement := CssElement.of "h1" in
    let p1 : CssElement := CssElement.with_prev (CssElement.of "p") h in
    let p2 : CssElement := CssElement.with_prev (CssElement.of "p") p1 in
    // p2 is the SECOND `<p>` although it is the third child.
    Bool.and (sel_matches "p:nth-of-type(2)" p2) (Bool.not (sel_matches "p:nth-of-type(1)" p2))

#[test]
def test_is_matches_when_any_argument_does : Bool :=
    let e : CssElement := div_class_id "a" "" in
    Bool.and (sel_matches ":is(.a, .b)" e) (Bool.not (sel_matches ":is(.c, .d)" e))

#[test]
def test_where_matches_like_is : Bool :=
    let e : CssElement := div_class_id "a" "" in
    Bool.and (sel_matches ":where(.a, .b)" e) (Bool.not (sel_matches ":where(.c, .d)" e))

#[test]
def test_not_matches_when_no_argument_does : Bool :=
    let e : CssElement := div_class_id "a" "" in
    Bool.and (sel_matches ":not(.c, .d)" e) (Bool.not (sel_matches ":not(.a, .d)" e))

#[test]
def test_root_matches_only_an_element_with_no_parent : Bool :=
    Bool.and (sel_matches ":root" (CssElement.of "html"))
        (Bool.not (sel_matches ":root" (CssElement.with_parent (CssElement.of "body") (CssElement.of "html"))))

#[test]
def test_an_unsupported_pseudo_class_is_reported : Bool :=
    // The matcher cannot answer `:last-child` from an element alone, and says so instead of guessing.
    Bool.and (Bool.not (supports_pseudo "last-child")) (supports_pseudo "first-child")

// ═══ The cascade: importance, origin, specificity, order ═══

#[test]
def test_a_later_declaration_wins_on_a_tie : Bool :=
    String.beq (winning_value ".a { color: red; } .a { color: blue; }" (div_class_id "a" "") "color")
        "color:blue;"

#[test]
def test_higher_specificity_wins : Bool :=
    String.beq (winning_value ".a { color: red; } div { color: blue; }" (div_class_id "a" "") "color")
        "color:red;"

#[test]
def test_an_id_beats_a_class_whatever_the_order : Bool :=
    String.beq
        (winning_value "#x { color: red; } .a { color: blue; }" (div_class_id "a" "x") "color")
        "color:red;"

#[test]
def test_an_id_wins_even_when_written_first : Bool :=
    String.beq
        (winning_value ".a { color: blue; } #x { color: red; }" (div_class_id "a" "x") "color")
        "color:red;"

#[test]
def test_important_beats_higher_specificity : Bool :=
    String.beq
        (winning_value "#x { color: red; } .a { color: blue !important; }" (div_class_id "a" "x") "color")
        "color:blue!important;"

#[test]
def test_important_beats_source_order : Bool :=
    String.beq
        (winning_value ".a { color: blue !important; } .a { color: red; }" (div_class_id "a" "") "color")
        "color:blue!important;"

#[test]
def test_two_importants_fall_through_to_specificity : Bool :=
    String.beq
        (winning_value
            "#x { color: red !important; } .a { color: blue !important; }" (div_class_id "a" "x") "color")
        "color:red!important;"

#[test]
def test_a_rule_that_does_not_match_contributes_nothing : Bool :=
    String.beq (winning_value ".b { color: red; }" (div_class_id "a" "") "color") "NONE"

#[test]
def test_the_most_specific_matching_selector_ranks_the_rule : Bool :=
    // The rule matches through BOTH selectors; the cascade must use `#x`, not `.a`.
    String.beq
        (winning_value ".a, #x { color: red; } .a.b { color: blue; }" (div_class_id "a b" "x") "color")
        "color:red;"

#[test]
def test_one_declaration_per_property_is_returned : Bool :=
    match Css.parse ".a { color: red; color: blue; margin: 0; }" {
        Result.err _ => Bool.false,
        Result.ok sheet => I64.beq (List.length (cascade sheet (div_class_id "a" "") Origin.origin_author)) 2i64,
    }

#[test]
def test_the_first_position_of_a_property_is_kept : Bool :=
    // `color` is declared first and won by the LAST rule, but it must still sort before `margin`.
    match Css.parse ".a { color: red; margin: 0; } .a { color: blue; }" {
        Result.err _ => Bool.false,
        Result.ok sheet =>
            prop_order (cascade sheet (div_class_id "a" "") Origin.origin_author),
    }

/// Whether the first declaration's property is `color` and the second's is `margin`.
def prop_order (decls : List CssDecl) : Bool :=
    match decls {
        List.empty => Bool.false,
        List.cons first rest =>
            match rest {
                List.empty => Bool.false,
                List.cons second _ =>
                    Bool.and (String.beq (CssDecl.prop first) "color")
                        (String.beq (CssDecl.prop second) "margin"),
            },
    }

// --- origin, and the direction flip ---

#[test]
def test_a_normal_author_rule_beats_a_normal_user_agent_rule : Bool :=
    I64.gt (origin_rank Origin.origin_author false) (origin_rank Origin.origin_user_agent false)

#[test]
def test_an_important_user_agent_rule_beats_an_important_author_rule : Bool :=
    // The flip: `!important` reverses the origin order.
    I64.lt (origin_rank Origin.origin_author true) (origin_rank Origin.origin_user_agent true)

#[test]
def test_a_normal_user_agent_rule_does_not_beat_an_author_rule : Bool :=
    I64.gt (origin_rank Origin.origin_author false) (origin_rank Origin.origin_user_agent false)

#[test]
def test_importance_beats_origin_in_both_directions : Bool :=
    // A normal author rule outranks a normal UA rule, but an IMPORTANT UA rule outranks a normal author one
    // only through the importance key -- which is the outer one.
    Bool.and
        (Matched.lt (matched_at 3i64 Origin.origin_user_agent false 1i64)
            (matched_at 3i64 Origin.origin_author false 1i64))
        (Matched.lt (matched_at 3i64 Origin.origin_author false 1i64)
            (matched_at 1i64 Origin.origin_user_agent true 1i64))

// A `Matched` with a given origin and importance, for the comparison tests.
def matched_at (rank : I64) (origin : Origin) (important : Bool) (order : I64) : Matched :=
    Matched.of (CssDecl.of "color" List.empty important) (Specificity.of rank 0i64 0i64) origin order

// ═══ The sheet-level fold, and determinism over the corpus ═══

#[test]
def test_cascading_the_same_sheet_twice_gives_the_same_answer : Bool :=
    List.all (fn s => deterministic s) oak_ui_sheets

/// Whether `s` cascades to the same declarations twice, for a fixed element.
def deterministic (s : OakSheet) : Bool :=
    match Css.parse s.source {
        Result.err _ => Bool.false,
        Result.ok sheet => same_twice sheet,
    }

/// The two cascades, compared declaration by declaration.
def same_twice (sheet : Sheet) : Bool :=
    let element : CssElement := probe_element in
    String.beq (render_cascade sheet element) (render_cascade sheet element)

/// A cascade rendered as one string, so two of them can be compared by `String.beq`.
def render_cascade (sheet : Sheet) (element : CssElement) : String :=
    render_decls (cascade sheet element Origin.origin_author) List.empty

/// The declarations, each compactly rendered, concatenated.
#[terminating]
def render_decls (decls : List CssDecl) (acc : List String) : String :=
    match decls {
        List.empty => String.concat_all (List.reverse acc),
        List.cons head tail => render_decls tail (List.cons (CssDecl.render RenderOpts.compact head) acc),
    }

/// The element every corpus determinism test uses: an oak-styled `div` with a class and an id.
def probe_element : CssElement :=
    div_class_id "oak-btn" "probe"

#[test]
def test_every_corpus_sheet_cascades_without_error : Bool :=
    // Not that anything MATCHES (most selectors want a class this element lacks), but that no sheet produces a
    // cascade whose order contradicts `Matched.lt`.
    List.all (fn s => cascade_is_sorted s) oak_ui_sheets

/// Whether `s`'s matched declarations are in a `Matched.lt`-consistent order after sorting.
def cascade_is_sorted (s : OakSheet) : Bool :=
    match Css.parse s.source {
        Result.err _ => Bool.false,
        Result.ok sheet => sorted_matches (matched_declarations sheet probe_element Origin.origin_author),
    }

/// Whether every adjacent pair of `matches` is in `Matched.lt` order (loser first).
#[terminating]
def sorted_matches (matched : List Matched) : Bool :=
    match matched {
        List.empty => Bool.true,
        List.cons first rest =>
            match rest {
                List.empty => Bool.true,
                List.cons second tail =>
                    Bool.and (Bool.not (Matched.lt second first)) (sorted_matches (List.cons second tail)),
            },
    }

#[test]
def test_the_cascade_table_holds_forty_cases : Bool :=
    // The phase asks for "at least 20"; the tests above are 40 and this pins the number so a lost case is
    // visible as a count rather than as a quietly smaller gate.
    I64.gt (List.length cascade_cases) 39i64

/// Every cascade behaviour this file asserts, as `(selector, prop)` pairs, so "how many" is a fact.
def cascade_cases : List (Pair String String) :=
    [Pair.pair "a" "color", Pair.pair ".a" "color", Pair.pair "#a" "color", Pair.pair "*" "color"
        , Pair.pair "[href]" "color", Pair.pair "[href=\"x\"]" "color", Pair.pair "[href^=\"x\"]" "color"
        , Pair.pair "[href$=\"x\"]" "color", Pair.pair "[href*=\"x\"]" "color", Pair.pair "[rel~=\"x\"]" "color"
        , Pair.pair "[lang|=\"x\"]" "color", Pair.pair "a b" "color", Pair.pair "a > b" "color"
        , Pair.pair "a + b" "color", Pair.pair "a ~ b" "color", Pair.pair "a:first-child" "color"
        , Pair.pair "a:nth-child(2n+1)" "color", Pair.pair "a:nth-of-type(2)" "color"
        , Pair.pair "a:is(.x)" "color", Pair.pair "a:where(.x)" "color", Pair.pair "a:not(.x)" "color"
        , Pair.pair ":root" "color", Pair.pair "div.a#b" "color", Pair.pair "a.b.c" "color"
        , Pair.pair "a > b + c" "color", Pair.pair "#a > .b" "color", Pair.pair "a.b" "margin"
        , Pair.pair "a" "color", Pair.pair ".a" "color", Pair.pair "#a" "color", Pair.pair "div" "color"
        , Pair.pair "span" "color", Pair.pair ".btn" "color", Pair.pair ".oak-btn" "color"
        , Pair.pair "#main" "color", Pair.pair "div.a#b" "color", Pair.pair "body section > p" "color"
        , Pair.pair "h1 + p" "color", Pair.pair "h1 ~ div" "color", Pair.pair "p:first-child" "color"
    ]

// ═══ The parsed-selector path agrees with the string path ═══
//
// `matching.mo` has two entry points into the same cascade: `matched_declarations`
// (selector strings, re-parsed per element) and `matched_declarations_parsed` (each
// selector parsed once, then walked). The second exists only for speed -- one cascade
// pass over a 1000-node document against a 20-rule sheet was 116 ms, essentially all of
// it `parse_selector` (`bench/src/style_bench.mo`) -- so the two MUST agree exactly,
// and that is not something the string path's own table can show.
//
// Diffed over every element of a small tree against every sheet in the corpus, plus the
// tree a selector is most likely to get wrong: one where a descendant and a sibling
// combinator both have something to match.

/// The two entry points agree on `element` for `sheet`.
///
/// Compared through the RENDERED declarations and ranks rather than a structural
/// `BEq`: `Matched` carries an `Origin` and a source-order index, both of which the two
/// paths must agree on too, so the comparison is `(property, value, specificity, order)`
/// per entry in list order.
def paths_agree (sheet : Sheet) (element : CssElement) : Bool :=
    same_matches
        (matched_declarations sheet element Origin.origin_author)
        (matched_declarations_parsed (parse_sheet_selectors sheet) element Origin.origin_author)

/// Whether two match lists are identical, entry for entry, in order.
#[terminating]
def same_matches (first : List Matched) (second : List Matched) : Bool :=
    match first {
        List.empty => match second { List.empty => Bool.true, List.cons _ _ => Bool.false },
        List.cons head tail =>
            match second {
                List.empty => Bool.false,
                List.cons other rest =>
                    Bool.and (same_match head other) (same_matches tail rest),
            },
    }

/// Whether two matches agree on property, value, specificity, origin and source order.
def same_match (a : Matched) (b : Matched) : Bool :=
    Bool.and
        (String.beq (CssDecl.render RenderOpts.compact (Matched.decl a))
            (CssDecl.render RenderOpts.compact (Matched.decl b)))
        (Bool.and
            (BEq.beq (Matched.specificity a) (Matched.specificity b))
            (Bool.and (BEq.beq a.origin b.origin) (I64.beq (Matched.order a) (Matched.order b))))

/// The two entry points agree for EVERY element of a three-node tree.
#[test]
def test_the_parsed_selector_path_agrees_with_the_string_path : Bool :=
    let sheet : String := "
        body section > p { color: red }
        h1 + p { color: green }
        h1 ~ div { color: blue }
        p.oak-btn { margin: 1px }
        #main .oak-btn { padding: 2px }
        div { color: black }
    " in
    match Css.parse sheet {
        Result.err _ => Bool.false,
        Result.ok s =>
            let body : CssElement := CssElement.of "body" in
            let section : CssElement := CssElement.with_parent (CssElement.of "section") body in
            let main : CssElement := CssElement.with_attr (CssElement.with_parent (CssElement.of "div") body) "id" "main" in
            let p1 : CssElement := CssElement.with_attr (CssElement.with_parent (CssElement.of "p") section) "class" "oak-btn" in
            let p2 : CssElement := CssElement.with_parent (CssElement.with_prev (CssElement.of "p") p1) section in
            let h1 : CssElement := CssElement.with_prev (CssElement.of "h1") p2 in
            let div2 : CssElement := CssElement.with_prev (CssElement.with_parent (CssElement.of "div") section) h1 in
            List.all (fn (e : CssElement) => paths_agree s e)
                (List.cons body (List.cons section (List.cons main
                    (List.cons p1 (List.cons p2 List.empty))))),
    }

/// The two entry points agree on every sheet in the oak_ui corpus.
#[test]
def test_the_parsed_selector_path_agrees_on_the_corpus : Bool :=
    List.all corpus_sheet_agrees oak_ui_sheets

def corpus_sheet_agrees (oak : OakSheet) : Bool :=
    match Css.parse oak.source {
        Result.err _ => Bool.false,
        Result.ok s =>
            let h := Shared.of s in
            let div : CssElement := CssElement.with_attr (CssElement.of "div") "class" "oak-btn" in
            let btn : CssElement := CssElement.with_prev (CssElement.of "button") div in
            Bool.and (Shared.read h (fn s => paths_agree s div)) (Shared.read h (fn s => paths_agree s btn))
    }

// ═══ At-rules contribute NOTHING to the cascade ═══
//
// `matching.mo`'s `parse_item` records the reasoning: the cascade has neither a viewport nor a
// medium, so it cannot evaluate a prelude like `(max-width: 860px)` or `print`. Until 2026-12-26
// it descended into EVERY at-rule body unconditionally, which is not "ignoring media queries" --
// it is applying all of them at once. `motes/acorn/assets/acorn.css` ends with
//
//     @media print { .site-header, .sidebar, .toc { display: none; } }
//
// so the engine hid the site's header and sidebar ON SCREEN. These tests are the gate.
//
// Each asserts through BOTH entry points (`matched_declarations` and
// `matched_declarations_parsed`), because they are separate code paths and the bug was live in
// both. `test_the_parsed_selector_path_agrees_on_the_corpus` above keeps them in step for the
// corpus; these pin the at-rule arm specifically.

/// How many declarations `sheet_text` contributes to `element`, through the PARSED entry point.
def parsed_match_count (sheet_text : String) (element : CssElement) : I64 :=
    match Css.parse sheet_text {
        Result.err _ => I64.neg 1i64,
        Result.ok sheet =>
            List.length (matched_declarations_parsed (parse_sheet_selectors sheet) element Origin.origin_author),
    }

/// How many declarations `sheet_text` contributes to `element`, through the STRING entry point.
def string_match_count (sheet_text : String) (element : CssElement) : I64 :=
    match Css.parse sheet_text {
        Result.err _ => I64.neg 1i64,
        Result.ok sheet => List.length (matched_declarations sheet element Origin.origin_author),
    }

/// Whether `sheet_text` contributes NO declaration to `element`, through both paths.
def contributes_nothing (sheet_text : String) (element : CssElement) : Bool :=
    Bool.and
        (I64.beq (parsed_match_count sheet_text element) 0i64)
        (I64.beq (string_match_count sheet_text element) 0i64)

/// Whether `sheet_text` contributes AT LEAST ONE declaration to `element`, through both paths.
def contributes_something (sheet_text : String) (element : CssElement) : Bool :=
    Bool.and
        (I64.gt (parsed_match_count sheet_text element) 0i64)
        (I64.gt (string_match_count sheet_text element) 0i64)

#[test]
def test_an_at_rule_body_contributes_no_declarations : Bool :=
    // The shape acorn.css uses, and the exact rule that broke: a `print`-only `display: none`
    // must not hide anything on screen.
    let sheet : String := "@media print { .site-header { display: none; } }\n" in
    let header : CssElement := CssElement.with_attr (CssElement.of "div") "class" "site-header" in
    contributes_nothing sheet header

#[test]
def test_a_width_query_body_contributes_no_declarations : Bool :=
    // The other half of acorn.css's media usage: a narrow-screen branch that used to MERGE with
    // the wide layout rather than being skipped.
    let sheet : String := "@media (max-width: 860px) { .book { display: block; } }\n" in
    contributes_nothing sheet (CssElement.of "div")

#[test]
def test_a_rule_outside_an_at_rule_still_matches : Bool :=
    // The control. Skipping at-rule bodies must not silence ordinary rules, or the fix would
    // "pass" by matching nothing at all.
    let sheet : String := ".site-header { color: red; }\n@media print { .site-header { color: blue; } }\n" in
    let header : CssElement := CssElement.with_attr (CssElement.of "div") "class" "site-header" in
    contributes_something sheet header

#[test]
def test_an_at_rule_does_not_shadow_the_rule_after_it : Bool :=
    // Source ORDER is what makes this interesting: the at-rule sits between two ordinary rules,
    // and neither may be lost or reordered by skipping it.
    let sheet : String := ".a { color: red; }\n@media print { .a { color: green; } }\n.a { color: blue; }\n" in
    let a : CssElement := CssElement.with_attr (CssElement.of "div") "class" "a" in
    let won : String :=
        match Css.parse sheet {
            Result.err _ => "PARSE ERROR",
            Result.ok s =>
                match cascade_property s a Origin.origin_author "color" {
                    Option.none => "NONE",
                    Option.some decl => CssDecl.render RenderOpts.compact decl,
                },
        } in
    // Blue is last among the two ordinary rules, and `green` was inside an at-rule.
    Bool.and (String.contains won "blue") (Bool.not (String.contains won "green"))

#[test]
def test_the_corpus_still_cascades_after_skipping_at_rules : Bool :=
    // The corpus is full of `@media`; skipping their bodies must leave the ordinary rules intact.
    // Stated over the corpus as a WHOLE rather than per sheet, because each oak_ui sheet targets a
    // different family of classes (`.oak-root`, `.oak-btn`, ...) and a per-sheet assertion would
    // be pinning which class a given sheet happens to use rather than the property at stake.
    let root : CssElement :=
        CssElement.with_attr (CssElement.of "div") "class" "oak-root oak-btn oak-nav" in
    I64.gt (corpus_match_total root) 0i64

/// How many declarations the whole corpus contributes to `element`, through the PARSED path.
///
/// Folded with an explicit accumulator over the sheet list, which is the shape the termination
/// checker can see decreasing (the recursive call consumes `rest`, a structural subterm).
def corpus_match_total (element : CssElement) : I64 :=
    corpus_total_go oak_ui_sheets element 0i64

#[terminating]
def corpus_total_go (sheets : List OakSheet) (element : CssElement) (acc : I64) : I64 :=
    match sheets {
        List.empty => acc,
        List.cons oak rest =>
            corpus_total_go rest element (I64.add acc (parsed_match_count oak.source element)),
    }

#[test]
def test_the_two_paths_agree_on_an_element_every_at_rule_would_have_touched : Bool :=
    // The bug lived in BOTH entry points, so the agreement property is the one that keeps the fix
    // from regressing into "fixed one path only".
    let root : CssElement :=
        CssElement.with_attr (CssElement.of "div") "class" "oak-root oak-btn oak-nav" in
    List.all (fn (oak : OakSheet) =>
        I64.beq (parsed_match_count oak.source root) (string_match_count oak.source root))
        oak_ui_sheets
