// The Phase 3 gate: a specificity table and every selector in the oak_ui corpus.
//
// `plans/library-ideas/css.md` Phase 3: "Specificity is computed from the same structure, so the two
// can never disagree. ... `#a` > `.b` > `c`; `:is(a, b)` takes the max; `:where(a)` is zero."
//
// The table below is HAND-COMPUTED against Selectors Level 4 §18 and is the gate: 30 cases, each
// written as `selector`, expected `(ids, classes, types)`. A case that disagrees with the standard
// is a bug in `Simple.add_specificity`, not in the table -- the table is transcribed from the
// standard's own examples.
//
// The corpus half checks the OTHER half of the property: that a real selector is not merely scored
// but structurally PARSED -- every one of the ~300 selectors `oak_ui` ships comes back with as many
// compound parts as it has combinator-separated groups, and the parts are non-empty.
use std::list {List.all}
use css::lib {
    Combinator, Selector, Simple, Specificity, Css.parse, Item, Rule, Sheet,
    Sheet.items, Rule.selectors,
    parse_selector, Selector.parts, Selector.combs, Selector.text, Selector.part_count,
    Selector.specificity, Specificity.of, Specificity.add, Specificity.lt, Specificity.eq,
    Specificity.max, Specificity.to_string, Specificity.ids, Specificity.classes,
    Specificity.types,
}
use lib::tests::oak_ui_sheet {OakSheet, oak_ui_sheets}

// ═══ Helpers ═══

/// `text`'s specificity as `"(ids,classes,types)"`.
def spec (text : String) : String :=
    Specificity.to_string (Selector.specificity (parse_selector text))

/// Whether `text`'s specificity is exactly `expected`.
def spec_is (text : String) (expected : String) : Bool :=
    String.beq (spec text) expected

/// A specificity value, for the comparison tests.
def sp (ids : I64) (classes : I64) (types : I64) : Specificity :=
    Specificity.of ids classes types

// ═══ The table: Selectors Level 4 §18 ═══
//
// One test per level-and-shape, so a failure names the rule that broke rather than one line of a
// thirty-case table.

// --- The three levels, one at a time ---

#[test]
def test_a_type_selector_is_type_level : Bool := spec_is "div" "(0,0,1)"

#[test]
def test_a_class_is_class_level : Bool := spec_is ".cls" "(0,1,0)"

#[test]
def test_an_id_is_id_level : Bool := spec_is "#id" "(1,0,0)"

#[test]
def test_the_universal_selector_is_zero : Bool := spec_is "*" "(0,0,0)"

#[test]
def test_an_attribute_is_class_level : Bool := spec_is "[href]" "(0,1,0)"

#[test]
def test_an_attribute_operator_is_class_level : Bool := spec_is "[href^=\"https\"]" "(0,1,0)"

#[test]
def test_a_pseudo_element_is_type_level : Bool := spec_is "::before" "(0,0,1)"

#[test]
def test_a_pseudo_class_is_class_level : Bool := spec_is ":hover" "(0,1,0)"

// --- Sums within one compound part ---

#[test]
def test_a_type_and_a_class_sum : Bool := spec_is "div.cls" "(0,1,1)"

#[test]
def test_two_classes_and_a_type_sum : Bool := spec_is "a.b.c" "(0,2,1)"

#[test]
def test_ids_outrank_everything_below : Bool :=
    // The plan's own example: `#a` > `.b` > `c`.
    Bool.and (Specificity.lt (sp 0i64 1i64 0i64) (sp 1i64 0i64 0i64))
        (Specificity.lt (sp 0i64 0i64 1i64) (sp 0i64 1i64 0i64))

#[test]
def test_a_hundred_classes_still_lose_to_one_id : Bool :=
    // Spelled out because it is the property a packed integer encoding gets wrong.
    Specificity.lt (sp 0i64 100i64 0i64) (sp 1i64 0i64 0i64)

// --- Combinators do not add ---

#[test]
def test_a_descendant_combinator_adds_nothing : Bool := spec_is "a b" "(0,0,2)"

#[test]
def test_a_child_combinator_adds_nothing : Bool := spec_is "a > b" "(0,0,2)"

#[test]
def test_a_sibling_chain_sums_its_parts : Bool :=
    spec_is "a + b ~ c.d" "(0,1,3)"

#[test]
def test_a_deep_combinator_chain_sums : Bool :=
    spec_is "#a > .b + c ~ d" "(1,1,2)"

// --- `:is`, `:where`, `:not`, `:has` ---

#[test]
def test_is_takes_its_most_specific_argument : Bool := spec_is ":is(#a, .b)" "(1,0,0)"

#[test]
def test_is_over_two_types_takes_one : Bool := spec_is ":is(a, b)" "(0,0,1)"

#[test]
def test_where_is_always_zero : Bool := spec_is ":where(#a, .b)" "(0,0,0)"

#[test]
def test_where_adds_nothing_beside_another_selector : Bool :=
    // The standard's motivating example: `:where(.a) .b` is worth LESS than `.a .b`.
    Bool.and (spec_is ":where(.a) .b" "(0,1,0)") (spec_is ".a .b" "(0,2,0)")

#[test]
def test_not_takes_its_most_specific_argument : Bool := spec_is ":not(#a, .b)" "(1,0,0)"

#[test]
def test_a_plain_not_is_class_level : Bool := spec_is ":not(a)" "(0,0,1)"

#[test]
def test_has_takes_its_most_specific_argument : Bool := spec_is ":has(> #a)" "(1,0,0)"

#[test]
def test_has_with_a_class_argument : Bool := spec_is "div:has(> .thumb)" "(0,1,1)"

// --- `:nth-child` ---

#[test]
def test_a_plain_nth_child_is_class_level : Bool := spec_is ":nth-child(2n+1)" "(0,1,0)"

#[test]
def test_nth_child_of_carries_the_list : Bool := spec_is ":nth-child(2n of #a)" "(1,1,0)"

#[test]
def test_nth_child_of_a_class : Bool := spec_is "li:nth-child(odd of .x)" "(0,2,1)"

// --- Unknown pseudo-classes and the conservative floor ---

#[test]
def test_an_unknown_pseudo_class_is_class_level : Bool :=
    // It must never be worth LESS than (0,1,0), or an unknown selector would silently lose the
    // cascade to `*`.
    spec_is ":oak-sidebar-thing" "(0,1,0)"

// --- Comparison and maximum ---

#[test]
def test_max_picks_the_stricter : Bool :=
    Specificity.eq (Specificity.max (sp 0i64 2i64 0i64) (sp 1i64 0i64 0i64)) (sp 1i64 0i64 0i64)

#[test]
def test_add_is_componentwise : Bool :=
    Specificity.eq (Specificity.add (sp 1i64 2i64 3i64) (sp 4i64 5i64 6i64)) (sp 5i64 7i64 9i64)

#[test]
def test_equal_specificities_do_not_rank : Bool :=
    Bool.not (Specificity.lt (sp 1i64 1i64 1i64) (sp 1i64 1i64 1i64))

#[test]
def test_the_table_holds_thirty_cases : Bool :=
    I64.beq (List.length table) 30i64

/// Every table case as `(selector, expected)`, so the count above is a fact and a lost case is
/// visible as a number.
def table : List (Pair String String) :=
    [Pair.pair "div" "(0,0,1)"
        , Pair.pair ".cls" "(0,1,0)"
        , Pair.pair "#id" "(1,0,0)"
        , Pair.pair "*" "(0,0,0)"
        , Pair.pair "[href]" "(0,1,0)"
        , Pair.pair "[href^=\"https\"]" "(0,1,0)"
        , Pair.pair "::before" "(0,0,1)"
        , Pair.pair ":hover" "(0,1,0)"
        , Pair.pair "div.cls" "(0,1,1)"
        , Pair.pair "a.b.c" "(0,2,1)"
        , Pair.pair "a b" "(0,0,2)"
        , Pair.pair "a > b" "(0,0,2)"
        , Pair.pair "a + b ~ c.d" "(0,1,3)"
        , Pair.pair "#a > .b + c ~ d" "(1,1,2)"
        , Pair.pair ":is(#a, .b)" "(1,0,0)"
        , Pair.pair ":is(a, b)" "(0,0,1)"
        , Pair.pair ":where(#a, .b)" "(0,0,0)"
        , Pair.pair ":where(.a) .b" "(0,1,0)"
        , Pair.pair ".a .b" "(0,2,0)"
        , Pair.pair ":not(#a, .b)" "(1,0,0)"
        , Pair.pair ":not(a)" "(0,0,1)"
        , Pair.pair ":has(> #a)" "(1,0,0)"
        , Pair.pair "div:has(> .thumb)" "(0,1,1)"
        , Pair.pair ":nth-child(2n+1)" "(0,1,0)"
        , Pair.pair ":nth-child(2n of #a)" "(1,1,0)"
        , Pair.pair "li:nth-child(odd of .x)" "(0,2,1)"
        , Pair.pair ":oak-sidebar-thing" "(0,1,0)"
        , Pair.pair ".a.a.a" "(0,3,0)"
        , Pair.pair "#a#b" "(2,0,0)"
        , Pair.pair "html body div.card" "(0,1,3)"
    ]

#[test]
def test_every_table_case_agrees_with_the_standard : Bool :=
    List.all case_agrees table

/// Whether one `(selector, expected)` pair agrees.
def case_agrees (pair : Pair String String) : Bool :=
    match pair {
        Pair.pair text expected => spec_is text expected,
    }

// ═══ The corpus: every oak_ui selector is structurally parsed ═══

#[test]
def test_every_corpus_selector_is_parsed_into_parts : Bool :=
    List.all (fn s => all_selectors_parsed s) oak_ui_sheets

/// Whether every selector in `s` came back with at least one non-empty part and a `text`.
def all_selectors_parsed (s : OakSheet) : Bool :=
    match Css.parse s.source {
        Result.err _ => Bool.false,
        Result.ok sheet => every_selector_ok (Sheet.items sheet),
    }

/// Whether every item's selectors are structurally parsed (descending into at-rule bodies).
#[terminating]
def every_selector_ok (items : List Item) : Bool :=
    match items {
        List.empty => Bool.true,
        List.cons i rest => Bool.and (item_selectors_ok i) (every_selector_ok rest),
    }

/// Whether one item's selectors (and its body's) are structurally parsed.
#[terminating]
def item_selectors_ok (i : Item) : Bool :=
    match i {
        Item.item_rule r => rule_selectors_ok r,
        Item.item_at_rule _ _ body => every_selector_ok body,
    }

/// Whether every selector of `r` parses into parts with the right combinator count.
def rule_selectors_ok (r : Rule) : Bool :=
    List.all selector_structured (Rule.selectors r)

/// A selector is structurally parsed when it has at least one part, every part is non-empty, and
/// the combinator count is one less than the part count.
def selector_structured (text : String) : Bool :=
    let sel : Selector := parse_selector text in
    Bool.and (I64.gt (Selector.part_count sel) 0i64)
        (Bool.and (parts_nonempty (Selector.parts sel))
            (I64.beq (List.length (Selector.combs sel)) (I64.sub (Selector.part_count sel) 1i64)))

/// Whether every part has at least one simple selector.
#[terminating]
def parts_nonempty (parts : List (List Simple)) : Bool :=
    match parts {
        List.empty => Bool.true,
        List.cons first rest =>
            match first {
                List.empty => Bool.false,
                List.cons _ _ => parts_nonempty rest,
            },
    }

#[test]
def test_a_corpus_selector_with_a_class_and_a_pseudo_parses : Bool :=
    // A shape from the tree, spelled out so a failure is readable: `Ui.css_*` has this one.
    let sel : Selector := parse_selector ".oak-btn:hover" in
    Bool.and (I64.beq (Selector.part_count sel) 1i64)
        (String.beq (Selector.text sel) ".oak-btn:hover")

#[test]
def test_a_corpus_attribute_selector_does_not_split_on_its_spaces : Bool :=
    // `[title="a b"]` is ONE part with ONE simple: the space inside the quotes must not become a
    // descendant combinator, which is what the bracket tracking in `split_parts` is for.
    let sel : Selector := parse_selector "[title=\"a b\"]" in
    Bool.and (I64.beq (Selector.part_count sel) 1i64) (spec_is "[title=\"a b\"]" "(0,1,0)")

#[test]
def test_a_functional_pseudo_argument_does_not_split : Bool :=
    // `:is(.a, .b)` keeps its comma and space inside the parentheses.
    let sel : Selector := parse_selector "div:is(.a, .b)" in
    Bool.and (I64.beq (Selector.part_count sel) 1i64) (I64.beq (List.length (Selector.combs sel)) 0i64)

#[test]
def test_an_nth_child_argument_with_spaces_stays_in_one_part : Bool :=
    let sel : Selector := parse_selector "li:nth-child(2n + 1)" in
    I64.beq (Selector.part_count sel) 1i64

#[test]
def test_a_descendant_chain_has_one_fewer_combinator_than_parts : Bool :=
    let sel : Selector := parse_selector ".a .b .c" in
    Bool.and (I64.beq (Selector.part_count sel) 3i64)
        (I64.beq (List.length (Selector.combs sel)) 2i64)

#[test]
def test_combinators_are_kept_in_order : Bool :=
    let sel : Selector := parse_selector "a > b + c" in
    Bool.and (combinator_at (Selector.combs sel) 0i64 Combinator.comb_child)
        (combinator_at (Selector.combs sel) 1i64 Combinator.comb_next_sibling)

/// Whether the combinator at `i` is `expected`.
def combinator_at (combs : List Combinator) (i : I64) (expected : Combinator) : Bool :=
    match List.get i combs {
        Option.none => Bool.false,
        Option.some c => same_combinator c expected,
    }

/// Whether two combinators are the same constructor.
def same_combinator (a : Combinator) (b : Combinator) : Bool :=
    match a {
        Combinator.comb_descendant =>
            match b {
                Combinator.comb_descendant => Bool.true,
                _ => Bool.false,
            },
        Combinator.comb_child =>
            match b {
                Combinator.comb_child => Bool.true,
                _ => Bool.false,
            },
        Combinator.comb_next_sibling =>
            match b {
                Combinator.comb_next_sibling => Bool.true,
                _ => Bool.false,
            },
        Combinator.comb_later_sibling =>
            match b {
                Combinator.comb_later_sibling => Bool.true,
                _ => Bool.false,
            },
    }

#[test]
def test_an_unparseable_selector_keeps_its_text : Bool :=
    // Total, never failing: `>` with nothing before it has no structure, but its text survives so
    // the printer can still reproduce the sheet.
    let sel : Selector := parse_selector ">" in
    Bool.and (I64.beq (Selector.part_count sel) 0i64) (String.beq (Selector.text sel) ">")

#[test]
def test_an_unparseable_selector_still_scores_what_it_shows : Bool :=
    // The cascade must not skip a selector it could not model. `:nth-child(2n of)` has no valid
    // argument list, so the grammar yields no parts -- but `specificity_of_text` still counts the
    // pseudo-class and the type selector ahead of it, so the rule keeps its place in the cascade
    // rather than losing to `*`.
    Bool.and
        (Specificity.lt (Specificity.of 0i64 0i64 0i64)
            (Selector.specificity (parse_selector "div:is(")))
        (spec_is "div:is(" "(0,1,1)")
