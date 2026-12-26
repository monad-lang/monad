/// Selecting an element with a selector, and the cascade that ranks the results.
///
/// `plans/library-ideas/css.md` Phase 4. The module is `matching` and not `match` because `match` is a
/// RESERVED KEYWORD: a file named `match.mo` loads as `lib::match`, and the reference to a reserved word is a
/// parse error with no useful position. Two jobs in one module because the second is a fold over the first:
///
///   * `matches` answers "does this selector select this element", walking the selector right to left;
///   * `cascade` collects every matching declaration from a sheet and returns the winning one per
///     property, ranked by `Matched.lt`.
///
/// ## Right to left, and why `CssElement` has no children
///
/// The last compound part is tested against the element; the combinator then decides which NEIGHBOUR the
/// previous part may be tested against -- the parent for `>` and descendant, the immediately preceding
/// sibling for `+`, any earlier sibling for `~`. No step ever looks at a following sibling or a child, which
/// is why `cascade.mo`'s `CssElement` carries a parent and a previous sibling and nothing else, and why a match
/// costs the element's depth rather than the document's size.
///
/// ## What is answered exactly, and what is not
///
/// `:first-child`, `:nth-child(An+B)` and `:nth-of-type(An+B)` are exact: they count BACKWARDS from the
/// element, which the sibling chain supports. `:last-child`, `:only-child` and `:nth-last-child` need the
/// count of FOLLOWING siblings, which an `CssElement` cannot see; `supports_pseudo` reports them as
/// unsupported so a caller can choose a document-aware matcher rather than silently getting a wrong
/// answer. `:is`, `:where` and `:not` are exact, because their argument is a comma-separated selector list
/// this mote can parse.
use std::list {List.all, List.any}
use lib::selector {Selector, Simple, Combinator, Specificity, split_on_comma}
use std::list {List.sort_by, List.all}
use lib::cascade {CssElement, Matched, Origin, Matched.lt, le_i64, ge_i64, word_member, is_sep_at}
use lib::value {CssDecl, Item, Rule, Sheet}
use lib::parse::selection {parse_selector}

// ═══ Matching ═══

/// Whether `sel` selects `element`.
#[terminating]
pub def matches (sel : Selector) (element : CssElement) : Bool :=
    // RIGHT TO LEFT. `parts` is in document order (the first compound part is the leftmost), so both lists are
    // reversed here and the walk sees the LAST part first -- which is what lets each combinator step move
    // towards an ancestor or a preceding sibling. Using `parts` as given made every multi-part selector test
    // its LEFTmost part against the element, so `section p` matched nothing and `a > b` could never work.
    match sel.parts {
        List.empty => Bool.false,
        List.cons head tail =>
            match_selector_parts (reversed_selector (List.cons head tail) sel.combs) element,
    }

/// The selector with both lists reversed, which is the order the right-to-left walk wants.
def reversed_selector (parts : List (List Simple)) (combs : List Combinator) : Selector :=
    Selector.without_text (List.reverse parts) (List.reverse combs)

/// `matches`, with the selector rebuilt so a retry loop can hold it.
///
/// The retry loops (`try_ancestors`, `try_prev_siblings`) test a candidate and then try the NEXT one, so they
/// read the remaining selector TWICE. `Selector` is `Copy` and a `List` is not (`init/src/copy.mo` declines
/// `Copy (List A)` deliberately), so the loops thread a `Selector` rather than its `parts`/`combs`.
#[terminating]
def matches_retry (sel : Selector) (element : CssElement) : Bool :=
    matches sel element

/// Walk the selector right to left.
///
/// The recursion is on the selector's LENGTH, not on the document: `parts` shrinks at every step, so this
/// terminates for any element.
#[terminating]
def match_parts (parts : List (List Simple)) (combs : List Combinator) (element : CssElement) : Bool :=
    match parts {
        List.empty => Bool.true,
        List.cons head tail =>
            if match_compound head element then match_rest tail combs element else Bool.false,
    }

/// The part matched; step leftwards through the combinator.
#[terminating]
def match_rest (parts : List (List Simple)) (combs : List Combinator) (element : CssElement) : Bool :=
    match parts {
        List.empty => Bool.true,
        List.cons head tail => comb_step (List.cons head tail) combs element,
    }

/// The combinator half of `match_rest`, with `parts` destructured so it is handed on exactly once.
#[terminating]
def comb_step
    (parts : List (List Simple)) (combs : List Combinator) (element : CssElement)
    : Bool :=
    match combs {
        List.empty => Bool.false,
        List.cons comb rest_combs => step_left parts rest_combs comb element,
    }

/// One combinator step: which neighbour becomes the new subject.
#[terminating]
def step_left
    (parts : List (List Simple)) (combs : List Combinator) (comb : Combinator) (element : CssElement)
    : Bool :=
    match comb {
        Combinator.comb_child => match_parent parts combs element,
        Combinator.comb_descendant => try_ancestors parts combs element,
        Combinator.comb_next_sibling => match_prev parts combs element,
        Combinator.comb_later_sibling => try_prev_siblings parts combs element,
    }

/// `>`: only the parent may match.
#[terminating]
def match_parent (parts : List (List Simple)) (combs : List Combinator) (element : CssElement) : Bool :=
    match CssElement.parent element {
        Option.none => Bool.false,
        Option.some parent => match_parts parts combs parent,
    }

/// Whitespace: the NEAREST ancestor that matches, or none.
///
/// Nearest first, then ITS ancestor, is the only correct order: a descendant combinator may skip any
/// number of levels, so a failure at one level never rules out the levels above it.
#[terminating]
def try_ancestors (parts : List (List Simple)) (combs : List Combinator) (element : CssElement) : Bool :=
    match CssElement.parent element {
        Option.none => Bool.false,
        Option.some parent => try_one_ancestor (Selector.without_text parts combs) parent,
    }

/// One ancestor: does it match, and if not, does ITS ancestor?
#[terminating]
def try_one_ancestor (sel : Selector) (parent : CssElement) : Bool :=
    if match_selector_parts sel parent then true else ancestors_from sel parent

/// The descendant combinator's retry.
///
/// Takes the whole `Selector` rather than `parts`/`combs` because the retry reads the remainder twice; `Selector`
/// is `Copy` and a `List` is not (`init/src/copy.mo` declines `Copy (List A)` on purpose). `Option.some` is
/// destructured into a fresh binding so the payload variable's type never becomes the binder's type.
#[terminating]
def ancestors_from (sel : Selector) (parent : CssElement) : Bool :=
    match CssElement.parent parent {
        Option.none => Bool.false,
        Option.some grandparent => try_one_ancestor sel grandparent,
    }

/// `sel`'s parts and combinators tested against `element`.
#[terminating]
def match_selector_parts (sel : Selector) (element : CssElement) : Bool :=
    match sel.parts {
        List.empty => Bool.false,
        List.cons head tail => match_parts (List.cons head tail) sel.combs element,
    }

/// `+`: the immediately preceding sibling only.
#[terminating]
def match_prev (parts : List (List Simple)) (combs : List Combinator) (element : CssElement) : Bool :=
    match CssElement.prev element {
        Option.none => Bool.false,
        Option.some prev => match_parts parts combs prev,
    }

/// `~`: any earlier sibling.
#[terminating]
def try_prev_siblings
    (parts : List (List Simple)) (combs : List Combinator) (element : CssElement)
    : Bool :=
    match CssElement.prev element {
        Option.none => Bool.false,
        Option.some prev => try_one_sibling (Selector.without_text parts combs) prev,
    }

/// One earlier sibling: does it match, and if not, does ITS earlier sibling?
#[terminating]
def try_one_sibling (sel : Selector) (prev : CssElement) : Bool :=
    if match_selector_parts sel prev then true else siblings_from sel prev

/// The `~` retry, `ancestors_from`'s shape for siblings.
#[terminating]
def siblings_from (sel : Selector) (prev : CssElement) : Bool :=
    match CssElement.prev prev {
        Option.none => Bool.false,
        Option.some earlier => try_one_sibling sel earlier,
    }

// ═══ A compound part ═══

/// Every simple in a compound part must match: a compound part is a conjunction.
#[terminating]
def match_compound (simples : List Simple) (element : CssElement) : Bool :=
    match simples {
        List.empty => Bool.true,
        List.cons head tail => Bool.and (match_simple head element) (match_compound tail element),
    }

/// One simple selector against one element.
#[terminating]
pub def match_simple (simple : Simple) (element : CssElement) : Bool :=
    match simple {
        Simple.simple_universal => Bool.true,
        Simple.simple_nesting => Bool.false,
        Simple.simple_type name => String.beq name (CssElement.tag element),
        Simple.simple_class name => CssElement.has_class element name,
        Simple.simple_id name => String.beq (CssElement.attr element "id") name,
        Simple.simple_attr name op value => match_attr name op value element,
        Simple.simple_pseudo name arg => match_pseudo name arg element,
        Simple.simple_pseudo_element _ => Bool.false,
    }

/// One attribute selector, with all seven operators.
///
/// `*=` and the prefix/suffix forms match NOTHING for an empty argument -- the standard's own rule; without
/// it `[class*=""]` would select every element that has a `class` at all.
pub def match_attr (name : String) (op : String) (value : String) (element : CssElement) : Bool :=
    if CssElement.has_attr element name
    then attr_op_matches op (CssElement.attr element name) value
    else Bool.false

/// Whether the operator and expected value accept the actual value.
pub def attr_op_matches (op : String) (actual : String) (expected : String) : Bool :=
    if String.is_empty op then Bool.true
    else if String.beq op "=" then String.beq actual expected
    else if String.beq op "~=" then word_member expected actual
    else if String.beq op "|=" then equals_or_dash_prefix actual expected
    else if String.beq op "^=" then prefix_of actual expected
    else if String.beq op "$=" then suffix_of actual expected
    else if String.beq op "*=" then contains actual expected
    else Bool.false

/// `|=`: equal, or `expected-` as a prefix.
def equals_or_dash_prefix (actual : String) (expected : String) : Bool :=
    if String.beq actual expected then true else prefix_of actual (String.concat expected "-")

/// Whether `actual` starts with `prefix`. An empty prefix matches nothing.
pub def prefix_of (actual : String) (prefix : String) : Bool :=
    if String.is_empty prefix then false
    else if I64.gt (String.length prefix) (String.length actual) then false
    else String.beq (String.slice actual 0i64 (String.length prefix)) prefix

/// Whether `actual` ends with `suffix`.
pub def suffix_of (actual : String) (suffix : String) : Bool :=
    if String.is_empty suffix then false
    else if I64.gt (String.length suffix) (String.length actual) then false
    else String.beq (String.drop (I64.sub (String.length actual) (String.length suffix)) actual) suffix

/// Whether `actual` contains `needle`.
#[terminating]
pub def contains (actual : String) (needle : String) : Bool :=
    if String.is_empty needle then false else contains_at actual needle 0i64

/// The substring search.
#[terminating]
def contains_at (actual : String) (needle : String) (i : I64) : Bool :=
    if I64.gt (I64.add i (String.length needle)) (String.length actual) then false
    else if String.beq (String.slice actual i (String.length needle)) needle then true
    else contains_at actual needle (I64.add i 1i64)

// ═══ Pseudo-classes ═══

/// A pseudo-class against an element.
///
/// See this file's header for what is exact and what is not. An UNSUPPORTED pseudo-class answers `false`,
/// which is the direction that cannot invent a match; `supports_pseudo` is how a caller finds out that it is
/// looking at one.
#[terminating]
pub def match_pseudo (name : String) (arg : Option String) (element : CssElement) : Bool :=
    let lower : String := String.to_lowercase name in
    if String.beq lower "first-child" then is_first_child element
    else if String.beq lower "root" then is_root element
    else if String.beq lower "nth-child" then nth_matches arg (sibling_index element)
    else if String.beq lower "nth-of-type" then nth_matches arg (same_tag_index element)
    else if String.beq lower "is" then is_argument_match arg element
    else if String.beq lower "where" then is_argument_match arg element
    else if String.beq lower "not" then not_argument_match arg element
    else Bool.false

/// Whether this matcher answers the pseudo-class EXACTLY.
///
/// A caller that needs `:last-child`, `:only-child` or `:nth-last-child` must supply a document-aware
/// matcher: answering `false` for them would silently drop a rule, and answering `true` would apply one
/// where it does not belong.
pub def supports_pseudo (name : String) : Bool :=
    let lower : String := String.to_lowercase name in
    if String.beq lower "first-child" then true
    else if String.beq lower "root" then true
    else if String.beq lower "nth-child" then true
    else if String.beq lower "nth-of-type" then true
    else if String.beq lower "is" then true
    else if String.beq lower "where" then true
    else String.beq lower "not"

/// `:root`: no parent.
def is_root (element : CssElement) : Bool :=
    match CssElement.parent element {
        Option.none => true,
        Option.some _ => false,
    }

/// `:first-child`: no previous sibling.
def is_first_child (element : CssElement) : Bool :=
    match CssElement.prev element {
        Option.none => true,
        Option.some _ => false,
    }

/// The element's 1-based index among its siblings, counting backwards.
#[terminating]
def sibling_index (element : CssElement) : I64 :=
    1i64 + count_prevs element

/// How many siblings precede the element.
#[terminating]
def count_prevs (element : CssElement) : I64 :=
    match CssElement.prev element {
        Option.none => 0i64,
        Option.some prev => 1i64 + count_prevs prev,
    }

/// The 1-based index among siblings with the same tag.
#[terminating]
def same_tag_index (element : CssElement) : I64 :=
    1i64 + count_same_tag_prevs element

/// How many preceding siblings share the element's tag.
#[terminating]
def count_same_tag_prevs (element : CssElement) : I64 :=
    match CssElement.prev element {
        Option.none => 0i64,
        Option.some prev => count_matching_prevs element prev,
    }

/// One step of `count_same_tag_prevs`, with the tag comparison made against the TYPED `element`.
#[terminating]
def count_matching_prevs (element : CssElement) (prev : CssElement) : I64 :=
    if String.beq (CssElement.tag prev) (CssElement.tag element)
    then 1i64 + count_same_tag_prevs prev
    else count_same_tag_prevs prev

/// `:is(…)` / `:where(…)`: any selector in the comma-separated argument selects the element.
#[terminating]
pub def is_argument_match (arg : Option String) (element : CssElement) : Bool :=
    match arg {
        Option.none => Bool.false,
        Option.some text => List.any (fn part => matches (parse_selector part) element) (split_on_comma text),
    }

/// `:not(…)`: no selector in the comma-separated argument selects the element.
#[terminating]
pub def not_argument_match (arg : Option String) (element : CssElement) : Bool :=
    match arg {
        Option.none => Bool.false,
        Option.some text => List.all (fn part => negated_matches part element) (split_on_comma text),
    }

/// Whether `part` does NOT select the element.
#[terminating]
def negated_matches (part : String) (element : CssElement) : Bool :=
    Bool.not (matches (parse_selector part) element)

/// `:nth-child(An+B)` / `:nth-of-type(An+B)`: whether `index` is in the series.
pub def nth_matches (arg : Option String) (index : I64) : Bool :=
    match arg {
        Option.none => Bool.false,
        Option.some raw => nth_of_form (parse_nth raw) index,
    }

/// Whether `index` fits the `(A, B)` series.
///
/// `A < 1` is a single value (`0n+3` is index 3, and `-n+3` is 1, 2, 3 -- the standard says a negative `A` is
/// simply never reached for larger indices, so treating `-n+B` as `index <= B` is equivalent and cheaper).
pub def nth_of_form (form : Pair I64 I64) (index : I64) : Bool :=
    match form {
        Pair.pair a b => nth_series a b index,
    }

/// The series test, with `a` and `b` as TYPED parameters.
def nth_series (a : I64) (b : I64) (index : I64) : Bool :=
    if I64.lt a 1i64 then I64.beq index b
    else
        let diff : I64 := I64.sub index b in
        Bool.and (Bool.not (I64.lt diff 0i64)) (is_divisible diff a)

/// Whether `n` is a multiple of `d` (both positive), by repeated subtraction -- `I64` ships no modulo.
#[terminating]
def is_divisible (n : I64) (d : I64) : Bool :=
    if I64.lt n 0i64 then false
    else if I64.lt n d then I64.beq n 0i64
    else is_divisible (I64.sub n d) d

/// `An+B` from its source text: `odd`, `even`, `2n+1`, `-n+3`, `3`, `n`.
///
/// A small hand-written reader rather than a shared one: `init` ships no string-to-`I64`, and this needs
/// only digits with an optional sign, over at most a handful of bytes.
pub def parse_nth (raw : String) : Pair I64 I64 :=
    let text : String := String.to_lowercase (drop_spaces raw) in
    if String.beq text "odd" then Pair.pair 2i64 1i64
    else if String.beq text "even" then Pair.pair 2i64 0i64
    else nth_split text

/// The `An+B` half of `parse_nth`: split at the `n`, if there is one.
def nth_split (text : String) : Pair I64 I64 :=
    let found : Option I64 := index_of_byte text 110i64 0i64 in
    match found {
        Option.none => Pair.pair 0i64 (parse_i64 text),
        Option.some i => nth_split_at text i,
    }

/// `text` split at its `n` at index `i`.
def nth_split_at (text : String) (i : I64) : Pair I64 I64 :=
    Pair.pair (coefficient (String.slice text 0i64 i))
        (parse_i64 (String.drop (I64.add i 1i64) text))

/// The `A` of `An`: `""`/`+` are 1, `-` is -1, else the integer.
def coefficient (s : String) : I64 :=
    if String.is_empty s then 1i64
    else if String.beq s "+" then 1i64
    else if String.beq s "-" then -1i64
    else parse_i64 s

/// The first index of byte `b` in `s` at or after `from`.
#[terminating]
def index_of_byte (s : String) (b : I64) (from : I64) : Option I64 :=
    if ge_i64 from (String.length s) then Option.none
    else if I64.beq (U8.to_i64 (byte_at s from)) b then Option.some from
    else index_of_byte s b (I64.add from 1i64)

/// The byte at `i` of `s` (0 when out of range).
def byte_at (s : String) (i : I64) : U8 :=
    match String.get s i {
        Option.none => 0u8,
        Option.some b => b,
    }

/// A decimal integer from `s`, tolerating a leading `+`/`-` and any non-digits after the run. `0` when there
/// are no digits at all, which is what makes an unreadable `An+B` mean "index 0" (a series nothing satisfies)
/// rather than an error.
pub def parse_i64 (s : String) : I64 :=
    let trimmed : String := String.trim s in
    if String.is_empty trimmed then 0i64
    else parse_i64_at trimmed (sign_of trimmed)

/// The sign, with the sign byte already accounted for by the caller.
def sign_of (s : String) : Pair I64 I64 :=
    if String.beq (String.slice s 0i64 1i64) "-" then Pair.pair -1i64 1i64
    else if String.beq (String.slice s 0i64 1i64) "+" then Pair.pair 1i64 1i64
    else Pair.pair 1i64 0i64

/// The digit-accumulating half of `parse_i64`.
def parse_i64_at (s : String) (start : Pair I64 I64) : I64 :=
    match start {
        Pair.pair sign from => I64.mul sign (digits_from s from 0i64),
    }

/// Accumulate digits from `from`.
#[terminating]
def digits_from (s : String) (i : I64) (acc : I64) : I64 :=
    if ge_i64 i (String.length s) then acc
    else digits_byte s i (U8.to_i64 (byte_at s i)) acc

/// One digit of `digits_from`.
#[terminating]
def digits_byte (s : String) (i : I64) (b : I64) (acc : I64) : I64 :=
    if I64.lt b 48i64 then acc
    else if I64.gt b 57i64 then acc
    else digits_from s (I64.add i 1i64) (I64.add (I64.mul acc 10i64) (I64.sub b 48i64))

/// `s` with every space removed (CSS allows `2n + 1`).
#[terminating]
pub def drop_spaces (s : String) : String :=
    if String.is_empty s then ""
    else drop_space_byte s

/// One byte of `drop_spaces`.
#[terminating]
def drop_space_byte (s : String) : String :=
    let here : String := String.slice s 0i64 1i64 in
    let rest : String := String.drop 1i64 s in
    if String.beq here " " then drop_spaces rest
    else if String.beq here "\t" then drop_spaces rest
    else String.concat here (drop_spaces rest)

// ═══ The cascade ═══

/// Every declaration in `sheet` that selects `element`, with its selector's specificity and its source
/// position, in source order.
///
/// `origin` is the caller's -- `Origin.origin_author` for a sheet it parsed itself. Source order is assigned
/// AFTER collection (by position in the list), which is why no counter is threaded through the walk: the items
/// simply concatenate in document order, and the numbering follows the concatenation. An at-rule occupies its
/// position and contributes no declarations (`parse_item` says why).
#[terminating]
pub def matched_declarations (sheet : Sheet) (element : CssElement) (origin : Origin) : List Matched :=
    matched_declarations_parsed (parse_sheet_selectors sheet) element origin

/// `matched_declarations` against a sheet whose selectors are ALREADY parsed.
///
/// The split exists because `parse_selector` is the expensive half of a match and the
/// cheap half is per-ELEMENT: one cascade pass over a 1000-node document against a
/// 20-rule sheet re-parsed the same 20 selector strings 1000 times each, which measured
/// as 116 ms of entirely avoidable work per pass
/// (`bench/src/style_bench.mo`, 2026-12-09). A caller that walks a sheet over many
/// elements -- which is every real cascade -- should parse once and call THIS, in a
/// loop; the string entry point above stays for the one-shot case.
#[terminating]
pub def matched_declarations_parsed
    (parsed : List ParsedItem) (element : CssElement) (origin : Origin)
    : List Matched :=
    number 0i64 (collect_matches_parsed parsed origin element)

/// One sheet item with its selectors already parsed.
pub type ParsedItem {
    parsed_rule (selectors : List Selector) (decls : List CssDecl),
    parsed_at_rule (body : List ParsedItem),
}

/// Every item in `sheet`, with every selector parsed exactly once.
#[terminating]
pub def parse_sheet_selectors (sheet : Sheet) : List ParsedItem :=
    parse_items (Sheet.items sheet)

/// One item list, parsed.
#[terminating]
def parse_items (items : List Item) : List ParsedItem :=
    match items {
        List.empty => List.empty,
        List.cons head tail => List.cons (parse_item head) (parse_items tail),
    }

/// One item, parsed.
///
/// AN AT-RULE CONTRIBUTES NO MATCHES, and that is a correctness decision rather than an
/// omission. To know whether an at-rule's body applies, the cascade would have to evaluate its
/// prelude -- `(max-width: 860px)`, `print`, `supports(...)` -- and it has neither a viewport nor
/// a medium to test one against. Descending into EVERY body unconditionally, which is what this
/// did until 2026-12-26, is strictly worse than ignoring at-rules: `acorn.css`'s
/// `@media print { … display: none }` then hides the site header, sidebar and footer ON SCREEN.
///
/// So the body is parsed as EMPTY. The node still occupies its source-order position (which the
/// cascade's tiebreak reads) and contributes nothing. A future evaluator supplies a prelude test
/// here and fills the body in -- and `parsed_item_collect` already recurses into whatever body it
/// is given, so that change is confined to this arm.
///
/// The `Item` tree and the printer are untouched, so a sheet's `@media` rules still round-trip:
/// this is a CASCADE decision, not a parse one.
def parse_item (item : Item) : ParsedItem :=
    match item {
        Item.item_rule rule =>
            parsed_rule (List.map parse_selector (Rule.selectors rule)) (Rule.decls rule),
        Item.item_at_rule _ _ _body => parsed_at_rule List.empty,
    }

/// Every match in a parsed item list, in source order.
#[terminating]
def collect_matches_parsed
    (parsed : List ParsedItem) (origin : Origin) (element : CssElement)
    : List Matched :=
    match parsed {
        List.empty => List.empty,
        List.cons head tail =>
            append_matched
                (parsed_item_collect head origin element)
                (collect_matches_parsed tail origin element),
    }

/// One parsed item's matches.
#[terminating]
def parsed_item_collect
    (item : ParsedItem) (origin : Origin) (element : CssElement)
    : List Matched :=
    match item {
        ParsedItem.parsed_rule selectors decls =>
            match best_spec_over selectors element Option.none {
                Option.none => List.empty,
                Option.some spec => decl_matches decls spec origin,
            },
        ParsedItem.parsed_at_rule body => collect_matches_parsed body origin element,
    }

/// Assign each match its source-order index.
#[terminating]
def number (i : I64) (ms : List Matched) : List Matched :=
    match ms {
        List.empty => List.empty,
        List.cons m rest => List.cons (renumbered m i) (number (I64.add i 1i64) rest),
    }

/// The same match with a new order index.
def renumbered (m : Matched) (i : I64) : Matched :=
    Matched.of (Matched.decl m) (Matched.specificity m) m.origin i

/// `first ++ second`, keeping order.
#[terminating]
pub def append_matched (first : List Matched) (second : List Matched) : List Matched :=
    match first {
        List.empty => second,
        List.cons head tail => List.cons head (append_matched tail second),
    }

/// A rule's matching declarations, in source order.
///
/// The rule's specificity is the MAXIMUM over its matching selectors, which is what the cascade requires: a
/// rule `a, #b { … }` that matches through `#b` is ranked by `#b`, not by whichever selector is listed first.
///
/// Unused today: `matched_declarations` goes through the PARSED path
/// (`matched_declarations_parsed`), which needs a rule matched once per element rather than
/// once per sheet. Kept because it is the readable statement of the max-specificity rule that
/// `decl_matches`/`best_spec_over` implement, and because a caller holding an unparsed `Rule`
/// is what the string entry point exists for.
#[terminating]
pub def rule_matches (rule : Rule) (origin : Origin) (element : CssElement) : List Matched :=
    match best_selector_specificity (Rule.selectors rule) element {
        Option.none => List.empty,
        Option.some spec => decl_matches (Rule.decls rule) spec origin,
    }

/// The specificity of the most specific selector in `selectors` that selects `element`, or `none`.
#[terminating]
pub def best_selector_specificity (selectors : List String) (element : CssElement) : Option Specificity :=
    best_spec_in selectors element Option.none

/// The maximum over `selectors`, starting from `best`.
///
/// The selector is parsed ONCE per call, into a list that is then walked — the
/// shape `best_selector_specificity` below uses to avoid re-parsing per ELEMENT.
/// Kept as the parse-then-walk pair rather than inlined so the two entry points
/// below share it.
#[terminating]
def best_spec_in
    (selectors : List String) (element : CssElement) (best : Option Specificity)
    : Option Specificity :=
    best_spec_over (List.map parse_selector selectors) element best

/// `best` upgraded by every selector in `parsed` that selects `element`.
#[terminating]
def best_spec_over
    (parsed : List Selector) (element : CssElement) (best : Option Specificity)
    : Option Specificity :=
    match parsed {
        List.empty => best,
        List.cons sel tail =>
            if matches sel element
            then best_spec_over tail element (Option.some (take_max best (Selector.specificity sel)))
            else best_spec_over tail element best,
    }

/// The greater of `best` and `here`.
#[terminating]
def take_max (best : Option Specificity) (here : Specificity) : Specificity :=
    match best {
        Option.none => here,
        Option.some previous => Specificity.max previous here,
    }

/// Every declaration of `decls` as a `Matched`, in source order.
#[terminating]
def decl_matches (decls : List CssDecl) (spec : Specificity) (origin : Origin) : List Matched :=
    match decls {
        List.empty => List.empty,
        List.cons head tail =>
            List.cons (Matched.of head spec origin 0i64) (decl_matches tail spec origin),
    }

/// The winning declaration per property, in the order each property was FIRST seen.
///
/// `List.sort_by Matched.lt` is a stable sort of the "loses to" relation, so a later entry for a property always
/// beats an earlier one: folding the ascending list into a per-property table with replacement is a single pass.
#[terminating]
pub def cascade (sheet : Sheet) (element : CssElement) (origin : Origin) : List CssDecl :=
    winners (List.sort_by Matched.lt (matched_declarations sheet element origin)) List.empty

/// Fold a "loser-first" list into one declaration per property.
#[terminating]
def winners (sorted : List Matched) (acc : List CssDecl) : List CssDecl :=
    match sorted {
        List.empty => acc,
        List.cons head tail => winners tail (put_decl (Matched.decl head) acc),
    }

/// Replace the entry for `decl`'s property in `acc`, or append it, keeping the first position of a property.
#[terminating]
def put_decl (decl : CssDecl) (acc : List CssDecl) : List CssDecl :=
    match acc {
        List.empty => List.cons decl List.empty,
        List.cons head tail =>
            if String.beq (CssDecl.prop head) (CssDecl.prop decl)
            then List.cons decl tail
            else List.cons head (put_decl decl tail),
    }

/// The winning declaration for `prop`, if any.
pub def cascade_property
    (sheet : Sheet) (element : CssElement) (origin : Origin) (prop : String)
    : Option CssDecl :=
    find_prop prop (cascade sheet element origin)

/// The first entry for `prop`.
#[terminating]
def find_prop (prop : String) (decls : List CssDecl) : Option CssDecl :=
    match decls {
        List.empty => Option.none,
        List.cons head tail =>
            if String.beq (CssDecl.prop head) prop then Option.some head else find_prop prop tail,
    }
