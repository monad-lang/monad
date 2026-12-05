/// Parsing a selector's source text into `Selector` parts, and its specificity.
///
/// `plans/library-ideas/css.md` Phase 3. Two passes, both linear and both total:
///
///   * `split_parts` cuts the text into compound parts and the combinators between them, using
///     bracket/paren/quote tracking so `[title="a b"]` and `:is(.a, .b)` are not split;
///   * `read_simples` reads each part's simples (`div.a:hover`, `[href^="x"]`, `::before`).
///
/// ## Total, never failing
///
/// `parse_selector` answers a `Selector`, not a `Result`. A selector this grammar cannot model
/// comes back with empty `parts` and its `text` intact, which the printer reproduces verbatim --
/// the same contract `Rule.selectors` already offered in Phase 2, and the reason that phase could
/// ship before this one existed. A specificity is STILL computed for such a selector
/// (`specificity` falls back to counting what it can see in the text), because the cascade cannot
/// skip a rule it could not parse: doing so would reorder the sheet.
///
/// ## Two accumulator schemes, both reversed
///
/// The parts pass accumulates `List String` (finished part texts, reversed); the combinators are
/// accumulated in the same walk. The simples pass accumulates `List Simple` per part. Both are
/// reversed once at the end, which is what lets every loop be self-tail-recursive.
///
/// ## `:is(…)`, `:not(…)`, `:has(…)`, `:where(…)`
///
/// Their arguments are selector LISTS, so their specificity is "the most specific argument". The
/// raw argument is kept (`Simple.simple_pseudo`'s `Option String`) and re-parsed when a
/// specificity is asked for -- once per rule per cascade, not once per selector per node.
use std::list {}
use lib::error {CssError}
use lib::lex {Cursor, skip_trivia, token_ident}
use lib::selector {
    Combinator, Selector, Simple, Specificity,
}

// ═══ Comparisons ═══
//
// `I64` ships `lt`/`gt`/`beq` and not `le`/`ge` (`init/src/number.mo`), so the inclusive forms are
// spelled here instead of at every call site -- the same two helpers `selector.mo` carries, kept
// local rather than shared so this module does not depend on the specificity half.

/// `a <= b`.
pub def le_i64 (a : I64) (b : I64) : Bool := Bool.not (I64.gt a b)

/// `a >= b`.
pub def ge_i64 (a : I64) (b : I64) : Bool := Bool.not (I64.lt a b)

// ═══ Byte classes ═══

/// Whitespace as CSS defines it.
pub def is_ws (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 32i64 then true
    else if I64.beq n 9i64 then true
    else if I64.beq n 10i64 then true
    else I64.beq n 13i64

/// `>`, `+` or `~`.
pub def is_combinator_byte (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 62i64 then true else if I64.beq n 43i64 then true else I64.beq n 126i64

/// A combinator as its value. Callers have already established that `b` is one.
pub def combinator_of (b : U8) : Combinator :=
    if U8.beq b 62u8 then Combinator.comb_child
    else if U8.beq b 43u8 then Combinator.comb_next_sibling
    else Combinator.comb_later_sibling

// ═══ The selector ═══

/// A selector from its source text.
pub def parse_selector (text : String) : Selector :=
    let trimmed : String := String.trim text in
    let split : Pair (List String) (List Combinator) :=
        split_parts (Cursor.of trimmed) List.empty List.empty List.empty 0i64 in
    match split {
        Pair.pair part_texts combs => build_selector part_texts combs trimmed,
    }

/// Turn the split part texts into a `Selector`. Reversed accumulators are reversed here, once.
pub def build_selector
    (part_texts : List String) (combs : List Combinator) (text : String) : Selector :=
    build_from (List.reverse part_texts) (List.reverse combs) text

/// `build_selector` after the reversals.
///
/// Every list is consumed EXACTLY ONCE. That is not stylistic: `Copy (List A)` is deliberately
/// absent from `init/src/copy.mo` ("a `Copy (List A)` instance would quietly convert a borrow-shaped
/// workload into silent deep copies"), so a `List` binder may not be read twice. `parts` is handed
/// straight to `pair_up`, and `ordered` is destructed once at each level with the cons rebuilt --
/// the shape `render.mo`'s `render_at_rule` uses for `prelude`/`body`.
pub def build_from
    (parts : List String) (ordered : List Combinator) (text : String) : Selector :=
    match parts {
        List.empty => unparsed_selector text,
        List.cons head tail => pair_up (List.cons head tail) ordered text,
    }

/// The `ordered` half: no combinators means one part; otherwise the counts must agree.
pub def pair_up
    (parts : List String) (ordered : List Combinator) (text : String) : Selector :=
    match ordered {
        List.empty => single_part parts text,
        List.cons head tail => pair_up_checked parts (List.cons head tail) text,
    }

/// A selector with no combinators: legal only when there is exactly one part.
pub def single_part (parts : List String) (text : String) : Selector :=
    match parts {
        List.empty => unparsed_selector text,
        List.cons head tail =>
            match tail {
                List.empty => Selector.of (map_parts (List.cons head List.empty)) List.empty text,
                List.cons _ _ => unparsed_selector text,
            },
    }

/// The counts must be exactly one apart: `n` parts and `n-1` combinators.
///
/// `List.length` on a list that is then USED is two affine reads, so each list is matched here and
/// its pieces are counted while being rebuilt -- `length_and_rebuild` for `parts`.
pub def pair_up_checked
    (parts : List String) (ordered : List Combinator) (text : String) : Selector :=
    let counted : Pair I64 (List String) := count_parts parts 0i64 List.empty in
    match counted {
        Pair.pair n rebuilt => check_combs rebuilt n ordered text,
    }

/// The combinator count, then the agreement test.
pub def check_combs
    (rebuilt : List String) (n : I64) (ordered : List Combinator) (text : String) : Selector :=
    let counted : Pair I64 (List Combinator) := count_combs ordered 0i64 List.empty in
    match counted {
        Pair.pair m rebuilt_combs =>
            if I64.beq m (I64.sub n 1i64)
            then Selector.of (map_parts (List.reverse rebuilt)) (List.reverse rebuilt_combs) text
            else unparsed_selector text,
    }

/// Count a list while reversing it -- one pass, one read.
#[terminating]
def count_parts (parts : List String) (n : I64) (acc : List String) : Pair I64 (List String) :=
    match parts {
        List.empty => Pair.pair n acc,
        List.cons head tail => count_parts tail (I64.add n 1i64) (List.cons head acc),
    }

/// The combinator half of `count_parts`.
#[terminating]
def count_combs (combs : List Combinator) (n : I64) (acc : List Combinator) : Pair I64 (List Combinator) :=
    match combs {
        List.empty => Pair.pair n acc,
        List.cons head tail => count_combs tail (I64.add n 1i64) (List.cons head acc),
    }

/// `read_part` over every part text, keeping the order given.
def map_parts (parts : List String) : List (List Simple) :=
    map_part_list parts

/// The map loop (a def rather than `List.map` so a future change can stop early).
#[terminating]
def map_part_list (parts : List String) : List (List Simple) :=
    match parts {
        List.empty => List.empty,
        List.cons head tail => List.cons (read_part head) (map_part_list tail),
    }

/// A selector as text with no structure: what an unmodelled selector becomes.
pub def unparsed_selector (text : String) : Selector :=
    Selector.of List.empty List.empty text

// ═══ Splitting into parts ═══

/// Cut `c` into compound-part texts and the combinators between them.
///
/// `pieces` is the current part's bytes (reversed), `parts` the finished parts (reversed), `combs`
/// the combinators seen (reversed), and `depth` the bracket/paren/quote nesting. Depth is what makes
/// `[title="a b"]` and `:is(.a, .b)` ONE part: without it the space inside them becomes a descendant
/// combinator and the comma inside `:is` splits a selector list. This was the bug the specificity
/// table caught -- the doc comment claimed the tracking and the code did not do it.
#[terminating]
pub def split_parts
    (c : Cursor) (pieces : List String) (parts : List String) (combs : List Combinator) (depth : I64)
    : Pair (List String) (List Combinator) :=
    match Cursor.peek c {
        Option.none => finish_part depth pieces parts combs,
        Option.some b => split_byte c b pieces parts combs depth,
    }

/// One byte of the split, with the byte TYPED (`U8` is `Copy`, so it may be tested more than once).
#[terminating]
pub def split_byte
    (c : Cursor) (b : U8) (pieces : List String) (parts : List String) (combs : List Combinator)
    (depth : I64)
    : Pair (List String) (List Combinator) :=
    if is_open_bracket b
    then keep_nested c b pieces parts combs (I64.add depth 1i64)
    else if is_close_bracket b
    then keep_nested c b pieces parts combs (deeper_out depth)
    else if is_nesting_byte b depth then split_nested c b pieces parts combs depth
    else keep_plain c b pieces parts combs depth

/// Keep `b` as part of the current part, at `depth`.
#[terminating]
pub def keep_nested
    (c : Cursor) (b : U8) (pieces : List String) (parts : List String) (combs : List Combinator)
    (depth : I64)
    : Pair (List String) (List Combinator) :=
    split_parts (Cursor.advance c 1i64) (List.cons (Cursor.text c 1i64) pieces) parts combs depth

/// Keep `b` as part of the current part, unchanged depth.
#[terminating]
pub def keep_plain
    (c : Cursor) (b : U8) (pieces : List String) (parts : List String) (combs : List Combinator)
    (depth : I64)
    : Pair (List String) (List Combinator) :=
    split_parts (Cursor.advance c 1i64) (List.cons (Cursor.text c 1i64) pieces) parts combs depth

/// The bytes whose meaning depends on nesting: whitespace, a combinator, a comma.
#[terminating]
pub def split_nested
    (c : Cursor) (b : U8) (pieces : List String) (parts : List String) (combs : List Combinator)
    (depth : I64)
    : Pair (List String) (List Combinator) :=
    if is_ws b then split_space c pieces parts combs depth
    else nested_punctuation c b pieces parts combs depth

/// A combinator or comma: a split at the top level, plain text inside a nest.
#[terminating]
pub def nested_punctuation
    (c : Cursor) (b : U8) (pieces : List String) (parts : List String) (combs : List Combinator)
    (depth : I64)
    : Pair (List String) (List Combinator) :=
    if I64.gt depth 0i64 then keep_plain c b pieces parts combs depth
    else if is_combinator_byte b then split_combinator c b pieces parts combs
    else keep_plain c b pieces parts combs depth

/// Whether `b` opens a nested region: `[` or `(`.
///
/// Quotes are deliberately NOT tracked. A simple depth counter cannot pair them (the only byte that
/// closes `"` is `"`, so a `]` inside `[href^="a]b"]` would close the wrong level), and it does not
/// need to: a quote only ever appears INSIDE a `[…]` or `(…)`, so the enclosing bracket already keeps
/// its interior from splitting. Treating quotes as brackets was this module's fourth bug, and it broke
/// `[href^="https"]` -- the `"` opened a level and the `]` closed it, leaving the depth at 1 and the
/// selector with no parts at all.
pub def is_open_bracket (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 91i64 then true else I64.beq n 40i64

/// Whether `b` closes one: `]` or `)`.
pub def is_close_bracket (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 93i64 then true else I64.beq n 41i64

/// One level less, never below zero: a stray `]` must not make the depth negative and turn the next
/// space into a split.
pub def deeper_out (depth : I64) : I64 :=
    if I64.lt depth 1i64 then 0i64 else I64.sub depth 1i64

/// Whether `b` is whitespace, or (at any depth) punctuation whose meaning depends on depth.
pub def is_nesting_byte (b : U8) (depth : I64) : Bool :=
    if is_ws b then true
    else if I64.gt depth 0i64 then true
    else if is_combinator_byte b then true
    else is_comma_byte2 b

/// Whether `b` is `,`. A top-level comma inside a single selector is not valid (`Rule.selectors`
/// already split the list), so it stays part of the part text and the fallback handles it.
pub def is_comma_byte2 (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    I64.beq n 44i64

/// A whitespace run at `depth`: a descendant split only at the top level.
#[terminating]
pub def split_space
    (c : Cursor) (pieces : List String) (parts : List String) (combs : List Combinator) (depth : I64)
    : Pair (List String) (List Combinator) :=
    let after : Cursor := skip_trivia c in
    if I64.gt depth 0i64
    then split_parts after (List.cons " " pieces) parts combs depth
    else split_space_at after pieces parts combs

/// After a top-level whitespace run: a combinator ends the part without a descendant step; a simple
/// selector starts a descendant step; nothing left ends the selector.
#[terminating]
pub def split_space_at
    (after : Cursor) (pieces : List String) (parts : List String) (combs : List Combinator)
    : Pair (List String) (List Combinator) :=
    match Cursor.peek after {
        Option.none => finish_part 0i64 pieces parts combs,
        Option.some b => split_space_byte after b pieces parts combs,
    }

/// The typed-byte half of `split_space_at`.
#[terminating]
pub def split_space_byte
    (after : Cursor) (b : U8) (pieces : List String) (parts : List String) (combs : List Combinator)
    : Pair (List String) (List Combinator) :=
    if is_combinator_byte b then split_parts after pieces parts combs 0i64
    else if is_simple_start b then descendant_split after pieces parts combs
    else split_parts (Cursor.advance after 1i64) (List.cons " " pieces) parts combs 0i64

/// Close the current part as a descendant step and continue with the next.
#[terminating]
pub def descendant_split
    (after : Cursor) (pieces : List String) (parts : List String) (combs : List Combinator)
    : Pair (List String) (List Combinator) :=
    match pieces {
        List.empty => split_parts after List.empty parts combs 0i64,
        List.cons head tail =>
            let part : String := String.concat_all (List.reverse (List.cons head tail)) in
            split_parts after List.empty (List.cons part parts)
                (List.cons Combinator.comb_descendant combs) 0i64,
    }

/// A `>`, `+` or `~`: close the part and record the combinator.
#[terminating]
pub def split_combinator
    (c : Cursor) (b : U8) (pieces : List String) (parts : List String) (combs : List Combinator)
    : Pair (List String) (List Combinator) :=
    let part : String := String.concat_all (List.reverse pieces) in
    split_parts (Cursor.advance c 1i64) List.empty (List.cons part parts)
        (List.cons (combinator_of b) combs) 0i64

/// Nothing left: close the final part.
#[terminating]
pub def finish_part
    (depth : I64) (pieces : List String) (parts : List String) (combs : List Combinator)
    : Pair (List String) (List Combinator) :=
    // A non-zero depth here means an unbalanced `(`, `[` or quote: the selector was truncated, so it
    // has no structure. Answering `List.empty` parts is what makes `div:is(` fall back to
    // `specificity_of_text` instead of pretending the text before the `(` was the whole selector.
    if I64.gt depth 0i64 then Pair.pair List.empty List.empty else close_part pieces parts combs

/// The ordinary close: the final part text, folded in.
#[terminating]
def close_part
    (pieces : List String) (parts : List String) (combs : List Combinator)
    : Pair (List String) (List Combinator) :=
    match pieces {
        List.empty => Pair.pair parts combs,
        List.cons head tail =>
            let part : String := String.concat_all (List.reverse (List.cons head tail)) in
            Pair.pair (List.cons part parts) combs,
    }

/// Whether `b` starts a simple selector: `#`, `.`, `[`, `:`, `*`, `&`, or an ident byte.
pub def is_simple_start (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 35i64 then true
    else if I64.beq n 46i64 then true
    else if I64.beq n 91i64 then true
    else if I64.beq n 58i64 then true
    else if I64.beq n 42i64 then true
    else if I64.beq n 38i64 then true
    else if I64.beq n 45i64 then true
    else if I64.beq n 95i64 then true
    else if I64.lt n 65i64 then false
    else le_i64 n 122i64

// ═══ Reading one part ═══

/// A compound part's simples. `""` and an unreadable part both give `List.empty`, which the
/// specificity walk then treats as "nothing known" rather than as an error.
pub def read_part (text : String) : List Simple :=
    read_simples (Cursor.of text) List.empty

/// The simple-selector loop over one part.
#[terminating]
pub def read_simples (c : Cursor) (acc : List Simple) : List Simple :=
    let at : Cursor := skip_trivia c in
    match Cursor.peek at {
        Option.none => List.reverse acc,
        Option.some b => read_simple_at at b acc,
    }

/// One simple selector, or the end of the readable run.
#[terminating]
pub def read_simple_at (at : Cursor) (b : U8) (acc : List Simple) : List Simple :=
    if U8.beq b 35u8 then read_ident_simple at 1i64 Simple.simple_id acc
    else if U8.beq b 46u8 then read_ident_simple at 1i64 Simple.simple_class acc
    else if U8.beq b 58u8 then read_pseudo at acc
    else if U8.beq b 91u8 then read_attr at acc
    else if U8.beq b 42u8 then read_simples (Cursor.advance at 1i64) (List.cons Simple.simple_universal acc)
    else if U8.beq b 38u8 then read_simples (Cursor.advance at 1i64) (List.cons Simple.simple_nesting acc)
    else read_type_simple at acc

/// A type selector: an ident at `at`.
#[terminating]
pub def read_type_simple (at : Cursor) (acc : List Simple) : List Simple :=
    let name : String := token_ident at in
    if String.is_empty name then List.reverse acc
    else
        read_simples (Cursor.advance at (String.length name))
            (List.cons (Simple.simple_type name) acc)

/// `#name` / `.name`: the `#`/`.` is `skip` bytes.
#[terminating]
pub def read_ident_simple
    (at : Cursor) (skip : I64) (make : String -> Simple) (acc : List Simple)
    : List Simple :=
    let after : Cursor := Cursor.advance at skip in
    let name : String := token_ident after in
    if String.is_empty name then List.reverse acc
    else read_simples (Cursor.advance after (String.length name)) (List.cons (make name) acc)

/// `:name` or `:name(arg)`, and `::name`.
#[terminating]
pub def read_pseudo (at : Cursor) (acc : List Simple) : List Simple :=
    let after_colon : Cursor := Cursor.advance at 1i64 in
    match Cursor.peek after_colon {
        Option.none => List.reverse acc,
        Option.some b =>
            if U8.beq b 58u8 then read_pseudo_element (Cursor.advance after_colon 1i64) acc
            else read_pseudo_class after_colon acc,
    }

/// `::name`.
#[terminating]
pub def read_pseudo_element (at : Cursor) (acc : List Simple) : List Simple :=
    let name : String := token_ident at in
    if String.is_empty name then List.reverse acc
    else
        read_simples (Cursor.advance at (String.length name))
            (List.cons (Simple.simple_pseudo_element name) acc)

/// `:name` or `:name(arg)` -- the argument is captured raw, `(` and `)` excluded.
#[terminating]
pub def read_pseudo_class (at : Cursor) (acc : List Simple) : List Simple :=
    let name : String := token_ident at in
    if String.is_empty name then List.reverse acc
    else pseudo_after_name (Cursor.advance at (String.length name)) name acc

/// The `(` of a functional pseudo-class, or the end of a plain one.
#[terminating]
pub def pseudo_after_name (after : Cursor) (name : String) (acc : List Simple) : List Simple :=
    match Cursor.peek after {
        Option.none => read_simples after (List.cons (Simple.simple_pseudo name Option.none) acc),
        Option.some b =>
            if U8.beq b 40u8 then pseudo_arg (Cursor.advance after 1i64) name acc
            else read_simples after (List.cons (Simple.simple_pseudo name Option.none) acc),
    }

/// The raw argument text up to the matching `)`, and the cursor past it.
#[terminating]
pub def pseudo_arg (at : Cursor) (name : String) (acc : List Simple) : List Simple :=
    match balance_parens at 1i64 List.empty {
        Pair.pair arg after =>
            read_simples after (List.cons (Simple.simple_pseudo name (Option.some arg)) acc),
    }

/// Read to the `)` matching an already-consumed `(`, tracking nested parens, and keep the text.
#[terminating]
pub def balance_parens (c : Cursor) (depth : I64) (pieces : List String) : Pair String Cursor :=
    match Cursor.peek c {
        Option.none => Pair.pair (String.concat_all (List.reverse pieces)) c,
        Option.some b => balance_byte c b depth pieces,
    }

/// One byte of a balanced run.
#[terminating]
pub def balance_byte (c : Cursor) (b : U8) (depth : I64) (pieces : List String) : Pair String Cursor :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 41i64 then balance_close c depth pieces
    else if I64.beq n 40i64 then balance_parens (Cursor.advance c 1i64) (I64.add depth 1i64) (List.cons "(" pieces)
    else balance_parens (Cursor.advance c 1i64) depth (List.cons (Cursor.text c 1i64) pieces)

/// A `)`: at depth 1 it closes the argument; deeper it is part of the text.
#[terminating]
pub def balance_close (c : Cursor) (depth : I64) (pieces : List String) : Pair String Cursor :=
    if le_i64 depth 1i64
    then Pair.pair (String.concat_all (List.reverse pieces)) (Cursor.advance c 1i64)
    else balance_parens (Cursor.advance c 1i64) (I64.sub depth 1i64) (List.cons ")" pieces)

/// `[name]`, `[name=value]`, `[name~=value]`, `[name|=value]`, `[name^=value]`, `[name$=value]`,
/// `[name*=value]`. The value's quotes are stripped, since `[a="b"]` and `[a=b]` select the same
/// nodes and the printer re-adds quotes only for a value that needs them.
#[terminating]
pub def read_attr (at : Cursor) (acc : List Simple) : List Simple :=
    match balance_brackets (Cursor.advance at 1i64) List.empty {
        Pair.pair body after =>
            match attr_of body {
                Option.some simple => read_simples after (List.cons simple acc),
                Option.none => List.reverse acc,
            },
    }

/// Read to the `]` matching an already-consumed `[`, and keep the text.
#[terminating]
pub def balance_brackets (c : Cursor) (pieces : List String) : Pair String Cursor :=
    match Cursor.peek c {
        Option.none => Pair.pair (String.concat_all (List.reverse pieces)) c,
        Option.some b =>
            if U8.beq b 93u8
            then Pair.pair (String.concat_all (List.reverse pieces)) (Cursor.advance c 1i64)
            else balance_brackets (Cursor.advance c 1i64) (List.cons (Cursor.text c 1i64) pieces),
    }

/// A `[ … ]` body as a `Simple`, or `none` when it has no name.
pub def attr_of (body : String) : Option Simple :=
    let trimmed : String := String.trim body in
    match split_attr_op (Cursor.of trimmed) List.empty {
        Pair.pair name rest =>
            let attr_name : String := String.trim name in
            if String.is_empty attr_name then Option.none
            else Option.some (attr_from_rest attr_name rest),
    }

/// The rest-of-body half of `attr_of`: operator and value, or the bare form.
pub def attr_from_rest (name : String) (rest : String) : Simple :=
    let trimmed : String := String.trim rest in
    match split_op (Cursor.of trimmed) List.empty {
        Pair.pair op value => attr_with_op name op value,
    }

/// The operator-and-value half of `attr_from_rest`.
pub def attr_with_op (name : String) (op : String) (value : String) : Simple :=
    if String.is_empty op
    then Simple.simple_attr name "" ""
    else Simple.simple_attr name op (attr_value value)

/// `[name` half: the name's bytes, then everything after the name.
#[terminating]
pub def split_attr_op (c : Cursor) (pieces : List String) : Pair String String :=
    match Cursor.peek c {
        Option.none => Pair.pair (String.concat_all (List.reverse pieces)) "",
        Option.some b => split_attr_byte c b pieces,
    }

/// One byte of an attribute NAME.
#[terminating]
pub def split_attr_byte (c : Cursor) (b : U8) (pieces : List String) : Pair String String :=
    if is_attr_name_byte b
    then split_attr_op (Cursor.advance c 1i64) (List.cons (Cursor.text c 1i64) pieces)
    else Pair.pair (String.concat_all (List.reverse pieces)) (Cursor.text c (Cursor.remaining c))

/// A byte that may appear in an attribute name.
pub def is_attr_name_byte (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 45i64 then true
    else if I64.beq n 95i64 then true
    else if I64.lt n 48i64 then false
    else if le_i64 n 57i64 then true
    else if I64.lt n 65i64 then false
    else if le_i64 n 90i64 then true
    else if I64.lt n 97i64 then false
    else le_i64 n 122i64

/// The operator and value of `[name OP value]`: `=` with an optional prefix byte from
/// `~|^$*`.
pub def split_op (c : Cursor) (pieces : List String) : Pair String String :=
    match Cursor.peek c {
        Option.none => Pair.pair "" "",
        Option.some b => split_op_byte c b,
    }

/// The typed-byte half of `split_op`.
pub def split_op_byte (c : Cursor) (b : U8) : Pair String String :=
    if U8.beq b 61u8
    then Pair.pair "=" (text_from (Cursor.advance c 1i64))
    else if is_op_prefix b
    then split_prefixed_op c (Cursor.advance c 1i64)
    else Pair.pair "" ""

/// `~=`, `|=`, `^=`, `$=`, `*=`.
pub def split_prefixed_op (c : Cursor) (after : Cursor) : Pair String String :=
    match Cursor.peek after {
        Option.none => Pair.pair "" "",
        Option.some eq =>
            if U8.beq eq 61u8
            then
                Pair.pair (String.concat (Cursor.text c 1i64) "=")
                    (text_from (Cursor.advance after 1i64))
            else Pair.pair "" "",
    }

/// The rest of a cursor, trimmed.
pub def text_from (c : Cursor) : String :=
    String.trim (Cursor.text c (Cursor.remaining c))

/// Whether `b` may prefix `=` in an attribute operator.
pub def is_op_prefix (b : U8) : Bool :=
    let n : I64 := U8.to_i64 b in
    if I64.beq n 126i64 then true
    else if I64.beq n 124i64 then true
    else if I64.beq n 94i64 then true
    else if I64.beq n 36i64 then true
    else I64.beq n 42i64

/// An attribute value with a matched pair of quotes stripped.
#[terminating]
pub def attr_value (raw : String) : String :=
    let trimmed : String := String.trim raw in
    if String.length trimmed < 2i64 then trimmed
    else attr_value_quoted trimmed

/// The quoted half of `attr_value`.
pub def attr_value_quoted (s : String) : String :=
    match String.get s 0i64 {
        Option.none => s,
        Option.some b => strip_if_mark s b,
    }

/// The typed-byte half of `attr_value_quoted`.
pub def strip_if_mark (s : String) (b : U8) : String :=
    if U8.beq b 34u8 then strip_trailing_mark s 34u8
    else if U8.beq b 39u8 then strip_trailing_mark s 39u8
    else s

/// `s`'s first and last bytes removed when the last is `mark`.
pub def strip_trailing_mark (s : String) (mark : U8) : String :=
    let n : I64 := String.length s in
    match String.get s (I64.sub n 1i64) {
        Option.some last =>
            if U8.beq last mark then String.slice s 1i64 (I64.sub n 2i64) else s,
        Option.none => s,
    }
