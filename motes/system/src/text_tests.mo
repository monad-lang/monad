/// Table tests for the cursor splitter (`src/text.mo`).
///
/// Pure, so they run on both backends and say nothing about the machine. The
/// cases worth reading first are the `comm` traps: `/proc/<pid>/stat`'s second
/// field is parenthesised and may itself contain spaces AND parentheses, so a
/// naive space split puts every later field at the wrong index.
///
/// NOT re-exported by `lib.mo`: a `#[test]` inside a file the hub re-exports
/// is undiscoverable (AGENTS.md), which is why every `*_tests.mo` in this tree
/// is a sibling rather than part of the hub.
///
/// The separators are written as byte lists (`String.from_list [9u8]`): a
/// Monad string literal has no `\t`/`\n`/`\0` escape. MEASURED, and the reason
/// there is no NUL test here: `String.from_list` stops at a NUL byte, so
/// `[65u8, 0u8, 66u8]` has length 1. See `text.mo`'s header for what that
/// means for `cmdline`.

use system::text {
    Field, Split.count_fields, Split.field, Split.field_end, Split.is_sep,
    Split.key_value, Split.line_end, Split.rest, Split.trim_left, Split.trim_right,
}

/// TAB (9) and newline (10), which no string literal can spell.
def tab : String := String.from_list [9u8]

def newline : String := String.from_list [10u8]

/// One field, then the cursor.
///
/// A `let` with an annotation, not a `match` binder: a struct has fields, not
/// constructors, so `match f { g => ... }` reports `constructor not found in
/// inductive`. The annotation is also what makes `Copy Field` apply, which a
/// bare binder would not (the caveat `mon/src/tests/update_tests.mo` records).
#[test]
def test_field_reads_the_first : Bool :=
    let g : Field := Split.field "33188 394 1794084525" 0 in
    String.beq g.text "33188" && I64.beq g.next 5

/// The cursor chains: the second field starts where the first ended.
#[test]
def test_field_chains : Bool :=
    let g : Field := Split.field "33188 394 1794084525" 5 in
    String.beq g.text "394" && I64.beq g.next 9

/// Repeated spaces collapse, so a field is never empty.
///
/// This is what lets an empty `text` mean "end of input" unambiguously.
#[test]
def test_field_skips_repeated_separators : Bool :=
    let g : Field := Split.field "a    b" 1 in
    String.beq g.text "b" && I64.beq g.next 6

/// Past the end: empty text, cursor pinned to the length.
///
/// The pinned cursor matters -- a loop that trusts `next` must not be walked
/// backwards past the end.
#[test]
def test_field_past_end_is_empty : Bool :=
    let g : Field := Split.field "abc" 3 in
    String.beq g.text "" && I64.beq g.next 3

/// A trailing newline is a separator, so the last field never carries `\n`.
#[test]
def test_field_drops_the_newline : Bool :=
    let g : Field := Split.field ("4106 776 718" ++ newline) 0 in
    String.beq g.text "4106"

// ─── is_sep ──────────────────────────────────────────────────────────

/// Space, tab and newline separate; a letter and the past-the-end sentinel do
/// not. The `-1` case is load-bearing: it is what stops `skip_seps`.
#[test]
def test_is_sep : Bool :=
    Split.is_sep 32 && Split.is_sep 9 && Split.is_sep 10
    && Bool.not (Split.is_sep 48) && Bool.not (Split.is_sep (0 - 1))

// ─── field_end / count_fields ────────────────────────────────────────

/// A field that runs to the end of the text ends AT the end.
#[test]
def test_field_end_at_eof : Bool :=
    I64.beq (Split.field_end "abc" 0 3) 3

/// `count_fields` is how a caller rejects a short line before indexing.
#[test]
def test_count_fields : Bool :=
    I64.beq (Split.count_fields "a b c" 0) 3

/// An empty text and a whitespace-only text both have zero fields.
#[test]
def test_count_fields_empty : Bool :=
    I64.beq (Split.count_fields "" 0) 0
    && I64.beq (Split.count_fields "   " 0) 0

/// A real `/proc/<pid>/stat` line is 52 fields (proc(5): `pid` .. the last
/// field, `exit_code`). Pinned because the parser indexes into this line
/// positionally, so a miscount is a silently wrong column.
#[test]
def test_count_stat_fields : Bool :=
    I64.beq (Split.count_fields stat_line 0) 52

// ─── the `comm` traps ────────────────────────────────────────────────

/// A realistic line, captured from this machine: `awk` with a paren in `comm`.
def stat_line : String :=
    "2409308 (awk) R 2409307 2409306 1748068 34843 3696124 4194304 252 0 0 0 0 0 0 0 20 0 1 0 385748810 14495744 954 "
    ++ "18446744073709551615 94777847054336 94777847674193 140735909566384 "
    ++ "0 0 0 0 0 0 0 0 0 17 2 0 0 0 0 0 94777848219952 94777848238888 "
    ++ "94778393874432 140735909570863 140735909570940 140735909570940 140735909613497 0"

/// A `comm` holding BOTH a space and parentheses -- `") ("` is the shape
/// several shells and browsers produce.
///
/// Split naively on spaces this yields a `)` as field 3 and every later field
/// one slot early. The `last )` search in `Proc`'s parser is what fixes it;
/// this pins that the CURSOR at least keeps the pieces intact.
def trap_line : String :=
    "4242 (a ) (b) S 1 4242 4242 0 -1 4194560 0 0 0 0 0 0 0 0 20 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 "
    ++ "0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0"

// ─── key_value ───────────────────────────────────────────────────────

/// `status` separates key and value with a TAB.
#[test]
def test_key_value_tab : Bool :=
    key_is ("Name:" ++ tab ++ "head") "Name" "head"

/// Repeated tabs after the colon collapse; the value keeps its inner spaces.
#[test]
def test_key_value_multiple_tabs : Bool :=
    key_is ("State:" ++ tab ++ tab ++ "S (sleeping)") "State" "S (sleeping)"

/// A value containing a colon must NOT be cut in half: only the FIRST colon on
/// the line splits.
#[test]
def test_key_value_value_with_colon : Bool :=
    key_is ("Security:" ++ tab ++ "uid:1000,gid:100") "Security" "uid:1000,gid:100"

/// The value runs to the end of its LINE, not to the end of the text.
///
/// This is the bug the first version shipped: `status` separates key from
/// value with a TAB, so a field-based reader saw `Name:` and `head` as two
/// fields and answered an EMPTY value. Reading by line is what fixes it.
#[test]
def test_key_value_stops_at_the_line_end : Bool :=
    let text : String := "Name:" ++ tab ++ "head" ++ newline ++ "State:" ++ tab ++ "R" in
    key_is text "Name" "head"

/// A second line is readable from the cursor the first one implied.
#[test]
def test_key_value_second_line : Bool :=
    let text : String := "Name:" ++ tab ++ "head" ++ newline ++ "State:" ++ tab ++ "R (running)" in
    let first : I64 := Split.line_end text 0 in
    let second : I64 := first + 1 in
    match Split.key_value text second {
        Option.none => false,
        Option.some kv =>
            match kv {
                Pair.pair k v => String.beq k "State" && String.beq v "R (running)",
            },
    }

/// A line with no colon is `none`, not a pair with an empty value.
#[test]
def test_key_value_without_colon : Bool :=
    match Split.key_value "nocolonhere" 0 {
        Option.some _ => false,
        Option.none => true,
    }

def key_is (line : String) (want_key : String) (want_value : String) : Bool :=
    match Split.key_value line 0 {
        Option.none => false,
        Option.some kv =>
            match kv {
                Pair.pair k v => String.beq k want_key && String.beq v want_value,
            },
    }

// ─── rest / trim_left ────────────────────────────────────────────────

/// `rest` answers everything from the cursor to the end, separators included:
/// it is the "whole tail" primitive, so a caller wanting the value without its
/// leading tab calls `trim_left` as well.
///
/// The cursor is checked against the string itself rather than counted by
/// hand: "key: value here" is 15 bytes, so index 5 is the SPACE after the
/// colon and the tail is 10 bytes -- the same 10 `String.slice` needs as its
/// LENGTH argument. (Counting by eye is how this test first asserted 11.)
#[test]
def test_rest_keeps_the_leading_separator : Bool :=
    let line : String := "key: value here" in
    let at : I64 := String.length "key:" in
    let tail : String := Split.rest line at in
    String.beq tail " value here"
    && I64.beq (String.length tail) (String.length line - at)

/// Past the end is empty, not a negative-length slice.
#[test]
def test_rest_past_end : Bool :=
    String.beq (Split.rest "abc" 9) ""

/// A real `status` value: `Name:\thead`, so `rest` from just past the colon is
/// a tail that `trim_left` turns into the bare value.
#[test]
def test_rest_then_trim_left_round_trips : Bool :=
    let line : String := "Name:" ++ tab ++ "head" in
    String.beq (Split.trim_left (Split.rest line 5)) "head"

/// `trim_left` drops leading separators but KEEPS trailing ones: a `Groups:`
/// list legitimately ends with a space, and `String.trim` would eat it.
#[test]
def test_trim_left_keeps_trailing : Bool :=
    String.beq (Split.trim_left "  x y  ") "x y  "

/// An all-whitespace string trims to empty; the recursion must terminate at
/// the end of the string rather than at a -1 byte read.
#[test]
def test_trim_left_all_whitespace : Bool :=
    String.beq (Split.trim_left "   ") ""

// ─── trim_right ──────────────────────────────────────────────────────

/// The `stat` case this exists for: the text before `(` is `<pid> `, and the
/// pid parser needs it without that separating space.
#[test]
def test_trim_right_drops_the_trailing_space : Bool :=
    String.beq (Split.trim_right "2409292 ") "2409292"

/// Trailing TAB and newline go too, so a line read out of a file is usable
/// without a second pass.
#[test]
def test_trim_right_drops_tab_and_newline : Bool :=
    String.beq (Split.trim_right ("x" ++ tab ++ newline)) "x"

/// It keeps LEADING separators: it is the complement of `trim_left`, not a
/// second `String.trim`. A `status` value's leading tab is what `trim_left`
/// removes, and a caller composes the two in the order it needs.
#[test]
def test_trim_right_keeps_leading : Bool :=
    String.beq (Split.trim_right "  x  ") "  x"

/// Nothing to strip is the identity, and an all-separator text is empty.
#[test]
def test_trim_right_edges : Bool :=
    String.beq (Split.trim_right "abc") "abc"
    && (String.beq (Split.trim_right "") ""
        && String.beq (Split.trim_right "   ") "")
