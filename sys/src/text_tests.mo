/// Pure tests for the packed-payload helpers: no natives, so these run on
/// both backends without a nightly that carries the floor's wiring.

use std::list {List.intercalate}
use sys::text {Text.parse_i64, Text.split_byte, Text.words, Text.sort}

def n_ok (r : Result String I64) : I64 :=
    match r {
        Result.ok v => v,
        Result.err _ => 0 - 1,
    }

/// A leading digit must never be read as a sign: `"33188"` parsed as
/// `-3188` when the check compared the DIGIT (`3`) instead of the byte.
#[test]
def test_parse_leading_digit : Bool :=
    I64.beq (n_ok (Text.parse_i64 "33188")) 33188 && I64.beq (n_ok (Text.parse_i64 "394")) 394

#[test]
def test_parse_negative : Bool :=
    I64.beq (n_ok (Text.parse_i64 "-3188")) (0 - 3188)

#[test]
def test_parse_rejects : Bool :=
    match Text.parse_i64 "12x" {
        Result.ok _ => false,
        Result.err _ => true,
    }

#[test]
def test_words_drops_empty : Bool :=
    I64.beq (List.length (Text.words "33188  394 1794084525 ")) 3

/// The NUL-separated list_dir payload uses the same splitter; a space
/// stands in here because Monad string literals have no `\0` escape.
#[test]
def test_split_byte_drops_empty : Bool :=
    I64.beq (List.length (Text.split_byte "a b " 32u8)) 2

#[test]
def test_sort_orders : Bool :=
    String.beq (List.intercalate "," (Text.sort ["b", "c", "a"])) "a,b,c"

#[test]
def test_sort_keeps_duplicates : Bool :=
    String.beq (List.intercalate "," (Text.sort ["b", "a", "b"])) "a,b,b"

#[partial]
def descending_text (n : I64) : List String :=
    if I64.lt n 1 then List.empty else List.cons (I64.to_string n) (descending_text (n - 1))

/// `(length, ascending?)` in one pass, so the test needs only one use of the
/// (affine) sorted list.
#[partial]
def sorted_count (xs : List String) (prev : Option String) (n : I64) : Pair I64 Bool :=
    match xs {
        List.empty => Pair.pair n true,
        List.cons a rest =>
            let ok : Bool := match prev {
                Option.some p => Bool.not (String.lt a p),
                Option.none => true,
            } in
            match sorted_count rest (Option.some a) (n + 1) {
                Pair.pair m good => Pair.pair m (Bool.and ok good),
            },
    }

/// A large descending input is the old insertion sort's worst case; the
/// merge sort must still order all 1024 entries.
#[test]
def test_sort_large_descending : Bool :=
    match sorted_count (Text.sort (descending_text 1024)) Option.none 0 {
        Pair.pair n good => Bool.and (I64.beq n 1024) good,
    }
