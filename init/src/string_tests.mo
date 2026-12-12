/// `String.contains` / `String.trim` after the scan was moved off `List U8`.
///
/// The scan steps by whole UTF-8 characters: `String.drop` returns `""` on a
/// mid-character offset, so a byte-at-a-time walk stopped at the first
/// non-ASCII byte. These pin the unicode cases that regressed.
use init::string {}

#[test]
def test_contains_ascii : Bool :=
    String.contains "hello world" "world"
        && Bool.not (String.contains "hello" "xyz")

#[test]
def test_contains_after_a_multibyte_character : Bool :=
    String.contains "héllo" "llo" && String.contains "abcédef" "def"

#[test]
def test_contains_a_multibyte_needle : Bool :=
    String.contains "naïve café" "café"

#[test]
def test_contains_an_empty_needle : Bool :=
    String.contains "anything" ""

#[test]
def test_contains_a_needle_longer_than_the_haystack : Bool :=
    Bool.not (String.contains "ab" "abcd")

#[test]
def test_trim_keeps_multibyte_text_intact : Bool :=
    String.beq (String.trim "  héllo  ") "héllo"

#[test]
def test_trim_still_handles_ascii : Bool :=
    String.beq (String.trim "\t  hi \n ") "hi"

#[test]
def test_byte_index_of_ascii : Bool :=
    match String.byte_index_of "hello world" "world" {
        Option.some i => I64.beq i 6i64,
        Option.none => false,
    }

#[test]
def test_byte_index_of_multibyte_prefix_counts_bytes : Bool :=
    // "é" is two bytes: the needle starts at byte 2.
    match String.byte_index_of "éllo" "llo" {
        Option.some i => I64.beq i 2i64,
        Option.none => false,
    }

#[test]
def test_byte_index_of_absent_and_empty : Bool :=
    (match String.byte_index_of "abc" "z" { Option.some _ => false, Option.none => true })
        && match String.byte_index_of "abc" "" {
            Option.some i => I64.beq i 0i64,
            Option.none => false,
        }

#[test]
def test_index_of_counts_codepoints : Bool :=
    // The same needle, one character in: "é" is a single codepoint.
    (match String.index_of "éllo" "llo" {
        Option.some i => I64.beq i 1i64,
        Option.none => false,
    })
        && (match String.index_of "hello world" "world" {
            Option.some i => I64.beq i 6i64,
            Option.none => false,
        })

#[test]
def test_index_of_absent_and_empty : Bool :=
    (match String.index_of "abc" "z" { Option.some _ => false, Option.none => true })
        && match String.index_of "abc" "" {
            Option.some i => I64.beq i 0i64,
            Option.none => false,
        }

#[test]
def test_index_of_multibyte_needle_prefix : Bool :=
    // Two codepoints before the match, though it is five bytes in.
    match String.index_of "aébc" "bc" {
        Option.some i => I64.beq i 2i64,
        Option.none => false,
    }

#[test]
def test_count_is_non_overlapping : Bool :=
    I64.beq (String.count "aaa" "aa") 1i64
        && I64.beq (String.count "a,b,c" ",") 2i64
        && I64.beq (String.count "abc" "z") 0i64
        && I64.beq (String.count "abc" "") 0i64

#[test]
def test_split_basic : Bool :=
    I64.beq (List.length (String.split "a,b,c" ",")) 3i64
        && (match List.get 0 (String.split "a,b,c" ",") {
            Option.some p => String.beq p "a",
            Option.none => false,
        })
        && (match List.get 2 (String.split "a,b,c" ",") {
            Option.some p => String.beq p "c",
            Option.none => false,
        })

#[test]
def test_split_keeps_empty_pieces : Bool :=
    let parts : List String := String.split "a," "," in
    // `parts` is read twice (its length, then an element), and a `List` has no
    // `Copy` instance, so the two reads are two owners: destructure once.
    match Clone.clone parts {
        Pair.pair p1 p2 =>
            I64.beq (List.length p1) 2i64
                && (match List.get 1 p2 {
                    Option.some p => String.is_empty p,
                    Option.none => false,
                }),
    }

#[test]
def test_split_empty_separator_is_the_whole_string : Bool :=
    let parts : List String := String.split "abc" "" in
    match Clone.clone parts {
        Pair.pair p1 p2 =>
            I64.beq (List.length p1) 1i64
                && (match List.get 0 p2 {
                    Option.some p => String.beq p "abc",
                    Option.none => false,
                }),
    }

#[test]
def test_split_multibyte_pieces : Bool :=
    I64.beq (List.length (String.split "héllo|wörld" "|")) 2i64
        && (match List.get 0 (String.split "héllo|wörld" "|") {
            Option.some p => String.beq p "héllo",
            Option.none => false,
        })
        && (match List.get 1 (String.split "héllo|wörld" "|") {
            Option.some p => String.beq p "wörld",
            Option.none => false,
        })

// `String.get`'s bounds check looks for the terminator in `s[0..i]`
// (`monad_string_has_index`) rather than taking a `strlen`; these pin every
// edge of that check on literal, concatenated and dropped (interior-pointer)
// strings.
def get_is (s : String) (i : I64) (b : U8) : Bool := match String.get s i {
    Option.some x => U8.beq x b,
    Option.none => false,
}

def get_none (s : String) (i : I64) : Bool := match String.get s i {
    Option.some _ => false,
    Option.none => true,
}

#[test]
def test_get_in_range : Bool :=
    get_is "abc" 0 97u8 && get_is "abc" 1 98u8 && get_is "abc" 2 99u8

#[test]
def test_get_out_of_range : Bool :=
    get_none "abc" 3 && get_none "abc" 4 && get_none "abc" 100 && get_none "abc" (0 - 1)
        && get_none "" 0 && get_none "" 1

#[test]
def test_get_on_built_strings : Bool :=
    let joined := String.concat "ab" "cd" in
    let tail := String.drop 2 "wxyz" in
    get_is joined 3 100u8 && get_none joined 4
        && get_is tail 1 122u8 && get_none tail 2

// ── String.byte_at: the O(1), bounds-free byte read ──────────────────────
//
// NOT YET EXERCISED HERE, DELIBERATELY. `String.get`'s bounds check is an O(i)
// `memchr` on the compiled backend, so a byte-by-byte scan built from it is
// quadratic (measured: 800,000 reads in 6086 ms, against 10 ms for the same
// loop reading no bytes). `String.byte_at` skips the check and returns -1 past
// the end.
//
// The tests that pin it live in `string_byte_at_tests.mo` and are marked
// `#[ignore]` with the reason, because the wiring is a TWO-STEP ROLLOUT: the
// declaration, the C, and the codegen entries land now, but until a nightly
// built from this tree is published, `monad test` runs under a compiler that
// does not know the native and fails the load with
//
//   native `string_byte_at` is not wired into the native backend
//
// which is `validate_no_unwired_natives` doing its job. Run
// `monad test init/src/string_byte_at_tests.mo` after a rebuild to flip them.

// ── String.ends_with ─────────────────────────────────────────────────────
//
// These pin a REAL BUG, not a hypothetical one. `ends_with` used to be
// `starts_with (reverse suffix) (reverse s)`, and `String.reverse` was declared
// later in this file and left private -- so `ends_with` returned `false` for
// EVERY input, `ends_with "" "abc"` included. Nothing caught it because the one
// suite that covers it (`slow_tests/src/codegen_wired_natives_e2e_tests.mo`)
// does not currently elaborate, so its `ends_with` assertions have not run.
//
// Measured before the fix: `String.ends_with "\n" "abc\n"` = `false`.

#[test]
def test_ends_with_matches_a_suffix : Bool :=
    String.ends_with "cli/src/main.mo" ".mo"

#[test]
def test_ends_with_rejects_a_non_suffix : Bool :=
    Bool.not (String.ends_with "lang/src/main.rs" ".mo")

#[test]
def test_ends_with_empty_suffix_is_true : Bool :=
    String.ends_with "anything" ""

#[test]
def test_ends_with_a_suffix_longer_than_the_subject : Bool :=
    Bool.not (String.ends_with "ab" "abc")

#[test]
def test_ends_with_a_whole_string : Bool :=
    String.ends_with "abc" "abc"

/// The case the contract format needed: a NEWLINE suffix.
#[test]
def test_ends_with_a_newline : Bool :=
    String.ends_with "line\n" "\n"

#[test]
def test_ends_with_empty_subject : Bool :=
    Bool.and (String.ends_with "" "") (Bool.not (String.ends_with "" "a"))
