/// String functions

use lib::math {}

#[native string_eq]
pub def String.beq (a b : String) : Bool

#[native string_concat]
pub def String.concat (a b : String) : String

#[native string_length]
pub def String.length (s : String) : I64

/// Number of `'\n'` bytes among the first `len` bytes of `s`.
///
/// Takes a LENGTH instead of a substring on purpose. The caller
/// (`resolve_ascending`, lang/parser/position.mo) asks about one segment
/// between two source spans and then moves on, so it would otherwise
/// have to `String.slice` a fresh string per span -- and the compiled
/// `monad_string_slice` (runtime/src/runtime.c) does a `strlen` plus a
/// malloc plus a memcpy per call, which would make that walk quadratic.
/// Scanning in place keeps it O(len) on both runtimes and allocates
/// nothing. `len` past the end of `s` is clamped, not an error.
#[native string_count_newlines]
pub def String.count_newlines (s : String) (len : I64) : I64

/// Number of CHARACTERS after the last `'\n'` among the first `len`
/// bytes of `s` -- or, if that range holds no newline, the character
/// count of the whole range. Together with `String.count_newlines` this
/// is enough to advance a line:column position across the range.
///
/// CHARACTERS, not bytes: a character is a byte that is not a UTF-8
/// continuation byte, matching `is_utf8_continuation_byte`
/// (lang/parser/position.mo). Counting bytes would put the column after
/// a multi-byte character in the wrong place -- see
/// `test_resolve_offsets_column_counts_characters`. Same length-not-
/// substring convention, and for the same reason, as
/// `String.count_newlines` above.
#[native string_trailing_chars]
pub def String.trailing_chars (s : String) (len : I64) : I64

#[native string_to_lowercase]
pub def String.to_lowercase (s : String) : String

#[native string_slice]
pub def String.slice (s : String) (start : I64) (len : I64) : String

#[native string_drop]
pub def String.drop (n : I64) (s : String) : String

#[native string_starts_with]
pub def String.starts_with (prefix : String) (s : String) : Bool

#[native string_get]
pub def String.get (s : String) (i : I64) : Option U8

/// The byte at `i` WITHOUT the bounds check, as an `I64` in `0..255`, or -1
/// past the end. This exists because `String.get`'s bounds check is an O(i)
/// `memchr` (`monad_string_has_index`), which makes any byte-by-byte scan
/// QUADRATIC in the length: measured, 800,000 `String.get` calls took
/// **6086 ms** where the same loop with no byte reads took 10 ms.
///
/// The cost is safe to skip on the COMPILED backend for the usual reason it is
/// safe in C: a NUL terminator ends every string, so `monad_string_slice`'s own
/// contract holds -- stepping off the end lands on the terminator (or, for an
/// index past the terminator, on bytes that are not this string). Callers must
/// therefore test the result against -1 rather than indexing blindly, and a
/// SCANNER is the intended caller: it walks forward from 0 and stops at the
/// first terminator, so it never asks about an index it has not already proven
/// is inside.
///
/// -1 past the end is what makes it testable: the terminator itself reads as 0,
/// so a caller cannot distinguish "past the end" from "a NUL byte in the
/// middle" by the byte alone, but it can by the index it asked for.
#[native string_byte_at]
pub def String.byte_at (s : String) (i : I64) : I64

/// NOT USABLE FOR SCANNING -- see AGENTS.md's `Char` item.
/// `i` is a CHARACTER index, not a byte offset, and the native decodes
/// the whole string into a `Vec<char>` on EVERY call, so any per-character
/// loop built on this is quadratic. `lang/parser/combinators.mo`'s
/// `utf8_char_width` uses `String.get` (an O(1) byte read) for exactly
/// this reason. There is also nothing you can do with the `Char` you get
/// back: `Char` has no operations and no `BEq` instance anywhere.
#[native string_get_char]
pub def String.get_char (s : String) (i : I64) : Option Char

#[native string_to_list]
pub def String.to_list (s : String) : List U8

#[native string_from_list]
pub def String.from_list (bytes : List U8) : String

// --- Self-hosted reference implementations, kept intentionally ---
//
// The four defs below (`String.hash_bytes_selfhosted`/
// `String.hash_selfhosted`, `bytes_lt_selfhosted`/`bytes_gt_selfhosted`,
// `String.lt_selfhosted`/`String.gt_selfhosted`) are NOT dead code. Every
// `String` comparison/hash used to run through here, converting through
// `String.to_list` (materializing a full `List U8` linked list) before
// comparing/folding — real self-hosted logic, but dominated by that
// allocation-heavy conversion rather than the comparison/hash itself
// (`String.beq` already had a native fast path, `string_eq`; these
// didn't). See self-hosted-compiler-perf.md Step 2: the active
// `String.hash`/`String.lt`/`String.gt` below now delegate to natives
// (`string_hash`/`string_lt`/`string_gt`, bit-identical algorithms,
// re-implemented in `rust/core/src/core_native.rs`) as a temporary,
// pragmatic win — every `Identifier`/`ModulePath` `BOrd`/`Hashable`
// instance (`lang/types.mo`) pays this cost on every scope hashmap op.
// Kept here, renamed rather than deleted, as the intended long-term
// implementation to switch back to once more of the compiler is
// self-hosted and the interpreter itself is faster (see the tail-call
// optimization work in `rust/core/src/core_eval.rs`, which reduces — but
// does not eliminate — the interpreter-overhead argument against pure
// `.mo` implementations of hot paths like this one).

/// djb2 hash: hash = hash * 33 + byte
def String.hash_bytes_selfhosted (bytes : List U8) (acc : U64) : U64 :=
    match bytes {
        List.empty => acc,
        List.cons b rest =>
            let byte : U64 := U8.to_u64 b in
            String.hash_bytes_selfhosted rest (U64.add (U64.mul acc 33u64) byte)
    }

def String.hash_selfhosted (s : String) : U64 :=
    String.hash_bytes_selfhosted (String.to_list s) 5381u64

#[native string_hash]
pub def String.hash (s : String) : U64

pub instance BEq String {
    def beq (a b : String) : Bool := String.beq a b
}

def bytes_lt_selfhosted (a b : List U8) : Bool :=
    match a {
        empty => match b {
            empty => false,
            cons _ _ => true
        },
        cons xa ta => match b {
            empty => false,
            cons xb tb =>
                if U8.lt xa xb then true
                else if U8.gt xa xb then false
                else bytes_lt_selfhosted ta tb
        }
    }

def bytes_gt_selfhosted (a b : List U8) : Bool :=
    match a {
        empty => false,
        cons xa ta => match b {
            empty => true,
            cons xb tb =>
                if U8.gt xa xb then true
                else if U8.lt xa xb then false
                else bytes_gt_selfhosted ta tb
        }
    }

def String.lt_selfhosted (a b : String) : Bool := bytes_lt_selfhosted (String.to_list a) (String.to_list b)

def String.gt_selfhosted (a b : String) : Bool := bytes_gt_selfhosted (String.to_list a) (String.to_list b)

#[native string_lt]
pub def String.lt (a b : String) : Bool

#[native string_gt]
pub def String.gt (a b : String) : Bool

pub instance BOrd String {
    def lt (a b : String) : Bool := String.lt a b
    def gt (a b : String) : Bool := String.gt a b
    def lte (a b : String) : Bool := Bool.not (String.gt a b)
    def gte (a b : String) : Bool := Bool.not (String.lt a b)
}

pub instance ToString String {
    def to_string (s : String) : String := s
}

pub instance Add String {
    def add (a b : String) : String := String.concat a b
}

pub instance Append String {
    def append (a b : String) : String := String.concat a b
}

pub instance Hashable String {
    def hash (s : String) : U64 := String.hash s
}

pub def String.is_empty (s : String) : Bool :=
    I64.beq (String.length s) 0

// ── List helpers (polymorphic) ──

def List.reverse_append (bytes : List A) (acc : List A) : List A :=
    match bytes {
        empty => acc,
        cons b rest => List.reverse_append rest (List.cons b acc)
    }

pub def List.reverse (self : List A) : List A :=
    List.reverse_append self List.empty

pub def List.singleton (a : A) : List A :=
    List.cons a List.empty

// ── Prefix / Suffix ──

/// Whether `s` ends with `suffix`.
///
/// BYTE comparison from the end, NOT `starts_with (reverse suffix) (reverse s)`.
/// That was the previous body and it could never have worked: `String.reverse`
/// was declared AFTER this def and left private, so the name did not resolve
/// here at all -- measured: `String.ends_with "\n" "abc\n"` returned `false` for
/// every input, including `ends_with "" "abc"`. Reversing two strings to compare
/// their tails also allocates twice for a question a suffix scan answers in place.
///
/// Comparison is BYTE-WISE, like `String.starts_with` and every other offset in
/// this module: on valid UTF-8 a byte-suffix match is a character-suffix match,
/// and a caller slicing at a mid-character offset already gets `""` from
/// `String.drop`.
///
/// `String.slice`'s third argument is a LENGTH, not an end index (measured:
/// `String.slice "abc" 1 3` is `"bc"`), so the tail is taken with `m`, not `n`.
/// Getting that wrong makes every non-full suffix fail, which is exactly the
/// symptom the bug report on this def would have shown.
pub def String.ends_with (s : String) (suffix : String) : Bool :=
    let n : I64 := String.length s in
    let m : I64 := String.length suffix in
    if I64.gt m n
    then false
    else String.beq (String.slice s (I64.sub n m) m) suffix

// ── Repetition ──

#[partial]
pub def String.repeat (s : String) (n : I64) : String :=
    if I64.beq n 0
    then ""
    else String.concat s (String.repeat s (n - 1))

// ── Reverse ──

def String.reverse (s : String) : String :=
    String.from_list (List.reverse (String.to_list s))

// ── Search ──

/// UTF-8 width of a leading byte. Used to step a scan by WHOLE
/// characters: `String.drop`/`String.slice` return `""` on a mid-character
/// offset, so a byte-at-a-time walk silently stops at the first non-ASCII
/// byte (`String.contains "héllo" "llo"` was false).
def utf8_lead_width (b : U8) : I64 :=
    if U8.lt b 128u8 then 1
    else if U8.lt b 224u8 then 2
    else if U8.lt b 240u8 then 3
    else 4

/// Scan `s` for `sub`, one CHARACTER at a time. `String.starts_with`
/// compares the prefix byte-wise (it `strlen`s the prefix, never the
/// haystack), `String.get` at index 0 is the runtime's O(1) fast path, and
/// `String.drop` is an O(1) interior pointer — so this is O(n·m) with no
/// list round-trip and no per-step `strlen`.
///
/// `#[partial]`: the recursion descends through the NATIVE `String.drop`, which
/// the termination checker cannot see through -- so no structural measure can
/// state the descent, and `#[terminating]` (this attribute's predecessor) was an
/// unverified assertion the checker now refuses.
#[partial]
def contains_from (s : String) (sub : String) : Bool :=
    if String.starts_with sub s then true
    else match String.get s 0 {
        Option.some b => contains_from (String.drop (utf8_lead_width b) s) sub,
        Option.none => false,
    }

pub def String.contains (s : String) (sub : String) : Bool :=
    contains_from s sub

/// `contains_from` with a character counter: the CODEPOINT index of the
/// first occurrence. Same character-at-a-time walk, so the answer never
/// lands inside a multi-byte character.
#[partial]
def index_of_codepoints (s : String) (sub : String) (at : I64) : Option I64 :=
    if String.starts_with sub s then Option.some at
    else match String.get s 0 {
        Option.some b => index_of_codepoints (String.drop (utf8_lead_width b) s) sub (I64.add at 1i64),
        Option.none => Option.none,
    }

/// The CODEPOINT index of the first occurrence of `sub`, or `none`. An
/// empty `sub` matches at 0. A `String` is addressed by byte at the
/// `slice`/`drop` level; this is the human-facing index, so `"éllo"` finds
/// `"llo"` at 1, not at 2.
pub def String.index_of (s : String) (sub : String) : Option I64 :=
    if String.is_empty sub then Option.some 0i64 else index_of_codepoints s sub 0i64

// ── Byte index / count / split ──
//
// These are byte-offset based at the API (like `slice`/`drop`), and the
// scan steps by UTF-8 character so a needle is never matched from inside a
// multi-byte character.

#[partial]
def byte_index_of_from (s : String) (sub : String) (offset : I64) : Option I64 :=
    if String.starts_with sub s then Option.some offset
    else match String.get s 0 {
        Option.some b =>
            let width : I64 := utf8_lead_width b in
            byte_index_of_from (String.drop width s) sub (I64.add offset width),
        Option.none => Option.none,
    }

/// The BYTE index of the first occurrence of `sub`, or `none`. An empty
/// `sub` matches at 0. This is the offset `slice`/`drop` expect; for the
/// character index use `String.index_of`.
pub def String.byte_index_of (s : String) (sub : String) : Option I64 :=
    if String.is_empty sub then Option.some 0i64 else byte_index_of_from s sub 0i64

#[partial]
def count_from (s : String) (sub : String) (n : I64) : I64 :=
    match String.byte_index_of s sub {
        Option.none => n,
        Option.some i =>
            count_from (String.drop (I64.add i (String.length sub)) s) sub (I64.add n 1),
    }

/// Non-overlapping occurrences of `sub` (`count "aaa" "aa"` is 1). An empty
/// `sub` counts 0, matching the usual split convention.
pub def String.count (s : String) (sub : String) : I64 :=
    if String.is_empty sub then 0i64 else count_from s sub 0i64

#[partial]
def split_from (s : String) (sep : String) (acc : List String) : List String :=
    match String.byte_index_of s sep {
        Option.none => List.reverse (List.cons s acc),
        Option.some i =>
            let piece : String := String.slice s 0i64 i in
            let cut : I64 := I64.add (String.length piece) (String.length sep) in
            split_from (String.drop cut s) sep (List.cons piece acc),
    }

/// Split on a non-empty separator. Leading/trailing separators produce
/// empty pieces (`"a,"` is `["a", ""]`); an empty separator returns `[s]`.
pub def String.split (s : String) (sep : String) : List String :=
    if String.is_empty sep then List.cons s List.empty else split_from s sep List.empty

// ── Trim ──

def is_whitespace_byte (b : U8) : Bool :=
    U8.beq b 32u8 || U8.beq b 9u8 || U8.beq b 10u8 || U8.beq b 13u8

/// Trim leading whitespace on the string itself. A `String` is `Copy`, so
/// this needs no list round-trip (and no second owner of the bytes).
///
/// `#[partial]` for the same reason as `String.contains`: the descent is
/// through the native `String.drop`, so no structural measure states it.
#[partial]
def trim_leading (s : String) : String :=
    match String.get s 0 {
        Option.some b =>
            if is_whitespace_byte b then trim_leading (String.drop 1 s) else s,
        Option.none => s,
    }

pub def String.trim (s : String) : String :=
    let lead_trimmed : String := trim_leading s in
    let reversed : String := String.reverse lead_trimmed in
    String.reverse (trim_leading reversed)

/// Index of the last occurrence of `needle` in `haystack`, or -1.
///
/// Canonical home for what `lang/codegen/emit.mo` had as a local
/// `string_find_last`/`_loop` pair. A second, DIVERGED copy lived in
/// `lang/parser.mo` with a real bug -- it passed an end index where
/// `String.slice`'s third argument is a LENGTH -- and was deleted
/// (2026-09-01) rather than repaired, since it had no callers.
///
/// `#[partial]`: `start_idx` counts DOWN to -1, which the structural
/// termination checker cannot see is well-founded (an `I64` countdown has no
/// subterm measure), so the exemption is the honest classification.
#[partial]
def String.find_last_loop (haystack : String) (needle : String) (start_idx : I64) : I64 :=
    if I64.lt start_idx 0 then -1
    else if String.beq (String.slice haystack start_idx (String.length needle)) needle then start_idx
    else String.find_last_loop haystack needle (start_idx - 1)

pub def String.find_last (haystack : String) (needle : String) : I64 :=
    if String.beq needle "" then -1
    else if I64.gt (String.length needle) (String.length haystack) then -1
    else String.find_last_loop haystack needle (String.length haystack - String.length needle)

/// Concatenate every string in a list, no separator.
/// (For a separator, use `List.intercalate` in `std/list.mo`.)
///
/// QUADRATIC in the total length -- see `String.concat_list` below, which is
/// the same function in one allocation and is what you want for anything
/// whose piece count grows with the input (`lang/json.mo`'s and
/// `lang/toml.mo`'s string bodies were switched to it for exactly that
/// reason: one piece per source character). Keep this one for the fixed,
/// small piece counts it was written for.
///
/// Moved here from `lang/json.mo`, which declared this `String` method
/// inside a compiler module; `cli/src/args.mo`'s `cli_concat_all` and
/// `lang/toml.mo`'s `toml_concat_list_body` were further copies.
pub def String.concat_all (ss : List String) : String :=
    match ss {
        empty => "",
        cons hd tl => String.concat hd (String.concat_all tl)
    }

/// Concatenate every piece in ONE allocation.
///
/// `String.concat` copies both sides, so the fold `String.concat_all`
/// does recopies the accumulated tail at every step, costing time
/// quadratic in the total length. At the size the compiler's own LLVM
/// emitters work with -- a 3.8 MB module assembled from thousands of
/// pieces -- that is the difference between seconds and hours. This
/// measures the total once, allocates once, and copies each piece once.
///
/// A separate name rather than replacing `concat_all`'s body because
/// `concat_all` is reachable from macro expansion, which runs in the
/// self-hosted meta-evaluator's deliberately small fixed native table
/// (`lang/core_eval.mo`); a codegen performance fix should not widen
/// that sandbox.
#[native string_concat_list]
pub def String.concat_list (ss : List String) : String
