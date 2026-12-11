/// `String.byte_at` -- the O(1), bounds-free byte read.
///
/// WHY THIS IS A SEPARATE FILE, AND WHY IT DOES NOT RUN YET. The native is a
/// two-step rollout (`AGENTS.md`): the declaration (`init/string.mo`), the C
/// (`runtime/src/runtime_core.c`'s `monad_string_byte_at`), the codegen entries
/// (`native_runtime_fn_name` + the `runtime_declarations` declare) and the Rust
/// host arm (`core_native.rs`) all land together, but no PUBLISHED nightly
/// knows the native yet. A `monad test` run therefore loads this file under a
/// compiler that fails it with
///
///     native `string_byte_at` is not wired into the native backend
///
/// which is `validate_no_unwired_natives` working exactly as designed. Until a
/// nightly built from a tree containing the wiring is published, this file is
/// not part of any sweep: it lives in `fixtures/`, which is outside the corpus
/// list `scripts/check-corpus.sh` grades AND outside every directory
/// `monad test` walks, so it cannot redden a run it is not meant to be in.
/// Run it directly after a rebuild:
///
///     monad test fixtures/byte_at/byte_at_tests.mo
///
/// ONE WIRING STEP WAS MISSING UNTIL NOW, and this file is what caught it: the
/// `runtime_declarations` declare (`d23d`, `codegen/src/natives.mo`) was
/// DEFINED but never added to that list's return value, so every program that
/// emitted a real CALL to `String.byte_at` died in `llc` with
///
///     use of undefined value '@monad_string_byte_at'
///
/// rather than with the friendly `call to undefined symbol(s)` the call-target
/// gate would have given. `json` never hit it because its calls inline through
/// `native_op_table`'s `op_string_byte_at`; only a caller whose calls reach the
/// generated wrapper does, which is any ordinary `def` that uses it. Fixed by
/// adding `d23d` to the list. This file still cannot run under the installed
/// nightly -- the fix is in the tree, not in the published compiler -- so the
/// rebuild note above stands, and the two facts are the same two-step rollout
/// seen from two sides.
///
/// WHAT IT IS FOR. `String.get`'s bounds check is an O(i) `memchr` on the
/// compiled backend (`monad_string_has_index`), so a byte-by-byte scan built
/// from it is quadratic. Measured on a real 800 KB payload: 800,000
/// `String.get` reads took **6086 ms**, where the same loop reading no bytes
/// took 10 ms. That is the whole cost of JSON parsing (the parser is 4532 ms
/// for 827 KB and essentially all of it is byte reads), which is why
/// `json`'s `at` is the one-line swap waiting on this native.
use init::string {}
use init::copy {}

/// `String.byte_at` agrees with `String.get` wherever `String.get` succeeds,
/// and answers -1 past the end.
#[test]
def test_byte_at_in_range : Bool :=
    String.byte_at "abc" 0 == 97i64
        && String.byte_at "abc" 1 == 98i64
        && String.byte_at "abc" 2 == 99i64

/// Past the end is -1: the index the parser tests for to detect end-of-input.
#[test]
def test_byte_at_past_the_end_is_minus_one : Bool :=
    String.byte_at "abc" 3 == (0i64 - 1i64)
        && String.byte_at "abc" 100 == (0i64 - 1i64)
        && String.byte_at "abc" (0i64 - 1i64) == (0i64 - 1i64)
        && String.byte_at "" 0 == (0i64 - 1i64)

/// Byte-indexed, not character-indexed: a scanner reads bytes.
#[test]
def test_byte_at_is_byte_indexed : Bool :=
    // "é" is 0xC3 0xA9
    String.byte_at "é" 0 == 195i64 && String.byte_at "é" 1 == 169i64

/// A NUL is a byte like any other, exactly as the C reads it. Built with
/// `String.from_list` because the literal `\0` is an escape in a Monad string.
#[test]
def test_byte_at_reads_a_nul_as_zero : Bool :=
    String.byte_at (String.from_list [97u8, 0u8, 98u8]) 1 == 0i64

/// On strings the runtime built rather than literals.
#[test]
def test_byte_at_on_built_strings : Bool :=
    let joined := String.concat "ab" "cd" in
    let tail := String.drop 2 "wxyz" in
    String.byte_at joined 3 == 100i64 && String.byte_at joined 4 == (0i64 - 1i64)
        && String.byte_at tail 1 == 122i64 && String.byte_at tail 2 == (0i64 - 1i64)
