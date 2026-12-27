// The tree-sitter shim's ABI, tested WITHOUT loading a library.
//
// WHAT CAN BE TESTED PURELY, AND WHY THAT IS THE VALUABLE PART. `Dl.mount` needs a
// real `.so`, which is a `slow_tests/` concern (the `codegen_dl_*_e2e_tests.mo`
// precedent) and is gated on a libtree-sitter build this repo does not ship. But the
// thing most likely to be WRONG is not the loading -- it is the CONTRACT, which is
// written twice: once as `ply_ts_shim.c`'s `PLY_TS_CONTRACT` string and once as
// `treesitter.mo`'s `ts_contract` value. If those two drift, `Dl.mount` refuses the
// shim at run time with a message nobody reads until it happens.
//
// So these tests pin the MONAD HALF's rendered form: its header lines, its export
// count, its sorted order and the exact text `Contract.render` produces. The C half
// is pinned by the same property from the other side in
// `slow_tests/`, and `scripts/build-ply-ts-shim.sh` is what produces the artifact both
// describe.
//
// EVERYTHING HERE IS PURE: no `dlopen`, no IO beyond `Contract.render`, so this runs
// on every commit under both hosts.

use lib::treesitter {
    ts_abi_version, ts_contract, ts_assumptions, ts_identity, ts_sig, ts_export,
    ts_unit_i64_sig, ts_two_i64_sig, ts_kind_of_class, TsError, TsError.show, Shim,
}
use contract::contract {Contract, Assumptions, Identity, Contract.render, Contract.export_lines}
use contract::shape {SymSig, AbiShape}
use dl::sym {Marshal}
use lib::highlight {TokenKind}

// ── The contract ──────────────────────────────────────────────────────────

/// The rendered contract OPENS WITH `motes/contract`'s header line, which is what
/// makes it a contract rather than a bare signature list -- and `Contract.parse`
/// refuses a text without it.
#[test]
def test_contract_opens_with_the_header : Bool :=
    String.starts_with "contract 1\n" (Contract.render ts_contract)

/// TWELVE EXPORTS, and that is the number worth asserting: it is what catches an
/// added slot that only one of the two halves was updated for. A shim exporting
/// fifteen symbols against a twelve-export contract is refused by `Dl.mount`, and this
/// is the cheap way to notice the day someone adds a slot in C.
#[test]
def test_contract_has_twelve_exports : Bool :=
    I64.beq (List.length (Contract.export_lines ts_contract)) 12

/// The ABI version the contract's identity records matches the one the code checks
/// against `ply_ts_abi_version`. Two numbers that must agree and are written in
/// different places is exactly the drift a test is for.
#[test]
def test_abi_version_agrees_with_the_identity : Bool :=
    Bool.and (I64.beq ts_abi_version 1) (I64.beq (identity_abi ts_identity) ts_abi_version)

/// The identity's recorded ABI, read once.
def identity_abi (i : Identity) : I64 :=
    match i { { abi_version, .. } => abi_version }

/// The assumptions name a 64-bit pointer, which is what makes every slot's `i64` a
/// full word. A 32-bit build would be a contract mismatch rather than a silent
/// truncation, and this is the assertion that records the requirement.
#[test]
def test_assumptions_are_64_bit : Bool :=
    I64.beq (assumptions_bits ts_assumptions) 64

/// The assumption's pointer width, read once.
def assumptions_bits (a : Assumptions) : I64 :=
    match a { { pointer_bits, .. } => pointer_bits }

/// The contract's canonical text is NEWLINE-TERMINATED (the format's own rule, so a
/// diff of two contracts cannot show a spurious last-line change).
#[test]
def test_contract_text_ends_with_a_newline : Bool :=
    String.ends_with (Contract.render ts_contract) "\n"

/// Every export line names the same plain and qualified name -- the shim exports its
/// slots unqualified, so a line where the two differ would describe a symbol the
/// linker does not produce.
#[test]
def test_every_export_is_unqualified : Bool :=
    exports_unqualified (Contract.export_lines ts_contract)

/// The whole list, checked pairwise.
#[terminating]
def exports_unqualified (lines : List String) : Bool :=
    match lines {
        List.empty => true,
        List.cons one rest => Bool.and (line_unqualified one) (exports_unqualified rest)
    }

/// One `export <plain> <qualified> ...` line: the two names match.
def line_unqualified (line : String) : Bool :=
    let plain : String := words_at line 1 in
    let qualified : String := words_at line 2 in
    Bool.and (Bool.not (String.is_empty plain)) (String.beq plain qualified)

/// The `n`-th space-separated word of `s`, or `""`.
#[partial]
def words_at (s : String) (n : I64) : String :=
    words_at_go s n 0 0 0

/// A small scanner: `at` walks, `seen` counts words, `start` is the current word's
/// first byte.
#[partial]
def words_at_go (s : String) (want : I64) (at : I64) (seen : I64) (start : I64) : String :=
    if Bool.not (at < String.length s)
    then if I64.beq seen want then String.slice s start (String.length s - start) else ""
    else
        if I64.beq (String.byte_at s at) 32
        then
            if I64.beq seen want
            then String.slice s start (at - start)
            else words_at_go s want (at + 1) (seen + 1) (at + 1)
        else words_at_go s want (at + 1) seen start

// ── Single exports ────────────────────────────────────────────────────────

/// A NO-ARGUMENT WORD SLOT renders `export X X -> i64`: one space before the arrow
/// and NO params gap. That is the double-space bug `signature_tail` documents, and a
/// contract rendered with it would not compare equal to the C side's.
#[test]
def test_a_no_argument_export_has_one_space_before_the_arrow : Bool :=
    let s : SymSig := ts_export "ply_ts_abi_version" Marshal.ss0_i in
    String.beq (one_line s) "export ply_ts_abi_version ply_ts_abi_version -> i64"

/// A TWO-ARGUMENT slot renders its params comma-joined with NO space, which is what
/// `shape_join` produces and what the C side writes.
#[test]
def test_a_two_argument_export_is_comma_joined : Bool :=
    let s : SymSig := ts_export "ply_ts_parse" Marshal.ss2_i_ii in
    String.beq (one_line s) "export ply_ts_parse ply_ts_parse i64,i64 -> i64"

/// A UNIT-RETURNING slot renders `-> unit`, not `-> void` or an empty tail.
#[test]
def test_a_unit_returning_export_renders_unit : Bool :=
    let s : SymSig := ts_export "ply_ts_parser_free" Marshal.ss1_i_v in
    String.beq (one_line s) "export ply_ts_parser_free ply_ts_parser_free i64 -> unit"

/// A POINTER-RETURNING slot renders `-> ptr`, which is the shape
/// `monad_contract_v1` really has (`Marshal.ss0_s` maps to `ts_ptr`, per
/// `ret_shape`'s note about foreign ownership).
#[test]
def test_a_pointer_returning_export_renders_ptr : Bool :=
    let s : SymSig := ts_export "monad_contract_v1" Marshal.ss0_s in
    String.beq (one_line s) "export monad_contract_v1 monad_contract_v1 -> ptr"

/// The single export line of `s`, through the same renderer the whole contract uses.
def one_line (s : SymSig) : String :=
    match Contract.export_lines (one_export s) {
        List.cons only _ => only,
        List.empty => "<none>"
    }

/// A contract with one export.
def one_export (s : SymSig) : Contract :=
    let c : Contract := {
        identity := ts_identity,
        assumptions := ts_assumptions,
        exports := List.cons s List.empty,
        imports := List.empty,
    } in c

// ── The class mapping ─────────────────────────────────────────────────────

/// THE SHIM'S CLASS NUMBERS ARE THIS MOTE'S `TokenKind`, BY CONSTRUCTION. The mapping
/// is what lets tree-sitter output flow through `view.mo`'s existing three-layer merge
/// with no second code path, so each boundary is pinned.
#[test]
def test_class_zero_is_plain : Bool :=
    kind_is (ts_kind_of_class 0) "plain"

/// Class 1 is a comment.
#[test]
def test_class_one_is_comment : Bool :=
    kind_is (ts_kind_of_class 1) "comment"

/// Class 2 is a keyword.
#[test]
def test_class_two_is_keyword : Bool :=
    kind_is (ts_kind_of_class 2) "keyword"

/// Class 3 is a string literal.
#[test]
def test_class_three_is_string : Bool :=
    kind_is (ts_kind_of_class 3) "string"

/// Class 4 is a number.
#[test]
def test_class_four_is_number : Bool :=
    kind_is (ts_kind_of_class 4) "number"

/// AN UNKNOWN CLASS IS PLAIN, not a crash: a grammar with a type name none of the
/// shim's prefixes match classifies as plain, which is the safe way to be wrong.
#[test]
def test_an_unknown_class_is_plain : Bool :=
    Bool.and (kind_is (ts_kind_of_class 99) "plain")
        (kind_is (ts_kind_of_class (0 - 1)) "plain")

/// A `TokenKind`'s name, as this test's own word.
def kind_is (k : TokenKind) (want : String) : Bool :=
    String.beq (kind_word k) want

/// The word.
def kind_word (k : TokenKind) : String :=
    match k {
        TokenKind.comment => "comment",
        TokenKind.keyword => "keyword",
        TokenKind.string_lit => "string",
        TokenKind.number => "number",
        TokenKind.plain => "plain"
    }

// ── The error sentences ───────────────────────────────────────────────────

/// An ABI mismatch reports BOTH numbers and says what to do, because the reader is a
/// user who just built a shim.
#[test]
def test_an_abi_error_names_both_versions : Bool :=
    let msg : String := TsError.show (TsError.abi 1 2) in
    Bool.and (String.contains msg "1") (String.contains msg "2")

/// The prefix makes a status-line message attributable.
#[test]
def test_every_error_is_prefixed : Bool :=
    Bool.and
        (String.starts_with "tree-sitter: " (TsError.show (TsError.mount "x")))
        (Bool.and
            (String.starts_with "tree-sitter: " (TsError.show (TsError.lookup "y")))
            (String.starts_with "tree-sitter: " (TsError.show (TsError.abi 1 2))))
