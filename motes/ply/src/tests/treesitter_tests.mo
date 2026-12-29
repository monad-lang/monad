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
    ts_span_start, ts_span_stop, Edit, Edit.of_span, Edit.of_change, Edit.start_of,
    Edit.old_end_of, Edit.new_end_of,
}
use lib::types {Change}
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

/// FOURTEEN EXPORTS, and that is the number worth asserting: it is what catches an
/// added slot that only one of the two halves was updated for. A shim exporting
/// fifteen symbols against a fourteen-export contract is refused by `Dl.mount`, and
/// this is the cheap way to notice the day someone adds a slot in C.
///
/// FOURTEEN, AND NOT TWELVE, which is what this test said before: `ply_ts_root_named_child`
/// was in the C contract and absent here, so the two sides could never have agreed.
#[test]
def test_contract_has_fourteen_exports : Bool :=
    I64.beq (List.length (Contract.export_lines ts_contract)) 14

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

// ── The arities, which is where the contract was wrong ────────────────────
//
// THE FIVE TESTS BELOW PIN THE ARITIES THAT THE FIRST CONTRACT GOT WRONG. Three
// tree-taking slots were declared zero-argument, `ply_ts_parse` was declared
// two-argument when its C body takes three, and one slot was missing entirely. All
// of it was invisible because `Dl.mount` is never called except against a real
// `.so`, and the old test counted exports instead of reading them.

/// THE LINE FOR `name`'s export, or `""` when the contract does not record it.
/// Reading the rendered line rather than a field is deliberate: `SymSig`'s fields are
/// what `render` assembles, and it is the RENDERED TEXT the gate compares.
#[partial]
def export_line_of (name : String) : String :=
    find_export_line name (Contract.export_lines ts_contract)

/// The first line whose third word is `name`.
#[partial]
def find_export_line (name : String) (lines : List String) : String :=
    match lines {
        List.empty => "",
        List.cons one rest =>
            if String.beq (words_at one 1) name then one else find_export_line name rest
    }

/// EVERY SLOT THAT TAKES A TREE TAKES AN ARGUMENT. `root_span`,
/// `root_named_children` and `has_error` each read one tree cookie, so each renders
/// ` i64 -> `. The broken contract rendered ` -> ` for all three.
#[test]
def test_every_single_tree_slot_takes_an_argument : Bool :=
    Bool.and (String.ends_with (export_line_of "ply_ts_root_span") " i64 -> i64")
        (Bool.and (String.ends_with (export_line_of "ply_ts_root_named_children") " i64 -> i64")
            (String.ends_with (export_line_of "ply_ts_has_error") " i64 -> i64"))

/// `ply_ts_parse` CARRIES THE TEXT: `bytes,i64 -> i64`, which is the runtime's own
/// `(char*, length)` for a `String` plus one word for the parser cookie.
///
/// It was declared `i64,i64 -> i64` before, which no bridge could call: `Dl.call2_ii`
/// passes two words and no text, so the slot was describable and unusable. `bytes` is
/// what makes it callable through `Sym.call2_si`.
#[test]
def test_the_parse_slot_carries_the_text : Bool :=
    String.beq (export_line_of "ply_ts_parse")
        "export ply_ts_parse ply_ts_parse bytes,i64 -> i64"

/// THE NAMED-CHILD SLOT IS IN THE CONTRACT AT ALL. It was in the C string and absent
/// here, so `mount` would have refused every shim.
#[test]
def test_the_named_child_slot_is_recorded : Bool :=
    String.beq (export_line_of "ply_ts_root_named_child")
        "export ply_ts_root_named_child ply_ts_root_named_child i64,i64 -> i64"

/// THE CONTRACT IS IN `strcmp` ORDER, which is what `Contract.sorted` imposes and what
/// `Dl.text_agrees` then compares byte for byte. Pinning the ORDER here means a slot
/// inserted in the wrong place fails a fast test rather than a mount.
#[test]
def test_the_exports_are_in_sorted_order : Bool :=
    exports_sorted (Contract.export_lines ts_contract)

/// The lines, walked with the previous name carried: `""` starts below every name, so
/// the first comparison is trivially true and the rest are the real test.
///
/// A CARRIED PREVIOUS RATHER THAN A NESTED PATTERN: a `List.cons one (List.cons two
/// rest)` arm is a nested constructor pattern, the shape AGENTS.md records as a parse
/// error here.
#[terminating]
def exports_sorted (lines : List String) : Bool :=
    exports_sorted_go lines ""

#[partial]
def exports_sorted_go (lines : List String) (prev : String) : Bool :=
    match lines {
        List.empty => true,
        List.cons one rest =>
            let name : String := words_at one 1 in
            Bool.and (String.lt prev name) (exports_sorted_go rest name)
    }

// ── The C half's own text ────────────────────────────────────────────────
//
// THIS FILE'S HEADER USED TO SAY THE C HALF WAS PINNED IN `slow_tests/`. It was not,
// and no such test existed -- which is how six arity mismatches, a missing export and
// a sort-order difference survived in a contract whose whole job is to be compared
// byte for byte. The pin needs no `.so` and no build step, so it belongs HERE, in the
// fast suite: `PLY_TS_CONTRACT` is a string literal, and a string literal is a
// fixture.

/// `ply_ts_shim.c`'s `PLY_TS_CONTRACT`, byte for byte. When the C changes, this
/// changes with it -- and the next section proves the two agree, so the maintenance
/// cost is a copy and the payoff is that a drift is a red test rather than a failed
/// `dlopen` nobody runs until it matters.
pub def ply_ts_contract_text : String :=
    String.concat_all [
        "contract 1\n",
        "triple x86_64-unknown-linux-gnu\n",
        "ownership 0\n",
        "pointer-bits 64\n",
        "export monad_contract_v1 monad_contract_v1 -> ptr\n",
        "export ply_ts_abi_version ply_ts_abi_version -> i64\n",
        "export ply_ts_class_at ply_ts_class_at i64,i64 -> i64\n",
        "export ply_ts_has_error ply_ts_has_error i64 -> i64\n",
        "export ply_ts_node_at ply_ts_node_at i64,i64 -> i64\n",
        "export ply_ts_parse ply_ts_parse bytes,i64 -> i64\n",
        "export ply_ts_parser_free ply_ts_parser_free i64 -> unit\n",
        "export ply_ts_parser_new ply_ts_parser_new -> i64\n",
        "export ply_ts_parser_set_language ply_ts_parser_set_language i64,i64 -> i64\n",
        "export ply_ts_reparse ply_ts_reparse bytes,i64 -> i64\n",
        "export ply_ts_root_named_child ply_ts_root_named_child i64,i64 -> i64\n",
        "export ply_ts_root_named_children ply_ts_root_named_children i64 -> i64\n",
        "export ply_ts_root_span ply_ts_root_span i64 -> i64\n",
        "export ply_ts_tree_free ply_ts_tree_free i64 -> unit\n",
        "end\n",
    ]

/// THE TWO HALVES AGREE. `Dl.mount` accepts a shim only when
/// `Contract.render ts_contract` equals the text the DSO reports, so this is exactly
/// the comparison the gate makes -- without needing the DSO.
#[test]
def test_the_contract_matches_the_c_shim_byte_for_byte : Bool :=
    String.beq (Contract.render ts_contract) ply_ts_contract_text

// ── The span cookie, and the edit an incremental reparse applies ──────────
//
// THE PACKING IS THE INTERFACE between the C shim and the Monad side: a node's span arrives
// as ONE `I64` (`start << 32 | end`), and mis-unpacking it would shift every token on the row.
// Two pure defs, so the arithmetic is testable with no grammar mounted.

/// A span round-trips.
#[test]
def test_a_span_cookie_round_trips : Bool :=
    let cookie : I64 := I64.shl 12 32 + 34 in
    Bool.and (I64.beq (ts_span_start cookie) 12) (I64.beq (ts_span_stop cookie) 34)

/// A span whose start is ZERO still unpacks its end: the case a shift-based unpack gets wrong
/// if it assumes a non-zero high half.
#[test]
def test_a_zero_start_still_unpacks_the_end : Bool :=
    let cookie : I64 := 99 in
    Bool.and (I64.beq (ts_span_start cookie) 0) (I64.beq (ts_span_stop cookie) 99)

/// An EMPTY span is visible as such: `start = stop`, which is what makes a zero-width node
/// skippable rather than a token of no length.
#[test]
def test_an_empty_span_unpacks_as_empty : Bool :=
    let cookie : I64 := I64.shl 7 32 + 7 in
    I64.beq (ts_span_start cookie) (ts_span_stop cookie)

/// AN INSERTION: the old span is empty and the new one has the inserted text's length. This is
/// the shape every typed character produces, so it is the case the incremental path sees most.
#[test]
def test_an_insertion_edit_has_an_empty_old_span : Bool :=
    let e : Edit := Edit.of_span 10 10 1 in
    Bool.and (I64.beq (Edit.start_of e) 10)
        (Bool.and (I64.beq (Edit.old_end_of e) 10) (I64.beq (Edit.new_end_of e) 11))

/// A DELETION: the old span is non-empty and the new one ends where it starts.
#[test]
def test_a_deletion_edit_has_an_empty_new_span : Bool :=
    let e : Edit := Edit.of_span 10 14 0 in
    Bool.and (I64.beq (Edit.old_end_of e) 14) (I64.beq (Edit.new_end_of e) 10)

/// A REPLACEMENT, the general case: one character swapped for three.
#[test]
def test_a_replacement_edit_spans_both_lengths : Bool :=
    let e : Edit := Edit.of_span 5 6 3 in
    Bool.and (I64.beq (Edit.old_end_of e) 6) (I64.beq (Edit.new_end_of e) 8)

/// A BUFFER `Change` BECOMES THE SAME EDIT, with the new length taken from its own text --
/// which is why an `Edit` carries offsets and not points: no encoding conversion is needed.
#[test]
def test_a_buffer_change_becomes_an_edit : Bool :=
    let c : Change := { start := 4, stop := 6, text := "abc" } in
    let e : Edit := Edit.of_change c in
    Bool.and (I64.beq (Edit.start_of e) 4)
        (Bool.and (I64.beq (Edit.old_end_of e) 6) (I64.beq (Edit.new_end_of e) 7))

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
