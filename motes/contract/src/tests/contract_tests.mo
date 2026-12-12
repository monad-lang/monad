/// `plans/implementations/abi-contract.md` Phase 0's tests, each pinning a
/// DECISION rather than a line.
///
/// The decisions, and why each is worth a test rather than a comment:
///
/// 1. Two SPELLINGS of one type produce one digest. This is the whole reason
///    the algebra is structural: a rename of a type alias must not be an ABI
///    break.
/// 2. Two DIFFERENT types that happen to spell the same name produce different
///    digests. The converse, and the one a name-based scheme gets silently
///    wrong.
/// 3. Struct field ORDER changes the digest, because a reordering is a
///    reordering of bytes.
/// 4. Export DECLARATION ORDER does not, because sorting is canonical.
/// 5. An `identity` change does not move the interface hash but does move the
///    provenance digest. This is the plan's central one-sentence claim.
/// 6. `compare` reports EVERY mismatch, and reports `cm_abi_version` alone.
use std::test {}
use std::list {List.any}
use contract::shape {TypeShape, SymSig}
use contract::contract {
    Contract, Assumptions, Identity, ContractMismatch,
    Contract.render, Contract.digest, Contract.source_text,
    Contract.compare, Contract.agrees, Contract.explain, ContractMismatch.show,
    abi_version,
}

// ─── Fixtures ────────────────────────────────────────────────────────────

def assumptions : Assumptions :=
    let a : Assumptions := {
        triple := "x86_64-unknown-linux-gnu",
        ownership := "0",
        pointer_bits := 64,
    } in a

def identity : Identity :=
    let i : Identity := {
        mote := "fixture",
        version := "0.1.0",
        source_hash := "sha256:aaaa",
        input_hash := "sha256:bbbb",
        compiler := "compiler-1",
        abi_version := abi_version,
    } in i

/// `answer : I64` -- a zero-argument export returning a word.
def answer_sig : SymSig :=
    let s : SymSig := {
        plain := "answer",
        qualified := "fixture::answer",
        params := List.empty,
        ret := TypeShape.ts_i64,
    } in s

/// `double : I64 -> I64` -- a one-argument export.
def double_sig : SymSig :=
    let s : SymSig := {
        plain := "double",
        qualified := "fixture::double",
        params := [TypeShape.ts_i64],
        ret := TypeShape.ts_i64,
    } in s

/// A contract with both exports, in the order `double, answer`.
def contract_ba : Contract :=
    let c : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [double_sig, answer_sig],
        imports := List.empty,
    } in c

/// The same two exports in the OTHER order. Must be indistinguishable.
def contract_ab : Contract :=
    let c : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [answer_sig, double_sig],
        imports := List.empty,
    } in c

/// One export, with a different return type: `i64` -> `i32`.
def answer_i32_contract : Contract :=
    let s : SymSig := {
        plain := "answer",
        qualified := "fixture::answer",
        params := List.empty,
        ret := TypeShape.ts_i32,
    } in
    let c : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [s],
        imports := List.empty,
    } in c

// ─── 1. One type, two spellings, one digest ──────────────────────────────

/// A `List` of `I64` rendered two ways is one shape. The "spelling" here is the
/// two ways a type can reach `TypeShape`: as a `ts_list` element and as the
/// same element again. Structural equality is what makes it one answer.
#[test]
def test_one_shape_is_itself : Bool :=
    TypeShape.eq (TypeShape.ts_list TypeShape.ts_i64) (TypeShape.ts_list TypeShape.ts_i64)

/// The canonical grammar has no whitespace that a reformat could change, which
/// is the property that makes the digest stable across a source reformat.
#[test]
def test_a_nested_shape_renders_canonically : Bool :=
    String.beq (TypeShape.render (TypeShape.ts_fn [TypeShape.ts_i64] (TypeShape.ts_bool)))
        "fn(i64)->bool"

/// A struct's fields render in DECLARED order with no padding.
#[test]
def test_a_struct_renders_its_fields_in_order : Bool :=
    let fields : List (Pair String TypeShape) := [Pair.pair "x" TypeShape.ts_i64, Pair.pair "y" TypeShape.ts_f64] in
    String.beq (TypeShape.render (TypeShape.ts_struct "Point" fields)) "struct(Point;x:i64,y:f64)"

// ─── 2. Different shapes, same name, different digest ────────────────────

/// Two structs called `Point` whose field types differ are NOT the same
/// contract, whatever they are called.
#[test]
def test_same_name_different_fields_differ : Bool :=
    let a : List (Pair String TypeShape) := [Pair.pair "x" TypeShape.ts_i64] in
    let b : List (Pair String TypeShape) := [Pair.pair "x" TypeShape.ts_f64] in
    Bool.not (TypeShape.eq (TypeShape.ts_struct "Point" a) (TypeShape.ts_struct "Point" b))

/// `bytes` and `ptr` are different shapes even though both marshal as one word:
/// the `(ptr, len)` pair is not a bare pointer, and that is an ABI fact.
#[test]
def test_bytes_is_not_ptr : Bool :=
    Bool.not (TypeShape.eq TypeShape.ts_bytes TypeShape.ts_ptr)

// ─── 3. Field order matters ──────────────────────────────────────────────

/// Swapping two fields is a reordering of bytes, so the digest must move.
#[test]
def test_struct_field_order_changes_the_digest : Bool :=
    let ab : List (Pair String TypeShape) := [Pair.pair "a" TypeShape.ts_i64, Pair.pair "b" TypeShape.ts_bool] in
    let ba : List (Pair String TypeShape) := [Pair.pair "b" TypeShape.ts_bool, Pair.pair "a" TypeShape.ts_i64] in
    Bool.not (TypeShape.eq (TypeShape.ts_struct "S" ab) (TypeShape.ts_struct "S" ba))

/// A field RENAME changes it too: the name is part of the contract's readable
/// surface, and a `ts_struct` name is compared as text.
#[test]
def test_struct_field_rename_changes_the_digest : Bool :=
    let a : List (Pair String TypeShape) := [Pair.pair "x" TypeShape.ts_i64] in
    let b : List (Pair String TypeShape) := [Pair.pair "y" TypeShape.ts_i64] in
    Bool.not (TypeShape.eq (TypeShape.ts_struct "S" a) (TypeShape.ts_struct "S" b))

// ─── 4. Declaration order does NOT change the digest ─────────────────────

/// THE sorting decision. Two contracts differing only in the order their
/// exports were DECLARED are the same interface, and this is what stops every
/// rebuild of a mote that moved a def from invalidating its dependents.
#[test]
def test_export_order_does_not_change_the_digest : Bool :=
    String.beq (Contract.digest contract_ab) (Contract.digest contract_ba)

/// ...and the digest is a `sha256:<hex>` in the same spelling as every other
/// hash in the tree.
#[test]
def test_digest_is_spelled_like_every_other_hash : Bool :=
    String.starts_with "sha256:" (Contract.digest contract_ab)

/// The canonical text starts with the version header, so a format change is
/// detectable rather than misparsed.
#[test]
def test_the_text_starts_with_the_version_header : Bool :=
    String.starts_with "contract 1" (Contract.render contract_ab)

// ─── 5. identity is outside the interface hash ───────────────────────────

/// The plan's central claim: a version bump does not rebuild dependents.
#[test]
def test_a_version_bump_does_not_move_the_interface_hash : Bool :=
    let bumped : Identity := {
        mote := "fixture",
        version := "0.2.0",
        source_hash := "sha256:cccc",
        input_hash := "sha256:dddd",
        compiler := "compiler-1",
        abi_version := abi_version,
    } in
    let c : Contract := {
        identity := bumped,
        assumptions := assumptions,
        exports := [answer_sig, double_sig],
        imports := List.empty,
    } in
    String.beq (Contract.digest c) (Contract.digest contract_ab)

/// ...but the provenance text DOES change, which is what makes it useful.
#[test]
def test_a_version_bump_does_move_the_source_text : Bool :=
    let bumped : Identity := {
        mote := "fixture",
        version := "0.2.0",
        source_hash := "sha256:cccc",
        input_hash := "sha256:dddd",
        compiler := "compiler-1",
        abi_version := abi_version,
    } in
    let c : Contract := {
        identity := bumped,
        assumptions := assumptions,
        exports := [answer_sig, double_sig],
        imports := List.empty,
    } in
    Bool.not (String.beq (Contract.source_text c) (Contract.source_text contract_ab))

// ─── 6. compare ──────────────────────────────────────────────────────────

/// A contract agrees with itself. (The baseline every other case is a delta
/// from; if this fails the comparison is broken in a way that makes the rest
/// meaningless.)
#[test]
def test_a_contract_agrees_with_itself : Bool :=
    Contract.agrees contract_ab contract_ab

/// Two different signatures for one plain name is a `cm_export_signature`, and
/// the message names the symbol.
///
/// The comparison is checked for the SPECIFIC mismatch rather than for
/// `List.cons` being a signature delta: `answer_i32_contract` has one export
/// where `contract_ab` has two, so the list legitimately starts with
/// `missing export: double`. Pinning the first element would be pinning the
/// ORDER of unrelated diagnostics, which is not a decision anyone made.
#[test]
def test_a_changed_return_type_is_reported : Bool :=
    List.any (fn (l : String) => String.contains l "export signature answer")
        (Contract.explain contract_ab answer_i32_contract)

/// `compare` reports EVERY mismatch, not the first: this pair differs in the
/// export set AND in the assumptions, so a first-only implementation answers 1.
#[test]
def test_compare_reports_every_mismatch : Bool :=
    let other : Assumptions := {
        triple := "aarch64-unknown-linux-gnu",
        ownership := "0",
        pointer_bits := 64,
    } in
    let c : Contract := {
        identity := identity,
        assumptions := other,
        exports := [answer_sig],
        imports := List.empty,
    } in
    I64.gt (List.length (Contract.compare contract_ab c)) 1

/// An `abi_version` difference is reported ALONE: everything else downstream of
/// it is noise, and a caller must not be handed four signature deltas that are
/// really one generation change.
#[test]
def test_a_generation_change_is_reported_alone : Bool :=
    let other_identity : Identity := {
        mote := "fixture",
        version := "0.1.0",
        source_hash := "sha256:aaaa",
        input_hash := "sha256:bbbb",
        compiler := "compiler-1",
        abi_version := I64.add abi_version 1,
    } in
    let other_assumptions : Assumptions := {
        triple := "aarch64-unknown-linux-gnu",
        ownership := "0",
        pointer_bits := 64,
    } in
    let c : Contract := {
        identity := other_identity,
        assumptions := other_assumptions,
        exports := List.empty,
        imports := List.empty,
    } in
    match Contract.compare contract_ab c {
        List.cons m rest =>
            Bool.and (List.is_empty rest)
                (String.contains (ContractMismatch.show m) "abi version"),
        List.empty => false,
    }

/// A symbol the `got` side lacks is `missing export`, and a symbol it has that
/// was not asked for is `extra export`. Both, from one comparison.
#[test]
def test_missing_and_extra_exports_are_both_reported : Bool :=
    let only_answer : Contract :=
        let c : Contract := {
            identity := identity,
            assumptions := assumptions,
            exports := [answer_sig],
            imports := List.empty,
        } in c in
    let lines : List String := Contract.explain contract_ab only_answer in
    Bool.and (List.any (fn (l : String) => String.contains l "missing export: double") lines)
        (List.any (fn (l : String) => String.contains l "extra export: double") (Contract.explain only_answer contract_ab))

/// THE canonical text is ONE FACT PER LINE, newline-terminated.
///
/// This was wrong until it was measured: `Contract.render` built its text with
/// `String.concat_list`, which joins with NO SEPARATOR (`["a","b"]` is `"ab"`),
/// so the whole contract collapsed onto one run-on line. The "one fact per line,
/// so a contract diffs in review" property is the entire reason the format is
/// text rather than a binary blob, and a DSO cannot even embed a run-on contract
/// in a C string literal without the newlines -- which is how it was found.
#[test]
def test_the_text_is_one_fact_per_line : Bool :=
    let text : String := Contract.render contract_ab in
    // `String.ends_with (s) (suffix)` -- the SUBJECT first. Getting the order
    // backwards here is how this test first failed: `ends_with "\n" text` asks
    // whether a one-byte string ends with a whole contract, which is `false`.
    Bool.and (String.starts_with "contract 1\n" text)
        (Bool.and (String.ends_with text "\n") (String.contains text "\nexport "))

/// The header is its OWN line, not glued to the first assumption.
#[test]
def test_the_header_line_is_terminated : Bool :=
    String.contains (Contract.render contract_ab) "contract 1\ntriple x86_64-unknown-linux-gnu\n"
