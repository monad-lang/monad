/// `motes/contract/src/parse.mo`'s tests, and every one of them pins a DECISION
/// rather than a line.
///
/// The decisions, and why each is worth a test:
///
/// 1. `parse (render c)` IS `c`. This is the property the whole module exists for:
///    the canonical text has exactly one reader, so a producer and a consumer
///    cannot disagree about a spelling.
/// 2. A text that is NOT canonical is refused with a line number, rather than
///    silently repaired into the nearest valid contract. A parser that repairs is a
///    parser whose two readers eventually disagree, which is the defect this format
///    exists to prevent.
/// 3. The parsed contract's `identity` is EMPTY, because `render` excludes it by
///    design. Stated as a test so the limitation cannot be quietly forgotten and
///    read as provenance.
/// 4. `Contract.compare` on two PARSED contracts produces the per-field delta that
///    `abi-contract.md` Phase 4 promised -- this is the capability the byte-exact
///    comparison lacked, and the reason `Dl.mount` gets a real diagnostic.
use std::test {}
use std::list {List.any}
use contract::shape {AbiShape, SymSig, SymSig.render}
use contract::contract {
    Contract, Assumptions, Identity, ContractMismatch, ContractMismatch.show,
    Contract.render, Contract.compare, Contract.explain, abi_version,
}
use contract::parse {Contract.parse, ContractError, ContractError.show, parsed_identity_is_empty}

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
        source_hash := "sha256:aaa",
        input_hash := "sha256:bbb",
        compiler := "sha256:ccc",
        abi_version := abi_version,
    } in i

def sig_double : SymSig :=
    let s : SymSig := {
        plain := "fixture_double",
        qualified := "main::fixture_double",
        params := [AbiShape.ts_i64],
        ret := AbiShape.ts_i64,
    } in s

def sig_answer : SymSig :=
    let s : SymSig := {
        plain := "fixture_answer",
        qualified := "main::fixture_answer",
        params := List.empty,
        ret := AbiShape.ts_i64,
    } in s

def sig_concat : SymSig :=
    let s : SymSig := {
        plain := "fixture_len_of_concat",
        qualified := "main::fixture_len_of_concat",
        params := [AbiShape.ts_bytes, AbiShape.ts_bytes],
        ret := AbiShape.ts_i64,
    } in s

def contract_three : Contract :=
    let c : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [sig_answer, sig_concat, sig_double],
        imports := List.empty,
    } in c

/// A contract with a nested `AbiShape` and an import, so the round trip covers
/// the grammar's nesting constructors and both fact prefixes rather than only the
/// flat leaves.
def nested_sig : SymSig :=
    let s : SymSig := {
        plain := "nested",
        qualified := "main::nested",
        params := [AbiShape.ts_list (AbiShape.ts_i32), AbiShape.ts_option AbiShape.ts_bytes],
        ret := AbiShape.ts_opaque "Handle",
    } in s

def contract_nested : Contract :=
    let c : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [nested_sig],
        imports := [sig_answer],
    } in c

// ─── 1. The round trip ──────────────────────────────────────────────────

/// `parse (render c)`'s `assumptions`/`exports`/`imports` equal `c`'s.
///
/// Compared by RE-RENDERING both rather than by a structural equality the tree
/// does not have: `render` is canonical, so equal text means equal structure --
/// the same argument `AbiShape.eq` makes for its own comparison.
#[test]
def test_render_parse_round_trips : Bool :=
    match Contract.parse (Contract.render contract_three) {
        Result.err _ => false,
        Result.ok parsed =>
            String.beq (Contract.render parsed) (Contract.render contract_three),
    }

/// The same, for a contract whose shapes NEST and whose import set is non-empty.
#[test]
def test_render_parse_round_trips_nested : Bool :=
    match Contract.parse (Contract.render contract_nested) {
        Result.err _ => false,
        Result.ok parsed =>
            String.beq (Contract.render parsed) (Contract.render contract_nested),
    }

/// A zero-argument signature renders as `name qualified -> ret` -- no double space,
/// no empty parameter slot -- and parses back to `List.empty` params. This is the
/// case `SymSig.render`'s `signature_tail` documents and the one a naive split on
/// `" "` gets wrong.
#[test]
def test_zero_parameter_signature_round_trips : Bool :=
    String.beq
        (SymSig.render sig_answer)
        "fixture_answer main::fixture_answer -> i64"

/// ...and its parse, through the whole contract, keeps the empty parameter list.
#[test]
def test_zero_parameter_signature_parses_to_no_params : Bool :=
    match Contract.parse (Contract.render contract_three) {
        Result.err _ => false,
        Result.ok parsed => has_unary_answer parsed,
    }

/// Whether `c` exports `fixture_answer` with NO parameters -- which is the only way
/// the zero-argument rendering could have survived the parse.
///
/// A named def so `parsed` crosses a parameter boundary once instead of being read
/// three times inside one arm.
#[partial]
def has_unary_answer (c : Contract) : Bool :=
    List.any (fn (s : SymSig) =>
        Bool.and (String.beq s.plain "fixture_answer") (List.is_empty s.params)) c.exports

// ─── 2. Non-canonical text is refused ───────────────────────────────────

/// A missing `end` is `Err`, not a contract with everything up to there.
#[test]
def test_a_text_without_end_is_refused : Bool :=
    match Contract.parse "contract 1\ntriple x86_64-unknown-linux-gnu\nownership 0\npointer-bits 64\n" {
        Result.ok _ => false,
        Result.err _ => true,
    }

/// A bad header is `Err`.
#[test]
def test_a_bad_header_is_refused : Bool :=
    match Contract.parse "contract 2\ntriple t\nownership 0\npointer-bits 64\nend\n" {
        Result.ok _ => false,
        Result.err _ => true,
    }

/// An unknown fact line names the line it was on.
#[test]
def test_an_unknown_fact_is_refused_with_its_line_number : Bool :=
    match Contract.parse "contract 1\ntriple t\nownership 0\npointer-bits 64\nbogus fact\nend\n" {
        Result.ok _ => false,
        Result.err e => String.contains (ContractError.show e) "line 5",
    }

/// A missing `pointer-bits` is `Err`.
#[test]
def test_a_missing_assumption_is_refused : Bool :=
    match Contract.parse "contract 1\ntriple t\nownership 0\nend\n" {
        Result.ok _ => false,
        Result.err e => String.contains (ContractError.show e) "pointer-bits",
    }

/// A malformed shape inside a signature is `Err` rather than the nearest match.
#[test]
def test_a_bad_shape_is_refused : Bool :=
    match Contract.parse
        "contract 1\ntriple t\nownership 0\npointer-bits 64\nexport f f wat -> i64\nend\n" {
        Result.ok _ => false,
        Result.err _ => true,
    }

// ─── 3. Identity is not recovered, and that is stated ───────────────────

/// A parsed contract carries the EMPTY identity: `render` excludes it by design, so
/// a parser that invented one would be claiming provenance it never read.
#[test]
def test_parse_does_not_invent_identity : Bool :=
    match Contract.parse (Contract.render contract_three) {
        Result.err _ => false,
        Result.ok parsed => parsed_identity_is_empty parsed,
    }

// ─── 4. Two parsed contracts compare field by field ────────────────────

/// THE CAPABILITY `Dl.mount` GAINS: a one-signature difference is reported as that
/// signature, not as a digest.
#[test]
def test_compare_of_parsed_contracts_names_the_differing_signature : Bool :=
    let wrong : SymSig := {
        plain := "fixture_double",
        qualified := "main::fixture_double",
        params := List.empty,
        ret := AbiShape.ts_i64,
    } in
    let wrong_contract : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [sig_answer, sig_concat, wrong],
        imports := List.empty,
    } in
    match Contract.parse (Contract.render wrong_contract) {
        Result.err _ => false,
        Result.ok parsed =>
            let lines : List String := Contract.explain contract_three parsed in
            List.any (fn (l : String) => String.contains l "fixture_double") lines,
    }

/// ...and the difference is a SIGNATURE mismatch, not a missing/extra export, which
/// is the distinction a digest cannot make at all.
#[test]
def test_compare_of_parsed_contracts_distinguishes_a_shape_change : Bool :=
    let wrong : SymSig := {
        plain := "fixture_double",
        qualified := "main::fixture_double",
        params := List.empty,
        ret := AbiShape.ts_i64,
    } in
    let wrong_contract : Contract := {
        identity := identity,
        assumptions := assumptions,
        exports := [sig_answer, sig_concat, wrong],
        imports := List.empty,
    } in
    match Contract.parse (Contract.render wrong_contract) {
        Result.err _ => false,
        Result.ok parsed =>
            List.any (fn (m : ContractMismatch) => is_signature_mismatch m)
                (Contract.compare contract_three parsed),
    }

/// Whether `m` is the `export signature` case. A named def because the match arms
/// are what the assertion is ABOUT, and reading it here is clearer than a nested
/// lambda in the `List.any` above.
#[partial]
def is_signature_mismatch (m : ContractMismatch) : Bool :=
    match m {
        ContractMismatch.cm_export_signature _p _w _g => true,
        _ => false,
    }
