// contract / contract -- `Contract`, its canonical TEXT form, its digest, and
// the mismatch enumerator.
//
// THE CENTRAL DESIGN DECISION, in one sentence: the interface hash covers
// `assumptions` + `exports` + `imports` and deliberately EXCLUDES `identity`.
// An implementation change is not an interface change, so a dependent must not
// rebuild when a def's body moved but its signature did not. `identity` gets
// its own digest (`Identity.digest`) so an artifact still says exactly which
// build produced it without that fact perturbing the interface hash.
//
// CANONICAL TEXT, NOT AN AD-HOC BINARY BLOB: a contract has to diff in review,
// be committable, and be auditable by eye. The encoding follows
// `Build.canonical_tree_checksum`'s precedent -- pin the encoding rather than
// inheriting a tool's:
//
//   * one fact per line, `key value` with a single space;
//   * `exports`/`imports` sorted by plain name, so DECLARATION ORDER in source
//     is not an interface change;
//   * no blank lines, no trailing whitespace, `\n` endings;
//   * a version header first (`contract 1`), so a format change is detectable
//     rather than misparsed.
//
// What a contract is NOT is worth repeating here, because "verified contract"
// reads like more than it is: a contract says what an artifact's surface LOOKS
// like, not that the code behind it is correct or well-behaved. A DSO is fully
// trusted once loaded (`plans/implementations/dynamic-loading.md`).
//
// WHY THE COMPARISON IS WRITTEN AS FILTER/ANY RATHER THAN A THREADED WALK: the
// affine rule counts every mention of a binder, so the natural recursive form
// (`compare_all ... got ...` where `got` is also the scrutinee) is "used 2
// times". A `Copy (List SymSig)` instance makes the sharing explicit and honest
// -- `SymSig` is an immutable pointer record, so duplicating the LIST SPINE is a
// pointer copy, not a value copy -- and the comparison then reads as the
// set difference it actually is.
use std::list {List.sort_by, List.intercalate, List.any, List.filter, List.filter_map}
use std::sha256 {Sha256.hash}
use lib::shape {TypeShape, SymSig, SymSig.render, SymSig.lt, SymSig.eq}

/// The canonical-text format version. Bumping it is a format change, which the
/// leading header line makes detectable rather than misparsed.
pub def contract_version : I64 := 1

/// The header every canonical contract starts with.
pub def contract_header : String := "contract 1"

/// THE `Copy` INSTANCE THE COMPARISON NEEDS. `SymSig` is already `Copy`, so a
/// list of them duplicates as a pointer copy of the spine; the instance is what
/// says so, and it is what lets `missing_in`/`signature_diffs`/`extras_in` each
/// read the same list.
pub instance Copy (List SymSig) {
    def copy (xs : List SymSig) : Pair (List SymSig) (List SymSig) := Pair.pair xs xs
}

/// The build assumptions a contract records: the facts that change the ABI
/// without changing a single signature.
///
/// `ownership` is here rather than in the export set because a mode mismatch
/// makes every signature detail downstream noise -- the same reason
/// `abi_version` is reported alone.
pub struct Assumptions {
    triple : String,
    ownership : String,
    pointer_bits : I64,
}

/// An immutable record; `render` reads each field once but `compare` may be
/// reached with the same value twice on a mismatch path.
pub instance Copy Assumptions {
    def copy (a : Assumptions) : Pair Assumptions Assumptions := Pair.pair a a
}

/// The provenance half: which build produced this artifact. Deliberately
/// OUTSIDE the interface hash (see the file header).
pub struct Identity {
    mote : String,
    version : String,
    source_hash : String,
    input_hash : String,
    compiler : String,
    abi_version : I64,
}

pub instance Copy Identity {
    def copy (i : Identity) : Pair Identity Identity := Pair.pair i i
}

/// Everything a contract describes.
///
/// `exports` are the symbols the artifact PROVIDES; `imports` are the ones it
/// REQUIRES from its host (its `#[extern "c"]` declarations and host
/// capabilities). Both are `SymSig`, because the marshalling question is
/// identical in both directions.
pub struct Contract {
    identity : Identity,
    assumptions : Assumptions,
    exports : List SymSig,
    imports : List SymSig,
}

pub instance Copy Contract {
    def copy (c : Contract) : Pair Contract Contract := Pair.pair c c
}

/// The ABI generation this tree's contracts describe. RECORDED, not frozen:
/// `1` means "one generator, one consumer, may change" -- a promise to keep it
/// stable is a decision for whoever ships a release that promises it.
pub def abi_version : I64 := 1

/// One thing that differs between two contracts.
///
/// `Contract.compare` returns a LIST of these rather than the first, because
/// the useful diagnostic is "these four signatures moved", not "one of them
/// did".
pub type ContractMismatch {
    cm_abi_version (want : I64) (got : I64),
    cm_assumption (key : String) (want : String) (got : String),
    cm_missing_export (plain : String),
    cm_extra_export (plain : String),
    cm_export_signature (plain : String) (want : String) (got : String),
    cm_missing_import (plain : String),
    cm_extra_import (plain : String),
    cm_import_signature (plain : String) (want : String) (got : String),
}

/// One line for a diagnostic; never empty. Shapes are rendered with
/// `TypeShape`'s canonical grammar so the message names the marshal, not an
/// internal representation.
#[partial]
pub def ContractMismatch.show (m : ContractMismatch) : String := match m {
    ContractMismatch.cm_abi_version want got =>
        "abi version: want " ++ I64.to_string want ++ ", got " ++ I64.to_string got,
    ContractMismatch.cm_assumption key want got =>
        key ++ ": want " ++ want ++ ", got " ++ got,
    ContractMismatch.cm_missing_export plain => "missing export: " ++ plain,
    ContractMismatch.cm_extra_export plain => "extra export: " ++ plain,
    ContractMismatch.cm_export_signature plain want got =>
        "export signature " ++ plain ++ ": want " ++ want ++ ", got " ++ got,
    ContractMismatch.cm_missing_import plain => "missing import: " ++ plain,
    ContractMismatch.cm_extra_import plain => "extra import: " ++ plain,
    ContractMismatch.cm_import_signature plain want got =>
        "import signature " ++ plain ++ ": want " ++ want ++ ", got " ++ got,
}

/// `sigs` in canonical order: by plain name, then by full signature.
///
/// Sorting is what makes declaration order in source NOT an interface change,
/// which a test pins (`test_export_order_does_not_change_the_digest`).
#[partial]
pub def Contract.sorted (sigs : List SymSig) : List SymSig :=
    List.sort_by SymSig.lt sigs

// ─── Canonical text ──────────────────────────────────────────────────────

/// The `key value` lines of `a`. Fixed order, one fact per line.
#[partial]
def assumptions_lines (a : Assumptions) : List String :=
    [
        "triple " ++ a.triple,
        "ownership " ++ a.ownership,
        "pointer-bits " ++ I64.to_string a.pointer_bits,
    ]

/// One `prefix <signature>` line.
#[partial]
def sig_line (prefix : String) (s : SymSig) : String :=
    prefix ++ " " ++ SymSig.render s

/// The `export <signature>` lines, in canonical order.
///
/// `pub` because `motes/dl`'s per-symbol contract check scans exactly these
/// lines: the check must agree with what the gate compared, and calling the
/// same def is how that is guaranteed rather than hoped for.
#[partial]
pub def export_lines (sigs : List SymSig) : List String :=
    List.map (sig_line "export") (Contract.sorted sigs)

/// The export lines of a whole `Contract` -- the shape a per-symbol check scans.
///
/// A wrapper over `export_lines` rather than a second walk, so a caller that
/// checks ONE symbol agrees with what `Contract.render` hashed: both go through
/// the same def, and the sorted order is applied once.
#[partial]
pub def Contract.export_lines (c : Contract) : List String := export_lines c.exports

/// The `import <signature>` lines, in canonical order.
#[partial]
def import_lines (sigs : List SymSig) : List String :=
    List.map (sig_line "import") (Contract.sorted sigs)

/// THE canonical text: what `Contract.digest` hashes and what a `.mti` file
/// holds.
///
/// `identity` is absent BY DESIGN (see the file header) -- this is the
/// interface, and two builds differing only in a version bump or a source hash
/// must render identically here. `Contract.source_text` is the sibling that
/// includes it.
#[partial]
pub def Contract.render (c : Contract) : String :=
    render_lines
        (List.append [contract_header]
            (List.append (assumptions_lines c.assumptions)
                (List.append (export_lines c.exports)
                    (List.append (import_lines c.imports) ["end"]))))

/// `lines` joined by `\n`, with a trailing newline.
///
/// NOT `String.concat_list`: that joins with NO SEPARATOR (verified:
/// `String.concat_list ["a","b"]` is `"ab"`), which would collapse the whole
/// canonical form onto one run-on line -- defeating the "one fact per line, so a
/// contract diffs in review" property this format exists for, and producing a
/// contract text a DSO cannot even embed in a C string literal. The trailing
/// newline makes every line terminated rather than separated, so a diff of two
/// contracts cannot show a spurious last-line change.
#[partial]
def render_lines (lines : List String) : String :=
    match lines {
        List.empty => "",
        List.cons head rest => head ++ "\n" ++ render_lines rest,
    }

/// The provenance lines, for `Contract.source_text` and `Identity.digest`.
#[partial]
def identity_lines (i : Identity) : List String :=
    [
        "mote " ++ i.mote,
        "version " ++ i.version,
        "source-hash " ++ i.source_hash,
        "input-hash " ++ i.input_hash,
        "compiler " ++ i.compiler,
        "abi " ++ I64.to_string i.abi_version,
    ]

/// The full text INCLUDING identity. A different def from `render`, not a flag
/// on it: the two are used for different purposes (provenance vs. an interface
/// hash) and a caller that confuses them should have to type the distinction.
#[partial]
pub def Contract.source_text (c : Contract) : String :=
    render_lines
        (List.append (identity_lines c.identity)
            (List.cons "--" (List.cons (Contract.render c) List.empty)))

/// The interface hash: `sha256` over `render`'s output, with the digest
/// rendered the way every other hash in this tree is (`sha256:<hex>`), so it
/// sits beside `input_hash`/`artifact_hash` without a second spelling.
#[partial]
pub def Contract.digest (c : Contract) : String :=
    "sha256:" ++ Sha256.hash (Contract.render c)

/// The provenance digest: `sha256` over the identity half only.
#[partial]
def Identity.digest (i : Identity) : String :=
    "sha256:" ++ Sha256.hash (render_lines (identity_lines i))

// ─── Comparison ──────────────────────────────────────────────────────────

/// `xs` in canonical order, as a single space-joined key for diagnostics.
#[partial]
def has_plain (plain : String) (xs : List SymSig) : Bool :=
    List.any (fn (s : SymSig) => String.beq s.plain plain) xs

/// First symbol in `xs` whose plain name is `plain`, or `Option.none`.
///
/// Local rather than `std::list`'s `List.find_by`, which is package-private to
/// `std` (unmarked, so invisible outside that mote) -- and this is a pure
/// predicate over a small list, so a local one is cheaper than widening another
/// mote's surface for it.
#[partial]
def find_sym (plain : String) (xs : List SymSig) : Option SymSig := match xs {
    List.empty => Option.none,
    List.cons s rest => if String.beq s.plain plain then Option.some s else find_sym plain rest,
}

/// Symbols `want` names that `got` does not provide at all.
#[partial]
def missing_in (want : List SymSig) (got : List SymSig)
    (mk : String -> ContractMismatch) : List ContractMismatch :=
    List.map (fn (s : SymSig) => mk s.plain) (List.filter (fn (s : SymSig) => Bool.not (has_plain s.plain got)) want)

/// Symbols `got` carries that `want` never asked for.
#[partial]
def extras_in (want : List SymSig) (got : List SymSig)
    (mk : String -> ContractMismatch) : List ContractMismatch :=
    List.map (fn (s : SymSig) => mk s.plain) (List.filter (fn (s : SymSig) => Bool.not (has_plain s.plain want)) got)

/// One candidate difference, given the `got` side of a matched plain name.
#[partial]
def diff_one (w : SymSig) (g : SymSig)
    (mk : String -> String -> String -> ContractMismatch) : Option ContractMismatch :=
    if SymSig.eq w g
    then Option.none
    else Option.some (mk w.plain (SymSig.render w) (SymSig.render g))

/// Symbols both sides carry, whose marshalled signature differs.
///
/// A symbol present on both sides with the SAME shape contributes nothing; one
/// present on only one side is `missing_in`/`extras_in`'s job, so the
/// `Option.none` arm here is the empty answer rather than a duplicate report.
///
/// `diff_one` is split out rather than written inline because the `Option.some`
/// arm binds `g` and then reads it twice (`SymSig.eq` and `SymSig.render`),
/// which the affine rule rejects; passing it to a def whose parameter it is
/// spends it once.
#[partial]
def signature_diffs (want : List SymSig) (got : List SymSig)
    (mk : String -> String -> String -> ContractMismatch) : List ContractMismatch :=
    List.filter_map
        (fn (w : SymSig) => match find_sym w.plain got {
            Option.none => Option.none,
            Option.some g => diff_one w g mk,
        })
        want

/// One assumption fact, when it differs.
#[partial]
def assumption_one (key : String) (want : String) (got : String) : List ContractMismatch :=
    if String.beq want got then List.empty
    else List.cons (ContractMismatch.cm_assumption key want got) List.empty

/// The assumption facts that differ, as `cm_assumption`.
#[partial]
def assumption_mismatches (want : Assumptions) (got : Assumptions) : List ContractMismatch :=
    List.append
        (assumption_one "triple" want.triple got.triple)
        (List.append (assumption_one "ownership" want.ownership got.ownership)
            (assumption_one "pointer-bits" (I64.to_string want.pointer_bits)
                (I64.to_string got.pointer_bits)))

/// THE comparison: total, and it enumerates EVERY mismatch rather than the
/// first.
///
/// `abi_version` is checked FIRST and, when it differs, reported ALONE: a
/// different ABI generation makes the rest of the comparison meaningless
/// noise, so a caller is never handed four signature deltas that are really one
/// generation change.
#[partial]
pub def Contract.compare (want : Contract) (got : Contract) : List ContractMismatch :=
    if Bool.not (I64.beq want.identity.abi_version got.identity.abi_version)
    then List.cons (ContractMismatch.cm_abi_version want.identity.abi_version got.identity.abi_version) List.empty
    else
        List.append (assumption_mismatches want.assumptions got.assumptions)
            (List.append
                (List.append
                    (List.append
                        (missing_in want.exports got.exports ContractMismatch.cm_missing_export)
                        (extras_in want.exports got.exports ContractMismatch.cm_extra_export))
                    (signature_diffs want.exports got.exports ContractMismatch.cm_export_signature))
                (List.append
                    (List.append
                        (missing_in want.imports got.imports ContractMismatch.cm_missing_import)
                        (extras_in want.imports got.imports ContractMismatch.cm_extra_import))
                    (signature_diffs want.imports got.imports ContractMismatch.cm_import_signature)))

/// `compare`, as a `Bool` for the sites that only need the verdict.
#[partial]
pub def Contract.agrees (want : Contract) (got : Contract) : Bool :=
    List.is_empty (Contract.compare want got)

/// Every mismatch, one line each. The shape a refusal message takes.
#[partial]
pub def Contract.explain (want : Contract) (got : Contract) : List String :=
    List.map ContractMismatch.show (Contract.compare want got)
