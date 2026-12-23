// cli / contract -- `monad contract`: read, render or check a compiled
// artifact's `monad_contract_v1`.
//
// WHY THIS EXISTS. The contract gate was landed with two halves and no way to
// look at either from a shell: `Contract.parse`'s only caller was `Dl.mount`, so
// the canonical text a build emits could be compared against a host's
// expectation (`monad test slow_tests/...`) but not READ. `abi-contract.md`'s
// Phase 1 lists the subcommand explicitly, and `motes/contract/src/lib.mo`
// names it as the reason `Contract.parse` is re-exported from the hub -- the
// reader half existed and nothing exposed it.
//
// TWO INPUTS, because a contract has two homes and they are not the same claim:
//
//   * a `.mti`/text file is the contract someone SAVED -- what a build recorded
//     or a review wrote down. Reading it says nothing about any artifact.
//   * a `.so` is the contract the build actually PUT THERE. `--artifact` reads it
//     the way a loader does: resolve `monad_contract_v1`, call it, copy the
//     `char*` it returns. This is the form that can disagree with a source tree,
//     and it is the form a loader will compare against, so it is the one worth
//     being able to inspect.
//
// WHAT IT DOES NOT DO, stated rather than implied: it does not diff two
// contracts into a verdict, because `Contract.compare` is already that and
// `--expect` is exactly its call site. And it does not touch `motes/dl`: the
// artifact path below is `std::dl`'s four externs, so the typed loader (and its
// `Load` state machine) is not in this binary's closure just to print a
// signature. The CONTRACT mote is pure, so nothing here is a second opinion
// about what a contract means -- it is the same algebra the loader and the
// emitter use.
use std::dl {Dl.load, Dl.close, Dl.symbol, Dl.call0_s, DlError, DlError.show}
use std::cstring {CString.read}
use std::path {Path, PathError, PathError.to_string}
use contract::contract {
    Contract, Contract.render, Contract.compare, Contract.export_lines,
    ContractMismatch, ContractMismatch.show,
    abi_version, contract_version,
}
use contract::parse {Contract.parse, ContractError, ContractError.show}
open IO {println}

/// The symbol an artifact must export to state its contract. The same string
/// `motes/dl` and `codegen`'s `contract_emit` hold; a test pins the three
/// together, because a reader that looks for a different name reports every
/// artifact as contractless.
pub def contract_symbol : String := "monad_contract_v1"

/// How a path names its contract.
pub type Source {
    /// A saved contract text (`--artifact` absent).
    text_file,
    /// A `.so` whose `monad_contract_v1` is called.
    artifact_file,
}

/// `Source` from the flag. A `Bool` and not the `Option String` the parser
/// produces: the flag's presence is the whole decision, and carrying the value
/// would invite a second meaning for a non-empty string.
pub def Source.of_flag (artifact : Bool) : Source :=
    if artifact then Source.artifact_file else Source.text_file

/// `monad contract <path> [--artifact] [--expect FILE] [--explain]`.
///
/// Exit codes: 0 the contract was read (and, with `--expect`, matched); 1 the
/// path or the artifact could not be read, or the contract did not parse; 2 the
/// contract parsed but DISAGREED with `--expect`. The distinction between 1 and
/// 2 is what lets a script tell "I could not look" from "I looked and it is
/// wrong".
pub def run (path : String) (source : Source) (expect : Option String) (explain : Bool)
    : IO I64 := do {
    let read <- read_contract path source;
    match read {
        Result.err msg => do { println msg; return 1 },
        Result.ok got => match expect {
            // No expectation: print and be done, so `got` is consumed exactly once
            // either way. `Contract` is affine, so printing AND comparing it would
            // be two uses of one value.
            Option.none => do {
                let _ <- show_contract got explain;
                return 0
            },
            Option.some spec => compare_against got spec,
        },
    }
}

/// The one place a contract is printed: `explain` picks the field-by-field
/// form over the canonical text.
///
/// Both go through the contract mote's own renderers (`Contract.render`,
/// `Contract.export_lines`) rather than printing `show`-style diagnostics,
/// because the canonical text is the thing a `.mti` holds and the thing a diff
/// is meaningful over. A second spelling here would be the defect the structural
/// design exists to prevent.
def show_contract (c : Contract) (explain : Bool) : IO Unit :=
    if explain then show_explained c else show_canonical c

/// The canonical text, which is the thing a `.mti` holds.
def show_canonical (c : Contract) : IO Unit := do {
    println (Contract.render c);
    IO.pure Unit.unit
}

/// The field-by-field form: provenance and target assumptions first, then the
/// exports. `Contract.render` ALREADY carries the assumptions in its header, so
/// this is a convenience view rather than a different answer -- and saying that
/// here is what stops the two from growing apart.
def show_explained (c : Contract) : IO Unit := do {
    println (String.concat "abi-version: " (I64.to_string abi_version));
    println (String.concat "contract-version: " (I64.to_string contract_version));
    println (String.concat "triple: " c.assumptions.triple);
    println (String.concat "ownership: " c.assumptions.ownership);
    println (String.concat "pointer-bits: " (I64.to_string c.assumptions.pointer_bits));
    println "exports:";
    print_lines (Contract.export_lines c)
}

/// One line per element, indented. A named def rather than a lambda so this
/// module has one place that decides what a listed line looks like.
def print_lines (lines : List String) : IO Unit := match lines {
    List.empty => IO.pure Unit.unit,
    List.cons l rest => do {
        println (String.concat "  " l);
        print_lines rest
    },
}

/// Compare against a SAVED expectation and report every difference, exit 2.
///
/// The expectation is a text FILE and not a flag value: a contract is many
/// lines, and one on an argv element is a shell-quoting exercise nobody should
/// have to do twice. This is also what makes `--expect` usable in CI: the
/// expected contract can be a checked-in file whose changes a review sees.
///
/// `Path.of` VALIDATES the flag: an empty `--expect` is a forgotten argument, and
/// saying so beats reporting that `""` could not be read.
def compare_against (got : Contract) (spec_path : String) : IO I64 :=
    match Path.of spec_path {
        Result.err e => do {
            println (String.concat "error: --expect: "
                (String.concat spec_path (String.concat ": " (PathError.to_string e))));
            return 1
        },
        Result.ok spec_file => compare_against_file got spec_path spec_file,
    }

/// The body of `compare_against`, with the expectation already validated as a
/// `Path`.
def compare_against_file (got : Contract) (spec_path : String) (spec_file : Path) : IO I64 := do {
    let want_text : Result _ String <- IO.read_file spec_file;
    match want_text {
        Result.err _ => do {
            println (String.concat "error: cannot read the expected contract: " spec_path);
            return 1
        },
        Result.ok text => do {
            let want := Contract.parse text;
            match want {
                Result.err e => do {
                    println (String.concat "error: the expected contract does not parse: "
                        (String.concat spec_path (String.concat " -- " (ContractError.show e))));
                    return 1
                },
                Result.ok w => report_verdict w got spec_path,
            }
        },
    }
}

/// One indented line per mismatch.
def print_mismatches (lines : List String) : IO Unit := match lines {
    List.empty => IO.pure Unit.unit,
    List.cons l rest => do {
        println (String.concat "  " l);
        print_mismatches rest
    },
}

/// The verdict, and the explanation only when there is one to give.
///
/// `Contract.agrees`, `Contract.compare` and `Contract.explain` all need the
/// expectation, and `Contract` is AFFINE -- asking two of them is two uses of
/// one binder (`affine misuse`). `Contract.explain` is precisely
/// `List.map ContractMismatch.show (Contract.compare want got)`, so ONE `compare`
/// answers both questions, and its result is what a mismatch report is made of
/// anyway.
def report_verdict (want : Contract) (got : Contract) (spec_path : String) : IO I64 := do {
    let diffs := Contract.compare want got;
    if List.is_empty diffs then do {
        println "contracts agree";
        return 0
    } else do {
        println (String.concat "contract mismatch against " spec_path);
        print_mismatches (List.map ContractMismatch.show diffs);
        return 2
    }
}

/// Read the contract at `path`, however `source` says it is stored.
/// The ONE place an argv path becomes a `Path`, and it VALIDATES: an empty
/// argument is an argument someone forgot, and reporting it here beats reaching the
/// OS as `""`. `Path.of` is `std::path`'s boundary constructor for exactly this
/// case -- the same rule `cli` follows for its own `--expect`-style arguments.
///
/// Both branches are taken from the validated `Path`, so the deeper defs read a
/// file and never construct one.
pub def read_contract (path : String) (source : Source) : IO (Result String Contract) :=
    match Path.of path {
        Result.err e => IO.pure (Result.err (String.concat "error: "
            (String.concat path (String.concat ": " (PathError.to_string e))))),
        Result.ok file => match source {
            Source.text_file => read_text_contract path file,
            Source.artifact_file => read_artifact_contract path,
        },
    }

/// A contract SAVED as text. Its `identity` is empty by `Contract.parse`'s
/// design (the canonical text excludes it), which is honest rather than lossy:
/// provenance is not part of the interface, so nothing a comparison reads is
/// missing.
def read_text_contract (path : String) (file : Path) : IO (Result String Contract) := do {
    let text : Result _ String <- IO.read_file file;
    match text {
        Result.err _ => do {
            println (String.concat "error: cannot read " path);
            return (Result.err "")
        },
        Result.ok t => match Contract.parse t {
            Result.err e => IO.pure (Result.err (String.concat "error: "
                (String.concat path (String.concat " is not a contract: " (ContractError.show e))))),
            Result.ok c => IO.pure (Result.ok c),
        },
    }
}

/// The contract an ARTIFACT reports, read the way a loader reads it.
///
/// `Dl.call0_s` and `CString.read`, exactly as `motes/dl`'s mount does it: the
/// entry point returns a `char*` into the DSO's own `.rodata`, so the string is
/// COPIED and the pointer dropped. Keeping the pointer would dangle the moment
/// the library closed, which is why there is no cheaper form that returns it.
///
/// A `.so` with no `monad_contract_v1` is a REFUSAL and not an empty answer: an
/// artifact that cannot state its interface is one a loader will refuse, so the
/// diagnostic says that rather than reporting a contract with no exports.
def read_artifact_contract (path : String) : IO (Result String Contract) := do {
    let loaded <- Dl.load path;
    match loaded {
        Result.err e => IO.pure (Result.err (String.concat "error: cannot load "
            (String.concat path (String.concat ": " (DlError.show e))))),
        Result.ok lib => do {
            let looked <- Dl.symbol lib contract_symbol;
            match looked {
                Pair.pair found lib2 =>
                    match found {
                        Result.err e => do {
                            let _ <- Dl.close lib2;
                            IO.pure (Result.err (String.concat "error: "
                                (String.concat path (String.concat " exports no "
                                    (String.concat contract_symbol (String.concat " ("
                                        (String.concat (DlError.show e) ")")))))))
                        },
                        Result.ok sym => do {
                            let raw <- Dl.call0_s sym;
                            let text <- CString.read raw;
                            let _ <- Dl.close lib2;
                            match Contract.parse text {
                                Result.err e => IO.pure (Result.err (String.concat "error: "
                                    (String.concat path (String.concat " reports a contract that does not parse: "
                                        (ContractError.show e))))),
                                Result.ok c => IO.pure (Result.ok c),
                            }
                        },
                    }
            }
        },
    }
}

/// The `explain` listing's per-export lines, so a caller that wants the listings
/// without printing gets the same renderer. Kept as a def rather than inlined so
/// the two printers cannot disagree about what a listed line is.
pub def export_detail (c : Contract) : List String := Contract.export_lines c
