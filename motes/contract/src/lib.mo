// The `contract` mote's library root -- bare `use contract` resolves here.
//
// Deliberately a thin hub, matching `motes/loom/src/lib.mo`'s precedent: the
// surface lives in `shape.mo` (`AbiShape`, `SymSig`) and `contract.mo`
// (`Contract`, the comparison, the digest). Name the module --
// `use contract::contract {Contract}` -- rather than expecting a bare
// `use contract` to re-export both, which is the same rule `loom` documents for
// its own four phases.
//
// Why the re-exports below are still here at all: `Contract` needs
// `SymSig`/`AbiShape` in its own signature, so a consumer that builds a
// contract almost always wants both, and `use contract::contract {Contract,
// SymSig}` resolves through this hub. What the hub does NOT do is flatten a
// sub-module's whole surface into one name, because a hub re-export makes every
// constructor ambient in files that say nothing about contracts.
//
// Nothing here touches the operating system: `shape.mo` is pure structural
// data, `contract.mo` adds canonical text and a `sha256` digest.
pub use lib::shape {
    AbiShape, AbiShape.render, AbiShape.eq,
    SymSig, SymSig.render, SymSig.lt, SymSig.eq,
}

pub use lib::contract {
    Contract, Contract.render, Contract.source_text, Contract.digest, Contract.compare,
    Contract.agrees, Contract.explain, Contract.sorted, Contract.export_lines,
    Assumptions, Identity, Identity.digest,
    ContractMismatch, ContractMismatch.show,
    abi_version, contract_header, contract_version,
}

// The canonical text's READER. Re-exported from the hub because `Contract.parse`
// is a `Contract` operation and every caller that has a `Contract` to compare is
// the caller that needs it (`motes/dl`'s mount, the future `monad contract`
// subcommand). `ContractError` comes with it: a reader that cannot say why it failed
// is not one a caller can report.
pub use lib::parse {
    Contract.parse, AbiShape.parse, ContractError, ContractError.show, parsed_identity_is_empty,
}
