// The `contract` mote's library root -- bare `use contract` resolves here.
//
// Deliberately a thin hub, matching `motes/loom/src/lib.mo`'s precedent: the
// surface lives in `shape.mo` (`TypeShape`, `SymSig`) and `contract.mo`
// (`Contract`, the comparison, the digest). Name the module --
// `use contract::contract {Contract}` -- rather than expecting a bare
// `use contract` to re-export both, which is the same rule `loom` documents for
// its own four phases.
//
// Why the re-exports below are still here at all: `Contract` needs
// `SymSig`/`TypeShape` in its own signature, so a consumer that builds a
// contract almost always wants both, and `use contract::contract {Contract,
// SymSig}` resolves through this hub. What the hub does NOT do is flatten a
// sub-module's whole surface into one name, because a hub re-export makes every
// constructor ambient in files that say nothing about contracts.
//
// Nothing here touches the operating system: `shape.mo` is pure structural
// data, `contract.mo` adds canonical text and a `sha256` digest.
pub use lib::shape {
    TypeShape, TypeShape.render, TypeShape.eq,
    SymSig, SymSig.render, SymSig.lt, SymSig.eq,
}

pub use lib::contract {
    Contract, Contract.render, Contract.source_text, Contract.digest, Contract.compare,
    Contract.agrees, Contract.explain, Contract.sorted, Contract.export_lines,
    Assumptions, Identity, Identity.digest,
    ContractMismatch, ContractMismatch.show,
    abi_version, contract_header, contract_version,
}
