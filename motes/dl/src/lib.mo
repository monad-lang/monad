// The `dl` mote's library root -- bare `use dl` resolves here.
//
// The typed loader layer (`plans/implementations/pure-libdl.md`), above `std`:
// `std::dl` owns the `#[extern "c"]` surface (dlopen/dlsym/dlerror/dlclose, the
// opaque `Library`/`DlSym` handles, the six raw call bridges) and knows nothing
// about signatures. This mote is where a symbol gets a TYPE.
//
// Name the module rather than expecting a flattened hub -- `motes/loom/src/lib.mo`'s
// rule. The surface lives in:
//
//   sym.mo    `SymSignature A`, `Sym A`, `Marshal`, the `Signature.*`
//             descriptors, `LookupError`
//   load.mo   the contract gate (`Dl.mount`/`Dl.lookup`), `Capabilities`,
//             `Load` and its phantom markers, `MountError`
//   call.mo   the typed `Dl.call*` bridges over `Shared (Sym A)`

pub use lib::sym {
    SymSignature, SymSignature.sig_of, Sym, Sym.raw_of, Sym.sig_of, Sym.agrees,
    Marshal, Marshal.render, Marshal.same, Marshal.marshallable, Marshal.shapes_of,
    Signature.unit_to_i64, Signature.unit_to_ptr, Signature.i64_to_i64,
    Signature.string_to_i64, Signature.i64_to_unit, Signature.string_to_unit,
    Signature.unit_to_unit,
    contract_sig, LookupError, LookupError.show,
}

pub use lib::load {
    Contracted, Capabilities, Load, Pending, Loaded, Disposed, MountError, MountError.show,
    contract_symbol, Dl.mount, Dl.shutdown, Dl.lookup, Dl.lookup_unchecked,
    Capabilities.host, Capabilities.host_with_log, Capabilities.host_alloc,
    Capabilities.host_free, Capabilities.alloc_call, Capabilities.free_call,
    Capabilities.ptr_of, Capabilities.word_of, Capabilities.alloc_count,
}

// Typed calls are `Sym.call*` rather than `Dl.call*`: `std::dl` already owns the
// `Dl.call*` names for the raw `DlSym`-taking bridges, and Monad has no
// overloading, so a second `Dl.call1_i` in one program scope would be the same
// declaration. See `call.mo`'s header.
pub use lib::call {
    Sym.call0_i, Sym.call0_s, Sym.call0_v,
    Sym.call1_i, Sym.call1_s, Sym.call1_v, Sym.call1_sv,
}
