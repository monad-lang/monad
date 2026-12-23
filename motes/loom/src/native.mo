/// `NativePlugin` -- a LOADED shared object mounted as a `loom::Plugin`.
///
/// The gap this closes, stated plainly: a `loom::Plugin` is a Monad value
/// (`mount : Unit -> Strand Pending Active Unit`), so a `.so` can never
/// literally BE one -- a Monad function value cannot be marshalled across a
/// `dlopen` boundary, and manufacturing one from an address is the
/// primitive `AGENTS.md` forbids. What a shared object CAN offer is a C
/// entry point, so this module is the adapter: it loads the object, runs a
/// small versioned handshake, and builds a `Plugin` whose `mount` keeps the
/// library mapped and whose disposer closes it.
///
/// The handshake, following `plans/implementations/pure-libdl.md`'s five
/// compatibility conditions in the part this layer can enforce:
///
///   1. `monad_plugin_abi_v1` returns the ABI integer. Read FIRST, so a
///      plugin built for another generation is refused before its name is
///      resolved or any of its code runs.
///   2. `monad_plugin_name` returns the plugin's name as a C string, which
///      `CString.read` copies (the plugin owns it).
///   3. Work is reached as `monad_plugin_<slot>`, one `Dl.call*` per slot.
///      There is no function-pointer table: Monad cannot read one out of
///      foreign memory, and one `dlsym` per slot is the honest alternative.
///
/// WHAT IS NOT CHECKED: the plugin's own correctness, and whether it is
/// safe to run. A loaded object has the host's address space; the ABI
/// integer proves PROVENANCE, not safety. `plans/implementations/abi-contract.md`'s
/// Known Limitations says the same at length, and it is repeated here
/// because "loaded and ABI-checked" reads like more than it is.
///
/// WHY THE HANDLE IS THREADED THROUGH EVERY LOOKUP: `Library` is affine and
/// not `Copy`, so a handle cannot be passed to two ordinary parameters.
/// `Dl.symbol` therefore consumes the owner and returns it on both paths,
/// and each step of the handshake passes the handle it got back to the next
/// step -- the owning `Library` is closed exactly once, by the disposer.
///
/// Compiled backend only: `std::dl` is (the Rust host has no `dlopen`).
use std::dl {Dl.load, Dl.close, Dl.symbol, Dl.call0_i, Dl.call0_s, Library, DlSym, DlError}
use std::cstring {CString.read}
use loom::disposer {Disposer}
use loom::strand {Strand, Active, Pending, StrandRun}
use loom::loader {Plugin}

/// The ABI generation this host speaks. A plugin reporting a different
/// integer is refused at `load`. `pure-libdl.md` is explicit that the
/// number is RECORDED rather than frozen, so bumping it is a compatibility
/// break by construction.
pub def native_abi_version : I64 := 1

/// The symbol a plugin must export to state its ABI generation.
pub def abi_symbol : String := "monad_plugin_abi_v1"

/// The symbol a plugin must export to state its own name.
pub def name_symbol : String := "monad_plugin_name"

/// The symbol prefix a work slot is looked up under.
pub def slot_prefix : String := "monad_plugin_"

/// Why a plugin was refused. Every case is a VALUE -- a plugin manager that
/// dies on a bad plugin is worse than one that names it.
pub type MountError {
    /// `dlopen` or `dlsym` failed; `text` is libdl's own message.
    load_failed (text : String),
    /// The object loaded but reports a different `monad_plugin_abi_v1`.
    abi_mismatch (want : I64) (got : I64),
    /// The object loaded but does not export `monad_plugin_name`.
    missing_name,
}

pub def MountError.show (e : MountError) : String :=
    match e {
        MountError.load_failed text => String.concat "cannot load plugin: " text,
        MountError.abi_mismatch want got =>
            String.concat "plugin ABI " (String.concat (I64.to_string got)
                (String.concat " != host " (I64.to_string want))),
        MountError.missing_name => "plugin exports no monad_plugin_name",
    }

/// A plugin that passed the handshake. `lib` is the owning handle; it is
/// affine, so this value is used once (`as_plugin`), and that is the only
/// route to the close.
pub struct NativePlugin {
    name : String,
    abi : I64,
    lib : Library,
}

pub def NativePlugin.plugin_name (p : NativePlugin) : String := p.name

/// Load the object at `path` and run the handshake: ABI first, name
/// second, nothing else. The handle is closed on every failure path, so a
/// refused plugin leaves nothing mapped.
pub def NativePlugin.load (path : String) : IO (Result MountError NativePlugin) := do {
    let loaded <- Dl.load path;
    match loaded {
        Result.err e => IO.pure (Result.err (MountError.load_failed (DlError.show e))),
        Result.ok lib => NativePlugin.handshake lib,
    }
}

def NativePlugin.handshake (lib : Library) : IO (Result MountError NativePlugin) := do {
    // `lib` is the OWNER and stays one for the whole handshake: `Dl.symbol`
    // returns the handle it was given, and each branch threads that return
    // into the close or the next lookup rather than reaching for a moved
    // original.
    let looked <- Dl.symbol lib abi_symbol;
    match looked {
        Pair.pair abi_sym lib2 =>
            match abi_sym {
                Result.err e => do {
                    let _ <- Dl.close lib2;
                    IO.pure (Result.err (MountError.load_failed (DlError.show e)))
                },
                Result.ok f => do {
                    let abi <- Dl.call0_i f;
                    if Bool.not (I64.beq abi native_abi_version)
                    then do {
                        let _ <- Dl.close lib2;
                        let err : MountError := MountError.abi_mismatch native_abi_version abi;
                        IO.pure (Result.err err)
                    } else NativePlugin.read_name lib2 abi
                },
            },
    }
}

/// The name comes from `monad_plugin_name`, a `char*` the PLUGIN owns, so
/// it is copied -- `Dl.call0_s` hands back the pointer and `CString.read`
/// copies it. Keeping the pointer would leave the name dangling the moment
/// the library closed.
def NativePlugin.read_name (lib : Library) (abi : I64) : IO (Result MountError NativePlugin) := do {
    let looked <- Dl.symbol lib name_symbol;
    match looked {
        Pair.pair name_sym lib2 =>
            match name_sym {
                Result.err _ => do {
                    let _ <- Dl.close lib2;
                    IO.pure (Result.err MountError.missing_name)
                },
                Result.ok f => do {
                    let raw <- Dl.call0_s f;
                    let name <- CString.read raw;
                    let p : NativePlugin := { name := name, abi := abi, lib := lib2 };
                    IO.pure (Result.ok p)
                },
            },
    }
}

/// The `Plugin` a loaded object mounts as. Consumes the `NativePlugin`,
/// because the handle moves into the mount.
///
/// Nothing here calls into the plugin's slots: a slot is a `Dl.call*` the
/// CONSUMER makes through `NativePlugin.slot`, because the marshal shape is
/// the consumer's contract with the plugin and this layer must not invent
/// one.
///
/// `requires`/`provides` stay empty: the handshake reads an ABI integer and
/// a name, and a dependency list would have to travel as bytes (no symbol
/// returns one yet). An empty list is the honest answer -- "this plugin
/// declared no needs" -- not a guess at parsing text this layer never reads.
pub def NativePlugin.as_plugin (p : NativePlugin) : Plugin :=
    {
        name := p.name,
        requires := List.empty,
        provides := List.empty,
        mount := fn (_u : Unit) => NativePlugin.mount_strand p.lib,
    }

/// The mount strand: keep the library mapped, and register the CLOSE as the
/// disposer so it unwinds LIFO with every other disposer in the stack.
///
/// Hand-written rather than `Strand.bracket`, because that combinator hands
/// its value to BOTH closures (the mount returns it, the disposer receives
/// it) and an affine handle cannot be captured twice. Here the handle moves
/// into the `Disposer`'s closure exactly once.
///
/// `Strand.pending` sets `Pending -> Active`, which is what a plugin's
/// `mount` field is: the thing that MAKES the context active. The indices
/// are phantom -- `loom/src/strand.mo` says so directly, the checker does
/// not enforce the transition -- so this is a spelling choice, not a claim
/// that a transition was verified.
pub def NativePlugin.mount_strand (lib : Library) : Strand Pending Active Unit :=
    Strand.pending (fn (_u : Unit) => do {
        let d : Disposer := { run := fn (_u2 : Unit) => NativePlugin.close_lib lib };
        let out : StrandRun Unit := StrandRun.run_result Unit.unit (List.cons d List.empty);
        IO.pure out
    })

/// `Dl.close` as a disposer's `Result String Unit`, split out so the
/// closure above is one call -- a `match` written inline in the
/// `Disposer` literal is a shape the checker loses the annotation on.
def NativePlugin.close_lib (lib : Library) : IO (Result String Unit) := do {
    let r <- Dl.close lib;
    match r {
        Result.ok _ => IO.pure (Result.ok Unit.unit),
        Result.err e => IO.pure (Result.err (DlError.show e)),
    }
}

/// Look one of the plugin's work slots up, e.g. `NativePlugin.slot p
/// "answer"` for `monad_plugin_answer`. The CALLER owns the call, because
/// the marshal shape (`Dl.call0_i`, `Dl.call1_s`, ...) is its contract with
/// the plugin, not this layer's.
pub def NativePlugin.slot (p : NativePlugin) (slot : String) : IO (Result String DlSym) := do {
    // `slot` consumes the plugin, so the handle `Dl.symbol` returns is set
    // down here; a caller that still needs the library keeps its own handle
    // and looks the slot up through `Dl.symbol` directly.
    let r <- Dl.symbol p.lib (String.concat slot_prefix slot);
    match r {
        Pair.pair found _lib =>
            match found {
                Result.ok sym => IO.pure (Result.ok sym),
                Result.err e => IO.pure (Result.err (DlError.show e)),
            },
    }
}
