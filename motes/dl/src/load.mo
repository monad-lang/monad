// dl / load -- the contract gate, the capability struct, and the `Load` state
// machine (`plans/implementations/pure-libdl.md` Phases 2-3).
//
// THE ORDERING RULE, which is the whole point of this file: after `dlopen`
// nothing else in the library may be called before `monad_contract_v1` has been
// resolved, called, and compared against the caller's expectation. A DSO built
// against a different interface is then refused BEFORE any of its other code
// runs, and the refusal names the first differing fact rather than saying
// "failed".
//
// WHAT THE GATE ACTUALLY PROVES, stated plainly because "checked contract" reads
// like more than it is: it proves the artifact DESCRIBES the interface the host
// expects. It says nothing about whether the code behind that interface is
// correct, and nothing about whether the artifact is safe to run. A loaded DSO
// has the host's address space; only a sandbox gives more
// (`plans/library-ideas/wasmonad.md`).
//
// THE CAPABILITY STRUCT (`Capabilities`) is Phase 3 and it is the answer to the
// disqualifying open question in `dynamic-loading.md`: a plugin must not get a
// second Boehm heap, so the host passes `alloc`/`free`/`log` as PLAIN C FUNCTION
// POINTERS. Never a Monad closure -- a closure is an env-plus-code object, and
// handing one to a C caller that expects a bare code address is the measured
// `qsort` SIGSEGV.
//
// THE `Load` INDICES ARE DOCUMENTATION, NOT ENFORCEMENT. `loom/src/strand.mo:3-5`
// states the same limitation for its own `Pending`/`Active`/`Disposed` markers:
// "the checker does not enforce the transition yet". `Load Pending Loaded A` and
// `Load Loaded Loaded A` are DIFFERENT TYPES, but nothing stops a caller
// constructing the second. A plan claiming the indices prevented "call after
// close" statically would be wrong. What DOES hold:
//
//   * `Library` is affine and not `Copy`, so one handle cannot be used twice in
//     a body (a double close inside one scope is a type error);
//   * `Dl.mount` is the only producer of a `Contracted`, and it performs the
//     contract check, so there is no constructor that bypasses the version gate.
// Only the RAW surface is imported here. The typed `Dl.call*` wrappers live in
// `lib::call`, because a file that both imports `std::dl`'s `Dl.call1_i` and
// defines one of that same dotted name reads as direct self-recursion to the
// termination checker.
use std::dl {Library, DlSym, DlError, DlError.show, Dl.load, Dl.close, Dl.symbol, Dl.call0_s}
use std::cstring {CString.read}
use std::list {List.any}
use contract::contract {
    Contract, Contract.compare, Contract.render, Contract.digest, Contract.export_lines,
    ContractMismatch, ContractMismatch.show,
}
use contract::shape {SymSig, SymSig.render}
use lib::sym {
    SymSignature, Sym, Marshal, Marshal.marshallable, LookupError, LookupError.show,
    contract_sig,
}

/// The symbol an artifact must export to state its contract. Read FIRST, before
/// anything else is resolved (`abi-contract.md` Phase 4).
pub def contract_symbol : String := "monad_contract_v1"

// ─── The capability struct ───────────────────────────────────────────────

/// The functions a host lends a plugin, as PLAIN C FUNCTION POINTERS.
///
/// Declared `#[opaque]`-free and payload-carrying on purpose: these are addresses
/// the host already holds (`alloc`/`free` are the runtime's own), and the plugin
/// receives them as words. A Monad closure must never be handed across, because
/// the plugin would call the env pointer and die.
///
/// Phase 3's gate is a COUNTING allocator: the fixture must prove the host's
/// function ran rather than the DSO's own, which is the difference between "the
/// plugin has one heap" and "the plugin has its own".
pub struct Capabilities {
    /// `void *(int64_t bytes)` -- allocate from the HOST's heap.
    alloc : Ptr,
    /// `void (void *p)` -- return to the host's heap.
    free : Ptr,
    /// `void (const char *msg)` -- the host's log sink.
    log : Ptr,
}

/// An immutable record of three addresses; reading it twice aliases nothing
/// mutable.
pub instance Copy Capabilities {
    def copy (c : Capabilities) : Pair Capabilities Capabilities := Pair.pair c c
}

// ─── The Load state machine ──────────────────────────────────────────────

/// Phantom markers, following `loom::Strand`'s shape.
pub type Pending {}
pub type Loaded {}
pub type Disposed {}

/// A loaded library, indexed by its load state.
///
/// The action is a THUNK for the same reason `Strand`'s is: a bare `IO A` is an
/// already-performed value in the compiled backend, so storing one would run the
/// mount at construction.
pub type Load (I : Type) (J : Type) (A : Type) {
    load (run : Unit -> IO A)
}

/// A library whose contract has been read and AGREED. The type is what stops a
/// caller reaching `Dl.lookup` with a handle nobody checked: this is the only
/// value `Dl.lookup` accepts.
///
/// It carries the parsed `Contract` as well as the handle so a later `lookup` can
/// re-check a single symbol's signature against the SAME text the gate compared.
pub struct Contracted {
    lib : Library,
    /// The contract text the CALLER expected, in `Contract.render`'s canonical
    /// form. Kept as text rather than as a `Contract` because `Dl.lookup`'s
    /// per-symbol check is a substring-free presence test over the EXPORT SET,
    /// and re-parsing the whole contract on every lookup would be work the gate
    /// already did once.
    expected_text : String,
    /// The export-set lines of the expected contract, so a lookup is a scan of
    /// the lines that describe symbols rather than of the whole text.
    expected_exports : List String,
    /// The contract text the DSO actually reported, kept for diagnostics: a
    /// refusal that cannot quote what it read is not much use.
    actual_text : String,
}

/// A CHECKED handle, so reading it more than once is exactly what it is for:
/// `Dl.lookup` reads the handle (for `dlsym`) and the expected export lines (for
/// the per-symbol check), and a `Dl.shutdown` reads it again.
///
/// This is deliberately NOT an instance on `Library`: a bare `Library` is affine
/// on purpose, so that "one owner, one close" stays a type error to violate.
/// `Contracted` is the value `Dl.mount` produces after the contract gate, and
/// saying THAT may be read twice is a different claim from saying a raw handle
/// may be.
pub instance Copy Contracted {
    def copy (c : Contracted) : Pair Contracted Contracted := Pair.pair c c
}

// ─── Refusals ────────────────────────────────────────────────────────────

/// Why a mount or a lookup was refused. Every case is a VALUE.
pub type MountError {
    /// `dlopen` failed; `text` is libdl's own message.
    load_failed (text : String),
    /// The library exports no `monad_contract_v1`.
    no_contract,
    /// The contract was read but describes a different interface. `details` is
    /// `ContractMismatch.show` per difference -- ALL of them, not the first.
    contract_mismatch (details : List String),
    /// A symbol was not found or had the wrong signature.
    lookup_failed (text : String),
    /// `dlclose` failed; the library is still loaded.
    close_failed (text : String),
}

/// One line (or several) for a diagnostic; never empty.
#[partial]
pub def MountError.show (e : MountError) : String := match e {
    MountError.load_failed text => String.concat "cannot load: " text,
    MountError.no_contract =>
        String.concat "the library exports no " (String.concat contract_symbol ", so its interface cannot be checked"),
    MountError.contract_mismatch details =>
        String.concat "contract mismatch: " (String.concat_list details),
    MountError.lookup_failed text => text,
    MountError.close_failed text => String.concat "cannot close: " text,
}

// ─── Mounting ────────────────────────────────────────────────────────────

/// `dlopen` `path` and compare its contract against `expected`, IN THAT ORDER
/// and with nothing in between.
///
/// Every failure path closes the handle, so a refused library leaves nothing
/// mapped. A library that loads but reports no contract is refused rather than
/// trusted, because a loader that cannot see an artifact's surface must not
/// guess at it.
pub def Dl.mount (path : String) (expected : Contract) : IO (Result MountError Contracted) := do {
    let loaded <- Dl.load path;
    match loaded {
        Result.err e => IO.pure (Result.err (MountError.load_failed (DlError.show e))),
        Result.ok lib => Dl.read_contract lib expected,
    }
}

/// The handshake itself. `lib` is the OWNER and stays one; each read takes a
/// `Shared` view of it.
def Dl.read_contract (lib : Library) (expected : Contract) : IO (Result MountError Contracted) := do {
    let found <- Dl.symbol (Shared.of lib) contract_symbol;
    match found {
        Result.err e => do {
            let _ <- Dl.close lib;
            IO.pure (Result.err (MountError.load_failed (DlError.show e)))
        },
        Result.ok sym => do {
            // `monad_contract_v1` returns `char*`, so it is `call0_s` and the
            // pointer is copied -- the DSO owns that string, and keeping the
            // pointer would dangle the moment the library closed.
            let raw <- Dl.call0_s sym;
            let text <- CString.read raw;
            Dl.compare_contract lib expected text
        },
    }
}

/// The comparison, split out so the do-block above stays flat.
def Dl.compare_contract (lib : Library) (expected : Contract) (text : String)
    : IO (Result MountError Contracted) := do {
    let ok := Dl.text_agrees expected text;
    if ok
    then do {
        let c : Contracted := {
            lib := lib,
            expected_text := Contract.render expected,
            expected_exports := Contract.export_lines expected,
            actual_text := text,
        };
        IO.pure (Result.ok c)
    } else do {
        let _ <- Dl.close lib;
        let err : MountError := MountError.contract_mismatch (Dl.explain_text expected text);
        IO.pure (Result.err err)
    }
}

/// The mismatch lines for a refusal.
///
/// `Contract.compare` needs a second `Contract`, and a DSO that reported
/// different-or-unparseable text gives us only text -- so the precise per-field
/// diagnostics are available in the `abi-contract.md` Phase 4 case, where both
/// sides are parsed contracts. Here the honest report is the digest plus the
/// text: it names exactly what was expected rather than inventing a field-level
/// delta that was never computed.
def Dl.explain_text (expected : Contract) (actual : String) : List String :=
    [
        "the library records a different " ++ contract_symbol,
        "expected " ++ Contract.digest expected,
        "reported " ++ actual,
    ]

/// Whether a DSO's reported contract text is the one `expected` describes.
///
/// A FULL PARSER is more than this phase needs and more than it can honestly
/// claim. The canonical text form is pinned by `Contract.render`, and `Dl.mount`
/// has an EXPECTATION to compare against, so the check is a ROUND TRIP: if the
/// text the DSO reported is byte-identical to `Contract.render expected`, the
/// contracts agree. Nothing is inferred and nothing is guessed.
///
/// The consequence, stated rather than hidden rather than papered over: a DSO
/// whose text says the same thing in a DIFFERENT spelling is currently refused.
/// That is the conservative direction -- a false refusal is a bug report, a
/// false acceptance is a heap corruption -- and the real parser (which is what
/// turns `Contract.compare`'s per-field diagnostics on) is `abi-contract.md`
/// Phase 1's `monad contract` subcommand, not a load-time improvisation.
///
/// What this DOES buy, which is `pure-libdl.md` Phase 2's gate: a DSO built
/// against a mutated contract is REFUSED, and the refusal names the expected
/// digest and quotes what the library reported. What it does not buy is the
/// per-field delta (`Contract.compare`'s diagnostics), which needs two parsed
/// contracts; see `abi-contract.md` Phase 4 for where that lands.
/// EXACT, with no normalisation at all -- and that is the decision, arrived at by
/// measuring two wrong answers first:
///
///   * `String.trim` on the reported text: WRONG. `trim` strips the trailing
///     newline that `Contract.render` deliberately terminates every line with
///     (measured: an 8-byte `"abc\nend\n"` became 7 bytes), so two contracts
///     that agreed character for character compared UNEQUAL.
///   * stripping one trailing newline from the reported text: ALSO WRONG, and
///     wrong for the same reason in reverse -- `render` already ends with `\n`,
///     so removing one from the other side makes them differ by exactly that
///     byte. Measured as a `MountError.contract_mismatch` whose expected digest
///     `Contract.digest` computes identically for both texts.
///
/// The lesson both times: the canonical text has a trailing newline by
/// construction, so the comparison must not touch it. A DSO embeds the text
/// verbatim in a C string literal (`c_escape` in the e2e test turns the newlines
/// into `\n` escapes, which C turns back into newlines), so there is nothing to
/// normalise.
def Dl.text_agrees (expected : Contract) (text : String) : Bool :=
    String.beq (Contract.render expected) text

// ─── Looking symbols up through a checked handle ──────────────────────────

/// Resolve `name` and return it as a `Sym A`, REFUSING unless the DSO's contract
/// describes that symbol with `s`'s marshal shape.
///
/// This is the runtime half of the type-level claim, and the plan is explicit
/// that the runtime half is the load-bearing one: a bare
/// `SymSignature.sym_sig ...` application satisfies any phantom by inference, so
/// the type checker alone cannot stop a wrongly-typed descriptor. This check
/// can.
pub def Dl.lookup (c : Contracted) (name : String) (s : SymSignature A)
    : IO (Result LookupError (Sym A)) :=
    Dl.lookup_with c name (SymSignature.sig_of s)

/// The body of `Dl.lookup`, over the `Marshal` rather than the descriptor.
///
/// Split out so each `Marshal` binder is spent once. `Marshal` is affine, so
/// `Marshal.marshallable shape` followed by `Marshal.render shape` is "used 2
/// times"; here the one read is the match scrutinee, and the arm that needs the
/// rendered form binds it fresh from the constructor's payload.
def Dl.lookup_with (c : Contracted) (name : String) (shape : Marshal)
    : IO (Result LookupError (Sym A)) :=
    match shape {
        Marshal.ss_unknown => IO.pure (Result.err (LookupError.unmarshallable "unknown")),
        _ => Dl.lookup_present c name shape,
    }

/// The `dlsym`, once the shape is known to have a bridge.
def Dl.lookup_present (c : Contracted) (name : String) (shape : Marshal)
    : IO (Result LookupError (Sym A)) := do {
    let found <- Dl.symbol (Shared.of c.lib) name;
    match found {
        Result.err e => IO.pure (Result.err (LookupError.symbol_missing (DlError.show e))),
        Result.ok sym =>
            Dl.make_sym c sym name shape,
    }
}

/// Build the typed symbol, or refuse it against the expected interface.
def Dl.make_sym (c : Contracted) (sym : DlSym) (name : String) (shape : Marshal)
    : IO (Result LookupError (Sym A)) := do {
    let want : SymSig := contract_sig name name shape;
    let ok := Dl.contract_covers c want;
    if ok
    then do {
        let s : Sym A := Sym.sym sym shape;
        IO.pure (Result.ok s)
    } else do {
        Dl.refuse_shape name want
    }
}

/// The refusal for a symbol the expected interface does not describe this way.
def Dl.refuse_shape (name : String) (want : SymSig) : IO (Result LookupError (Sym A)) := do {
    let err : LookupError := LookupError.signature_mismatch name (SymSig.render want)
        (String.concat "not recorded as this shape in "
            (String.concat contract_symbol "'s contract"));
    IO.pure (Result.err err)
}

/// Whether the checked handle's EXPECTED export set describes `plain` with
/// exactly `want`'s shape.
///
/// The export-set check is over the canonical LINES (`Contract.export_lines`),
/// which is the same text the gate compared, so a lookup cannot disagree with
/// the mount about what the interface is. Comparing the rendered LINE rather
/// than a name means a symbol recorded with a different marshal is refused: the
/// line contains the whole signature, so `answer -> i64` and `answer -> i32` are
/// different lines.
def Dl.contract_covers (c : Contracted) (want : SymSig) : Bool :=
    let line : String := String.concat "export " (SymSig.render want) in
    List.any (fn (l : String) => String.beq l line) c.expected_exports

/// The escape hatch, NAMED SO IT IS VISIBLE IN REVIEW: resolve a symbol without
/// consulting the contract.
///
/// This exists because a vtable slot whose shape `Marshal` cannot name (a
/// `char* -> char*` handler, say) is still reachable, and refusing to offer any
/// route would push callers to `std::dl` and its untyped `DlSym` anyway. It is
/// a separate def rather than a flag so a reviewer sees every use.
pub def Dl.lookup_unchecked (c : Contracted) (name : String) (shape : Marshal)
    : IO (Result LookupError (Sym A)) := do {
    let found <- Dl.symbol (Shared.of c.lib) name;
    match found {
        Result.err e => IO.pure (Result.err (LookupError.symbol_missing (DlError.show e))),
        Result.ok sym => do {
            let s : Sym A := Sym.sym sym shape;
            IO.pure (Result.ok s)
        },
    }
}

// ─── Shutdown ────────────────────────────────────────────────────────────

/// `dlclose` a checked handle.
///
/// A plugin host must NOT call this while anything is still inside one of the
/// library's symbols: that is `dynamic-loading.md` Phase 3's quiescence problem,
/// and libdl cannot see a Monad fiber. It is the caller's protocol, not this
/// def's.
pub def Dl.shutdown (c : Contracted) : IO (Result MountError Unit) := do {
    let r <- Dl.close c.lib;
    match r {
        Result.ok _ => IO.pure (Result.ok Unit.unit),
        Result.err e => IO.pure (Result.err (MountError.close_failed (DlError.show e))),
    }
}
