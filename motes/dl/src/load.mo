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
    Contract.explain, ContractMismatch, ContractMismatch.show,
}
use contract::parse {Contract.parse, ContractError, ContractError.show}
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

// ─── Reaching the capability functions ───────────────────────────────────

/// The HOST's own `alloc`, as an address to put in `Capabilities.alloc`.
///
/// The native is `monad_cap_host_alloc_addr`, which is `&monad_cap_host_alloc` in
/// C, and that address is the same `alloc_constructor` the host's generated code
/// calls -- which is what makes "the plugin allocated from the host" a measurable
/// claim rather than a hope: a plugin whose `alloc` came from its own runtime
/// would call a DIFFERENT function.
///
/// The ADDRESS and not a call, and that was a measured bug: written as
/// `:= cap_host_alloc_raw Unit.unit` the def CALLS the allocator and evaluates to
/// a heap word, so the capability slot held garbage and the plugin jumped through
/// it (`GC: Failed to expand heap by 1032019095608 KiB`). Taking a function's
/// address is something only the C side can express, so the native does it.
#[native "cap_host_alloc_addr"]
priv def cap_host_alloc_addr_raw (_u : Unit) : Ptr

pub def Capabilities.host_alloc : Ptr := cap_host_alloc_addr_raw Unit.unit

/// The host's `free`. A no-op under Boehm (`monad_cap_host_free`), and present so
/// the struct is complete: a future owned allocator fills this slot without an ABI
/// change.
#[native "cap_host_free_addr"]
priv def cap_host_free_addr_raw (_u : Unit) : Ptr

pub def Capabilities.host_free : Ptr := cap_host_free_addr_raw Unit.unit

/// A host's `Capabilities` value: its own `alloc`/`free` and a log sink of the
/// caller's choosing.
///
/// `log` is a `Ptr` rather than a `String -> IO Unit`, and that is the honest
/// line the plan draws: a Monad lambda is a closure object, so it can NOT cross.
/// A caller with no sink yet passes `Ptr.null` and the plugin must not call it --
/// which is what the contract records, not what the type enforces.
pub def Capabilities.host_with_log (log : Ptr) : Capabilities :=
    let c : Capabilities := {
        alloc := Capabilities.host_alloc,
        free := Capabilities.host_free,
        log := log,
    } in c

/// A host's `Capabilities` with no log sink.
pub def Capabilities.host : Capabilities := Capabilities.host_with_log Ptr.null

/// `void *(int64_t)`: call a capability's `alloc`.
///
/// The `alloc` slot is a C function pointer, so this goes through the SAME bridge
/// shape as the DSO call surface -- an address is called, not applied, because a
/// Monad function value is a closure object (`std::dl`'s header measures the
/// difference with `qsort`).
#[native "cap_call1_i"]
priv def cap_call1_i_raw (f : Ptr) (a : I64) : RawIO I64

pub def Capabilities.alloc_call (c : Capabilities) (bytes : I64) : IO I64 :=
    IO.mk (cap_call1_i_raw c.alloc bytes)

/// `void (void *)`: call a capability's `free`. Its result is discarded, which is
/// why this is the `_v` bridge rather than an `I64` one.
#[native "cap_call1_v"]
priv def cap_call1_v_raw (f : Ptr) (a : I64) : RawIO Unit

pub def Capabilities.free_call (c : Capabilities) (p : I64) : IO Unit :=
    IO.mk (cap_call1_v_raw c.free p)

/// A word as a `Ptr`.
///
/// `Ptr` is `#[opaque]`, so there is no conversion to a function-pointer-shaped
/// value anywhere else -- and a C function pointer crossing a C ABI IS a word. This
/// is the one reinterpretation, which is what makes a capability address receivable
/// from a library (`fixture_alloc_through (alloc_addr : I64)` above) without a
/// second opaque type.
#[native "ptr_of_word"]
priv def ptr_of_word_raw (w : I64) : Ptr

pub def Capabilities.ptr_of (w : I64) : Ptr := ptr_of_word_raw w

/// A `Ptr` as a word: `Capabilities.ptr_of`'s inverse.
///
/// The pair exists because a capability slot is a C FUNCTION POINTER and the only
/// way to hand one across a C ABI is as a word. `Ptr` stays `#[opaque]` (so no
/// arithmetic is possible on it); these two are total reinterpretations and are the
/// only conversions.
#[native "word_of_ptr"]
priv def word_of_ptr_raw (p : Ptr) : I64

pub def Capabilities.word_of (p : Ptr) : I64 := word_of_ptr_raw p

/// How many times the HOST's `alloc` capability has been called in this process.
///
/// The Phase 3 gate's counter, and it lives on the HOST's side of the ABI on
/// purpose: a plugin can only move it by calling the pointer it was handed, so the
/// number is evidence rather than assertion. `monad_cap_alloc_count` increments once
/// per `monad_cap_host_alloc` call.
#[native "cap_alloc_count"]
priv def cap_alloc_count_raw (_u : Unit) : I64

pub def Capabilities.alloc_count : I64 := cap_alloc_count_raw Unit.unit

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
    /// The caller's expectation as a VALUE, so a per-symbol check can reuse the
    /// qualified spelling the contract records (`module::name`) rather than the
    /// plain `dlsym` name it is handed.
    expected_contract : Contract,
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
///
/// The reported text is PARSED and compared field by field when it parses, so a
/// refusal names the first differing fact rather than two digests. A text the
/// parser cannot read is still refused -- but with the parser's own diagnostic,
/// which is the honest report for a library whose entry point returned something
/// that is not a contract at all.
///
/// The round-trip check is still what decides ACCEPTANCE: `text_agrees` compares
/// the rendered forms, so a text that merely parses to an equal-shaped contract
/// while spelling it differently is refused. That is deliberate and unchanged --
/// see `text_agrees`' own comment.
def Dl.compare_contract (lib : Library) (expected : Contract) (text : String)
    : IO (Result MountError Contracted) := do {
    let ok := Dl.text_agrees expected text;
    if ok
    then do {
        let c : Contracted := {
            lib := lib,
            expected_contract := expected,
            expected_text := Contract.render expected,
            expected_exports := Contract.export_lines expected,
            actual_text := text,
        };
        IO.pure (Result.ok c)
    } else do {
        let _ <- Dl.close lib;
        let err : MountError := MountError.contract_mismatch (Dl.explain_contract expected text);
        IO.pure (Result.err err)
    }
}

/// The mismatch lines for a refusal.
///
/// TWO answers, because the reported side is either readable or it is not:
///
///   * it PARSES, so both sides are `Contract` values and `Contract.compare` runs.
///     The refusal then names every differing fact (`export signature
///     fixture_double: want fn(i64)->i64, got fn()->i64`), which is the diagnostic
///     `abi-contract.md` Phase 4 promised and the reason `motes/contract/src/parse.mo`
///     exists.
///   * it does NOT parse -- the DSO's entry point returned something that is not a
///     contract. Inventing a field-level delta for that would be a fiction, so the
///     report is the parser's own diagnostic plus the digest and the raw text.
///
/// Note that a text which parses to a DIFFERENT-SHAPED contract still gets the
/// field-level report even though it may also merely be spelled differently: the
/// acceptance decision is `text_agrees`'s byte comparison (see its own comment), so
/// this def only ever explains a refusal that has already been made.
def Dl.explain_contract (expected : Contract) (actual : String) : List String :=
    match Contract.parse actual {
        Result.err e => Dl.explain_text expected actual (ContractError.show e),
        Result.ok got => Dl.explain_parsed expected got,
    }

/// The per-field delta, when the reported text parsed.
///
/// `Contract.compare` reports EVERY difference and `abi_version` alone; the list is
/// prefixed with one line naming what was being compared, so a caller reading only
/// the first line still knows which question was answered.
#[partial]
def Dl.explain_parsed (expected : Contract) (got : Contract) : List String :=
    List.cons
        ("the library's " ++ contract_symbol ++ " describes a different interface")
        (Contract.explain expected got)

/// The unparseable case: the digest plus the raw text plus the parser's reason.
///
/// `Contract.digest expected` rather than the text, because the text is what the
/// LIBRARY should have produced and printing it back would be one long line in a
/// refusal; the parser's message already names the offending line.
def Dl.explain_text (expected : Contract) (actual : String) (why : String) : List String :=
    [
        "the library records something other than a " ++ contract_symbol ++ " contract (" ++ why ++ ")",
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
///
/// The expectation's `qualified` half comes from the CONTRACT, not from the name
/// the caller passed, and that is the whole point: `dlsym` takes the PLAIN name
/// while codegen emits every def under `module::name`, so a `SymSig` built as
/// `contract_sig name name shape` describes a symbol that has no qualified part at
/// all. Measured 2026-12-12 against a real Monad cdylib: the mount agreed and then
/// every lookup was refused, because the library's contract says
/// `fixture_double fixture_lib::fixture_double i64 -> i64` and the check looked for
/// `fixture_double fixture_double i64 -> i64`.
///
/// `qualified_of_contract` finds the recorded line for `name` and reuses its
/// qualified spelling. A name the contract does not record is refused with the
/// shape comparison anyway (the empty qualified half simply cannot match), which is
/// the honest answer: the caller's expected interface does not describe this symbol.
def Dl.make_sym (c : Contracted) (sym : DlSym) (name : String) (shape : Marshal)
    : IO (Result LookupError (Sym A)) := do {
    let want : SymSig := contract_sig name (Dl.qualified_of_contract c name) shape;
    let ok := Dl.contract_covers c want;
    if ok
    then do {
        let s : Sym A := Sym.sym sym shape;
        IO.pure (Result.ok s)
    } else do {
        Dl.refuse_shape name want
    }
}

/// The QUALIFIED symbol the expected contract records for `plain`, or `plain`
/// itself when it records none.
///
/// The fallback is the caller's own spelling rather than the empty string, so a
/// refusal message quotes something a reader can act on (`fixture_double
/// fixture_double i64 -> i64` says the contract has no qualified form) instead of a
/// trailing space.
def Dl.qualified_of_contract (c : Contracted) (plain : String) : String :=
    qualified_from plain (find_qualified plain c.expected_contract.exports)

/// `found`, or `plain` when the contract records no qualified form.
///
/// Split out so the `match` is on a PARAMETER: a `match` on a call result is the
/// shape the compiled backend rejects (`cannot resolve `{ .. }`), while `monad
/// check` accepts it.
#[partial]
def qualified_from (plain : String) (found : Option String) : String :=
    match found {
        Option.none => plain,
        Option.some q => q,
    }

/// `plain`'s qualified spelling in `sigs`.
#[partial]
def find_qualified (plain : String) (sigs : List SymSig) : Option String := match sigs {
    List.empty => Option.none,
    List.cons s rest =>
        if String.beq s.plain plain then Option.some s.qualified else find_qualified plain rest,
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
