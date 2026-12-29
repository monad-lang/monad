// std / dl -- the dynamic loader (`plans/implementations/pure-libdl.md`,
// `plans/implementations/dynamic-loading.md`).
//
// How a Monad program loads code it was not compiled with.
//
// THE SPLIT, stated rather than assumed: `dlopen`/`dlsym`/`dlerror`/
// `dlclose` are ordinary C symbols, and `#[extern "c"]` binds any C symbol
// by name at LINK time, so all four cost no native, no `runtime.c` row and
// no compiler edit. Measured before this file existed
// (`plans/implementations/dynamic-loading.md`, 2026-12-02): open, look up,
// NULL-on-a-miss, read the error text, and close all work as four externs.
//
// What does need a native is two things the pointer type cannot do:
//
//   1. A NULL TEST. `Ptr`/`Library` are `#[opaque]`, so there is no `BEq`
//      instance and `p == Ptr.null` is a type error. `memcmp(p, q, 0)` is
//      not a substitute (it answers "equal" for ANY two pointers). Every
//      one of `dlopen`, `dlsym` and `dlerror` signals its "nothing" answer
//      with NULL, so a loader without a null test cannot be written.
//
//   2. CALLING THROUGH a symbol. A resolved symbol is an address; Monad
//      has no way to apply one, and it must not get one (`AGENTS.md`,
//      Memory Safety: no `I64 -> Ptr`, no general pointer load/store). A
//      Monad function value is also NOT a C function pointer -- it is a
//      closure object, and handing one to a C caller that expects a bare
//      code address is the measured `qsort` SIGSEGV. So the application
//      form is `Dl.call*`: one def per marshal shape, which is affordable
//      because a vtable's slots are declared in advance.
//
// NOT on `std/src/lib.mo`'s hub: this module names its own error type and
// a linear handle, and a hub re-export would make `DlError`'s
// constructors ambient in every file that says nothing about loading. Use
// `use std::dl {Dl}` -- the shape `std::cstring` and `std::sha256` use.
//
// Compiled backend only, like `std::cstring`: the Rust host ignores
// `#[extern "c"]` and has no raw addresses.
//
// macOS and Windows are deliberately absent: `-dynamiclib`/
// `-undefined dynamic_lookup` and `LoadLibrary`/`GetProcAddress` are
// separate arms (`dynamic-loading.md` Phase 1), and neither has a runner
// here. `dlopen` is the Linux story, which is the CI story.

use std::cstring {CString.read}

// ── The C surface ────────────────────────────────────────────────────

/// `RTLD_NOW`, from `<dlfcn.h>` (`RTLD_LAZY` is 1). A loader wants NOW so
/// an unresolved symbol is an error at `load` time rather than a crash at
/// the first call.
def rtld_now : I64 := 2

// The four libdl entry points. Each takes or returns a raw address, which
// is exactly what an extern is for, and each returns an OPAQUE handle
// rather than a `Ptr`: the type is what keeps an address out of reach of
// Monad code that could otherwise pass it somewhere it does not belong.
//
// `dlopen` is `RawIO` because it mutates the process's link map; `dlsym`
// is pure (it only reads the handle's symbol table); `dlerror` reads and
// clears a thread-local slot, so it is `RawIO`; `dlclose` unloads.
#[extern "c" {link_name := "dlopen"}]
priv def dl_open_raw (path : String) (flags : I64) : RawIO Library

#[extern "c" {link_name := "dlsym"}]
priv def dl_sym_raw (handle : Library) (name : String) : DlSym

#[extern "c" {link_name := "dlerror"}]
priv def dl_error_raw (_u : Unit) : RawIO Ptr

#[extern "c" {link_name := "dlclose"}]
priv def dl_close_raw (handle : Library) : RawIO I64

// ── Handles ──────────────────────────────────────────────────────────

/// A loaded shared object.
///
/// `#[opaque]` because the representation is libdl's business; values come
/// only from `Dl.load`, which is why there is no constructor to bypass the
/// load path.
///
/// Deliberately NOT `#[linear]`, and the reason is a measured constraint
/// rather than a preference. A `#[linear]` value may not be captured by a
/// CLOSURE (`linear ... is captured by a closure`), and a handle that a
/// `loom::Strand` owns must travel through a thunk -- `Strand.bracket`'s
/// mount and its disposer are both closures. Making `Library` linear made
/// `NativePlugin.as_plugin` untypable.
///
/// What is lost is small and what is kept is the part that matters. The
/// affine rule still forbids using one handle twice in a function body
/// (`Dl.close l` twice is `Library is used 2 times but is affine`), so a
/// double close inside one scope is still a type error; `#[linear]` would
/// only have extended that across a closure boundary, which is exactly the
/// boundary a plugin host must cross.
#[opaque]
pub type Library { library_witness }

/// One symbol found in a library. Not `#[linear]`: a symbol is looked up
/// once and called many times, and a vtable's slots are read in a fixed
/// order, so consuming it per call would only add ceremony.
#[opaque]
pub type DlSym { dl_sym_witness }

/// Is this handle NULL? The one null test there is (`Ptr`/`Library` are
/// `#[opaque]` with no `BEq`); see the module doc's point 1.
#[native "dl_library_is_null"]
pub def Library.is_null (lib : Library) : Bool

/// The same test for a symbol, because `dlsym` returns NULL on a miss.
#[native "dl_sym_is_null"]
pub def DlSym.is_null (s : DlSym) : Bool

// ── The capability ABI's runtime natives ─────────────────────────────
//
// These bodyless `#[native]` declarations live here rather than in
// `motes/dl` because a native is a claim on the compiler's shared runtime
// table, and only the core motes may make that claim
// (`codegen/src/validate.mo`'s `validate_native_declaration_scope`; the
// `term_ctl` move from `motes/tui` to `sys` is the standing precedent).
// The capability wrappers that call them stay in `motes/dl` beside the
// `Capabilities` struct they serve. The native NAMES are unchanged, so the
// wiring in `codegen/src/natives.mo` and the C definitions in `runtime/`
// are untouched by the move.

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
pub def cap_host_alloc_addr_raw (_u : Unit) : Ptr

/// The host's `free`. A no-op under Boehm (`monad_cap_host_free`), and present so
/// the struct is complete: a future owned allocator fills this slot without an ABI
/// change.
#[native "cap_host_free_addr"]
pub def cap_host_free_addr_raw (_u : Unit) : Ptr

/// `void *(int64_t)`: call a capability's `alloc`.
///
/// The `alloc` slot is a C function pointer, so this goes through the SAME bridge
/// shape as the DSO call surface -- an address is called, not applied, because a
/// Monad function value is a closure object (`std::dl`'s header measures the
/// difference with `qsort`).
#[native "cap_call1_i"]
pub def cap_call1_i_raw (f : Ptr) (a : I64) : RawIO I64

/// `void (void *)`: call a capability's `free`. Its result is discarded, which is
/// why this is the `_v` bridge rather than an `I64` one.
#[native "cap_call1_v"]
pub def cap_call1_v_raw (f : Ptr) (a : I64) : RawIO Unit

/// A word as a `Ptr`.
///
/// `Ptr` is `#[opaque]`, so there is no conversion to a function-pointer-shaped
/// value anywhere else -- and a C function pointer crossing a C ABI IS a word. This
/// is the one reinterpretation, which is what makes a capability address receivable
/// from a library (`fixture_alloc_through (alloc_addr : I64)` above) without a
/// second opaque type.
#[native "ptr_of_word"]
pub def ptr_of_word_raw (w : I64) : Ptr

/// A `Ptr` as a word: `Capabilities.ptr_of`'s inverse.
///
/// The pair exists because a capability slot is a C FUNCTION POINTER and the only
/// way to hand one across a C ABI is as a word. `Ptr` stays `#[opaque]` (so no
/// arithmetic is possible on it); these two are total reinterpretations and are the
/// only conversions.
#[native "word_of_ptr"]
pub def word_of_ptr_raw (p : Ptr) : I64

/// How many times the HOST's `alloc` capability has been called in this process.
///
/// The Phase 3 gate's counter, and it lives on the HOST's side of the ABI on
/// purpose: a plugin can only move it by calling the pointer it was handed, so the
/// number is evidence rather than assertion. `monad_cap_alloc_count` increments once
/// per `monad_cap_host_alloc` call.
#[native "cap_alloc_count"]
pub def cap_alloc_count_raw (_u : Unit) : I64

// ── Errors ───────────────────────────────────────────────────────────

/// What went wrong. Every operation returns this rather than panicking:
/// `dlopen` on a missing file, `dlsym` on a name the object does not
/// export, and a `dlclose` the platform refused all arrive here as values.
pub type DlError {
    /// `dlopen` could not load the path (missing, not a shared object, or
    /// an unresolved symbol under RTLD_NOW). `text` is libdl's own
    /// message, which names the path or the symbol it choked on.
    load_failed (text : String),
    /// `dlsym` found no such symbol. `text` is libdl's message; it is
    /// carried because it is the one thing that says WHY (a name that is
    /// valid but absent reads differently from one libdl rejected).
    no_symbol (name : String) (text : String),
    /// The path named nothing. Refused before `dlopen` is called, since
    /// `dlopen("")` searches the loader's path for the empty name.
    empty_path,
    /// `dlclose` failed; the library is still loaded, so this is a
    /// diagnostic rather than an unmount.
    close_failed (text : String),
}

/// One line for a diagnostic; never empty.
pub def DlError.show (e : DlError) : String :=
    match e {
        DlError.load_failed text => String.concat "cannot load: " text,
        DlError.no_symbol name text =>
            String.concat "no such symbol: " (String.concat name (String.concat ": " text)),
        DlError.empty_path => "empty library path",
        DlError.close_failed text => String.concat "cannot close: " text,
    }

// ── Loading ──────────────────────────────────────────────────────────

/// `dlopen` `path` with RTLD_NOW.
///
/// An empty path is a value, not a crash, and it is refused BEFORE the
/// call: `dlopen("")` would search the loader's configured path for the
/// empty name, which is not what a caller that forgot to set one means.
pub def Dl.load (path : String) : IO (Result DlError Library) :=
    if String.is_empty path
    then IO.pure (Result.err DlError.empty_path)
    else Dl.load_checked path

def Dl.load_checked (path : String) : IO (Result DlError Library) := do {
    let lib <- IO.mk (dl_open_raw path rtld_now);
    if Library.is_null lib
    then do {
        // `dlerror` is a one-shot slot that reading CLEARS, so it is read
        // only here, on the failure branch -- a successful load must not
        // consume a message that belongs to someone else.
        let msg <- Dl.take_error unit;
        let text <- CString.read msg;
        let e : DlError := DlError.load_failed text;
        IO.pure (Result.err e)
    } else IO.pure (Result.ok lib)
}

/// `dlerror`'s message ("" when there is none), read and cleared. The
/// `Unit` argument exists because a zero-argument `RawIO` def passed as a
/// value runs at the call site when compiled -- the thunk rule weaver's
/// trust gate was reshaped for -- so the `unit` is threaded explicitly.
def Dl.take_error (u : Unit) : IO Ptr := IO.mk (dl_error_raw u)

// ── Symbols ──────────────────────────────────────────────────────────

/// `dlsym` `name` in `lib`, threading the owner through.
///
/// The handle is consumed and returned on BOTH paths, so a missed symbol
/// never loses the only route to `Dl.close`: `dlsym` itself only reads the
/// handle, and the second use goes through a `let` alias of the same owner
/// rather than a duplicate (`Library` has no `Copy` instance -- giving it
/// one would make a double `dlclose` typable). Callers that look a symbol
/// up many times thread the returned handle into the next call; a caller
/// that is done with the library passes the handle to `Dl.close`.
///
/// A missing symbol is `Result.err`, never a NULL symbol handed back: the
/// caller cannot test the NULL one (no `BEq`), so this is the only correct
/// shape.
pub def Dl.symbol (lib : Library) (name : String) : IO (Pair (Result DlError DlSym) Library) := do {
    let handle := lib;
    let s := dl_sym_raw handle name;
    if DlSym.is_null s
    then do {
        let msg <- Dl.take_error unit;
        let text <- CString.read msg;
        let e : DlError := DlError.no_symbol name text;
        IO.pure (Pair.pair (Result.err e) handle)
    } else IO.pure (Pair.pair (Result.ok s) handle)
}

// ── Calls ────────────────────────────────────────────────────────────
//
// One def per marshal shape. The NAME carries the arity and the payload
// types, and the native behind it does the same narrowing the extern
// wrapper would: `call0_i` takes no argument and returns an `I64`,
// `call1_s` passes one `String` (`char*`) and returns an `I64`, and
// `call1_v` is a one-argument call whose result is discarded.
//
// Why not one generic `call`? Because Monad has no way to type "call this
// address with these arguments" -- a function pointer is a value of
// function type, and manufacturing one from an address is exactly the
// primitive `AGENTS.md`'s Memory Safety section forbids. Each of these is
// a declared C signature, which is the honest number of them a vtable
// needs.

// ── Calling ──────────────────────────────────────────────────────────
//
// EVERY ONE OF THESE IS `RawIO`, AND THE `.mo` WRAPPER ADDS THE `IO.mk`.
// That is AGENTS.md's "no IO-producing wrap kind" rule, and getting it wrong
// here produced a REAL crash rather than a type error: wired as
// `NativeWrapKind.raw_io_passthrough`, the codegen emits `RawIO.io raw` around
// the C call's result, so a raw `int64_t` 77 became the PAYLOAD of a `RawIO` --
// while the declaration said plain `IO I64`, whose convention is that the value
// is already a finished `IO` box. The caller then read field 0 of the integer
// 77 (`monad_get_field(i64 77, i64 0)`) and took SIGSEGV. Measured end to end:
// a zero-argument `int64_t fixture_zero(void) { return 77; }` called through
// `Dl.call0_i` crashed with `rdi = 0x4d` inside `monad_get_field`.
//
// The split below is the one `Proc.read_line` uses: the C bridge is a raw
// payload producer, and the user-facing op is a thin `IO.mk` over it.

#[native "dl_call0_i"]
priv def dl_call0_i_raw (f : DlSym) : RawIO I64

/// Call a zero-argument symbol returning a machine word.
pub def Dl.call0_i (f : DlSym) : IO I64 := IO.mk (dl_call0_i_raw f)

/// `int64_t (int64_t, int64_t)`: two word arguments. A capability slot needs an
/// ADDRESS and a size, so the one-argument bridge is not enough -- and currying
/// would pass a closure, which is the measured `qsort` SIGSEGV.
#[native "dl_call2_ii"]
priv def dl_call2_ii_raw (f : DlSym) (a : I64) (b : I64) : RawIO I64

pub def Dl.call2_ii (f : DlSym) (a : I64) (b : I64) : IO I64 := IO.mk (dl_call2_ii_raw f a b)

/// `int64_t (char*, int64_t)`: a STRING and a word.
///
/// THE TEXT CROSSES AS THE RUNTIME'S OWN STRING, which is the only way to hand a slot both
/// a buffer's bytes and a length: `Dl.call1_s` gives the text and no second word, and
/// `Dl.call2_ii` gives two words and no text. A parser call needs exactly this pair -- the
/// source and the parser cookie -- and a `char*` alone would be wrong for a buffer holding
/// a NUL.
///
/// GATED, because the pinned nightly's codegen predates it. THE RULE, measured rather
/// than inferred (it cost several experiments): the value inside `#[cfg]` is the BARE
/// feature name, while `MONAD_FEATURES` is a comma-separated list of `mote/feature` specs
/// matched against the mote DECLARING the gate. So `#[cfg {feature := "call2si"}]` here is
/// enabled by `MONAD_FEATURES="std/call2si"`, and the same gate in `motes/dl` by
/// `...,dl/call2si`. A bare `MONAD_FEATURES="call2si"` matches NOTHING -- a spec without a
/// `/` is dropped -- which is the trap that made this look broken.
///
/// Delete the gate, `std/mote.toml`'s `call2si` entry and `bootstrap/next-features.txt`'s
/// line once a nightly carries the native.
#[native "dl_call2_si"]
#[cfg {feature := "call2si"}]
priv def dl_call2_si_raw (f : DlSym) (a : String) (b : I64) : RawIO I64

#[cfg {feature := "call2si"}]
pub def Dl.call2_si (f : DlSym) (a : String) (b : I64) : IO I64 := IO.mk (dl_call2_si_raw f a b)

#[native "dl_call0_s"]
priv def dl_call0_s_raw (f : DlSym) : RawIO Ptr

/// Call a zero-argument symbol returning a C string (`char*`), as a `Ptr` so
/// `CString.read` can copy it into an owned `String`.
///
/// A separate operation from `call0_i` rather than a cast at the call site: the
/// returned pointer is FOREIGN-owned, and the only honest way to turn one into a
/// Monad `String` is the copy `CString.read` performs. Returning `I64` here and
/// reinterpreting it would hand the caller an address, which is the primitive
/// AGENTS.md forbids.
pub def Dl.call0_s (f : DlSym) : IO Ptr := IO.mk (dl_call0_s_raw f)

#[native "dl_call1_i"]
priv def dl_call1_i_raw (f : DlSym) (a : I64) : RawIO I64

/// Call a one-argument symbol with a machine word, returning a word.
pub def Dl.call1_i (f : DlSym) (a : I64) : IO I64 := IO.mk (dl_call1_i_raw f a)

#[native "dl_call1_s"]
priv def dl_call1_s_raw (f : DlSym) (a : String) : RawIO I64

/// Call a one-argument symbol with a C string (`char*`), returning a word.
pub def Dl.call1_s (f : DlSym) (a : String) : IO I64 := IO.mk (dl_call1_s_raw f a)

#[native "dl_call1_v"]
priv def dl_call1_v_raw (f : DlSym) (a : I64) : RawIO Unit

/// Call a one-argument symbol for its effect, discarding the result.
pub def Dl.call1_v (f : DlSym) (a : I64) : IO Unit := IO.mk (dl_call1_v_raw f a)

#[native "dl_call1_sv"]
priv def dl_call1_sv_raw (f : DlSym) (a : String) : RawIO Unit

/// Call a one-argument symbol with a C string for its effect.
pub def Dl.call1_sv (f : DlSym) (a : String) : IO Unit := IO.mk (dl_call1_sv_raw f a)

#[native "dl_call0_v"]
priv def dl_call0_v_raw (f : DlSym) : RawIO Unit

/// Call a zero-argument symbol for its effect.
pub def Dl.call0_v (f : DlSym) : IO Unit := IO.mk (dl_call0_v_raw f)

// ── Unloading ────────────────────────────────────────────────────────

/// `dlclose` `lib`. Consumes the linear handle, so a double close is a
/// type error rather than a use-after-free.
///
/// A plugin host must not call this while anything is still inside a
/// symbol it resolved (`dynamic-loading.md` Phase 3: quiescence). That is
/// the caller's protocol, not this def's: libdl cannot see a Monad fiber.
pub def Dl.close (lib : Library) : IO (Result DlError Unit) := do {
    let rc <- IO.mk (dl_close_raw lib);
    if I64.beq rc 0
    then IO.pure (Result.ok Unit.unit)
    else do {
        let msg <- Dl.take_error unit;
        let text <- CString.read msg;
        let e : DlError := DlError.close_failed text;
        IO.pure (Result.err e)
    }
}
