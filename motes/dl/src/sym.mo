// dl / sym -- typed symbols: `SymSignature A`, `Sym A`, and `Dl.lookup`.
//
// THE PROBLEM THIS SOLVES. The naive loader API is
// `lookup : Library -> String -> IO (Result DlError DlSym)` and
// `call1_i : DlSym -> I64 -> IO I64`. Every symbol is then ONE type, so
// `Dl.call1_i` on a symbol that actually returns `char*` compiles and corrupts
// at run time. That is exactly the hazard
// `plans/implementations/named-opaque-handles.md` retires, reintroduced at the
// boundary where it costs the most.
//
// THE FIX is to index the symbol by its Monad type, so the marshal shape is a
// TYPE the checker sees:
//
//   * `SymSignature A` is a descriptor VALUE carrying the runtime signature,
//     indexed by the Monad type, so the two cannot drift apart;
//   * `Sym A` is a resolved symbol carrying the same signature;
//   * `Dl.lookup` takes a `SymSignature A` and returns a `Sym A`, so the type
//     flows from the descriptor to the symbol in one step.
//
// MEASURED, and the caveats matter as much as the guarantee (all three were
// re-verified against this tree while writing this file):
//
// 1. `struct` CANNOT take type parameters (`expected '{'` at the parenthesis),
//    so the descriptor is a one-constructor `type`, not a struct. An inductive
//    takes parameters fine.
//
// 2. The phantom IS enforced for a NAMED descriptor constant: passing
//    `Signature.str_to_i64` where `SymSignature (I64 -> I64)` is wanted is
//    `type mismatch: expected (SymSignature (I64 -> I64)), found
//    (SymSignature (String -> I64))`. Same for `Sym A` through `Dl.call*`.
//
// 3. BUT a bare constructor application satisfies any phantom BY INFERENCE:
//    `want_i (SymSignature.sym_sig Marshal.ss_str_to_i64)` type-checks, because
//    the checker simply infers the phantom to match the expected type. Nothing
//    is unsound at run time -- the value really is a `Marshal` -- but the
//    TYPE-LEVEL claim is not upheld for a raw application.
//
//    THE CONSEQUENCE, stated rather than papered over: **descriptor constants
//    are the API**, and `SymSignature.sym_sig` must not be applied at a use
//    site. That is a convention, which is precisely why **the runtime half is
//    load-bearing**: `Dl.lookup` compares the descriptor's `Marshal` against the
//    contract the DSO records, so a wrongly-typed descriptor is REFUSED before
//    the symbol is used whether or not the type checker noticed. The type is an
//    early-warning layer; the contract comparison is the guarantee.
//
// WHY `Sym A` IS NOT `#[opaque]`: a symbol is a word, and hiding it behind a
// witness buys nothing here because the `Sym` constructor is already the only
// way to make one and it is not `pub`. `DlSym` (in `std::dl`) is the opaque
// one; `Sym` is a record wrapping it.
//
// `Shared` FOR THE CALLS, which is this plan's Open question 1 answered by the
// checker: `Sym A` is not `Copy`, a vtable slot is looked up ONCE and called
// many times, and an ordinary owning parameter would consume the symbol per
// call. `Shared (Sym A)` is the prelude's "read this more than once" mechanism,
// the same shape `CString.read (Shared Ptr)` and `Dl.symbol (Shared Library)`
// already use -- so `Dl.call1_i` and its siblings take a `Shared (Sym A)`.
use std::dl {
    Library, DlSym, DlSym.is_null, DlError, Dl.take_error,
    Dl.call0_i, Dl.call1_i, Dl.call1_s, Dl.call1_v, Dl.call1_sv, Dl.call0_v, Dl.call0_s,
}
use std::cstring {CString.read}
use contract::shape {AbiShape, SymSig}

// ─── The runtime signature ───────────────────────────────────────────────

/// The marshal shapes `std::dl`'s bridges implement. ONE CONSTRUCTOR PER C
/// BRIDGE, which is what makes the pairing checkable: `Marshal.ss1_s_i` is
/// `Dl.call1_s`'s shape and nothing else's.
///
/// `ss_unknown` exists so a contract can DESCRIBE a signature this layer has no
/// bridge for -- a `char* -> char*` slot in a vtable, say. It is refused at
/// `Dl.lookup` (there is no bridge to call it through), which is the honest
/// answer: a symbol whose shape the host cannot marshal is not usable, and
/// saying so beats a caller reaching for `lookup_unchecked`.
pub type Marshal {
    ss0_i, // Unit -> I64
    ss0_s, // Unit -> bytes
    ss1_i_i, // I64 -> I64
    ss1_s_i, // String -> I64
    ss1_i_v, // I64 -> Unit
    ss1_s_v, // String -> Unit
    ss0_v, // Unit -> Unit
    /// `I64 -> I64 -> I64`. Two words, because a capability slot needs an
    /// ADDRESS and a size, and one is not enough.
    ss2_i_ii,
    /// `String -> I64 -> I64`. A STRING AND A WORD, which is what a parser call needs:
    /// the text plus one cookie. `ts_bytes` in the contract's vocabulary, because a
    /// Monad `String` crosses as `(char*, length)` and the length is the second word.
    ss2_s_ii,
    ss_unknown,
}

/// A `Marshal` is a NULLARY TAG: no payload, no mutable state, nothing to
/// alias. Sharing one is the whole point (a shape is inspected, then passed to
/// `contract_sig`), and a `Copy` instance is what says so rather than threading a
/// `Shared` through a two-word enum. The same reasoning `llvm/src/target.mo`'s
/// `TargetKind`/`CrateType` instances give.
pub instance Copy Marshal {
    def copy (m : Marshal) : Pair Marshal Marshal := Pair.pair m m
}

/// `s`'s canonical text, in the SAME grammar `contract`'s `AbiShape` uses, so
/// a contract built from these and a contract read from a DSO compare equal
/// when they describe the same marshal.
#[partial]
pub def Marshal.render (s : Marshal) : String := match s {
    Marshal.ss0_i => "fn()->i64",
    Marshal.ss0_s => "fn()->bytes",
    Marshal.ss1_i_i => "fn(i64)->i64",
    Marshal.ss1_s_i => "fn(bytes)->i64",
    Marshal.ss1_i_v => "fn(i64)->unit",
    Marshal.ss1_s_v => "fn(bytes)->unit",
    Marshal.ss0_v => "fn()->unit",
    Marshal.ss2_i_ii => "fn(i64,i64)->i64",
    Marshal.ss2_s_ii => "fn(bytes,i64)->i64",
    Marshal.ss_unknown => "unknown",
}

/// Structural equality. Every constructor is nullary, so this is an identity
/// test written out rather than a rendered compare (cheaper, and it cannot
/// accidentally depend on `render`'s spelling).
#[partial]
pub def Marshal.same (a : Marshal) (b : Marshal) : Bool := match a {
    Marshal.ss0_i => match b { Marshal.ss0_i => true, _ => false },
    Marshal.ss0_s => match b { Marshal.ss0_s => true, _ => false },
    Marshal.ss1_i_i => match b { Marshal.ss1_i_i => true, _ => false },
    Marshal.ss1_s_i => match b { Marshal.ss1_s_i => true, _ => false },
    Marshal.ss1_i_v => match b { Marshal.ss1_i_v => true, _ => false },
    Marshal.ss1_s_v => match b { Marshal.ss1_s_v => true, _ => false },
    Marshal.ss0_v => match b { Marshal.ss0_v => true, _ => false },
    Marshal.ss2_i_ii => match b { Marshal.ss2_i_ii => true, _ => false },
    Marshal.ss2_s_ii => match b { Marshal.ss2_s_ii => true, _ => false },
    Marshal.ss_unknown => match b { Marshal.ss_unknown => true, _ => false },
}

/// Whether `s` has a `std::dl` bridge. `ss_unknown` does not, which is what
/// `Dl.lookup` refuses on.
#[partial]
pub def Marshal.marshallable (s : Marshal) : Bool := match s {
    Marshal.ss_unknown => false,
    _ => true,
}

/// The `contract`-side shape of one param. Kept here rather than derived from
/// `Marshal` generically because the two live on different sides of the boundary
/// and the mapping is the interesting part.
#[partial]
pub def param_shape (s : Marshal) : List AbiShape := match s {
    Marshal.ss0_i => List.empty,
    Marshal.ss0_s => List.empty,
    Marshal.ss1_i_i => [AbiShape.ts_i64],
    Marshal.ss1_s_i => [AbiShape.ts_bytes],
    Marshal.ss1_i_v => [AbiShape.ts_i64],
    Marshal.ss1_s_v => [AbiShape.ts_bytes],
    Marshal.ss0_v => List.empty,
    Marshal.ss2_i_ii => [AbiShape.ts_i64, AbiShape.ts_i64],
    Marshal.ss2_s_ii => [AbiShape.ts_bytes, AbiShape.ts_i64],
    Marshal.ss_unknown => List.empty,
}

/// The `contract`-side return shape.
///
/// `ss0_s` is `ts_ptr`, not `ts_bytes`: `Dl.call0_s` hands back a FOREIGN-owned
/// pointer that `CString.read` copies, and it returns no length. Recording it
/// as `ts_bytes` would claim a `(ptr, len)` pair the bridge does not produce.
#[partial]
pub def ret_shape (s : Marshal) : AbiShape := match s {
    Marshal.ss0_i => AbiShape.ts_i64,
    Marshal.ss0_s => AbiShape.ts_ptr,
    Marshal.ss1_i_i => AbiShape.ts_i64,
    Marshal.ss1_s_i => AbiShape.ts_i64,
    Marshal.ss1_i_v => AbiShape.ts_unit,
    Marshal.ss1_s_v => AbiShape.ts_unit,
    Marshal.ss0_v => AbiShape.ts_unit,
    Marshal.ss2_i_ii => AbiShape.ts_i64,
    Marshal.ss2_s_ii => AbiShape.ts_i64,
    Marshal.ss_unknown => AbiShape.ts_unit,
}

/// The `contract` `Marshal` a symbol with this marshal shape and this plain name
/// has. This is the bridge between the two halves: `Dl.lookup` builds one and
/// compares it against what the DSO records.
///
/// The two shape reads are split into `Marshal.params_of`/`ret_of` on a
/// DESTRUCTURED binder rather than two calls on `s`: a `Marshal` is affine, and
/// `param_shape s` then `ret_shape s` is two uses of one binder. Binding the
/// constructor's payload once is the shape that spends it once.
pub def contract_sig (plain : String) (qualified : String) (s : Marshal) : SymSig :=
    let shapes : Pair (List AbiShape) AbiShape := Marshal.shapes_of s in
    match shapes {
        Pair.pair ps r =>
            let c : SymSig := {
                plain := plain,
                qualified := qualified,
                params := ps,
                ret := r,
            } in c,
    }

/// One `Marshal`, both shapes, from a single read.
#[partial]
pub def Marshal.shapes_of (s : Marshal) : Pair (List AbiShape) AbiShape := match s {
    Marshal.ss0_i => Pair.pair List.empty AbiShape.ts_i64,
    Marshal.ss0_s => Pair.pair List.empty AbiShape.ts_ptr,
    Marshal.ss1_i_i => Pair.pair [AbiShape.ts_i64] AbiShape.ts_i64,
    Marshal.ss1_s_i => Pair.pair [AbiShape.ts_bytes] AbiShape.ts_i64,
    Marshal.ss1_i_v => Pair.pair [AbiShape.ts_i64] AbiShape.ts_unit,
    Marshal.ss1_s_v => Pair.pair [AbiShape.ts_bytes] AbiShape.ts_unit,
    Marshal.ss2_i_ii => Pair.pair [AbiShape.ts_i64, AbiShape.ts_i64] AbiShape.ts_i64,
    Marshal.ss2_s_ii => Pair.pair [AbiShape.ts_bytes, AbiShape.ts_i64] AbiShape.ts_i64,
    Marshal.ss0_v => Pair.pair List.empty AbiShape.ts_unit,
    Marshal.ss_unknown => Pair.pair List.empty AbiShape.ts_unit,
}

// ─── The type-level descriptor ───────────────────────────────────────────

/// A symbol's signature, WITNESSED AT THE TYPE LEVEL.
///
/// One constructor, and `sym_sig` is not `pub`: a use site names a
/// `Signature.*` constant instead (see the file header's caveat 3 for why that
/// convention is load-bearing rather than stylistic).
pub type SymSignature (A : Type) {
    sym_sig (sig : Marshal)
}

/// The runtime half: which `Marshal` a descriptor carries.
#[partial]
pub def SymSignature.sig_of (s : SymSignature A) : Marshal :=
    match s { SymSignature.sym_sig g => g }

/// `Zero -> I64`: `Dl.call0_i`'s shape.
pub def Signature.unit_to_i64 : SymSignature (Unit -> I64) :=
    SymSignature.sym_sig Marshal.ss0_i

/// `Unit -> Ptr`: `Dl.call0_s`'s shape. A `Ptr` rather than `String` because
/// the returned pointer is FOREIGN-owned and must go through `CString.read`.
pub def Signature.unit_to_ptr : SymSignature (Unit -> Ptr) :=
    SymSignature.sym_sig Marshal.ss0_s

/// `I64 -> I64`: `Dl.call1_i`'s shape.
pub def Signature.i64_to_i64 : SymSignature (I64 -> I64) :=
    SymSignature.sym_sig Marshal.ss1_i_i

/// `String -> I64`: `Dl.call1_s`'s shape.
pub def Signature.string_to_i64 : SymSignature (String -> I64) :=
    SymSignature.sym_sig Marshal.ss1_s_i

/// `I64 -> Unit`: `Dl.call1_v`'s shape.
pub def Signature.i64_to_unit : SymSignature (I64 -> Unit) :=
    SymSignature.sym_sig Marshal.ss1_i_v

/// `String -> Unit`: `Dl.call1_sv`'s shape.
pub def Signature.string_to_unit : SymSignature (String -> Unit) :=
    SymSignature.sym_sig Marshal.ss1_s_v

/// `I64 -> I64 -> I64`: `Dl.call2_ii`'s shape -- TWO words in, one out.
///
/// Two and not more, because that is what a capability slot needs: an ADDRESS and a
/// size. A general arity would need a bridge per arity on both sides, and the
/// measured demand stops here.
pub def Signature.i64_i64_to_i64 : SymSignature (I64 -> I64 -> I64) :=
    SymSignature.sym_sig Marshal.ss2_i_ii

/// `String -> I64 -> I64`: `Dl.call2_si`'s shape -- a STRING and a word.
///
/// A string crosses as `(char*, length)`, so this is the only shape that can hand text to
/// a foreign slot: `ss1_s_i` gives the text and no second word, and `ss2_i_ii` gives two
/// words and no text. `ply`'s tree-sitter `parse` is the call that needs both -- a parser
/// cookie plus the source -- which is why `motes/ply`'s contract could describe that slot
/// but could not call it.
pub def Signature.string_i64_to_i64 : SymSignature (String -> I64 -> I64) :=
    SymSignature.sym_sig Marshal.ss2_s_ii

/// `Unit -> Unit`: `Dl.call0_v`'s shape.
pub def Signature.unit_to_unit : SymSignature (Unit -> Unit) :=
    SymSignature.sym_sig Marshal.ss0_v

// ─── The typed symbol ────────────────────────────────────────────────────

/// A resolved symbol carrying its signature IN ITS TYPE.
///
/// The phantom `A` is what makes `Dl.call1_i` on a `char*`-returning symbol a
/// compile error instead of a heap corruption. Both fields are needed at run
/// time: `raw` to call through, `sig` to re-check against a contract.
pub type Sym (A : Type) {
    sym (raw : DlSym) (sig : Marshal)
}

/// A `Sym` duplicates as its two fields do: a resolved ADDRESS (an opaque
/// `DlSym` word, which `std::dl` already lets a caller look up repeatedly) and a
/// NULLARY shape tag. Nothing is owned, nothing is mutable, and the plan's own
/// design says a symbol is "looked up once and called many times" -- so `Copy` is
/// the instance that says what the type already means, and it is what makes the
/// call bridges usable without threading a symbol through a `Pair`.
///
/// This is NOT an instance on `Library`: a handle OWNS a mapping and must be
/// closed exactly once, which is a different claim entirely.
pub instance {A : Type} Copy (Sym A) {
    def copy (s : Sym A) : Pair (Sym A) (Sym A) := Pair.pair s s
}

pub def Sym.raw_of (s : Sym A) : DlSym := match s { Sym.sym r _ => r }

pub def Sym.sig_of (s : Sym A) : Marshal := match s { Sym.sym _ g => g }

/// Whether `s`'s recorded signature agrees with `w`'s. The RUNTIME half of the
/// type-level claim, for a caller holding a `Sym A` and an expectation.
#[partial]
pub def Sym.agrees (s : Sym A) (w : SymSignature A) : Bool :=
    Marshal.same (Sym.sig_of s) (SymSignature.sig_of w)

// ─── Why a symbol lookup refuses ─────────────────────────────────────────

/// Why `Dl.lookup` would not hand out a symbol. Every case is a VALUE.
///
/// `symbol_missing` and `load_failed` come from `std::dl`'s `DlError`, carried
/// through unchanged: this layer must not rewrite a libdl message, because it is
/// the one thing that says WHY.
pub type LookupError {
    /// `dlsym` found no such symbol, or `dlerror` had a message.
    symbol_missing (text : String),
    /// The DSO exported no contract, so nothing could be checked. A loader that
    /// cannot see an artifact's surface does not guess at it.
    no_contract,
    /// The DSO's contract does not describe this symbol with this shape.
    signature_mismatch (plain : String) (want : String) (got : String),
    /// The descriptor names a marshal shape `std::dl` has no bridge for.
    unmarshallable (want : String),
}

/// One line for a diagnostic; never empty.
#[partial]
pub def LookupError.show (e : LookupError) : String := match e {
    LookupError.symbol_missing text => text,
    LookupError.no_contract =>
        "the library exports no monad_contract_v1, so its surface cannot be checked",
    LookupError.signature_mismatch plain want got =>
        "signature mismatch for " ++ plain ++ ": want " ++ want ++ ", the library records " ++ got,
    LookupError.unmarshallable want =>
        "no call bridge for " ++ want ++ " (std::dl has one per fixed marshal shape)",
}
