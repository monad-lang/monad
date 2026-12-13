// codegen / contract_emit -- EMIT `monad_contract_v1` into a cdylib
// (`plans/implementations/abi-contract.md` Phase 4, the producer half of
// `pure-libdl.md` Phase 2's gate).
//
// THE HOLE THIS CLOSES, measured 2026-12-12 before a line of this file existed:
// `monotes/dl`'s `Dl.mount` resolves `monad_contract_v1` FIRST, calls it, and
// refuses a library whose text disagrees with the caller's expectation -- but no
// Monad build wrote that entry point. A Monad-built plugin therefore could not
// satisfy the gate it would be loaded by; only a hand-written C fixture could.
// The reader half was landed and green (26 tests) while the producer half did not
// exist, and the asymmetry was invisible to `monad check`.
//
// WHAT IS EMITTED, and why each piece is shaped the way it is:
//
//   * a constant byte global holding the canonical contract text;
//   * a private `main::monad_contract_v1` that returns its ADDRESS as a `word`
//     (the compiled `String` convention is a raw `char*` in an `i64`, so this is
//     a `ptrtoint` of the global and nothing else);
//   * a plain-named `monad_contract_v1` export thunk over it, because every def
//     is emitted under its module-qualified symbol and `dlsym` finds only the
//     plain one.
//
// The thunk is built by hand rather than by an `add_export_shims` entry, and the
// difference matters: `export_shim` brackets every web export with
// `monad_export_enter`/`monad_export_leave` and passes the result through
// `monad_export_leave`. That is a GC-depth hook, and it is the WRONG thing to
// call from a contract handshake: the text this returns points into the module's
// own `.rodata`, so it needs no rooting, and the DSO must be callable before it
// has been told anything about the host. A thunk with no host dependency at all
// is the honest shape -- it works even when the loader has exported nothing.
//
// THE TEXT IS THE HOST'S OWN RENDERER. `motes/contract`'s `Contract.render` is
// what `Contract.digest` hashes and what `Dl.mount` compares against, so the
// producer and the consumer cannot disagree about a spelling: both call the one
// def. A `.mti` file written by some other tool would be a second spelling of one
// contract, which is the defect the structural design exists to avoid.
//
// WHAT THE EMITTED CONTRACT DESCRIBES -- and this is narrower than "the ABI":
// the EXPORT SET, each symbol's marshal shape, the build assumptions, and the
// ABI generation. It does not describe a calling protocol, a vtable layout or a
// codec; those are `pure-libdl.md`'s five conditions and remain the library
// author's job. A contract is a DESCRIPTION, not a promise.
//
// SHAPE MAPPING IS DELIBERATELY CONSERVATIVE. Only the marshals `std::dl` has a
// bridge for are described with a name: `I64` as `i64`, `String` as `bytes`,
// `Unit` as `unit`. Anything else -- a `Ptr` return, a `Bool`, an `F64`, a
// user type -- is recorded as `opaque(<monad type>)` and REFUSED at `mount` time
// by the contract comparison, rather than being guessed at. Guessing is how a
// contract stops being true, and the failure mode it causes (a call through a
// wrong marshal) is heap corruption. An export the layer cannot describe is a
// symbol the layer cannot safely call, so refusing it is the honest answer.
//
// `String` maps to `ts_bytes` and NOT `ts_ptr`, matching `motes/dl`'s
// `Marshal.shapes_of` for `ss1_s_*` exactly: that is the pair the host's
// `Dl.call1_s` implements, and a producer that said `ptr` would make every
// `String -> I64` slot unloadable for no reason. The one deliberate split is the
// zero-argument `char*` RETURN, which `motes/dl` records as `ts_ptr` because
// `Dl.call0_s` hands back a foreign pointer and no length -- so a Monad export
// returning `String` is described as `ts_ptr` there too.
use std::list {List.filter_map}
use lang::types {
    Attribute, Binder, DebugName, Identifier, Term,
    binder_is_explicit, has_attr, show_identifier,
}
use lang::checked {Checked.Decl, Checked.Def, Checked.Param, Checked.decl_name}
use lang::name_text {unqualify_def_name}
use lang::scope {strip_all_leading_binders}
use lib::symbols {def_symbol_name}
use llvm::ir {
    LLVMBasicBlock, LLVMFunction, LLVMGlobal, LLVMInstruction, LLVMModule, LLVMType,
    LLVMValue,
}
use contract::contract {
    Assumptions, Contract, Contract.render, Identity, abi_version,
}
use contract::shape {SymSig, AbiShape}
// The shape grammar's ONE reader: `AbiShape.parse` decides whether a recorded
// text denotes a shape, so this file cannot invent a second spelling of one.
use contract::parse {AbiShape.parse, ContractError}

/// The symbol a loadable artifact must export to state its contract. The SAME
/// string `motes/dl`'s `contract_symbol` holds; a test pins the two together,
/// because a producer and a consumer that spell it differently fail at `mount`
/// with "the library exports no ...", which reads like a missing export rather
/// than a typo.
pub def contract_symbol : String := "monad_contract_v1"

/// The same symbol, spelled through a def whose NAME cannot shadow anything: an
/// `Identifier`-shaped binder called `contract_symbol` exists in the tree's own
/// validate pass, and a bare use of this one there resolves to that binder
/// instead. Consumers out of `codegen/validate.mo` should name this.
pub def contract_export_name : String := contract_symbol

/// The provenance block a compiled artifact records.
///
/// `source_hash`/`input_hash`/`compiler` are EMPTY strings, and that is a
/// deliberate limit rather than an oversight: codegen does not have the build's
/// input hash (it is computed in `build/`, above this layer) and inventing one
/// here would be a fact nobody computed. They are also outside the interface
/// hash by design (`contract/src/contract.mo`'s header), so an empty value
/// cannot make two compatible artifacts disagree -- `Dl.mount` compares
/// `Contract.render`, which excludes `identity` entirely.
#[partial]
def identity_of (mote : String) (version : String) : Identity :=
    // The ABI generation is bound to a LOCAL first, and not for style: the field
    // is also named `abi_version`, and `abi_version := abi_version` inside a
    // record literal resolves the right-hand side to the RECORD FIELD rather than
    // to the imported def -- which the compiled backend then cannot resolve
    // (`cannot resolve `{ .. }`: the matched value's type isn't known here`).
    // A local binding makes the right-hand side unambiguous.
    let generation : I64 := abi_version in
    let i : Identity := {
        mote := mote,
        version := version,
        source_hash := "",
        input_hash := "",
        compiler := "",
        abi_version := generation,
    } in i

/// The build assumptions, read from the values the LINK already decided.
///
/// `triple` is the build target and `ownership` is `MONAD_OWNERSHIP`'s own
/// spelling (`0`/`1`/`poison`, via `OwnershipMode`) -- the two facts that change
/// the ABI without changing a single signature, which is why they live in
/// `assumptions` rather than in the export set.
#[partial]
def assumptions_of (triple : String) (ownership : String) (pointer_bits : I64)
    : Assumptions :=
    let a : Assumptions := {
        triple := triple,
        ownership := ownership,
        pointer_bits := pointer_bits,
    } in a

/// Every `#[export "c"]` def of a program, as `(plain, qualified, param
/// types, return type)`.
///
/// Declaration order, and `Contract.render` sorts by plain name, so a source
/// reordering is not an interface change -- which is the property the canonical
/// form exists for.
#[partial]
def export_entries (decls : List Checked.Decl) : List (Pair String String) :=
    List.filter_map export_entry_of decls

#[partial]
def export_entry_of (d : Checked.Decl) : Option (Pair String String) :=
    match d {
        Checked.Decl.def_cd def_ => export_entry_of_def def_,
        _ => Option.none,
    }

/// `none` unless the def is an `#[export "c"]`. `Checked.Def` is affine, so the
/// attribute test and the name are read off ONE destructuring match rather than
/// two accessor calls.
#[partial]
def export_entry_of_def (d : Checked.Def) : Option (Pair String String) :=
    match d {
        Checked.Def.mk {name, typ := _typ, term := _t, constraints := _c, attrs, vis := _v, params := _p, ..} =>
            if has_attr (Identifier.id "export") attrs
            then
                let qualified : String := def_symbol_name name in
                Option.some (Pair.pair (unqualify_def_name qualified) qualified)
            else Option.none,
    }

/// The declared parameter and return TYPE TEXTS, from one walk of the `pi`
/// chain.
///
/// Text rather than terms, and that is what makes this cheap to get right: a
/// `Term` is affine, so a walk that returned the terms would have to hand the
/// same one to two readers (the parameter list and the return type) and the
/// affine rule rejects that. The texts are what the shapes are computed FROM, so
/// nothing is lost by converting at the one place the walk already has the
/// subterm in hand.
///
/// The `IO`/`RawIO` peel on the return type is load-bearing. An exported def
/// declaring `IO T`/`RawIO T` has a return type whose HEAD is the monad, so a
/// walk that stopped at the first non-`pi` shape would describe every effectful
/// export as `opaque(IO)` and refuse it. Peeling to the payload is what makes
/// `: IO I64` describable -- and `export_return` (`export_shim`'s ABI decision)
/// reads the same text through the same predicate, so the recorded shape and the
/// emitted thunk cannot describe different words.
#[partial]
def sig_parts (typ : Term) (acc : List String) : Pair (List String) String :=
    match typ {
        Term.ctx _loc inner => sig_parts inner acc,
        Term.pi b arg body => sig_parts_pi b arg body acc,
        _ => Pair.pair (List.reverse acc) (export_return_text typ),
    }

#[partial]
def sig_parts_pi (b : Binder) (arg : Term) (body : Term) (acc : List String)
    : Pair (List String) String :=
    if binder_is_explicit b
    then sig_parts body (List.cons (type_text arg) acc)
    else sig_parts body acc

/// The return type's text, with any `IO`/`RawIO` head peeled to its payload.
///
/// "Peeled" is `export_return`'s decision, and this must agree with it: the
/// CONTRACT records the payload's shape while the THUNK hands over the payload
/// itself, so a text and a thunk that disagree would make the contract describe
/// a word the artifact does not produce. See `export_return`.
#[partial]
pub def export_return_text (t : Term) : String :=
    match t {
        Term.ctx _loc inner => export_return_text inner,
        Term.app fun_ arg =>
            if term_head_is_monadic fun_ then export_return_text arg else type_text t,
        _ => type_text t,
    }

/// Whether `t`'s head is `IO`/`RawIO`: a monad whose VALUE at the ABI is its
/// payload.
///
/// Both spellings, because an export may declare either and both are peeled
/// (though not by the same amount -- see `export_monadic_layers`). This is the
/// ONE predicate the contract and the export thunk share; a second spelling of
/// it is how the two halves drift.
#[partial]
pub def term_head_is_monadic (t : Term) : Bool :=
    match t {
        Term.ctx _loc inner => term_head_is_monadic inner,
        Term.app fun_ _arg => term_head_is_monadic fun_,
        Term.var _idx dbg => dbg_is_monadic_head dbg,
        _ => false,
    }

#[partial]
def dbg_is_monadic_head (dbg : DebugName) : Bool :=
    match dbg {
        DebugName.named id => is_monadic_name (show_identifier id),
        DebugName.unnamed => false,
    }

#[partial]
def is_monadic_name (name : String) : Bool :=
    Bool.or (String.beq name "RawIO") (String.beq name "IO")

/// How many one-field boxes stand between an exported def's compiled value and
/// the payload a C caller wants.
///
/// COUNTED PER HEAD, not per application, and that is a measured fact rather
/// than a convention: `IO A` compiles to `IO.mk (RawIO.io payload)` -- TWO
/// allocations (measured 2026-12-13 in a real cdylib's IR:
/// `IO.pure` calls `RawIO.pure` and then wraps its result in another
/// `alloc_constructor`) -- while a `RawIO A` is that inner box alone. So `IO`
/// contributes 2 and `RawIO` 1, and `IO (RawIO A)` (a shape only a foreign
/// binding would write) would be 3.
#[partial]
pub def export_monadic_layers (typ : Term) : I64 :=
    monadic_layers_in (strip_all_leading_binders typ) 0

#[partial]
def monadic_layers_in (t : Term) (n : I64) : I64 :=
    match t {
        Term.ctx _loc inner => monadic_layers_in inner n,
        Term.app fun_ arg =>
            let head_layers : I64 := monadic_head_layers fun_ in
            if I64.beq head_layers 0 then n
            else monadic_layers_in arg (I64.add n head_layers),
        _ => n,
    }

/// The number of boxes `t`'s head introduces: 2 for `IO`, 1 for `RawIO`, 0 for
/// anything else.
#[partial]
def monadic_head_layers (t : Term) : I64 := match t {
    Term.ctx _loc inner => monadic_head_layers inner,
    Term.app fun_ _arg => monadic_head_layers fun_,
    Term.var _idx dbg => dbg_monadic_layers dbg,
    _ => 0,
}

/// `IO` is two boxes and `RawIO` one, and the difference is why this is a count
/// rather than a Bool: see `export_monadic_layers`.
#[partial]
def dbg_monadic_layers (dbg : DebugName) : I64 := match dbg {
    DebugName.named id =>
        if String.beq (show_identifier id) "IO" then 2
        else if String.beq (show_identifier id) "RawIO" then 1
        else 0,
    DebugName.unnamed => 0,
}

/// What an `#[export "c"]` thunk must do with the def's compiled return value.
///
/// This type exists because the contract and the emitted thunk must not be able
/// to disagree, and they DID: `contract_emit` described an `IO I64` export as
/// `-> i64` (correctly, that is the word the caller wants) while
/// `emit.mo`'s `export_shim` returned the `IO.mk` BOX unchanged. Measured
/// 2026-12-13 against a real cdylib: `fixture_alloc_through 3` answered
/// 125052951396784 -- a heap address -- where the contract promised `3`, so the
/// Phase 3 capability gate could never pass and the artifact's own contract was
/// untrue for every effectful export.
pub type ExportReturn {
    /// No monadic head: the value the def computes IS the ABI word.
    export_return_value,
    /// `IO A`/`RawIO A` with a non-`Unit` payload: the def's value is `layers`
    /// one-field boxes and the caller wants `A`.
    export_return_payload (layers : I64),
    /// `IO Unit`/`RawIO Unit`: the ABI says `unit`, which is the word 0. The
    /// payload a `Unit` box holds is a heap address with no meaning, so
    /// handing it over would be a lie the contract cannot describe.
    export_return_unit,
}

/// The ABI decision for one exported def's declared (full, binder-including)
/// type. `export_return_text` reads the same term through the same predicate.
#[partial]
pub def export_return (typ : Term) : ExportReturn :=
    let layers : I64 := export_monadic_layers typ in
    if I64.beq layers 0 then ExportReturn.export_return_value
    else if String.beq (export_return_text (strip_all_leading_binders typ)) "Unit"
    then ExportReturn.export_return_unit
    else ExportReturn.export_return_payload layers

/// Every exported def's ABI decision, keyed by the def's QUALIFIED symbol -- the
/// same spelling `export_pairs` (decls.mo) records as each thunk's target, so
/// `add_export_shims` joins the two lists on one key rather than re-deriving
/// either.
#[partial]
pub def export_returns (decls : List Checked.Decl) : List (Pair String ExportReturn) :=
    List.filter_map export_return_of decls

#[partial]
def export_return_of (d : Checked.Decl) : Option (Pair String ExportReturn) :=
    match d {
        Checked.Decl.def_cd def_ => export_return_of_def def_,
        _ => Option.none,
    }

#[partial]
def export_return_of_def (d : Checked.Def) : Option (Pair String ExportReturn) :=
    match d {
        Checked.Def.mk {name, typ, term := _t, constraints := _c, attrs, vis := _v, params := _p, ..} =>
            if has_attr (Identifier.id "export") attrs
            then Option.some (Pair.pair (def_symbol_name name) (export_return typ))
            else Option.none,
    }

/// A type's text as it is recorded in a contract: a named type's own spelling,
/// or a structural type's head-and-arguments rendering.
///
/// This is what an `opaque(...)` record carries, so it is a NAME and not a pretty
/// printing: `show_term` emits presentation syntax (`" : "`, `.`-vs-`::`) whose
/// output is not a function of the type alone, and hashing that would make a
/// cosmetic reformat an interface change -- the exact defect `contract/shape.mo`
/// exists to prevent. Here two artifacts agree iff the source spelled the type the
/// same way.
#[partial]
def type_text (t : Term) : String :=
    match t {
        Term.ctx _loc inner => type_text inner,
        Term.var _idx dbg => name_text dbg,
        Term.app fun_ arg => app_text (type_text fun_) (type_text arg),
        _ => "?",
    }

#[partial]
def app_text (head : String) (arg : String) : String :=
    head ++ "(" ++ arg ++ ")"

#[partial]
def name_text (dbg : DebugName) : String :=
    match dbg {
        DebugName.named id => show_identifier id,
        DebugName.unnamed => "?",
    }

/// The canonical shape of one type, from its recorded text.
///
/// The work is done by `motes/contract`'s own parser (`AbiShape.parse`), and that
/// is the point rather than an economy: the SHAPE GRAMMAR has exactly one reader,
/// so a shape this file records and a shape a `.mti` file holds cannot disagree.
/// A producer that constructed `AbiShape` values by hand would be the second
/// spelling the structural design exists to prevent.
///
/// The MAPPING is the producer's own decision and stays here, because only this
/// side knows which Monad types the emitter ever sees at a boundary:
///
///   * `I64` is `i64`; `Unit` is `unit`; `Bool` is `bool`.
///   * `String` is `ts_bytes` for a PARAMETER and `ts_ptr` for a RETURN, matching
///     `motes/dl`'s `Marshal.shapes_of` exactly -- a `String` parameter is a
///     `(ptr)` the callee reads, while a `String` RETURN is a foreign `char*` with
///     no length (`ss0_s` records `ts_ptr` for that reason, since `Dl.call0_s`
///     returns a pointer and no length). One shape for both would make one of the
///     two unloadable.
///   * ANYTHING ELSE is `opaque(<its source text>)`, never a guess. `motes/dl` has
///     one bridge per marshal shape and refuses a descriptor it cannot name, so an
///     export whose shape the layer cannot describe is a symbol the layer cannot
///     call. Recording it honestly as opaque makes that refusal happen at `mount`
///     (naming the type) instead of at the first call.
///
/// A text the grammar rejects also degrades to `opaque(text)`: the contract records
/// what it saw, and the mount refuses it, which is the same conservative answer for
/// the same reason.
#[partial]
def shape_of_text (name : String) (ret_position : Bool) : AbiShape :=
    if String.beq name "String" then string_shape ret_position
    else canonical_shape (shape_key name)

/// The name the CANONICAL grammar uses for `name`, for the three Monad types that
/// have one. Everything else is passed through untouched, so `canonical_shape`
/// either recognizes it or records it as opaque under its own spelling.
#[partial]
def shape_key (name : String) : String :=
    if String.beq name "I64" then "i64"
    else if String.beq name "Unit" then "unit"
    else if String.beq name "Bool" then "bool"
    else if String.beq name "I32" then "i32"
    else if String.beq name "U32" then "u32"
    else if String.beq name "F64" then "f64"
    else if String.beq name "F32" then "f32"
    else name

/// `key`'s shape through the contract mote's parser, or `opaque(key)` when the
/// grammar does not know it.
///
/// The `match` is on a PARAMETER, not on `AbiShape.parse key` directly, and the
/// split is required rather than cosmetic: a `match` on a call result is the shape
/// the compiled backend reports as `cannot resolve `{ .. }`: the matched value's
/// type isn't known here` (measured 2026-12-12 -- `monad check` accepted it and the
/// whole-program build did not). Binding first makes the scrutinee's type the
/// annotated parameter's.
#[partial]
def canonical_shape (key : String) : AbiShape :=
    canonical_from key (AbiShape.parse key)

#[partial]
def canonical_from (key : String) (r : Result ContractError AbiShape) : AbiShape :=
    match r {
        Result.err _ => AbiShape.ts_opaque key,
        Result.ok shape => shape,
    }

#[partial]
def string_shape (ret_position : Bool) : AbiShape :=
    if ret_position then AbiShape.ts_ptr else AbiShape.ts_bytes

/// One parameter's shape: always the parameter position, never the return one.
#[partial]
def contract_shape_of_param (text : String) : AbiShape := shape_of_text text false

/// One export's contract record.
#[partial]
def sig_of (plain : String) (qualified : String) (typ : Term) : SymSig :=
    let parts : Pair (List String) String := sig_parts typ List.empty in
    match parts {
        Pair.pair params ret =>
            let s : SymSig := {
                plain := plain,
                qualified := qualified,
                params := shape_list params,
                ret := shape_of_text ret true,
            } in s,
    }

/// One `shape_of_text` per parameter, as a named def rather than a lambda inside
/// the record literal: it keeps the literal free of a closure and puts the
/// parameter walk beside the return walk where the asymmetry is visible.
#[partial]
def shape_list (texts : List String) : List AbiShape := match texts {
    List.empty => List.empty,
    List.cons t rest => List.cons (contract_shape_of_param t) (shape_list rest),
}

/// The `(plain, sig)` pairs for every export in a decl list, in declaration
/// order. Sorted by `Contract.render`; the pair list is what a caller needs to
/// report which exports were described.
#[partial]
def export_sigs (decls : List Checked.Decl) : List SymSig :=
    List.filter_map sig_for_decl decls

#[partial]
def sig_for_decl (d : Checked.Decl) : Option SymSig :=
    match d {
        Checked.Decl.def_cd def_ => sig_for_def def_,
        _ => Option.none,
    }

#[partial]
def sig_for_def (d : Checked.Def) : Option SymSig :=
    match d {
        Checked.Def.mk {name, typ, term := _t, constraints := _c, attrs, vis := _v, params := _p, ..} =>
            if has_attr (Identifier.id "export") attrs
            then
                let qualified : String := def_symbol_name name in
                Option.some (sig_of (unqualify_def_name qualified) qualified typ)
            else Option.none,
    }

/// The contract entry point's own signature: `() -> ptr`, because the compiled
/// `String` it returns is an address the loader copies with `CString.read`.
#[partial]
def contract_entry_sig : SymSig :=
    let s : SymSig := {
        plain := contract_symbol,
        qualified := contract_symbol,
        params := List.empty,
        ret := AbiShape.ts_ptr,
    } in s

/// The contract a cdylib's exports describe.
///
/// `monad_contract_v1` is IN the export set, at its real shape (`() -> ptr`),
/// because that is what the artifact actually exports -- a consumer checking the
/// export set against the artifact must find it there, and `Dl.mount` reads it
/// with `Dl.call0_s`, which is that shape.
///
/// `imports` is empty, and the reason is honest rather than tidy: a cdylib's
/// imports are the host symbols it resolves at `dlopen`
/// (`monad_string_concat`, `alloc_closure`, ...), and codegen does not currently
/// compute that set as a fact -- the call-target gate checks it against the
/// module's own definitions, not against a host. An empty list says "not
/// described", which compares equal to another artifact that also declines to
/// describe it, and that is the current state of both sides. Filling it in is a
/// real improvement (`abi-contract.md` owns it) and is NOT approximated here.
#[partial]
pub def contract_of (decls : List Checked.Decl) (mote : String) (version : String)
    (triple : String) (ownership : String) (pointer_bits : I64) : Contract :=
    let c : Contract := {
        identity := identity_of mote version,
        assumptions := assumptions_of triple ownership pointer_bits,
        exports := List.cons contract_entry_sig (export_sigs decls),
        imports := List.empty,
    } in c

// ─── Emitting ───────────────────────────────────────────────────────────
/// The producer's own symbol, module-qualified in the same shape every def uses
/// so it reads as part of the program rather than as a stray global.
#[partial]
def producer_name : String := "monad::contract_v1_text"

/// The global's name. Prefixed and unusual so it cannot collide with a
/// `fresh_label` string constant (`str_<n>`), and quoted-safe (`@` rendering
/// goes through `llvm_symbol_ref`).
#[partial]
def contract_global_name : String := "monad_contract_text"

/// `monad_contract_text`'s address as a `word`: the compiled representation of
/// a `String`.
///
/// `ptrtoint` is an INSTRUCTION here, not an inline constant expression, and that
/// is required rather than stylistic: LLVM only allows a `ptrtoint` of a global as
/// a constant expression in a `global` initializer, not in a `ret` -- emitting
/// `ret i64 ptrtoint i8* @text to i64` fails at `llc` with
/// `expected '(' after constantexpr cast` (measured). Assigning it to a temp first
/// is what makes it a value.
///
/// The global IS the bytes, so there is no load: the compiled `String`
/// convention is the address in an `i64` (AGENTS.md: "a compiled `String` is a raw
/// `char*`"). The trailing NUL that `LLVMGlobal.mk`'s `byte_len` appends is what
/// makes the result valid for `strlen`, which is how `CString.read` measures it.
#[partial]
def contract_producer : LLVMFunction :=
    let addr : LLVMValue := LLVMValue.global_ contract_global_name in
    let word : LLVMValue := LLVMValue.ptrtoint addr (LLVMType.ptr LLVMType.i8_) LLVMType.i64_ in
    let instrs : List LLVMInstruction := [
        LLVMInstruction.assign "t0" word,
        LLVMInstruction.ret (LLVMValue.var_ "t0"),
    ] in
    LLVMFunction.mk producer_name List.empty LLVMType.i64_
        (List.cons (LLVMBasicBlock.mk "entry" instrs) List.empty) Option.none

/// The plain-named export thunk over the producer.
///
/// Two instructions, and no `monad_export_*` bracket: see the file header for
/// why a contract handshake must not depend on the host's GC hooks. The DSO is
/// asked "what are you" before it is allowed to do anything, so the answer must
/// be producible by a library that has been told nothing.
#[partial]
def contract_thunk : LLVMFunction :=
    let call_ : LLVMValue := LLVMValue.call producer_name LLVMType.i64_ List.empty false in
    let instrs : List LLVMInstruction := [
        LLVMInstruction.assign "t0" call_,
        LLVMInstruction.ret (LLVMValue.var_ "t0"),
    ] in
    LLVMFunction.mk contract_symbol List.empty LLVMType.i64_
        (List.cons (LLVMBasicBlock.mk "entry" instrs) List.empty) Option.none

/// Add the contract's byte global, its producer and its export thunk to `m`.
///
/// Total, and it appends only: the three new symbols are named from
/// `contract_symbol`, which `validate_export_defs` refuses a source def from
/// using (see `contract_symbol_is_reserved`), so a collision here is impossible
/// by construction rather than by a check that could be forgotten.
#[partial]
pub def add_contract_export (text : String) (m : LLVMModule) : LLVMModule :=
    match m {
        LLVMModule.mk triple globals funcs decls dbg_src dbg_files =>
            let global : LLVMGlobal := LLVMGlobal.mk contract_global_name text (String.length text + 1) true
            in LLVMModule.mk triple
                (List.cons global globals)
                (List.append funcs (List.cons contract_thunk (List.cons contract_producer List.empty)))
                decls dbg_src dbg_files,
    }
