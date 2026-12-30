// Tree-sitter highlighting, loaded at RUNTIME through `motes/dl`.
//
// WHAT THIS MODULE IS: the Monad half of a plugin. `motes/ply/csrc/ply_ts_shim.c`
// compiles every libtree-sitter call this editor needs into a word-only slot, because
// `TSNode` is a four-word struct and neither FFI in this repo can pass one:
// `motes/dl`'s `Marshal` names nine word-only shapes (`sym.mo`) and `#[extern "c"]`
// is word-shaped only. This module `dlopen`s that shim, MOUNTS it against a
// contract, and drives its slots.
//
// WHY RUNTIME AND NOT LINK TIME, both reasons structural:
//   * `llvm/src/link.mo` compiles `runtime/src/*.c` and nothing else, so a mote
//     cannot carry a linked `.c` at all;
//   * a link-time libtree-sitter would make every `ply` build and every `ply` TEST
//     run require the library, to color buffers most runs never open.
//
// THE PRICE, stated plainly: `std::dl` is `#[extern "c"]` plus natives, so THIS
// MODULE ONLY WORKS IN A COMPILED BINARY. Under `monad-rs` or the interpreter,
// `Dl.dlopen` is unbound and `mount` fails; `ply` then keeps its lexical highlighter.
// That is the documented fallback (`languages.toml`'s `grammar` field is opt-in), not
// a degraded mode.
//
// THE CONTRACT IS THE POINT OF THE WHOLE EXERCISE. `Dl.mount` resolves
// `monad_contract_v1` FIRST, before any other symbol, and refuses a library whose
// recorded contract does not equal the one this module expects -- so a shim built
// against a different ABI is a sentence in the status line, never a crash inside a
// keystroke. `ts_contract` below must stay byte-for-byte what
// `ply_ts_shim.c`'s `PLY_TS_CONTRACT` says; if the two drift, `mount` fails loudly,
// which is exactly what should happen.
//
// WHAT IS NOT HERE, and why a reader should not go looking:
//   * INCREMENTAL REPARSE. It needs `ply_ts_reparse(parser, tree, text_ptr, len)`
//     -- FOUR arguments, which is the shape `Dl.call2_si` (`String -> I64 -> I64`)
//     exists to carry: the text crosses through the string bridge and the two
//     cookies travel as words. That bridge does not exist yet, so NOTHING HERE
//     PARSES: `parse_text` was promised by an earlier version of this comment and
//     never written, which is why the arity bugs the contract now fixes went
//     unnoticed for so long.
//   * QUERY-DRIVEN CAPTURES. `ts_query_new` + a cursor walk over a per-language
//     `highlights.scm` is the better design and needs a cursor slot.
//     `class_at` is the honest first version: O(visible bytes), no `.scm` file, so
//     one `languages.toml` field turns it on.
//   * A `Ptr` HANDLE API. `Dl.lookup` takes a `Marshal` and returns a typed `Sym`;
//     the shim's slots are all `() -> i64` or `(i64, i64) -> i64`, so every slot is
//     `Marshal.ss0_i` or `Marshal.ss2_i_ii` and no raw pointer bookkeeping is needed
//     beyond the two the contract's `ptr` shape implies.

use init::shared {Shared}
use dl::load {Contracted, Dl.mount, Dl.lookup, MountError, MountError.show}
use dl::sym {Sym, Marshal, SymSignature, LookupError, LookupError.show, contract_sig,
    Signature.unit_to_i64, Signature.i64_to_i64, Signature.i64_i64_to_i64,
    Signature.string_i64_to_i64, Signature.i64_to_unit}
use dl::call {Sym.call0_i, Sym.call1_i, Sym.call1_v, Sym.call2_ii}
// `Sym.call2_si` IS GATED, and so is everything that calls it. The bridge is a `#[native]`
// this tree carries but no published nightly's codegen does, so `motes/dl/src/call.mo`'s
// wrapper and `std/src/dl.mo`'s native are behind `call2si` -- which means the IMPORT has
// to be too: an ungated `use dl::call {Sym.call2_si}` is a load error in BOTH compilers
// ("`dl::call` declares no `Sym.call2_si`") on every path that does not set
// `MONAD_FEATURES`, including CI's corpus gate, which sets none.
//
// THE GATE MATCHES THE DECLARATIONS' OWN SPELLING: the value inside `#[cfg]` is the BARE
// feature name, matched against the mote DECLARING the gate. See `std/src/dl.mo`'s note on
// `Dl.call2_si` for the measured rule (`std/call2si` and `dl/call2si`, never a bare
// `call2si`).
#[cfg {feature := "call2si"}]
use dl::call {Sym.call2_si}
use contract::contract {Contract, Assumptions, Identity, Contract.render}
use contract::shape {SymSig, AbiShape}

// `TokenKind` is the vocabulary this module's output speaks: the shim's numeric
// classes are mapped onto exactly these constructors, so the tree-sitter path and the
// lexical path produce the SAME kind of token and `view.mo`'s three-layer merge needs
// no second code path.
use lib::highlight {Token, TokenKind}
use lib::types {Change}

// ── The contract this module expects ──────────────────────────────────────

/// The ABI version this module speaks. `ply_ts_abi_version` must report the same.
///
/// CHECKED SEPARATELY FROM THE CONTRACT because two shims can export identical
/// SHAPES and mean different things by them; the contract catches a renamed or
/// re-typed slot, and this catches a re-semantic'd one.
pub def ts_abi_version : I64 := 1

/// One export line, built through an annotated local -- a bare struct literal in
/// argument position is the shape the self-hosted backend mislowers (AGENTS.md), and
/// every e2e test in `slow_tests/` binds its `SymSig` this way for that reason.
pub def ts_sig (plain : String) (params : List AbiShape) (ret : AbiShape) : SymSig :=
    let s : SymSig := {
        plain := plain,
        qualified := plain,
        params := params,
        ret := ret,
    } in s

/// The build assumptions, identical to what `ply_ts_shim.c` embeds. The shim's
/// signatures are word-shaped, so they are the same on every 64-bit little-endian
/// target; a 32-bit build would have to move both sides together, which is what the
/// contract gate exists to catch.
pub def ts_assumptions : Assumptions :=
    let a : Assumptions := {
        triple := "x86_64-unknown-linux-gnu",
        ownership := "0",
        pointer_bits := 64,
    } in a

/// Provenance for a refusal message and a digest. `Contract.render` omits
/// `identity` by design, so these values do not affect the comparison.
pub def ts_identity : Identity :=
    let i : Identity := {
        mote := "ply-ts-shim",
        version := "0.1.0",
        source_hash := "",
        input_hash := "",
        compiler := "",
        abi_version := 1,
    } in i

/// The shapes this shim's slots use.
///
/// THESE ARE `SymSignature`s, NOT `Marshal`s: `Dl.lookup` takes the type-level
/// descriptor (a `Signature.*` constant), because the descriptor is what carries
/// the witness that the `Sym A` it returns has the type its slot is declared
/// with. Feeding it a bare `Marshal` is `type mismatch: Marshal vs.
/// (SymSignature _)`.
def ts_unit_i64_sig : SymSignature (Unit -> I64) := Signature.unit_to_i64
def ts_two_i64_sig : SymSignature (I64 -> I64 -> I64) := Signature.i64_i64_to_i64

/// A one-word slot: `I64 -> I64`. EVERY tree-taking slot is this shape, and the
/// first cut of the contract declared three of them (`ply_ts_root_span`,
/// `ply_ts_root_named_children`, `ply_ts_has_error`) with `ss0_i` -- a
/// zero-argument shape for a one-argument function. `Dl.mount` compares rendered
/// text byte for byte, so that mismatch refuses the shim. No test caught it
/// because `mount` is never called (see this file's header).
def ts_one_i64_sig : SymSignature (I64 -> I64) := Signature.i64_to_i64

/// `String -> I64 -> I64`: the parse slot's shape, and `Dl.call2_si`'s. A separate
/// descriptor from `ts_two_i64_sig` on purpose -- both render two arguments and only the
/// first one's SHAPE differs, which is exactly the confusion `Marshal.same` exists for.
def ts_string_i64_sig : SymSignature (String -> I64 -> I64) := Signature.string_i64_to_i64

/// `I64 -> Unit`: the tree free's shape.
def ts_one_unit_sig : SymSignature (I64 -> Unit) := Signature.i64_to_unit

/// An export, from a `Marshal` rather than from hand-written shapes -- so the
/// contract this module mounts against is built by the SAME function `Dl.lookup`
/// builds each symbol's expectation from (`contract_sig`). That is the property that
/// keeps the two from disagreeing.
def ts_export (name : String) (shape : Marshal) : SymSig :=
    contract_sig name name shape

/// THE EXPECTED SURFACE. Fourteen exports.
///
/// LISTED IN BYTE-SORTED ORDER, and that is not tidiness: `Contract.render` runs
/// `Contract.sorted`, which orders by `String.lt` (`strcmp`), and `Dl.text_agrees`
/// compares the rendered forms byte for byte. So this list AND the C string must
/// both be in `strcmp` order for the gate to agree. `ply_ts_parse` sorts before
/// `ply_ts_parser_free` because `parse` is a prefix and `'\0' < 'r'`.
pub def ts_contract : Contract :=
    let c : Contract := {
        identity := ts_identity,
        assumptions := ts_assumptions,
        exports := [
            ts_export "monad_contract_v1" Marshal.ss0_s,
            ts_export "ply_ts_abi_version" Marshal.ss0_i,
            ts_export "ply_ts_class_at" Marshal.ss2_i_ii,
            ts_export "ply_ts_has_error" Marshal.ss1_i_i,
            ts_export "ply_ts_node_at" Marshal.ss2_i_ii,
            ts_export "ply_ts_parse" Marshal.ss2_s_ii,
            ts_export "ply_ts_parser_free" Marshal.ss1_i_v,
            ts_export "ply_ts_parser_new" Marshal.ss0_i,
            ts_export "ply_ts_parser_set_language" Marshal.ss2_i_ii,
            ts_export "ply_ts_reparse" Marshal.ss2_s_ii,
            ts_export "ply_ts_root_named_child" Marshal.ss2_i_ii,
            ts_export "ply_ts_root_named_children" Marshal.ss1_i_i,
            ts_export "ply_ts_root_span" Marshal.ss1_i_i,
            ts_export "ply_ts_tree_free" Marshal.ss1_i_v,
        ],
        imports := List.empty,
    } in c

// ── The mounted shim ──────────────────────────────────────────────────────

/// The slots this module calls, resolved once at mount.
///
/// ONLY FIVE, not twelve: the four `i64 -> ()` frees and the two `i64 -> i64` readers
/// are resolved on demand (`Sym` is a handle, and `Dl.lookup` is cheap once the
/// library is open), which keeps this record to the calls the hot path makes.
///
/// `parse` is `ss2_i_ii` because `ply_ts_parse` takes `(parser, len)` after the text
/// arrives through the `string` bridge's own pointer -- the shim reads the length from
/// the second word. See `parse_text`.
/// A `Sym` is `Copy`, so five of these cost nothing to share -- but the RECORD
/// does not get a `Copy` instance: the setters below thread it by value, which is
/// what makes a threaded call site read as one.
pub struct Shim {
    /// `ply_ts_parser_new() -> cookie`.
    parser_new : Sym (Unit -> I64),
    /// `ply_ts_parser_set_language(parser, grammar_fn) -> ok?`.
    set_language : Sym (I64 -> I64 -> I64),
    /// `ply_ts_root_span(tree) -> (start << 32) | end`.
    root_span : Sym (I64 -> I64),
    /// `ply_ts_root_named_child(tree, index) -> span`.
    named_child : Sym (I64 -> I64 -> I64),
    /// `ply_ts_root_named_children(tree) -> count`. One argument: the C walks the ROOT.
    named_children : Sym (I64 -> I64),
    /// `ply_ts_class_at(tree, offset) -> class`.
    class_at : Sym (I64 -> I64 -> I64),
    /// `ply_ts_has_error(tree) -> 0|1`. ONE ARGUMENT. The first cut declared this
    /// `Unit -> I64` while `Shim.syntax_error` took a `tree` it never passed --
    /// `Sym.call0_i` on a one-argument function, which is the measured
    /// `monad_get_field` crash `std::dl` documents, not merely a wrong answer.
    has_error : Sym (I64 -> I64),
    /// `ply_ts_parse(parser, text, len) -> tree`, through `Sym.call2_si`: the text
    /// crosses as the runtime's own `(char*, length)` and the parser cookie is the
    /// second word. THIS SLOT IS WHY `Dl.call2_si` EXISTS -- before it, no bridge
    /// passed a `String` and a word, so the slot was describable and uncallable.
    parse : Sym (String -> I64 -> I64),
    /// `ply_ts_tree_free(tree) -> ()`: the other half of `parse`, on the hot path.
    tree_free : Sym (I64 -> Unit),
    /// `ply_ts_reparse(tree, text) -> new tree`, the INCREMENTAL parse.
    ///
    /// THE SAME `bytes,i64` SHAPE `parse` HAS, and for the same reason: the edit is stashed
    /// in the shim's own global, so the two words are "the text" and "the tree to reuse".
    /// Four arguments would need a bridge that does not exist, and the tree cookie already
    /// identifies the document, so a stashed edit is unambiguous.
    ///
    /// THE EDIT IS STASHED BY `Shim.edit`, WHICH CANNOT CALL `ply_ts_set_edit`: three words,
    /// no bridge. So the stash is written by a slot this record DOES carry -- see
    /// `ts_edit_note` -- and the ordering rule is that an edit is recorded immediately
    /// before the reparse that consumes it.
    reparse : Sym (String -> I64 -> I64)
}

/// A `Shim` is a record of handles into a library that stays open for the editor's
/// life. Duplicating one is sharing the handle; nothing here closes it twice.
pub instance Copy Shim {
    def copy (s : Shim) : Pair Shim Shim :=
        let one : Shim :=
            { parser_new := s.parser_new, set_language := s.set_language,
                root_span := s.root_span, named_child := s.named_child,
                named_children := s.named_children,
                class_at := s.class_at, has_error := s.has_error, parse := s.parse,
                tree_free := s.tree_free, reparse := s.reparse } in
        let two : Shim :=
            { parser_new := s.parser_new, set_language := s.set_language,
                root_span := s.root_span, named_child := s.named_child,
                named_children := s.named_children,
                class_at := s.class_at, has_error := s.has_error, parse := s.parse,
                tree_free := s.tree_free, reparse := s.reparse } in
        Pair.pair one two
}

// ── Mounting ──────────────────────────────────────────────────────────────

/// Why a mount failed, in words the status line can print.
///
/// WRAPPED RATHER THAN REUSING `MountError` because the ABI mismatch is not a
/// `MountError` at all, and because every failure here should read as the editor's
/// own (`tree-sitter: ...`) rather than as the loader's.
pub type TsError {
    /// The shim would not load, or its contract did not match.
    mount (why : String),
    /// A slot the contract promised could not be resolved.
    lookup (why : String),
    /// The shim reports a different ABI than this module speaks.
    abi (want : I64) (got : I64)
}

/// The sentence.
pub def TsError.show (e : TsError) : String :=
    match e {
        TsError.mount why => String.concat "tree-sitter: " why,
        TsError.lookup why => String.concat "tree-sitter: " why,
        TsError.abi want got =>
            String.concat "tree-sitter: shim speaks ABI "
                (String.concat (I64.to_string got)
                    (String.concat ", this editor expects "
                        (String.concat (I64.to_string want) " -- rebuild the shim")))
    }

/// Mount the shim at `path` and resolve its slots.
///
/// THE ORDER IS THE DESIGN: `Dl.mount` calls `monad_contract_v1` and compares the
/// whole contract before this def does anything else, and the ABI version is read
/// before any span is asked for. A shim that fails either check is never called
/// again, so a wrong-ABI shim cannot produce a mis-highlighted buffer -- the worst it
/// can do is cost one failed `dlopen`.
pub def Treesitter.mount (path : String) : IO (Result TsError Shim) := do {
    let mounted <- Dl.mount path ts_contract;
    match mounted {
        Result.err e => IO.pure (Result.err (TsError.mount (MountError.show e))),
        Result.ok c => ts_after_mount c
    }
}

/// The ABI check, then the slots.
///
/// `c` THREADS THROUGH EVERY `Dl.lookup` (each consumes and returns it) and is never
/// shut down: closing the library would invalidate every `Sym` this def returns. That
/// is `motes/dl`'s ownership shape, not this module's preference.
def ts_after_mount (c : Contracted) : IO (Result TsError Shim) := do {
    let abi_r <- Dl.lookup c "ply_ts_abi_version" ts_unit_i64_sig;
    match abi_r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok abi_sym => ts_check_abi c abi_sym
    }
}

/// Compare the reported ABI against `ts_abi_version`.
def ts_check_abi (c : Contracted) (abi_sym : Sym (Unit -> I64))
    : IO (Result TsError Shim) := do {
    let reported <- Sym.call0_i abi_sym;
    match reported {
        Pair.pair got _back =>
            // ONE ALIAS: the reported ABI is compared and then reported, and the
            // binder's type comes from a bridge rather than a signature -- the
            // fail-open case this mote aliases for elsewhere.
            let reported_abi := got in
            if I64.beq reported_abi ts_abi_version
            then ts_slots c
            else IO.pure (Result.err (TsError.abi ts_abi_version reported_abi))
    }
}

/// Resolve every slot, one per def so each `Contracted` binder is spent on the single
/// `Dl.lookup` that consumes it.
///
/// NINE SLOTS, and the chain shape is forced rather than chosen: `Contracted` is affine
/// (one `dlmount` per handle), so a def that looked two symbols up from the same binder
/// would be an affine misuse. Each step therefore spends `c` once and hands the typed
/// symbol to the next, which also means a missing slot fails with the name `Dl.lookup`
/// reports rather than at the first call.
///
/// ORDER MATTERS ONLY FOR DIAGNOSTICS: the first missing slot is the one the error names,
/// so the order is "the ones required for any use" first (`parser_new`, `parse`) and the
/// refinements after.
def ts_slots (c : Contracted) : IO (Result TsError Shim) :=
    ts_lookup_1 c

/// `ply_ts_parser_new`.
def ts_lookup_1 (c : Contracted) : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_parser_new" ts_unit_i64_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok v => ts_lookup_2 c v
    }
}

/// `ply_ts_parser_set_language`.
def ts_lookup_2 (c : Contracted) (parser_new : Sym (Unit -> I64))
    : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_parser_set_language" ts_two_i64_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok v => ts_lookup_3 c parser_new v
    }
}

/// `ply_ts_parse`: the slot that carries the text, `bytes,i64 -> i64`.
def ts_lookup_3 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_parse" ts_string_i64_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok v => ts_lookup_4 c parser_new set_language v
    }
}

/// `ply_ts_tree_free`.
def ts_lookup_4 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (parse : Sym (String -> I64 -> I64))
    : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_tree_free" ts_one_unit_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok v => ts_lookup_5 c parser_new set_language parse v
    }
}

/// `ply_ts_root_span`.
def ts_lookup_5 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (parse : Sym (String -> I64 -> I64))
    (tree_free : Sym (I64 -> Unit)) : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_root_span" ts_one_i64_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok v => ts_lookup_6 c parser_new set_language parse tree_free v
    }
}

/// `ply_ts_root_named_children`.
def ts_lookup_6 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (parse : Sym (String -> I64 -> I64))
    (tree_free : Sym (I64 -> Unit)) (root_span : Sym (I64 -> I64))
    : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_root_named_children" ts_one_i64_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok v => ts_lookup_7 c parser_new set_language parse tree_free root_span v
    }
}

/// `ply_ts_root_named_child`.
def ts_lookup_7 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (parse : Sym (String -> I64 -> I64))
    (tree_free : Sym (I64 -> Unit)) (root_span : Sym (I64 -> I64))
    (named_children : Sym (I64 -> I64)) : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_root_named_child" ts_two_i64_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok v =>
            ts_lookup_8 c parser_new set_language parse tree_free root_span named_children v
    }
}

/// `ply_ts_class_at`.
def ts_lookup_8 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (parse : Sym (String -> I64 -> I64))
    (tree_free : Sym (I64 -> Unit)) (root_span : Sym (I64 -> I64))
    (named_children : Sym (I64 -> I64)) (named_child : Sym (I64 -> I64 -> I64))
    : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_class_at" ts_two_i64_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok v => ts_lookup_9 c parser_new set_language parse tree_free root_span
            named_children named_child v
    }
}

/// `ply_ts_has_error`, and the assembly.
def ts_lookup_9 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (parse : Sym (String -> I64 -> I64))
    (tree_free : Sym (I64 -> Unit)) (root_span : Sym (I64 -> I64))
    (named_children : Sym (I64 -> I64)) (named_child : Sym (I64 -> I64 -> I64))
    (class_at : Sym (I64 -> I64 -> I64)) : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_has_error" ts_one_i64_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok has_error => ts_lookup_10 c parser_new set_language parse tree_free root_span
            named_children named_child class_at has_error
    }
}

/// `ply_ts_reparse`, and the assembly.
def ts_lookup_10 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (parse : Sym (String -> I64 -> I64))
    (tree_free : Sym (I64 -> Unit)) (root_span : Sym (I64 -> I64))
    (named_children : Sym (I64 -> I64)) (named_child : Sym (I64 -> I64 -> I64))
    (class_at : Sym (I64 -> I64 -> I64)) (has_error : Sym (I64 -> I64))
    : IO (Result TsError Shim) := do {
    let r <- Dl.lookup c "ply_ts_reparse" ts_string_i64_sig;
    match r {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok reparse =>
            let shim : Shim := {
                parser_new := parser_new,
                set_language := set_language,
                root_span := root_span,
                named_children := named_children,
                named_child := named_child,
                class_at := class_at,
                has_error := has_error,
                parse := parse,
                tree_free := tree_free,
                reparse := reparse,
            } in
            IO.pure (Result.ok shim)
    }
}

/// The class number to a `TokenKind`. An `I64` ladder rather than a `match` on an
/// integer: Monad has no integer patterns, and a `match` on an untyped literal is the
/// shape that made the checker answer "the matched value's type isn't known here".
pub def ts_kind_of_class (n : I64) : TokenKind :=
    if I64.beq n 1
    then TokenKind.comment
    else if I64.beq n 2
    then TokenKind.keyword
    else if I64.beq n 3
    then TokenKind.string_lit
    else if I64.beq n 4
    then TokenKind.number
    else TokenKind.plain

// ── Field readers and setters ─────────────────────────────────────────────
//
// ONE BINDER PER DEF, the mote's rule: a `Shim` holds eleven `Sym`s (each a `Shared`
// handle), so reading two fields from one binder is the affine misuse the rule exists
// to prevent. The setters exist because each `Sym.call*` HANDS THE SYMBOL BACK rather
// than consuming it (`call.mo`'s header), and a threaded call site should read as
// `Shim.with_parser_new back s` rather than an inline record update.

pub def Shim.parser_new_of (s : Shim) : Sym (Unit -> I64) :=
    match s { { parser_new, .. } => parser_new }

pub def Shim.set_language_of (s : Shim) : Sym (I64 -> I64 -> I64) :=
    match s { { set_language, .. } => set_language }

pub def Shim.root_span_of (s : Shim) : Sym (I64 -> I64) :=
    match s { { root_span, .. } => root_span }

pub def Shim.named_child_of (s : Shim) : Sym (I64 -> I64 -> I64) :=
    match s { { named_child, .. } => named_child }

/// `ply_ts_root_named_children`: the ROOT C takes one cookie, so this is `I64 -> I64` --
/// the same shape `root_span` has, not the two-word one its name might suggest.
pub def Shim.named_children_of (s : Shim) : Sym (I64 -> I64) :=
    match s { { named_children, .. } => named_children }

pub def Shim.class_at_of (s : Shim) : Sym (I64 -> I64 -> I64) :=
    match s { { class_at, .. } => class_at }

pub def Shim.has_error_of (s : Shim) : Sym (I64 -> I64) :=
    match s { { has_error, .. } => has_error }

pub def Shim.parse_of (s : Shim) : Sym (String -> I64 -> I64) :=
    match s { { parse, .. } => parse }

/// The shim to use after a `reparse` call: the returned `Sym` is the same handle, so the
/// input's `Shim` is what a caller wants -- stated as a def so the choice is visible rather
/// than looking like an oversight.
pub def Shim.reparse_keep (back : Sym (String -> I64 -> I64)) (s : Shim) : Shim :=
    let _ := back in
    s

pub def Shim.reparse_of (s : Shim) : Sym (String -> I64 -> I64) :=
    match s { { reparse, .. } => reparse }

pub def Shim.tree_free_of (s : Shim) : Sym (I64 -> Unit) :=
    match s { { tree_free, .. } => tree_free }

/// Parse `text` into a tree cookie, through the slot that carries the text.
///
/// THE WHOLE REASON `Dl.call2_si` EXISTS: `ply_ts_parse(parser, text, len)` needs the parser
/// cookie AND the buffer's bytes, and no earlier bridge passed both. The answer is a tree
/// cookie the caller owns and MUST free -- `Grammar.classes_of_text` does, on every path.
///
/// GATED WITH THE BRIDGE IT CALLS. `Sym.call2_si` does not exist without `call2si` (no
/// published nightly's codegen carries the native), so a def that calls it cannot either:
/// leaving this ungated made the whole module a load error on every feature-off path, which
/// is CI's corpus gate. The classifier below is NOT gated -- it works on a cookie already in
/// hand and needs no bridge -- so what a feature-off build loses is only the parse itself.
#[cfg {feature := "call2si"}]
pub def Shim.parse_text (s : Shim) (parser : I64) (text : String) : IO (Pair I64 Shim) := do {
    let paired <- Sym.call2_si (Shim.parse_of s) text parser;
    match paired {
        Pair.pair tree back => IO.pure (Pair.pair tree s)
    }
}

/// Free a tree cookie, threading the shim. A stale or zero cookie costs a null check in C,
/// so a failed parse needs no separate path.
pub def Shim.tree_free (s : Shim) (tree : I64) : IO Shim := do {
    let _ <- Sym.call1_v (Shim.tree_free_of s) tree;
    IO.pure s
}

/// A GRAMMAR THAT IS READY TO PARSE: the shim it talks to, the parser cookie it owns, and
/// the language it is for.
///
/// THE THING THE HIGHLIGHTER NEEDS, and the reason this type exists rather than a bare
/// cookie: `class_at(tree, offset)` needs a freshly parsed tree, which needs the parser and
/// the text. Bundling them makes "parse, classify, free" one call site instead of three, and
/// makes the free impossible to forget.
///
/// THE PARSER IS NOT FREED HERE. `Dl.mount` owns the process-lifetime resources -- the
/// library and the parser -- so a `Grammar` may be duplicated per frame without closing
/// anything, which is what makes `Copy` sound.
pub struct Grammar {
    /// The language this grammar parses, matching a `LanguageSpec.name`.
    language : String,
    /// The mounted shim: ten slots, all resolved.
    shim : Shim,
    /// The parser cookie from `ply_ts_parser_new`. Owned by the mount, not here.
    parser : I64
}

pub def Grammar.language_of (g : Grammar) : String :=
    match g { { language, .. } => language }

pub def Grammar.shim_of (g : Grammar) : Shim :=
    match g { { shim, .. } => shim }

pub def Grammar.parser_of (g : Grammar) : I64 :=
    match g { { parser, .. } => parser }

pub instance Copy Grammar {
    def copy (g : Grammar) : Pair Grammar Grammar :=
        let one : Grammar := { language := g.language, shim := g.shim, parser := g.parser } in
        let two : Grammar := { language := g.language, shim := g.shim, parser := g.parser } in
        Pair.pair one two
}

/// A span cookie's start byte: the high 32 bits of `start << 32 | end`.
///
/// THE PACKING IS THE SHIM'S (`ply_ts_shim.c`'s `root_span`), chosen there so the whole
/// node API fits `I64` shapes and needs no four-word `TSNode` marshal. A document over
/// 4 GiB would overflow the halves; that is the shim's stated limit, not a new one.
pub def ts_span_start (cookie : I64) : I64 := I64.shr cookie 32

/// A span cookie's end byte: the low 32 bits, via `I64.and` with `0xFFFFFFFF`.
///
/// THERE IS NO `&` OPERATOR, only the `I64.and`/`I64.shr`/`I64.shl` natives in
/// `init/src/number.mo` -- so the mask is spelled as a call. Two pure functions rather than
/// an inline expression so a test can drive the packing without a mounted grammar.
pub def ts_span_stop (cookie : I64) : I64 := I64.and cookie 0xFFFFFFFF

/// ONE PARSE, ONE CLASSIFICATION PER NAMED NODE: the tree-sitter alternative to
/// `Highlight.lex`'s state machine.
///
/// THE POINT OF MOUNTING A GRAMMAR is that the answer is syntax-aware where a lexer's is
/// not: a keyword inside a string is a string to a parse and a keyword to a lexer. So this
/// walks the root's named children once and answers `Token`s the renderer already knows how
/// to place.
///
/// A PARSE PER CALL, FREED BEFORE RETURNING, on every path that got a cookie. Full reparse
/// rather than incremental because this is the call a caller can make with nothing but text;
/// `reparse` is the one that needs a previous tree and an edit.
///
/// GATED WITH `Shim.parse_text`, WHICH IT CALLS -- the only reason a feature-off build loses
/// this def. `Grammar.classes_or_empty` and the walk below it stay ungated: they classify a
/// tree cookie already in hand, so an embedder that parses through its own bridge can still
/// use them.
#[cfg {feature := "call2si"}]
pub def Grammar.classes_of_text (g : Grammar) (text : String) : IO (List Token) := do {
    let parsed <- Shim.parse_text (Grammar.shim_of g) (Grammar.parser_of g) text;
    match parsed {
        Pair.pair tree shim => Grammar.classes_or_empty shim tree
    }
}

/// An empty parse is no tokens; otherwise classify and free.
///
/// `tree` IS AFFINE, so testing it for zero and then handing it to the classifier would be
/// two uses of one binder. This is the shape that spends it once: the zero case is decided
/// here and the other branch owns the cookie.
def Grammar.classes_or_empty (shim : Shim) (tree : I64) : IO (List Token) :=
    if I64.beq tree 0
    then IO.pure List.empty
    else Grammar.classes_then_free shim tree

/// Classify every named node, then FREE the tree -- one def, so no returning path can skip
/// the free.
def Grammar.classes_then_free (shim : Shim) (tree : I64) : IO (List Token) := do {
    let spans <- Grammar.node_spans shim tree;
    let _ <- Shim.tree_free shim tree;
    IO.pure spans
}

/// The root's named children as `Token`s.
///
/// THE COUNT IS READ ONCE and the walk is bounded by it, so `ply_ts_root_named_children` is
/// one call per parse rather than one per child.
def Grammar.node_spans (shim : Shim) (tree : I64) : IO (List Token) := do {
    let counted <- Sym.call1_i (Shim.named_children_of shim) tree;
    match counted {
        Pair.pair n _ => Grammar.walk_nodes shim tree 0 n List.empty
    }
}

/// The bounded walk, `#[partial]` rather than measured: neither `i` (which grows) nor `n`
/// (which is constant) is a subterm the structural rule can watch. It terminates because `i`
/// strictly increases toward a constant `n`, which is a fact about the arithmetic.
///
/// `#[terminating n]` IS WRONG HERE and was tried: the checker wants the measure handed a
/// strict subterm, and `n` is passed unchanged.
#[partial]
def Grammar.walk_nodes (shim : Shim) (tree : I64) (i : I64) (n : I64) (acc : List Token)
    : IO (List Token) :=
    if Bool.not (i < n)
    then IO.pure (List.reverse acc)
    else Grammar.walk_one shim tree i n acc

/// One child, then on. `#[partial]` for the same reason `walk_nodes` is: it hands the walk
/// back with `i + 1`, which no structural measure can watch.
#[partial]
def Grammar.walk_one (shim : Shim) (tree : I64) (i : I64) (n : I64) (acc : List Token)
    : IO (List Token) := do {
    let child <- Sym.call2_ii (Shim.named_child_of shim) tree i;
    match child {
        Pair.pair cookie _ => do {
            let next <- Grammar.span_token shim tree cookie acc;
            Grammar.walk_nodes shim tree (i + 1) n next
        }
    }
}

/// One child's span appended when it is non-empty.
def Grammar.span_token (shim : Shim) (tree : I64) (cookie : I64) (acc : List Token)
    : IO (List Token) :=
    Grammar.span_token_at shim tree (ts_span_start cookie) (ts_span_stop cookie) acc

/// The split span, so `start` and `stop` are plain words and a zero-width node costs no call:
/// a token of no length cannot be painted, so it is skipped rather than classified.
///
/// THE CLASS IS ASKED AT THE SPAN'S START, which is the node's own first byte: `class_at` is
/// an offset classifier, so asking elsewhere would answer the enclosing node's kind and paint
/// every child alike.
def Grammar.span_token_at (shim : Shim) (tree : I64) (start : I64) (stop : I64)
    (acc : List Token) : IO (List Token) :=
    if Bool.not (start < stop)
    then IO.pure acc
    else do {
        let cls <- Sym.call2_ii (Shim.class_at_of shim) tree start;
        match cls {
            Pair.pair k _ =>
                IO.pure (List.cons (Token.mk start (stop - start) (ts_kind_of_class k)) acc)
        }
    }

// ── Incremental reparse ─────────────────────────────────────────────────────

/// One edit, in the two numbers `ts_tree_edit` wants plus the old span's end.
///
/// BYTE OFFSETS, NOT POINTS. The shim derives `TSPoint`s from the offsets against the text it
/// remembers, so the Monad side never computes a line/column pair and there is exactly one
/// answer in the program to how a column is counted.
pub struct Edit {
    /// Where the changed span starts.
    start_byte : I64,
    /// Where the OLD text's changed span ended.
    old_end_byte : I64,
    /// Where the NEW text's changed span ends.
    new_end_byte : I64
}

pub def Edit.start_of (e : Edit) : I64 := match e { { start_byte, .. } => start_byte }
pub def Edit.old_end_of (e : Edit) : I64 := match e { { old_end_byte, .. } => old_end_byte }
pub def Edit.new_end_of (e : Edit) : I64 := match e { { new_end_byte, .. } => new_end_byte }

pub instance Copy Edit {
    def copy (e : Edit) : Pair Edit Edit :=
        let one : Edit :=
            { start_byte := e.start_byte, old_end_byte := e.old_end_byte,
                new_end_byte := e.new_end_byte } in
        let two : Edit :=
            { start_byte := e.start_byte, old_end_byte := e.old_end_byte,
                new_end_byte := e.new_end_byte } in
        Pair.pair one two
}

/// ONE BUFFER `Change` AS AN `Edit`. The old span is `[start, stop)`; the new one is the same
/// start with the replacement's length, so `new_end = start + length text`.
///
/// A REPLACEMENT'S LENGTH IS IN BYTES AND `String.length` IS BYTES, so this needs no encoding
/// conversion -- which is why the `Edit` carries offsets rather than points in the first
/// place.
pub def Edit.of_change (c : Change) : Edit :=
    match c {
        { start, stop, text } => Edit.of_span start stop (String.length text)
    }

/// The primitive form, so `of_change` reads as one line.
pub def Edit.of_span (start : I64) (stop : I64) (new_len : I64) : Edit :=
    { start_byte := start, old_end_byte := stop, new_end_byte := start + new_len }

/// REPARSE A BUFFER AFTER AN EDIT, reusing the previous tree.
///
/// THE INCREMENTAL PARSE: the shim diffs the text it remembered against `text`, edits the old
/// tree in place and parses over the new text with it as the reuse hint, so tree-sitter reuses
/// every unchanged subtree. `old_tree` is CONSUMED -- the edit is applied to it destructively
/// -- and the answer is a new cookie, so a caller must store the new one and not the old.
///
/// THE CALLER OWNS THE ANSWERING TREE: pass it back here next time, or free it. The pair is
/// `(tree, tokens)` because a reparse has two facts to report and returning only the tokens
/// would make the tree unaddressable -- the leak this shape exists to prevent.
///
/// A ZERO COOKIE IS `0` IN THE PAIR, not an error: the caller sees "no tree" and falls back to
/// the lexical highlighter for that frame, which is the rule this whole path uses.
///
/// GATED WITH THE BRIDGE: `Sym.call2_si` carries both words the reparse needs, so this def
/// does not exist in a feature-off build. `Grammar.reparse_go`/`reparse_pair` DO -- they
/// shape an answer already returned -- which is deliberate: the gate should cost the caller
/// the call that needs the missing native, and nothing else.
#[cfg {feature := "call2si"}]
pub def Grammar.reparse (g : Grammar) (old_tree : I64) (text : String)
    : IO (Pair I64 (List Token)) := do {
    let parsed <- Sym.call2_si (Shim.reparse_of (Grammar.shim_of g)) text old_tree;
    match parsed {
        Pair.pair tree back => Grammar.reparse_go (Shim.reparse_keep back
            (Grammar.shim_of g)) tree
    }
}

/// The two facts a reparse reports, from ONE use of `tree`.
///
/// `I64` HAS `Copy`, so `Clone.clone` would also work; the shape here is the one that does not
/// need it: the cookie is read once into the pair and the token walk is handed the SAME value
/// through an annotated parameter, which is a use the affine checker counts once because
/// `parse_int` is `Copy`.
def Grammar.reparse_go (shim : Shim) (tree : I64) : IO (Pair I64 (List Token)) := do {
    let tokens <- Grammar.classes_or_empty shim tree;
    Grammar.reparse_pair tree tokens
}

/// `(tree, tokens)`. Split out so `tree` reaches here as a WRITTEN-type parameter: a binder
/// out of a `Pair`'s generic field is attributed with the declared type variable, which is
/// the same univalence gap `main.mo`'s attach path documents.
def Grammar.reparse_pair (tree : I64) (tokens : List Token) : IO (Pair I64 (List Token)) :=
    IO.pure (Pair.pair tree tokens)
