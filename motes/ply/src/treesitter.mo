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
    Signature.unit_to_i64, Signature.i64_to_i64, Signature.i64_i64_to_i64}
use dl::call {Sym.call0_i, Sym.call1_i, Sym.call2_ii}
use contract::contract {Contract, Assumptions, Identity, Contract.render}
use contract::shape {SymSig, AbiShape}

// `TokenKind` is the vocabulary this module's output speaks: the shim's numeric
// classes are mapped onto exactly these constructors, so the tree-sitter path and the
// lexical path produce the SAME kind of token and `view.mo`'s three-layer merge needs
// no second code path.
use lib::highlight {TokenKind}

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

/// `ply_ts_parse`'s REAL shape: THREE words. Its C signature is
/// `(parser_cookie, text_ptr, len)`, and text cannot cross any existing bridge --
/// `Dl.call2_ii` is `fn(i64,i64)->i64`, so the text pointer is a word the Monad
/// side has no way to produce. The contract can still DESCRIBE the slot (a
/// contract describes a surface; `Dl.lookup` and the call bridges are what refuse
/// an unusable shape), and describing it correctly is what makes `mount` succeed
/// so the slots that ARE callable can be used.
///
/// Built from `ts_sig` rather than from a `Marshal` because no `Marshal` names
/// three words, and widening the marshal algebra for one slot would add a bridge,
/// a codegen row and a runtime function that nothing calls yet.
pub def ts_export_three (name : String) : SymSig :=
    ts_sig name
        [AbiShape.ts_i64, AbiShape.ts_i64, AbiShape.ts_i64] AbiShape.ts_i64

/// An export, from a `Marshal` rather than from hand-written shapes -- so the
/// contract this module mounts against is built by the SAME function `Dl.lookup`
/// builds each symbol's expectation from (`contract_sig`). That is the property that
/// keeps the two from disagreeing.
def ts_export (name : String) (shape : Marshal) : SymSig :=
    contract_sig name name shape

/// THE EXPECTED SURFACE. Thirteen exports.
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
            ts_export_three "ply_ts_parse",
            ts_export "ply_ts_parser_free" Marshal.ss1_i_v,
            ts_export "ply_ts_parser_new" Marshal.ss0_i,
            ts_export "ply_ts_parser_set_language" Marshal.ss2_i_ii,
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
    /// `ply_ts_class_at(tree, offset) -> class`.
    class_at : Sym (I64 -> I64 -> I64),
    /// `ply_ts_has_error(tree) -> 0|1`. ONE ARGUMENT. The first cut declared this
    /// `Unit -> I64` while `Shim.syntax_error` took a `tree` it never passed --
    /// `Sym.call0_i` on a one-argument function, which is the measured
    /// `monad_get_field` crash `std::dl` documents, not merely a wrong answer.
    has_error : Sym (I64 -> I64)
}

/// A `Shim` is a record of handles into a library that stays open for the editor's
/// life. Duplicating one is sharing the handle; nothing here closes it twice.
pub instance Copy Shim {
    def copy (s : Shim) : Pair Shim Shim :=
        let one : Shim :=
            { parser_new := s.parser_new, set_language := s.set_language,
                root_span := s.root_span, named_child := s.named_child,
                class_at := s.class_at, has_error := s.has_error } in
        let two : Shim :=
            { parser_new := s.parser_new, set_language := s.set_language,
                root_span := s.root_span, named_child := s.named_child,
                class_at := s.class_at, has_error := s.has_error } in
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

/// Resolve the slots the hot path needs, one per def so each `Contracted` binder is
/// spent on the single `Dl.lookup` that consumes it.
///
/// `ply_ts_parse` IS NOT RESOLVED: its shape (three words, the middle one a text
/// pointer) has no `Sym.call*` bridge, so a `Sym` for it could not be called. It is
/// described in `ts_contract` so the mount gate agrees with the C side, and this
/// list stops where callability stops.
def ts_slots (c : Contracted) : IO (Result TsError Shim) := do {
    let r1 <- Dl.lookup c "ply_ts_parser_new" ts_unit_i64_sig;
    match r1 {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok s1 => ts_slot2 c s1
    }
}

/// The second slot.
def ts_slot2 (c : Contracted) (parser_new : Sym (Unit -> I64))
    : IO (Result TsError Shim) := do {
    let r2 <- Dl.lookup c "ply_ts_parser_set_language" ts_two_i64_sig;
    match r2 {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok s2 => ts_slot3 c parser_new s2
    }
}

/// The third: the root span, a ONE-argument tree slot.
def ts_slot3 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) : IO (Result TsError Shim) := do {
    let r3 <- Dl.lookup c "ply_ts_root_span" ts_one_i64_sig;
    match r3 {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok s3 => ts_slot4 c parser_new set_language s3
    }
}

/// The fourth: named children of the root, by index.
def ts_slot4 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (root_span : Sym (I64 -> I64))
    : IO (Result TsError Shim) := do {
    let r4 <- Dl.lookup c "ply_ts_root_named_child" ts_two_i64_sig;
    match r4 {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok s4 => ts_slot5 c parser_new set_language root_span s4
    }
}

/// The fifth: the classifier, which is what the highlighter actually asks.
def ts_slot5 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (root_span : Sym (I64 -> I64))
    (named_child : Sym (I64 -> I64 -> I64)) : IO (Result TsError Shim) := do {
    let r5 <- Dl.lookup c "ply_ts_class_at" ts_two_i64_sig;
    match r5 {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok s5 => ts_slot6 c parser_new set_language root_span named_child s5
    }
}

/// The sixth, and the assembly. `c` is deliberately NOT shut down (see
/// `ts_after_mount`), so it is passed and dropped -- naming that intent rather than
/// leaving an unused affine binder for the checker to refuse.
def ts_slot6 (c : Contracted) (parser_new : Sym (Unit -> I64))
    (set_language : Sym (I64 -> I64 -> I64)) (root_span : Sym (I64 -> I64))
    (named_child : Sym (I64 -> I64 -> I64)) (class_at : Sym (I64 -> I64 -> I64))
    : IO (Result TsError Shim) := do {
    let r6 <- Dl.lookup c "ply_ts_has_error" ts_one_i64_sig;
    match r6 {
        Result.err e => IO.pure (Result.err (TsError.lookup (LookupError.show e))),
        Result.ok s6 =>
            let shim : Shim := {
                parser_new := parser_new,
                set_language := set_language,
                root_span := root_span,
                named_child := named_child,
                class_at := class_at,
                has_error := s6,
            } in
            IO.pure (Result.ok shim)
    }
}

// ── Slots as typed calls ──────────────────────────────────────────────────

/// Create a parser: `ply_ts_parser_new()`. 0 means "no cookie".
///
/// `Sym.call*` HANDS THE SYMBOL BACK rather than consuming it (`call.mo`'s header:
/// "`Pair` is the threading shape -- `Shared` was an attempt to avoid it, and it does
/// not work"), so each bridge below answers `(result, shim)` and the caller threads.
pub def Shim.new_parser (s : Shim) : IO (Pair I64 Shim) := do {
    let paired <- Sym.call0_i (Shim.parser_new_of s);
    match paired {
        Pair.pair v back => IO.pure (Pair.pair v (Shim.with_parser_new s back))
    }
}

/// Point the parser at a grammar: the address `dlsym` produced for the grammar's
/// exported language function. Answers 1 on success, 0 on failure.
pub def Shim.attach (s : Shim) (parser : I64) (grammar_fn : I64)
    : IO (Pair I64 Shim) := do {
    let paired <- Sym.call2_ii (Shim.set_language_of s) parser grammar_fn;
    match paired {
        Pair.pair v back => IO.pure (Pair.pair v (Shim.with_set_language s back))
    }
}

/// Whether the current tree has a syntax error anywhere -- the "the grammar is not
/// keeping up" signal. A partial tree still colors correctly, so this is REPORTED,
/// never used to suppress highlighting.
pub def Shim.syntax_error (s : Shim) (tree : I64) : IO (Pair Bool Shim) := do {
    let paired <- Sym.call1_i (Shim.has_error_of s) tree;
    match paired {
        Pair.pair v back =>
            IO.pure (Pair.pair (Bool.not (I64.beq v 0)) (Shim.with_has_error s back))
    }
}

/// The tree-sitter class of `offset`, as a `TokenKind`.
///
/// THE SHIM'S CLASS NUMBERS ARE THIS MOTE'S `TokenKind` NUMBERS BY CONSTRUCTION
/// (`ply_ts_shim.c`'s `TS_CLASS_*` constants), so the mapping is a total match rather
/// than a table -- and an unrecognized number falls back to `plain`, the safe way to
/// be wrong.
pub def Shim.kind_at (s : Shim) (tree : I64) (offset : I64)
    : IO (Pair TokenKind Shim) := do {
    let paired <- Sym.call2_ii (Shim.class_at_of s) tree offset;
    match paired {
        Pair.pair v back =>
            // THE CLASS ARRIVES AS AN UNTYPED WORD, so it is named as one before the
            // ladder reads it -- an inferred binder here is what made the checker
            // refuse `ts_kind_of_class`.
            let class_word : I64 := v in
            IO.pure (Pair.pair (ts_kind_of_class class_word) (Shim.with_class_at s back))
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

pub def Shim.class_at_of (s : Shim) : Sym (I64 -> I64 -> I64) :=
    match s { { class_at, .. } => class_at }

pub def Shim.has_error_of (s : Shim) : Sym (I64 -> I64) :=
    match s { { has_error, .. } => has_error }

pub def Shim.with_parser_new (s : Shim) (v : Sym (Unit -> I64)) : Shim :=
    let s2 := s in
    match s2 {
        { set_language, root_span, named_child, class_at, has_error, .. } =>
            { parser_new := v, set_language := set_language, root_span := root_span,
                named_child := named_child, class_at := class_at, has_error := has_error }
    }

pub def Shim.with_set_language (s : Shim) (v : Sym (I64 -> I64 -> I64)) : Shim :=
    let s2 := s in
    match s2 {
        { parser_new, root_span, named_child, class_at, has_error, .. } =>
            { parser_new := parser_new, set_language := v, root_span := root_span,
                named_child := named_child, class_at := class_at, has_error := has_error }
    }

pub def Shim.with_class_at (s : Shim) (v : Sym (I64 -> I64 -> I64)) : Shim :=
    let s2 := s in
    match s2 {
        { parser_new, set_language, root_span, named_child, has_error, .. } =>
            { parser_new := parser_new, set_language := set_language, root_span := root_span,
                named_child := named_child, class_at := v, has_error := has_error }
    }

pub def Shim.with_has_error (s : Shim) (v : Sym (I64 -> I64)) : Shim :=
    let s2 := s in
    match s2 {
        { parser_new, set_language, root_span, named_child, class_at, .. } =>
            { parser_new := parser_new, set_language := set_language, root_span := root_span,
                named_child := named_child, class_at := class_at, has_error := v }
    }
