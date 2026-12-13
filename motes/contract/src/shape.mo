// contract / shape -- `AbiShape`, the canonical STRUCTURAL shape of one ABI
// type, and the signature records built from it.
//
// WHY `AbiShape` AND NOT `TypeShape`: `init/src/meta.mo:83` already declares a
// `TypeShape` (the meta-evaluator's normalized view of a `TypeInfo`), and the
// prelude is AMBIENT in every module. Two declarations of one name meet at
// elaboration, where a bare constructor becomes
//
//   cannot resolve `{ .. }`: the matched value's type isn't known here
//
// -- an error with no mention of the collision, in a file that looks correct, on a
// path `monad check` on one file passes (measured 2026-12-12: three decls, none of
// them touched). Renaming ours is the fix, and the `Abi` prefix says which shape
// this is: the one at an artifact boundary.
//
// WHY STRUCTURAL AND NOT `show_term`: `lang/src/pretty.mo`'s pretty printer
// emits presentation syntax (`" : "`, `.`-vs-`::` spellings) and is used for
// diagnostics. Its output is not a function of the type alone, so hashing it
// would make a cosmetic reformat an ABI break. Two motes can also spell ONE
// type differently, and two motes can spell two DIFFERENT types identically;
// both cases must be decided by shape, which is what `AbiShape` is for.
//
// A DELIBERATE CONSEQUENCE, stated rather than discovered later: structural
// comparison is not semantic. Two types equal up to a `newtype` are different
// contracts, because the marshal differs.
//
// `Copy` IS REQUIRED, on both `AbiShape` and `SymSig`. `render` and a
// structural comparison each walk one value more than once, and the affine
// rule counts that as two uses. The instance is a genuine no-op (an immutable
// two-word record sharing one list), not an escape hatch: it is what says
// "reading this twice is safe", which is exactly true here.
//
// The manual instance rather than a derive: these are recursive types with
// `List` payloads, Region-classified and never freed individually, which is
// the same reasoning `llvm/src/target.mo`'s `TargetSpec` gives for its own
// hand-written instance.
use std::list {List.intercalate}

/// One ABI type, canonically.
///
/// `ts_bytes` is the `(ptr, len)` pair a string crosses as, and is distinct
/// from `ts_ptr` because the MARSHAL differs and the marshal is the ABI.
///
/// `ts_opaque` is the escape hatch for a type the boundary must not interpret.
/// Its `name` is compared as TEXT, and that is intentional: it is the contract
/// saying "this is the same handle type", and nothing more can be checked. It
/// is the contract-level mirror of `plans/implementations/named-opaque-handles.md`
/// -- inside one program a handle's identity is a TYPE, and across an artifact
/// boundary it degrades to a NAME because that is all a boundary can check.
///
/// Field order in `ts_struct` is SIGNIFICANT and recorded as written: a struct
/// reordering is an ABI break and must not hash the same.
pub type AbiShape {
    ts_i64,
    ts_i32,
    ts_u32,
    ts_f64,
    ts_f32,
    ts_bool,
    ts_unit,
    ts_bytes,
    ts_ptr,
    ts_opaque (name : String),
    ts_list (element : AbiShape),
    ts_option (element : AbiShape),
    ts_struct (name : String) (fields : List (Pair String AbiShape)),
    ts_fn (params : List AbiShape) (ret : AbiShape),
}

pub instance Copy AbiShape {
    def copy (s : AbiShape) : Pair AbiShape AbiShape := Pair.pair s s
}

/// `shape`'s canonical text. THE ONLY RENDERER THE HASH MAY USE; anything else
/// reintroduces the pretty-printer problem this file exists to avoid.
///
/// The grammar is deliberately boring and unambiguous: constructors nest in
/// parentheses, struct fields are `name:shape` in declared order, and nothing
/// carries whitespace that a reformat could change.
#[partial]
pub def AbiShape.render (s : AbiShape) : String := match s {
    AbiShape.ts_i64 => "i64",
    AbiShape.ts_i32 => "i32",
    AbiShape.ts_u32 => "u32",
    AbiShape.ts_f64 => "f64",
    AbiShape.ts_f32 => "f32",
    AbiShape.ts_bool => "bool",
    AbiShape.ts_unit => "unit",
    AbiShape.ts_bytes => "bytes",
    AbiShape.ts_ptr => "ptr",
    AbiShape.ts_opaque name => "opaque(" ++ name ++ ")",
    AbiShape.ts_list element => "list(" ++ AbiShape.render element ++ ")",
    AbiShape.ts_option element => "option(" ++ AbiShape.render element ++ ")",
    AbiShape.ts_struct name fields =>
        "struct(" ++ name ++ ";"
            ++ render_fields fields ++ ")",
    AbiShape.ts_fn params ret =>
        "fn(" ++ render_shapes params ++ ")->" ++ AbiShape.render ret,
}

/// One field as `name:shape`.
///
/// `match p { Pair.pair n s => ... }` at the TOP of the body, destructuring
/// both halves in one pattern: reading `p` twice through two accessor defs is
/// the affine rule's "used 2 times" (a `Copy` instance does not help -- it is
/// resolved by type HEAD, so an instance on `Pair String AbiShape` does not
/// reach the generic `Pair A B` the rule is looking at). One destructure binds
/// both halves from a single use, which is the shape that actually works.
#[partial]
def render_field (p : Pair String AbiShape) : String :=
    match p { Pair.pair n s => n ++ ":" ++ AbiShape.render s }

/// `name:shape` joined by `,`, in declared order.
///
/// `List.intercalate` over the mapped field texts rather than a hand-written
/// recursive join: the recursive version needs `rest` twice (as the match
/// scrutinee and as the recursive argument), which the affine rule rejects.
#[partial]
def render_fields (fields : List (Pair String AbiShape)) : String :=
    List.intercalate "," (List.map render_field fields)

/// The same for a parameter list.
#[partial]
def render_shapes (shapes : List AbiShape) : String :=
    List.intercalate "," (List.map AbiShape.render shapes)

/// Structural equality, by the SAME grammar `render` prints. Two shapes are
/// equal exactly when they render identically, which is the property that lets
/// the digest be trusted: `render` is canonical, so equal digests mean equal
/// shapes.
#[partial]
pub def AbiShape.eq (a : AbiShape) (b : AbiShape) : Bool :=
    String.beq (AbiShape.render a) (AbiShape.render b)

/// One exported or required symbol: its plain name, its qualified symbol, and
/// its marshalled ABI signature.
///
/// `plain` is what `dlsym` is handed; `qualified` is what codegen actually
/// names a def. Recording both is the fix for the measured gap
/// `abi-contract.md` Phase 1 records: on native an exported def emitted only
/// under `qualified`, so `dlsym("foo")` missed even when the code was present.
pub struct SymSig {
    plain : String,
    qualified : String,
    params : List AbiShape,
    ret : AbiShape,
}

/// `SymSig` is read by `render` (three fields), by `Contract.compare`
/// (all four) and by the sort key, so the affine rule needs the instance.
pub instance Copy SymSig {
    def copy (s : SymSig) : Pair SymSig SymSig := Pair.pair s s
}

/// `sym`'s canonical text: `name qualified params -> ret`, one symbol per line
/// in a contract.
///
/// The QUALIFIED name is part of the text (not just the plain one) because it
/// is part of the ABI: a dependent's `monad_extern_*` wrapper binds the
/// qualified symbol, so two artifacts agreeing on `plain` and disagreeing on
/// `qualified` are NOT interchangeable.
#[partial]
pub def SymSig.render (s : SymSig) : String :=
    // FIELD NAMES, not four positional binders: `SymSig` is a struct, and a
    // positional pattern wide enough to reach `params`/`ret` by position is
    // exactly what the style ratchet exists to catch -- a field added to the
    // middle of this record would silently re-bind every name after it.
    match s {
        SymSig.mk {plain, qualified, params, ret} =>
            plain ++ " " ++ qualified ++ signature_tail params ret,
    }

/// `" params -> ret"`, or `" -> ret"` when there are no params.
///
/// The empty case is spelled out rather than left to string concatenation
/// because `" " ++ "" ++ " -> "` renders a DOUBLE space. The canonical text is
/// meant to be read and diffed by a human, so a stray space is a defect in the
/// format rather than a cosmetic detail -- and it would be baked into every
/// artifact's recorded contract.
///
/// The two arms exist because `params` is AFFINE: naming it again after the
/// match is a second use, so the `List.cons` arm renders the tail from `rest`
/// rather than from the whole list.
#[partial]
def signature_tail (params : List AbiShape) (ret : AbiShape) : String :=
    match params {
        List.empty => " -> " ++ AbiShape.render ret,
        List.cons head rest => " " ++ shape_join (AbiShape.render head) rest
            ++ " -> " ++ AbiShape.render ret,
    }

/// `head`, then `rest` comma-joined. `List.intercalate` is skipped here for the
/// same reason: it would want `rest` a second time, and this arm already has it.
#[partial]
def shape_join (head : String) (rest : List AbiShape) : String :=
    match rest {
        List.empty => head,
        List.cons next more => head ++ "," ++ shape_join (AbiShape.render next) more,
    }

/// `a` sorts before `b` by plain name, then by full rendered signature.
///
/// Sorted by PLAIN NAME FIRST so the canonical order is the order a reader
/// looks things up by; the rendered signature breaks ties so two symbols that
/// share a plain name (a duplicate, which `validate_export_defs` rejects but a
/// contract can still describe) have a deterministic order rather than
/// inheriting declaration order.
#[partial]
pub def SymSig.lt (a : SymSig) (b : SymSig) : Bool :=
    if String.beq a.plain b.plain
    then String.lt (SymSig.render a) (SymSig.render b)
    else String.lt a.plain b.plain

/// `a` and `b` describe the same symbol.
#[partial]
pub def SymSig.eq (a : SymSig) (b : SymSig) : Bool :=
    String.beq a.plain b.plain && String.beq (SymSig.render a) (SymSig.render b)
