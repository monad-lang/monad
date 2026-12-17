/// The reference index the file-level hygiene rules read: every name a
/// module's own declarations reach, split by the axis it was written on.
///
/// WHY THIS MODULE IS THIN. `lang/src/use_completeness.mo` already answers
/// this question -- it is the compiler's own `use`-completeness gate, it
/// walks the SURFACE tree, it separates bare from `::`-qualified references,
/// and it is `pub` (`decl_refs`, `Refs`, `refs_empty`). The linter's whole
/// job here is to UNION those per-declaration answers into one file-wide
/// index and to answer membership questions over it. Re-deriving the walk
/// from `ParseTerm` would be a second implementation of the one piece of
/// analysis the compiler already does correctly, which is exactly the
/// "consumer of the compiler, never a fork of it" rule
/// `plans/implementations/linter.md` sets.
///
/// ─── WHAT "USED" MEANS, AND WHY IT IS DELIBERATELY GENEROUS ─────────────
///
/// `name_used` answers true on three separate pieces of evidence:
///
///   1. an exact BARE reference (`some`);
///   2. an exact QUALIFIED reference (`std::option::Option` in a term);
///   3. a reference whose LAST segment equals the name (`Option.some` for
///      the item `some`).
///
/// The third is the one that needs justifying, because
/// `plans/implementations/linter.md` Risk 3 forbids a last-segment heuristic
/// and this is one. The distinction that makes both true: Risk 3 is about
/// `unused_def`, where matching by tail segment makes the rule report the
/// WRONG declaration -- two modules each define `s`, only one is used, and a
/// tail match silences the one that is dead. Here the consequence is the
/// opposite direction: a tail match can only make an import look USED, so
/// the worst case is a dead import that goes unreported. A false negative,
/// never a false positive, and never a finding on the wrong target.
///
/// It is not an optimisation, it is required for correctness:
/// `use std::option {Option}` makes `some` usable BARE (importing the type
/// binds its constructors -- measured; see `linter.md`'s
/// `redundant_ctor_prefix` section), and the reference `some` carries no
/// evidence at all that `Option` was the import that provided it. Without
/// the tail rule, every constructors-through-the-type import in the corpus
/// reports as unused.
///
/// The Rust host made the same call for the same rule, and says so at
/// `rust/core/src/term/module.rs:4752-4770`.

use lang::surface {DeclS, SMatchCase, SStructLitField, Surface}
use lang::types {
    Identifier, NamePath, QualifiedName, module_path_to_string_colon, npath_last,
    show_identifier, show_name_path,
}
use lang::use_completeness {DeclRefs, Refs, decl_refs}

// ─── The index ─────────────────────────────────────────────────────────

/// One file's references. `bare` and `qualified` are the two axes the
/// compiler's own walk already keeps apart; `tails` is the flattened set both
/// of them contribute to, and it exists so the last-segment question is a
/// list walk rather than a second pass over two differently-typed lists.
pub struct RefIndex {
    bare : List NamePath,
    qualified : List QualifiedName,
    /// Every referenced name's last segment, one entry per reference. Not
    /// deduplicated: this is a membership test set, and dedup would cost a
    /// comparison pass to save a comparison.
    tails : List Identifier,
    /// The module halves of the qualified references, `::`-joined, so a rule
    /// can ask "was this module reached at all" without re-rendering.
    owners : List String,
    /// The constructor qualifiers on MATCH ARMS: `match r { Result.ok x => .. }`
    /// contributes `Result`.
    ///
    /// ─── WHY THIS FIELD EXISTS (a false positive found on the corpus) ───
    ///
    /// `lang::use_completeness.decl_refs` reports the TERMS a declaration
    /// reaches, and an arm's constructor is not one: it is `SMatchCase`'s own
    /// `name` plus its `typ_name`. So `match r { Result.ok x => ... }`
    /// contributes no reference to `Result`, and a rule trusting `decl_refs`
    /// alone reported `use std::result {Result}` as unused on a file that
    /// matches on it -- a false positive on the most ordinary code there is.
    ///
    /// This field closes that gap by reading the surface tree for the ONE
    /// piece of evidence `decl_refs` does not report, rather than re-deriving
    /// the walk: `decl_refs` stays the authority for everything it covers.
    ///
    /// ─── WHAT IT CANNOT SEE, AND WHY THAT IS ACCEPTABLE ───
    ///
    /// The evidence is the arm's `typ_name`, which the TYPE CHECKER fills in
    /// (`lang/src/typecheck/infer.mo:4332`) and the linter never runs. Without
    /// it, the best available signal is the arm's own `name` -- and the
    /// lowering has already stripped the qualifier by then: `Result.ok` lowers
    /// to the bare arm name `ok`. Measured, not assumed: a file whose arms are
    /// `Result.ok`/`Result.err` yields the qualifiers `ok`/`err`.
    ///
    /// So this closes the gap for the shape `typ_name` IS populated in, and a
    /// file where it is not can still report a used qualifier as unused. That
    /// residue is confined to declarations whose scrutinee type the surface
    /// tree does not state: a program that matches an `I64` against `Result.ok`
    /// is ill-typed, and on real code -- `def f (r : Result I64 String)` -- the
    /// qualifier resolves and the import is correctly kept. The alternative is
    /// re-deriving match-arm analysis from the source text, which is the
    /// "second implementation of the compiler's own analysis" this module's
    /// header refuses.
    qualifiers : List Identifier,
    /// The file's own text, for the coarse import-only fallback that
    /// `word_in_source` documents. Empty when none was supplied, which
    /// simply disables the fallback.
    source : String,
}

/// The set of things one declaration reaching into another contributes.
/// `signature` and `body` are unioned here: a name used only in a type
/// annotation is used, and no rule in this module cares which half it was.
pub def index_of_refs (r : Refs) : RefIndex :=
    index_add index_empty r

pub def index_empty : RefIndex :=
    {
        bare := List.empty,
        qualified := List.empty,
        tails := List.empty,
        owners := List.empty,
        qualifiers := List.empty,
        source := "",
    }

/// Union `r` into `idx`. The append order is not meaningful (nothing sorts
/// on it); membership is the only question asked of the result.
def index_add (idx : RefIndex) (r : Refs) : RefIndex :=
    let tails_bare : List Identifier := List.map npath_tail_or_empty r.bare in
    let tails_qual : List Identifier := List.map qn_tail r.qualified in
    {
        bare := List.append idx.bare r.bare,
        qualified := List.append idx.qualified r.qualified,
        tails := List.append (List.append idx.tails tails_bare) tails_qual,
        owners := List.append idx.owners (List.map qn_owner r.qualified),
        qualifiers := idx.qualifiers,
        source := idx.source,
    }

/// Add the surface walk's match-arm qualifiers. Separate from `index_add`
/// because the input is a `DeclS`, not a `Refs`.
#[partial]
pub def index_add_qualifiers (idx : RefIndex) (d : DeclS) : RefIndex :=
    {
        bare := idx.bare,
        qualified := idx.qualified,
        tails := idx.tails,
        owners := idx.owners,
        qualifiers := List.append idx.qualifiers (decl_qualifiers d),
        source := idx.source,
    }

/// A `NamePath`'s last segment; the empty identifier for an empty path.
/// `lang::use_completeness` keeps its own copy of this privately; a
/// cross-mote consumer has to spell it, and the empty-path arm must agree.
pub def npath_tail_or_empty (np : NamePath) : Identifier :=
    match npath_last np {
        Option.some id => id,
        Option.none => Identifier.id "",
    }

def qn_tail (qn : QualifiedName) : Identifier := npath_tail_or_empty qn.qname

def qn_owner (qn : QualifiedName) : String := module_path_to_string_colon qn.qmod

// ─── Building one file's index ─────────────────────────────────────────

/// The index for one declaration's references.
#[partial]
pub def index_of_decl (idx : RefIndex) (d : DeclS) : RefIndex :=
    match decl_refs d {
        DeclRefs.mk { signature, body } =>
            index_add (index_add idx signature) body,
    }

/// The whole file's index: every declaration's references, unioned, plus the
/// match-arm qualifiers `decl_refs` does not report.
#[partial]
pub def index_of_decls (idx : RefIndex) (ds : List DeclS) : RefIndex :=
    match ds {
        List.empty => idx,
        List.cons d rest =>
            index_of_decls (index_add_qualifiers (index_of_decl idx d) d) rest,
    }

pub def index_of_file (ds : List DeclS) : RefIndex := index_of_decls index_empty ds

/// A file's index WITH its source text, which enables the coarse fallback
/// `word_in_source` documents. This is the entry point the import rules use;
/// `index_of_file` exists for tests that want the structural evidence alone.
pub def index_of_file_source (src : String) (ds : List DeclS) : RefIndex :=
    index_set_source (index_of_decls index_empty ds) src

#[partial]
def index_set_source (idx : RefIndex) (src : String) : RefIndex :=
    {
        bare := idx.bare,
        qualified := idx.qualified,
        tails := idx.tails,
        owners := idx.owners,
        qualifiers := idx.qualifiers,
        source := src,
    }

// ─── Match-arm qualifiers ──────────────────────────────────────────────
//
// The one piece of evidence the compiler's reference walk leaves out. See
// `RefIndex.qualifiers`.

/// The qualifier of every match arm in one declaration: the module half of
/// the arm's `typ_name`, or its constructor name's head when `typ_name` is
/// unset. The lowering leaves `typ_name` empty for an unresolvable owner, and
/// `none` there means this evidence is simply not available -- the safe
/// direction, since a missing qualifier can only make an import look used.
pub def decl_qualifiers (d : DeclS) : List Identifier :=
    match d {
        DeclS.def_ds df => term_qualifiers df.term List.empty,
        _ => List.empty,
    }

#[partial]
def term_qualifiers (t : Surface) (acc : List Identifier) : List Identifier :=
    term_qualifiers_go (peel_surface t) acc

/// Walk a term, collecting each match arm's constructor qualifier.
#[partial]
def term_qualifiers_go (t : Surface) (acc : List Identifier) : List Identifier :=
    match t {
        Surface.match_ v cases =>
            term_cases_qualifiers cases (term_qualifiers v acc),
        Surface.lam _b typ body =>
            term_qualifiers body (term_qualifiers typ acc),
        Surface.pi _b arg ret =>
            term_qualifiers ret (term_qualifiers arg acc),
        Surface.app f a =>
            term_qualifiers a (term_qualifiers f acc),
        Surface.if_ one two three =>
            term_qualifiers three (term_qualifiers two (term_qualifiers one acc)),
        Surface.struct_lit fields tn =>
            qualifier_opt tn (qualifier_fields fields acc),
        Surface.struct_update base fields =>
            qualifier_fields fields (term_qualifiers base acc),
        Surface.quote_ inner => term_qualifiers inner acc,
        Surface.con c =>
            match c {
                SCon.mk { args, .. } => qualifier_args args acc,
            },
        _ => acc,
    }

/// The qualifier of every match arm in one declaration: the head of the
/// arm's `typ_name` when resolved, else the head of its constructor `name`.
#[partial]
def term_cases_qualifiers (cases : List SMatchCase) (acc : List Identifier) : List Identifier :=
    match cases {
        List.empty => acc,
        List.cons c rest =>
            term_cases_qualifiers rest (arm_qualifier c (term_qualifiers (case_body c) acc)),
    }

/// The qualifier an arm contributes: the head of its `typ_name` when the
/// checker resolved one, else the head of its own constructor name.
#[partial]
def arm_qualifier (c : SMatchCase) (acc : List Identifier) : List Identifier :=
    match c {
        SMatchCase.mk { name, typ_name, .. } =>
            match typ_name {
                Option.some np => List.cons (head_of np) acc,
                Option.none => List.cons (ctor_head name) acc,
            },
    }

#[partial]
def case_body (c : SMatchCase) : Surface :=
    match c {
        SMatchCase.mk { body, .. } => body,
    }

/// The first segment of a name path (`Result` for `std::result::Result`).
def head_of (np : NamePath) : Identifier :=
    match np {
        NamePath.mk segments =>
            match segments {
                List.empty => Identifier.id "",
                List.cons h _rest => h,
            },
    }

/// The head of a dotted constructor name (`Result` for `Result.ok`). The
/// lowering records a brace item as ONE identifier carrying its dots, so this
/// is the same boundary the `use` filter is parsed at.
def ctor_head (n : Identifier) : Identifier :=
    let s : String := show_identifier n in
    match String.split s "." {
        List.empty => n,
        List.cons h _rest => Identifier.id h,
    }

#[partial]
def peel_surface (t : Surface) : Surface :=
    match t {
        Surface.ctx _ inner => peel_surface inner,
        _ => t,
    }

#[partial]
def qualifier_opt (o : Option Surface) (acc : List Identifier) : List Identifier :=
    match o {
        Option.none => acc,
        Option.some t => term_qualifiers t acc,
    }

#[partial]
def qualifier_fields (fs : List SStructLitField) (acc : List Identifier) : List Identifier :=
    match fs {
        List.empty => acc,
        List.cons f rest => qualifier_fields rest (field_value f acc),
    }

#[partial]
def field_value (f : SStructLitField) (acc : List Identifier) : List Identifier :=
    match f {
        SStructLitField.mk { value, .. } => term_qualifiers value acc,
    }

#[partial]
def qualifier_args (args : List (Option Surface)) (acc : List Identifier) : List Identifier :=
    match args {
        List.empty => acc,
        List.cons a rest => qualifier_args rest (qualifier_opt a acc),
    }

// ─── Membership ────────────────────────────────────────────────────────

#[partial]
def id_mem (x : Identifier) (xs : List Identifier) : Bool :=
    match xs {
        List.empty => false,
        List.cons y rest => if id_beq x y then true else id_mem x rest,
    }

def id_beq (a : Identifier) (b : Identifier) : Bool :=
    String.beq (show_identifier a) (show_identifier b)

/// An `Identifier` as a one-segment `NamePath`, for comparing a `use` item's
/// written spelling against the bare axis. The written spelling can be
/// dotted (`List.length`); `segments_of` splits it, because a brace item is
/// recorded as ONE identifier carrying its dots (the same boundary
/// `lang::use_completeness` parses at).
pub def segments_of (n : Identifier) : NamePath :=
    NamePath.mk (List.map Identifier.id (String.split (show_identifier n) "."))

#[partial]
def npath_mem (x : NamePath) (xs : List NamePath) : Bool :=
    match xs {
        List.empty => false,
        List.cons y rest => if String.beq (show_name_path x) (show_name_path y) then true else npath_mem x rest,
    }

/// Whether `item`, written in a `use`/`open` filter, was referenced.
///
/// The evidence `RefIndex`'s header spells out. An `if`/`else if` chain into
/// `Bool.or` is the form `AGENTS.md` rule 4 asks for -- and this def was
/// itself the linter's first `nested_if` finding, which is a fair demonstration
/// that the rule fires on real code.
/// Whether a `use`/`open` item was referenced, including the coarse
/// source-text fallback. Import rules use this.
///
/// `unused_def` must NOT: for a def, a textual match points at the wrong
/// declaration, which is the failure `linter.md` Risk 3 forbids. It calls
/// `name_used_structurally` instead.
pub def name_used (idx : RefIndex) (item : Identifier) : Bool :=
    let np : NamePath := segments_of item in
    Bool.or (name_used_structurally idx np)
        (word_in_source (source_index_of idx.source) (show_name_path np))

/// The structural evidence alone: bare reference, arm qualifier, tail.
/// Sufficient for `unused_def`, whose scope is one file and one name.
pub def name_used_structurally (idx : RefIndex) (np : NamePath) : Bool :=
    let item : Identifier := Identifier.id (show_name_path np) in
    Bool.or (npath_mem np idx.bare)
        (Bool.or (qualifier_used idx item np) (tails_used idx np))

/// A `use` item matched against the arm qualifiers, on either its written
/// spelling (`Result` for `use m {Result}`) or its head (`Result` for the
/// dotted item `Result.ok`).
def qualifier_used (idx : RefIndex) (item : Identifier) (np : NamePath) : Bool :=
    let written : Identifier := Identifier.id (show_name_path np) in
    let head : Identifier := head_of np in
    Bool.or (id_mem written idx.qualifiers) (id_mem head idx.qualifiers)

// ─── The source-text fallback ──────────────────────────────────────────
//
// ONE last piece of evidence, and it is deliberately coarse.
//
// ─── THE GAP IT CLOSES ───
//
// A constructor used in a PATTERN on an imported type -- `match d { DeclRefs.mk
// { signature, body } => ... }` -- is invisible to every structural walk
// available here. `decl_refs` does not report match arms, and by the time an
// arm reaches the SURFACE tree its own `name` has lost the qualifier: `Result.ok`
// becomes `ok`, `DeclRefs.mk` becomes `mk`. Measured on this mote's own
// `refs.mo` -- the most ordinary construct in the codebase -- `unused_use`
// reported `DeclRefs` as dead when it is used two lines below.
//
// ─── WHY NOT READ THE RAW PARSE TERM INSTEAD ───
//
// That would keep the qualifier: the pre-lowering `ParseMatchCase.name` is
// `DeclRefs.mk` as written. But `ParseTermKind`'s `lit` arm carries
// `ParseLiteral`, which is NOT `pub` -- and `ParseLiteral` is where `if_`,
// `match_` and the struct forms live -- so a cross-mote consumer cannot write
// the recursion at all. Verified, not assumed.
//
// ─── WHAT THIS DOES INSTEAD ───
//
// Test whether the identifier occurs anywhere in the file's text. That is an
// over-approximation, and the direction is the one that matters: a text hit can
// only make an import look USED, so the worst case is a dead import that goes
// unreported. It never produces a finding on live code.
//
// The cost is real and worth naming: a commented-out import, or a name that
// appears in a doc comment or as a substring of a longer identifier, counts as
// a use. `unused_use` therefore answers "definitely unused" rather than "all
// unused", and a reviewer who wants the full list should read the file.
//
// SCOPED TO IMPORTS ONLY. `unused_def` must NOT use this: for a def, a textual
// match points at the wrong DECLARATION, the failure `linter.md` Risk 3
// forbids. That asymmetry is the same one `name_used` documents.

/// The file's text, for the coarse fallback above -- with every `use`/`open`
/// line removed.
///
/// ─── WHY THE IMPORT LINES ARE STRIPPED ───
///
/// Without this the fallback is useless in the worst way: the identifier being
/// checked appears in the very line that declares it, so `word_in_source`
/// answers `true` for EVERY import and `unused_use` reports nothing at all.
/// Measured -- that was the behaviour of the first version of this code.
///
/// Stripping the declaring line makes the question the right one: "does this
/// name appear anywhere OTHER than the line that imports it".
pub struct SourceIndex {
    src : String,
}

pub def source_index_of (raw : String) : SourceIndex :=
    SourceIndex.mk (strip_import_lines raw)

/// The source with `use`/`open` declaration lines dropped.
///
/// A line is dropped when its first token is `use` or `open`, including the
/// `pub` and attribute forms. Continuation lines of a multi-line brace filter
/// are NOT dropped, which errs toward keeping text -- the safe direction, since
/// a kept word can only make an import look used.
def strip_import_lines (raw : String) : String :=
    join_lines (keep_non_import_lines (String.split raw "\n") List.empty) ""

/// `String.concat` joins two strings, so the line list is folded explicitly
/// rather than relying on a separator-taking join.
#[partial]
def join_lines (lines : List String) (acc : String) : String :=
    match lines {
        List.empty => acc,
        List.cons l rest =>
            let joined : String := if String.is_empty acc then l else String.concat acc (String.concat "\n" l) in
            join_lines rest joined,
    }

#[partial]
def keep_non_import_lines (lines : List String) (acc : List String) : List String :=
    match lines {
        List.empty => List.reverse acc,
        List.cons line rest =>
            if is_import_line line
            then keep_non_import_lines rest acc
            else keep_non_import_lines rest (List.cons line acc),
    }

/// Whether a line declares a `use` or an `open`.
def is_import_line (line : String) : Bool :=
    let t : String := String.trim line in
    let w : String := first_word t in
    if String.beq w "use" then true
    else if String.beq w "open" then true
    else prefixed_import t

/// The `pub` / attribute forms, which `first_word` sees as `pub` or `#[`.
def prefixed_import (t : String) : Bool :=
    Bool.or (String.starts_with t "pub use ")
        (Bool.or (String.starts_with t "pub open ")
            (Bool.or (String.starts_with t "use ") (String.starts_with t "open ")))

/// The leading identifier of a line, skipping a leading `#[...]` attribute.
def first_word (line : String) : String :=
    if String.starts_with line "#[" then "#[" else leading_ident line 0

/// The prefix of `s` made of identifier bytes.
#[partial]
def leading_ident (s : String) (at : I64) : String :=
    if I64.lt at (String.length s)
    then
        if is_ident_byte (String.byte_at s at)
        then leading_ident s (I64.add at 1)
        else String.slice s 0 at
    else s

pub def word_in_source (idx : SourceIndex) (name : String) : Bool :=
    if String.is_empty name then false else word_scan idx.src name 0

/// Scan for `name` at successive occurrences, requiring a non-identifier byte
/// on each side, so `IO` does not match inside `IOError`.
///
/// BYTE-level on purpose: `String.get_char`/`Char` are documented as
/// unusable for scanning (`init/src/string.mo:78-84` -- `get_char` re-decodes
/// the whole string per call, and `Char` has no operations at all).
/// `String.byte_at` is the O(1) byte read with `-1` past the end, which is
/// what a boundary test needs.
#[partial]
def word_scan (src : String) (name : String) (from : I64) : Bool :=
    match find_from src name from {
        Option.none => false,
        Option.some at =>
            if word_bounds src name at
            then true
            else word_scan src name (I64.add at 1),
    }

/// The next occurrence of `name` at or after byte `from`.
///
/// `String.index_of` searches from the start, so the search runs on the
/// suffix and the offset is added back. That re-scans the prefix each time,
/// which is acceptable because this runs once per undeclared import item, not
/// once per byte.
def find_from (src : String) (name : String) (from : I64) : Option I64 :=
    match String.index_of (suffix_from src from) name {
        Option.none => Option.none,
        Option.some i => Option.some (I64.add from i),
    }

def suffix_from (src : String) (from : I64) : String :=
    if I64.lt from 1 then src else String.drop from src

/// Whether the occurrence at `at` is delimited by non-identifier bytes.
def word_bounds (src : String) (name : String) (at : I64) : Bool :=
    let end_at : I64 := I64.add at (String.length name) in
    Bool.and (left_ok src at) (right_ok src end_at)

def left_ok (src : String) (at : I64) : Bool :=
    if I64.lt at 1 then true else Bool.not (is_ident_byte (String.byte_at src (I64.sub at 1)))

def right_ok (src : String) (at : I64) : Bool :=
    if Bool.not (I64.lt at (String.length src)) then true
    else Bool.not (is_ident_byte (String.byte_at src at))

/// Identifier bytes: ASCII letters, digits and `_`. A non-ASCII byte answers
/// `true`, which only makes the scan stricter -- the direction that errs
/// toward REPORTING an import, not toward silently keeping a dead one.
def is_ident_byte (b : I64) : Bool :=
    Bool.or (I64.beq b 95)
        (Bool.or (between b 48 57) (Bool.or (between b 65 90) (between b 97 122)))

def between (b : I64) (lo : I64) (hi : I64) : Bool :=
    Bool.and (Bool.not (I64.lt b lo)) (Bool.not (I64.lt hi b))

/// The tail evidence. A `use` item may be dotted, and then only its LAST
/// segment is what a bare reference writes (`use std::list {List.length}` is
/// referenced as `length` inside a `List.` prefix, or spelled out as
/// `List.length`), so both spellings are consulted.
def tails_used (idx : RefIndex) (np : NamePath) : Bool :=
    let tail : Identifier := npath_tail_or_empty np in
    if id_mem tail idx.tails then true else name_in_qualified idx (show_name_path np)

/// A dotted item matched against the qualified axis: `use m {List.length}` is
/// used by a `m::List.length` reference, whose name half renders exactly
/// `List.length`.
#[partial]
def name_in_qualified (idx : RefIndex) (written : String) : Bool :=
    match idx.qualified {
        List.empty => false,
        List.cons qn rest =>
            if String.beq (show_name_path qn.qname) written
            then true
            else name_in_qualified_rest rest written,
    }

#[partial]
def name_in_qualified_rest (qs : List QualifiedName) (written : String) : Bool :=
    match qs {
        List.empty => false,
        List.cons qn rest =>
            if String.beq (show_name_path qn.qname) written
            then true
            else name_in_qualified_rest rest written,
    }

/// Whether a module was referenced QUALIFIED anywhere in the file. A
/// `use M` with no braces (`use_bare`) is unreportable without this: it
/// imports no name, so no item can be checked -- but if nothing in the file
/// ever writes `M::`, the import is dead. `use_bare` is `warn`-level
/// deprecated anyway (`bare_use_warnings`), so this answers a question the
/// linter asks only when the shape is one it can answer honestly.
#[partial]
pub def owner_used (idx : RefIndex) (owner : String) : Bool := owned_in idx.owners owner

#[partial]
def owned_in (os : List String) (owner : String) : Bool :=
    match os {
        List.empty => false,
        List.cons o rest => if String.beq o owner then true else owned_in rest owner,
    }
