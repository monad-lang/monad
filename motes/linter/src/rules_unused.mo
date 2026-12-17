/// The import-hygiene rules: `unused_use`, `unused_open`, `unused_def` and
/// `redundant_use`.
///
/// These are FILE-level rules (they need every declaration's references, not
/// one declaration's), so they answer `List FileFinding` rather than the
/// `List String` a declaration rule answers. See `driver.mo`'s `FileRule`
/// note for why the two registries exist instead of one widened one.
///
/// Every rule here reads `refs::RefIndex`, i.e. the compiler's own
/// reference walk. Nothing in this file parses source or walks a term.

use lang::surface {DeclS, DefS}
use lang::types {
    Identifier, ModulePath, NamePath, OpenFilter, UseFilter, UseItem, Visibility,
    has_attr, module_path_as_npath, module_path_to_string_colon, npath_last, show_identifier,
    show_name_path,
}
use lib::refs {RefIndex, name_used, name_used_structurally}
use lib::finding {FileFinding, LocatedS, located_s_decl, file_finding_of}

// ─── Rule names ────────────────────────────────────────────────────────
//
// One def each, for the same reason `rules.mo` has them: `--deny` names
// these as strings, and a typo is silent.

pub def rule_name_unused_use : String := "unused_use"

pub def rule_name_unused_open : String := "unused_open"

pub def rule_name_unused_def : String := "unused_def"

pub def rule_name_redundant_use : String := "redundant_use"

// ─── unused_use ────────────────────────────────────────────────────────
//
// SKIPPED SHAPES, each for a reason:
//
//   * `pub use` -- a re-export. Naming something IS the point, and the
//     importers that consume it are other files this rule cannot see.
//     Flagging one would delete a mote's `lib.mo` hub. The Rust host skips
//     these for the same reason (`module.rs:4807-4814`).
//   * `use M` / `use M {}` (`use_bare`) -- imports no name, so there is no
//     item to check. `use_bare` has its own deprecation warning.
//   * `use_glob` -- `{*}` names nothing to report.
//   * a `use_sub`'s own sub-module name -- `use m {Sub {...}}` is reported
//     through the LEAF items inside `Sub`, not through `Sub` itself.

/// The names a `UseFilter` imports as leaves, in source order. Sub-modules
/// are descended: `use m {Sub {a, b}}` yields `a` and `b`.
#[partial]
pub def use_leaf_names (f : UseFilter) : List Identifier :=
    match f {
        UseFilter.use_bare => List.empty,
        UseFilter.use_items items => use_items_leaves items List.empty,
    }

#[partial]
def use_items_leaves (items : List UseItem) (acc : List Identifier) : List Identifier :=
    match items {
        List.empty => acc,
        List.cons item rest =>
            match item {
                UseItem.use_name n => use_items_leaves rest (List.cons n acc),
                UseItem.use_rename n _alias => use_items_leaves rest (List.cons n acc),
                UseItem.use_glob => use_items_leaves rest acc,
                UseItem.use_sub _n sub => use_items_leaves rest (use_items_leaves sub acc),
                UseItem.use_sub_rename _n _a sub => use_items_leaves rest (use_items_leaves sub acc),
            },
    }

/// `unused_use` for one located `use`, or nothing.
///
/// The `#[allow unused_use]` filter is applied by `driver.mo`'s dispatch
/// (`file_findings`), not here: a rule module stays pure and knows nothing
/// about suppression.
#[partial]
pub def unused_use_findings (idx : RefIndex) (ls : List LocatedS) (acc : List FileFinding)
    : List FileFinding :=
    match ls {
        List.empty => acc,
        List.cons l rest =>
            unused_use_findings idx rest (List.append acc (unused_use_one idx l)),
    }

#[partial]
def unused_use_one (idx : RefIndex) (l : LocatedS) : List FileFinding :=
    match located_s_decl l {
        DeclS.use_ds _path filter public =>
            if public
            then List.empty
            else unused_names idx l (use_leaf_names filter),
        _ => List.empty,
    }

/// The leaf names of one `use`/`open` that the file never references.
#[partial]
def unused_names (idx : RefIndex) (l : LocatedS) (names : List Identifier) : List FileFinding :=
    match names {
        List.empty => List.empty,
        List.cons n rest =>
            if name_used idx n
            then unused_names idx l rest
            else List.cons (file_finding_of l (show_identifier n)) (unused_names idx l rest),
    }

// ─── unused_open ───────────────────────────────────────────────────────
//
// `open T` (unfiltered) is SKIPPED: it can put an unbounded set of names in
// scope, so any claim about it would be a guess. `lang::use_completeness`
// makes the same call for the same reason (its `collect_opens` returns
// `none` for the whole file). A scoped open is checked like an ordinary one:
// the names it binds are bound inside the declaration it wraps.
//
// An `open`ed name is used BARE by definition -- that is what opening does --
// so this is the one rule where the bare axis is the whole question. It
// still routes through `name_used`, because a name opened and then used only
// in its `T.n` spelling is not dead.

#[partial]
pub def unused_open_findings (idx : RefIndex) (ls : List LocatedS) (acc : List FileFinding)
    : List FileFinding :=
    match ls {
        List.empty => acc,
        List.cons l rest =>
            unused_open_findings idx rest (List.append acc (unused_open_one idx l)),
    }

#[partial]
def unused_open_one (idx : RefIndex) (l : LocatedS) : List FileFinding :=
    match located_s_decl l {
        DeclS.open_ds _path filter => open_unused_idx idx l filter,
        DeclS.scoped_open_ds _path filter _inner => open_unused_idx idx l filter,
        _ => List.empty,
    }

def open_unused_idx (idx : RefIndex) (l : LocatedS) (f : OpenFilter) : List FileFinding :=
    match f {
        OpenFilter.open_all => List.empty,
        OpenFilter.open_only names => unused_names idx l names,
    }

// ─── unused_def ────────────────────────────────────────────────────────
//
// ONLY `priv` defs are judged, and that is a correctness boundary rather
// than a choice of conservatism: `priv` is module-only, so "never referenced
// in this file" IS "never referenced", and the file-wide index is exactly
// the right scope. `package_private` (the default) is visible mote-wide and
// `pub` is visible anywhere, so a file-local index cannot see their users
// and reporting them would be wrong on its face. The Rust host draws the same
// line (`module.rs:4864-4890`).
//
// EXEMPTIONS: `#[test]` (called by the harness, never by name), `main` (the
// entry point), and `#[native]`/`#[extern]` (the C side may call them).
//
// KNOWN FALSE POSITIVE, and the reason this rule ships at `allow`: the index
// is built from the PRE-expansion surface tree, so a reference produced by a
// macro (`#[derive ...]`, a `defmacro`) is invisible, and a `priv` def
// reached only from generated code reports as unused. That direction is a
// false positive -- the one direction the unused-use rules are built to
// avoid -- so it must not be on by default. Promote it per project with
// `--deny unused_def` once its findings have been checked by hand.

#[partial]
pub def unused_def_findings (idx : RefIndex) (ls : List LocatedS) (acc : List FileFinding)
    : List FileFinding :=
    match ls {
        List.empty => acc,
        List.cons l rest =>
            unused_def_findings idx rest (List.append acc (unused_def_one idx l)),
    }

#[partial]
def unused_def_one (idx : RefIndex) (l : LocatedS) : List FileFinding :=
    match located_s_decl l {
        DeclS.def_ds d =>
            if Bool.not (is_priv d.vis) then List.empty
            else if exempt_def d then List.empty
            else if def_name_used idx d.name then List.empty
            else List.cons (file_finding_of l (show_name_path d.name)) List.empty,
        _ => List.empty,
    }

/// One field read per def, returning a `Bool`: the same discipline
/// `lang/src/module.mo`'s accessors use, because reading two fields of a
/// record inside a match arm is the recorded self-hosted codegen hazard.
def is_priv (v : Visibility) : Bool :=
    match v {
        Visibility.priv_ => true,
        _ => false,
    }

#[partial]
def exempt_def (d : DefS) : Bool :=
    has_attr (Identifier.id "test") d.attrs
        || has_attr (Identifier.id "native") d.attrs
        || has_attr (Identifier.id "extern") d.attrs
        || String.beq (show_name_path d.name) "main"

#[partial]
def def_name_used (idx : RefIndex) (np : NamePath) : Bool :=
    match npath_last np {
        Option.none => true,
        Option.some _tail => name_used_structurally idx np,
    }

// ─── redundant_use ─────────────────────────────────────────────────────
// Two `use` lines naming the same module and the same leaf. Only the
// DUPLICATE is reported -- the second and later occurrence -- so the fix is
// "delete this one" and one line always survives.
//
// A `use` that is merely SUBSUMED by a glob (`use m {a}` beside `use m {*}`)
// is deliberately not reported: that is a rewrite with a readability
// argument on both sides, and `monadfmt`/organize-imports owns rewrites.
// `unused_use` already reports the subsumed name if nothing uses it.

#[partial]
pub def redundant_use_findings (ls : List LocatedS) (acc : List FileFinding) : List FileFinding :=
    redundant_use_go ls List.empty acc

/// Walk with the ALREADY-SEEN prefix threaded. Passing the whole list down
/// (as the sibling rules do) would compare each `use` against itself and
/// report every one of them -- which is what a first version of this did.
#[partial]
def redundant_use_go (ls : List LocatedS) (earlier : List LocatedS) (acc : List FileFinding)
    : List FileFinding :=
    match ls {
        List.empty => acc,
        List.cons l rest =>
            redundant_use_go rest (List.cons l earlier) (List.append acc (redundant_use_one earlier l)),
    }

/// A `use` whose leaf names all already appeared in an EARLIER `use` of the
/// same module. Reporting requires every leaf to be a duplicate, so a `use`
/// that adds one new name is not reported (its new name is checked by
/// `unused_use` instead).
#[partial]
def redundant_use_one (earlier : List LocatedS) (l : LocatedS) : List FileFinding :=
    match located_s_decl l {
        DeclS.use_ds path filter _public =>
            let leaves : List Identifier := use_leaf_names filter in
            if List.is_empty leaves then List.empty
            else if all_seen earlier path leaves
                then List.cons (file_finding_of l (show_name_path (module_path_as_npath path))) List.empty
                else List.empty,
        _ => List.empty,
    }

/// Whether every leaf of this `use` was already imported from `path` by an
/// earlier declaration in `earlier`.
#[partial]
def all_seen (earlier : List LocatedS) (path : ModulePath) (leaves : List Identifier) : Bool :=
    match leaves {
        List.empty => true,
        List.cons n rest =>
            if leaf_seen earlier path n
            then all_seen earlier path rest
            else false,
    }

#[partial]
def leaf_seen (earlier : List LocatedS) (path : ModulePath) (n : Identifier) : Bool :=
    match earlier {
        List.empty => false,
        List.cons l rest =>
            if same_module_path path (decl_use_path l)
            then leaf_in_decl l n rest path
            else leaf_seen rest path n,
    }

/// The `then` half of `leaf_seen`, named because a nested `match` on a list
/// inside a `MatchTraversalMismatch`-prone arm is the shape `AGENTS.md`
/// warns about ("avoid nested `match` on two different type variables").
#[partial]
def leaf_in_decl (l : LocatedS) (n : Identifier) (rest : List LocatedS) (path : ModulePath)
    : Bool :=
    let names : List Identifier := decl_use_leaves l in
    if List.is_empty names then leaf_seen rest path n
    else if id_mem_id n names then true
    else leaf_seen rest path n

#[partial]
def id_mem_id (x : Identifier) (xs : List Identifier) : Bool :=
    match xs {
        List.empty => false,
        List.cons y rest => if String.beq (show_identifier x) (show_identifier y) then true else id_mem_id x rest,
    }

def decl_use_path (l : LocatedS) : ModulePath :=
    match located_s_decl l {
        DeclS.use_ds path _filter _public => path,
        _ => ModulePath.mk List.empty,
    }

def decl_use_leaves (l : LocatedS) : List Identifier :=
    match located_s_decl l {
        DeclS.use_ds _path filter _public => use_leaf_names filter,
        _ => List.empty,
    }

def same_module_path (a : ModulePath) (b : ModulePath) : Bool :=
    String.beq (module_path_to_string_colon a) (module_path_to_string_colon b)
