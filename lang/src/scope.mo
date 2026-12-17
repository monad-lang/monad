use lang::types {Minor, map_minors, minor_bodies, type_alias_map_insert, type_alias_map_lookup,
    Attribute, Binder, Class, ClassDef, Con, CubicalPrim, DebugName, Decl, DeclGroup, Def, Elim,
    NameSet,
    FieldPattern, FieldPatternEntry, Identifier, InductConstructor, Inductive,
    Infix, Instance, InstanceKey, Literal, LocalScope, LocalVar, MatchCase, Module,
    ModulePath, ModuleRegistry, NamePath, NameRef, Native, NumSuffix, OpenFilter,
    Operator, Param, QualifiedName, Scope, ScopeClassDef, ScopeData, ScopeDef,
    ScopeError, ScopeInstance, Similar, SortLevel, Struct, StructField,
    OwnedInstance, StructLitField, Term, TypeConstraint, TypeError, UseFilter, UseItem, Visibility,
    attr_args, binder_anon, binder_binder, binder_explicit, binder_is_explicit,
    binder_is_level,
    binder_level, binder_name, binder_named, cubical_prim_of_name, dict_hint_marker_prefix,
    f32, f64, i16, i32,
    i64, i8, id_eq, id_member,
    many, module_mote_of, module_path_is_empty, name_path_similar, open_all, open_only, package_private, param_many,
    priv_, pub_, sentinel, show_identifier, show_module_path, show_name_path, show_operator,
    name_map_empty, name_map_empty_for_defs, name_map_empty_for_inductives, name_map_insert, name_map_lookup, name_map_values,
    bare_name_map_empty, bare_name_map_lookup, bare_name_map_note,
    ClassIndex, class_index_add, class_index_bucket, class_index_empty, class_index_of,
    name_set_empty, name_set_insert, name_set_member, npath_extend,
    term_peel, u16, u32, u64, u8, union_ids, use_bare, use_glob, use_items,
    use_name, use_rename, use_sub, use_sub_rename,
    AttrArg,
}
use lib::typecheck::name_subst {name_subst_term, surface_name_subst_term}
use lib::typecheck::subst {term_shift}
use lib::typecheck::traverse {con_map_children, native_map_children, surface_map_children, term_map_children}
use lib::surface {
    ClassDefS, ClassS, DeclGroupS, DeclS, DefS, InductConstructorS, InductiveS,
    InstanceS, ParamS, SCon, SMatchCase, SStructLitField, StructFieldS, StructS, Surface,
    surface_decl_to_legacy, surface_strip_ctx,
}
use lib::checked {
    Checked.Class, Checked.Decl, Checked.Param, Checked.class_to_class, Checked.params_of_params,
}
// `collect_def_types` registers `elaborate_def`-wrapped types and needs the
// same whole-graph known-name set the `check` path's `elaborate_def_typs`
// uses -- see `registered_def_type`'s own doc comment for why.
use lib::elaborate {elaborate_def, names_of_decls}
use lib::name_text {string_matches_bare, unqualify_def_name}
// `ScopeData.def_refs` is a `std.map` `HashMap ModulePath ScopeDef` — see
// `bench/scope_lookup.mo` — so this module names what it reaches from
// `std::map` like any other import. It used to be an empty import, to
// stay clear of a suspected instance/dictionary-resolution bug in
// naming `std.map`'s `Map`-class-instance exports; see
// std/map_tests.mo's note for why that suspicion is gone.
use std::map {
    HashMap, HashMap.bucket_insert_str, HashMap.bucket_lookup_str,
    HashMap.bucket_of, HashMap.empty_buckets, HashMap.get_bucket,
    HashMap.set_bucket, HashMap.to_list, map,
}
use std::list {List.filter, List.filter_map}
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}

// --- NamePath-keyed HashMap ops, bypassing `Map`'s typeclass dispatch ---
//
// `Map.insert`/`Map.lookup` (the `[Hashable K, BOrd K] Map HashMap`
// instance, `std/map.mo`) resolve `Hashable.hash key`/`BOrd.lt`/`BOrd.gt`
// as abstract class-method references INSIDE `HashMap`'s own generic
// `[K, V]`-parameterized body. AGENTS.md's own documented evaluator
// limitation ("`resolve_class_method_instance` picks the FIRST
// REGISTERED instance", not a type-directed lookup) means these can
// silently resolve to the WRONG instance's implementation whenever
// they're invoked from deep within an already-polymorphic call chain
// where `K` is still abstract at the call site -- exactly the shape
// `lang.module`'s dynamic dependency-loading path has (AGENTS.md item 3
// already documents this exact class of bug for `BTreeMap`/self-hosted-
// compiler code paths, with the same prescribed fix: bypass the class
// methods, call the concrete map's own bucket operations directly with
// PLAIN function values).
//
// Confirmed as a real, live bug for `ScopeData.def_refs`/`inductives`
// specifically (not just a theoretical risk this comment is guarding
// against): a minimal 2-file repro -- a dependency module defining a
// couple of plain dotted defs, a caller `use`-ing it with an empty
// filter and referencing them by qualified name -- fails with `unknown
// variable` when checked through `cli/src/main.mo`'s own `check` command
// (exercising the real dynamic dependency-walk), even though the exact
// same insert-then-lookup round-trip works fine in a shallow, directly-
// run `#[test]`. `scope_data_find_def`'s own PRIOR doc comment claimed
// "`Map.lookup`/`Map.insert` resolve correctly here... monomorphic over
// the concrete `ModulePath`/`ScopeDef` types" -- that reasoning doesn't
// actually hold (the fragility lives inside `HashMap`'s own generic
// body, not the call site's own polymorphism), and is superseded by this
// fix.
//
// `modpath_lt`/`modpath_gt`/`modpath_hash` delegate to the SAME
// dotted-string-based logic `BOrd ModulePath`/`Hashable ModulePath`
// (`lang/types.mo`) already use, just calling the underlying native
// `String.lt`/`String.gt`/`String.hash` directly instead of through
// `BOrd.lt`/`BOrd.gt`/`Hashable.hash`'s own abstract dispatch.
def modpath_lt (a : ModulePath) (b : ModulePath) : Bool :=
    String.lt (show_module_path a) (show_module_path b)

def modpath_gt (a : ModulePath) (b : ModulePath) : Bool :=
    String.gt (show_module_path a) (show_module_path b)

def modpath_hash (mp : ModulePath) : U64 :=
    String.hash (show_module_path mp)

// The rendered-key map machinery that used to live here (`npath_map_*`)
// is `NameMap` in `lang/types.mo`; its own comment there records the
// measured reason the key is a rendering rather than the structured
// name.

/// String-keyed map for the bare-name -> qualified-name rewrite tables
/// `resolve_open_alias_decls` drives. Mirrors `modpath_map_*` just
/// above (and `codegen.emit`'s `str_map_*`) in bypassing `Map`'s
/// typeclass dispatch for direct `HashMap` bucket calls.
///
/// Deliberately NOT called `str_map_*`: `codegen.emit` already
/// exports helpers by that name, and until every def carries its module
/// path those two would have been one LLVM symbol with one surviving
/// body -- the exact failure this whole change exists to remove. Named
/// apart so the gate never has to catch it.
pub def alias_map_empty : HashMap String String :=
    HashMap.map HashMap.empty_buckets

pub def alias_map_insert (key : String) (val : String) (m : HashMap String String) : HashMap String String :=
    match m {
        HashMap.map buckets =>
            let idx := HashMap.bucket_of (String.hash key) in
            let bucket := HashMap.get_bucket buckets idx in
            let new_bucket := HashMap.bucket_insert_str key val bucket in
            HashMap.map (HashMap.set_bucket buckets idx new_bucket)
    }

pub def alias_map_lookup (key : String) (m : HashMap String String) : Option String :=
    match m {
        HashMap.map buckets =>
            let idx := HashMap.bucket_of (String.hash key) in
            let bucket := HashMap.get_bucket buckets idx in
            HashMap.bucket_lookup_str key bucket
    }

#[partial]
def build_alias_map (aliases : List OpenAlias) (acc : HashMap String String) : HashMap String String :=
    match aliases {
        List.empty => acc,
        List.cons a rest =>
            match a {
                { bare_name := b, qualified_name := q } =>
                    // FIRST wins, matching `lookup_open_alias`'s own
                    // linear-scan semantics -- `resolve_open_aliases_in_
                    // module_info` relies on it, putting a module's own
                    // names ahead of the ambient root ones so they
                    // shadow.
                    match alias_map_lookup b acc {
                        Option.some _ => build_alias_map rest acc,
                        Option.none => build_alias_map rest (alias_map_insert b q acc),
                    },
            },
    }

// --- Helper: empty ScopeData ---
//
// `pub` because it crosses a mote boundary: `bench/src/affine_report.mo`
// builds an instance-free `Scope` from it to test that the affine
// experiment's `Copy` gate denies every carrier when nothing is
// registered (the fail-closed direction). Package-private would stop
// crossing that boundary, and the checker warns about it today.

pub def scope_data_empty : ScopeData := {
    def_refs := name_map_empty_for_defs,
    class_defs := List.empty,
    instances := List.empty,
    inductives := name_map_empty_for_inductives,
    classes := List.empty,
    class_index := class_index_empty,
    infixes := List.empty,
    conflicts := List.empty,
    bare_aliases := bare_name_map_empty,
}

// --- Helpers: name path / module path equality ---

def npath_eq (a : NamePath) (b : NamePath) : Bool :=
    name_path_similar a b

/// Module-PATH equality, for the places a real file/module identity is
/// still being compared (`LowerAcc`'s interned `seen` list,
/// `ModuleRegistry` entry paths, `codegen/qualify.mo`'s open-alias
/// tables) as opposed to a DECL's own name, which is a `NamePath` and
/// goes through `npath_eq` above.
pub def modpath_eq (a : ModulePath) (b : ModulePath) : Bool :=
    Similar.similar a b

/// Exactly `!modpath_lt(a,b) && !modpath_gt(a,b)`, but rendering each
/// side ONCE instead of twice. `String.beq` is native, and no typeclass
/// dispatch is involved -- see `modpath_map_*`'s own doc comment.
def modpath_str_eq (a : ModulePath) (b : ModulePath) : Bool :=
    String.beq (show_module_path a) (show_module_path b)

// --- Helper: add a ScopeDef to ScopeData ---

/// Notes a QUALIFIED registration key under its bare spelling in
/// `bare_aliases` -- the side table both bare-vs-qualified miss
/// fallbacks (`scope_data_find_inductive`, `resolve_free_var_def`)
/// consult instead of scanning every key per miss. Bare keys (no `::`)
/// are skipped: they are reachable by the exact lookup that always
/// runs first, and pass-2's alias entries under them would otherwise
/// phantom-ambiguate a qualified owner of the same name. A key already
/// noted is not added twice -- `build_scope_inductive` registers a
/// type's name in BOTH `def_refs` and `inductives`, and a duplicate
/// would make every type name look self-ambiguous.
def scope_data_note_bare (sd : ScopeData) (key : NamePath) : ScopeData :=
    { sd with bare_aliases := bare_name_map_note key sd.bare_aliases }

/// The `bare_aliases` key for `name`: the name's own spelling, verbatim.
/// The table's keys are bare spellings, so a bare reference (one flat
/// identifier) matches one; a module-qualified reference does NOT, and
/// that is deliberate -- the exact lookup is authoritative for a
/// qualified name, and rescuing its miss through the bare table would
/// bind a same-named declaration from a different module instead of
/// falling through to `resolve_qualified_in_scope`.
def bare_alias_key (name : NamePath) : Identifier :=
    Identifier.id (show_name_path name)

def scope_data_add_def (sd : ScopeData) (d : ScopeDef) : ScopeData :=
    match d {
        mk dname _ _ _ _ =>
            let noted : ScopeData := scope_data_note_bare sd dname in
            { noted with def_refs := name_map_insert dname d noted.def_refs }
    }

// --- Helper: add an Inductive to ScopeData ---

def scope_data_add_inductive (sd : ScopeData) (ind : Inductive) : ScopeData :=
    match ind {
        mk indname _ _ _ _attrs _ =>
            let noted : ScopeData := scope_data_note_bare sd indname in
            { noted with inductives := name_map_insert indname ind noted.inductives }
    }

// --- build_scope_from_groups/build_scope_from_decls: build ScopeData
// from parsed declarations, carrying each decl's OWNING module ---------

// Two-pass: pass 1 (`build_scope_from_decls_go`, unchanged) registers every
// real `def`/`type`/`class`/`instance`/`infix` declaration exactly as
// before, `use_d`/`open_d` still no-ops there. Pass 2 (`alias_decls_in_scope`,
// below) re-walks the SAME decl_list' `use_d`/`open_d`/`scoped_open_d` against
// the now-complete pass-1 result, registering BARE (or renamed) names
// for the real qualified names they bring in -- this has to be a separate
// pass, not folded into pass 1's single left-to-right walk, because an
// `open`/`use` very commonly appears BEFORE the def(s) it names (e.g.
// `init/prelude.mo`'s `open Bool {and, false, not, or, true}` precedes
// `def Bool.not` itself) and pass 1's fold can't see forward.
//
// Deliberately narrower than the reference compiler's own `open`/`use`
// handling in two ways, both confirmed safe by checking real usage
// first: (1) only `def_refs` entries get aliased (not inductives/classes/
// constructors -- no confirmed real corpus need for aliasing those bare,
// only plain defs like `Bool.not`); (2) a glob filter (`OpenFilter.
// open_all`/`UseFilter.use_items` containing `UseItem.use_glob`) is not
// expanded -- doing so needs enumerating every entry under a path prefix
// (a `HashMap.to_list`-shaped walk), which no confirmed real corpus case
// currently needs (the one real glob, `cli/src/main.mo`'s `use clap.args
// {*}`, is only ever referenced through its own already-qualified
// `Command.*` names, not bare) -- left for future work if that changes.
// `scoped_open_d` (`open X in <decl>`, meant to scope its alias to just
// the one wrapped declaration) is treated the same as a top-level open
// (i.e. NOT actually scoped) -- true isolation would need per-decl scope
// extension during typecheck, which this checker doesn't have, and no
// non-test `.mo` file in the corpus was found using `scoped_open_d`'s
// real scoping semantics (only `lang/parser.mo`'s own unit tests and
// `lang/pretty.mo`'s round-trip fixture construct one directly).
/// One module's declarations -- the overwhelmingly common shape. A thin
/// wrapper over `build_scope_from_groups` with a single group, so the
/// whole list is stamped with `path` exactly as it was before the grouped
/// builder existed.
pub def build_scope_from_decls (path : ModulePath) (decl_list : List Decl) : ScopeData :=
    build_scope_from_groups (List.cons (DeclGroup.mk path decl_list) List.empty)

/// `build_scope_from_decls`, with each GROUP's decls stamped with that
/// group's own module path instead of one path for the whole list.
///
/// Pass 1 (`build_scope_from_decls_go`) is per-decl independent -- it
/// folds one declaration's own registrations into the accumulator and
/// consults nothing else -- so folding it group by group, in order,
/// produces exactly the same `ScopeData` as one fold over
/// `decl_groups_flatten groups` would, apart from each `ScopeDef.module`.
/// That difference is the whole point: a dependency def stamped with the
/// CONSUMER's path can never pair-match in `find_def_by_module_and_name`,
/// so a qualified reference across a module boundary could not resolve.
///
/// Pass 2 (`alias_decls_in_scope`) deliberately still runs ONCE over the
/// flattened view: the flat-scope model lets one module's `use`/`open`
/// alias be visible to another module's defs, and narrowing that to
/// per-module aliasing is a separate behaviour change that no corpus case
/// asks for.
pub def build_scope_from_groups (groups : List DeclGroup) : ScopeData :=
    let all_decls : List Decl := decl_groups_flatten groups in
    // Seeded BEFORE the fold: `build_scope_def` reads the class set back
    // out of the accumulator while registering each def, and the set is a
    // property of the whole decl list, not of any one registration (a
    // def's class may be declared after the def).
    //
    // INVARIANT: the set is only as wide as the list THIS build was
    // handed, and the checker's D4 resolution compares its answer against
    // Phase 3's decision over the whole program. A scope built from a
    // NARROWER list (one module) therefore under-reports a qualified
    // method's constraints and would make D4 supply fewer dict arguments
    // than the callee's signature demands -- the dict-slot shift this
    // predicate exists to prevent. Every whole-graph caller
    // (`compile_input_of_modules`, `elaborate_loaded_modules`,
    // `rebuild_target_scope`) and `merge_scope_data`'s union keep the two
    // lists equal; per-module scopes are safe only where nothing resolves
    // class calls through them.
    let empty : ScopeData := { scope_data_empty with dict_classes := collect_dict_classes all_decls } in
    let with_decls : ScopeData := build_scope_from_groups_go groups empty in
    let with_builtins : ScopeData := add_builtins with_decls in
    // Skip pass 2 entirely when this module has no use_d/open_d/
    // scoped_open_d decls at all (~12% of the current corpus, grep-
    // counted) -- there is nothing for it to alias, so re-walking every
    // decl just to find that out is wasted work. Measured directly
    // (self-hosted-compiler-perf.md Track B): alias_decls_in_scope
    // accounts for ~29% of the scope build's own cost on a
    // representative sample -- real, but the scope build's own cost is
    // itself a minority of a file's total "scope" phase (most of which
    // is I/O/parsing, see check_file_cached's --verbose timings), so this
    // is a modest, not dominant, win -- worth taking since it's free and
    // correctness-preserving, not because it explains the bulk of any
    // single regression.
    if decls_have_aliasable_decls all_decls
    then alias_groups_in_scope groups with_builtins
    else with_builtins

/// Refine the instance registry's wildcards the same way the syntactic
/// class-call pass refines its own `collect_instances` list
/// (`resolve_class_calls_decls`), so the CHECKER's D4 resolution
/// (`lang.typecheck.infer`'s `resolve_class_method_carrier` and
/// `dict_forwarding_override`) matches the same instances against the
/// same carriers that pass does.
///
/// Without it, an instance whose arg mentions an UNDECLARED type variable
/// -- `instance [Monad M] Monad (TuiT M I I)` names `I` with no `{I :
/// Type}` binder -- has `I` missing from `instance_wildcard_names` in the
/// registry, so `term_matches_carrier` requires a literal `I` at that
/// position and the instance matches NO concrete carrier. The prelude's
/// bridge `instance {I : Type} [IndexedMonad M] Monad (M I I)` declares
/// both, matches every carrier, and took the call instead: the checker's
/// hint-channel rewrite committed the do-block's `Monad.bind`/`Monad.pure`
/// to the bridge's promoted methods, codegen never revisited the choice,
/// and the compiled driver died calling `prelude::Monad_M_I_I_bind` with
/// an IndexedMonad dictionary (motes/tui/src/tests/tuit_tests.mo,
/// do-notation at equal indices). The syntactic pass, whose list IS
/// refined, picked the wrapper -- the two passes disagreed, and the
/// checker's answer is final (`resolve_class_method_d4`'s own doc
/// comment: "a call that succeeds HERE is rewritten and is never handed
/// to `lang.scope`'s pass again").
///
/// WHOLE-GRAPH CALLERS ONLY. The known-name filter
/// (`declared_type_names`) must cover every type the program can name,
/// exactly like `resolve_class_calls_decls`' own call site -- which runs
/// "on the FULL loaded decl graph". Refining a scope built from ONE
/// module's decls recovers real imported types as pattern variables: in
/// a single-module scope, `instance Copy I64` has no `I64` in its
/// `known` list, so `I64` becomes a wildcard, the instance stops being
/// fully concrete, `is_copy` (`lang.typecheck.copy_class`) denies ω,
/// and the affine walk reports a use-after-move in `Copy`'s own method
/// body. This is why the refinement is NOT folded into
/// `build_scope_from_groups` itself despite that being the one funnel
/// every scope build passes through: the three whole-graph callers
/// (`elaborate_loaded_modules`, `rebuild_target_scope`,
/// `compile_input_of_modules`) apply it explicitly, and per-module
/// scope builds keep the registry exactly as the decls wrote it.
pub def refine_scope_instances (decl_list : List Decl) (sd : ScopeData) : ScopeData :=
    { sd with instances := refine_scope_instance_groups (declared_type_names decl_list) sd.instances }

#[partial]
def refine_scope_instance_groups (known : List Identifier) (groups : List ScopeInstance) : List ScopeInstance :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            List.cons { g with instances := refine_owned_instance_wildcards known g.instances }
                (refine_scope_instance_groups known rest),
    }

/// `refine_instance_wildcards` over owned entries, keeping each instance's
/// declaring module attached.
#[partial]
def refine_owned_instance_wildcards (known : List Identifier) (owned : List OwnedInstance) : List OwnedInstance :=
    match owned {
        List.empty => List.empty,
        List.cons o rest =>
            match o {
                OwnedInstance.mk owner ins =>
                    List.cons (OwnedInstance.mk owner (add_unquantified_instance_vars known ins))
                        (refine_owned_instance_wildcards known rest),
            },
    }

def build_scope_from_groups_go (groups : List DeclGroup) (acc : ScopeData) : ScopeData :=
    match groups {
        List.empty => acc,
        List.cons g rest =>
            match g {
                DeclGroup.mk gpath gdecls =>
                    build_scope_from_groups_go rest (build_scope_from_decls_go gdecls gpath acc),
            },
    }

/// The flattened view of a group list -- every group's decls, in group
/// order, with nothing added or dropped: the list the pre-group pipeline
/// would have held at that point.
pub def decl_groups_flatten (groups : List DeclGroup) : List Decl :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            match g {
                DeclGroup.mk _ gdecls => list_append gdecls (decl_groups_flatten rest),
            },
    }

/// O(decls) but O(1) per decl (a bare tag match, no `ScopeData` work) --
/// far cheaper than actually running `alias_decls_in_scope`'s own walk
/// (which does real `Map.lookup`/`Map.insert` work per aliased name)
/// just to discover there's nothing to do.
def decls_have_aliasable_decls (decl_list : List Decl) : Bool :=
    match decl_list {
        List.empty => false,
        List.cons d ds =>
            match d {
                Decl.use_d _ _ _ => true,
                Decl.open_d _ _ => true,
                Decl.scoped_open_d _ _ _ => true,
                _ => decls_have_aliasable_decls ds
            }
    }

def alias_decls_in_scope (module_ : ModulePath) (decl_list : List Decl) (acc : ScopeData) : ScopeData :=
    match decl_list {
        List.empty => acc,
        List.cons d ds => alias_decls_in_scope module_ ds (alias_one_decl module_ d acc)
    }

def alias_one_decl (module_ : ModulePath) (d : Decl) (acc : ScopeData) : ScopeData :=
    match d {
        Decl.use_d path filter _public => apply_use_filter acc path filter,
        Decl.open_d path filter => apply_open_filter acc module_ path filter,
        Decl.scoped_open_d path filter inner =>
            alias_one_decl module_ inner (apply_open_filter acc module_ path filter),
        _ => acc
    }

/// Fold pass 2 group by group so an `open`'s TYPE aliases are recorded under
/// that group's own module. `def_refs` aliasing stays flat (unchanged), so
/// this does not narrow any existing def/`use` behaviour.
def alias_groups_in_scope (groups : List DeclGroup) (acc : ScopeData) : ScopeData :=
    match groups {
        List.empty => acc,
        List.cons g rest =>
            match g {
                DeclGroup.mk path decls => alias_groups_in_scope rest (alias_decls_in_scope path decls acc),
            },
    }

// --- Aliasing: register a bare/renamed name pointing at an already-real entry ---

/// If `real_path` is a real, already-registered `def_refs` entry, ALSO
/// register it under `alias_name` (bare, or a `use ... as` rename) --
/// same `ScopeDef`, different key, matching how `scope_data_add_def`
/// already inserts under whatever `.name` it's handed.
///
/// Type aliases are a separate, module-scoped table (`type_alias_note`):
/// mutating the shared `inductives`/`class_index` here would let one
/// module's `open` shadow another module's type for the whole program.
def alias_def (acc : ScopeData) (real_path : NamePath) (alias_name : Identifier) : ScopeData :=
    match scope_data_find_def acc real_path {
        Option.some sd =>
            match sd {
                mk _ module_ sig body vis =>
                    let alias_np : NamePath := NamePath.mk (List.cons alias_name List.empty) in
                    let aliased : ScopeDef := {
                        name := alias_np,
                        module := module_,
                        sig := sig,
                        body := body,
                        // An alias is the same declaration under another
                        // key, so it carries the same visibility.
                        vis := vis,
                    } in
                    scope_data_add_def acc aliased
            },
        Option.none => acc
    }

/// Record an `open`ed TYPE under the opening module: `bare -> target` in
/// `ScopeData.type_aliases`. Only a target that really is an inductive
/// (structs are synthetic inductives) or a class is recorded; opens of plain
/// defs stay in `def_refs`. The lookup side consults this table last, so the
/// open fills a gap but never steals an existing binding.
def type_alias_note (acc : ScopeData) (module_ : ModulePath) (bare : Identifier) (target : NamePath)
    : ScopeData :=
    let is_type : Bool :=
        match name_map_lookup target acc.inductives {
            Option.some _ => true,
            Option.none =>
                match class_index_find (scope_data_class_index acc) target {
                    Option.some _ => true,
                    Option.none => false,
                },
        } in
    if is_type
    then { acc with type_aliases :=
        type_alias_map_insert (show_module_path module_) (show_identifier bare) target acc.type_aliases }
    else acc

def path_extend (path : ModulePath) (name : Identifier) : ModulePath :=
    match path {
        ModulePath.mk ids => ModulePath.mk (list_append ids (List.cons name List.empty))
    }

/// A `use` module path widened to the `NamePath` the def-keyed tables
/// take -- `use` paths stay `ModulePath` since the qualified-names
/// split (`Decl.use_d`), def names don't.
def npath_of (path : ModulePath) : NamePath :=
    match path {
        ModulePath.mk ids => NamePath.mk ids
    }

/// The inverse boundary conversion: a `NamePath` handed to a position
/// that still carries a `ModulePath` (the core-IR `match_fail` node and
/// `LowerError`'s path-carrying variants, both kept `ModulePath` on the
/// Rust host side too, converted only where the two meet). Mirrors the
/// Rust host's `impl From<NamePath> for ModulePath`.
pub def modpath_of (np : NamePath) : ModulePath :=
    match np {
        NamePath.mk ids => ModulePath.mk ids
    }

/// `path_extend`'s NamePath-in, NamePath-out sibling -- `open` paths
/// are NamePaths now (`Decl.open_d`).
///
/// NOTE (2026-12-16): this used to be a private DUPLICATE of
/// `lang::types.npath_extend` (`pub`), spelled identically -- it predated that
/// one. A package-private copy of a `pub` function is visible mote-wide, so
/// every reference from another module (`lang::checked`, `use_completeness.mo`)
/// had two owners, and `monad test`'s `qualify_modules` stage refused to
/// qualify `proofs/src/checker/sort_props.mo` over it. `monad check` does not
/// run qualification, so the corpus looked green while 11 downstream decls
/// failed to elaborate: `constructor not found in inductive` in `type_check_app`
/// and friends, which is what a half-qualified program looks like. The body was
/// `types.mo`'s character for character, so the copy is simply gone.
def apply_open_filter (acc : ScopeData) (module_ : ModulePath) (path : NamePath) (filter : OpenFilter) : ScopeData :=
    match filter {
        OpenFilter.open_all => acc,
        OpenFilter.open_only names => apply_open_names acc module_ path names
    }

#[terminating names]
def apply_open_names (acc : ScopeData) (module_ : ModulePath) (path : NamePath) (names : List Identifier) : ScopeData :=
    match names {
        List.empty => acc,
        List.cons n rest =>
            let target : NamePath := npath_extend path n in
            let with_def : ScopeData := alias_def acc target n in
            apply_open_names (type_alias_note with_def module_ n target) module_ path rest
    }

def apply_use_filter (acc : ScopeData) (path : ModulePath) (filter : UseFilter) : ScopeData :=
    match filter {
        UseFilter.use_bare => acc,
        UseFilter.use_items items => apply_use_items acc path items
    }

#[terminating items]
def apply_use_items (acc : ScopeData) (path : ModulePath) (items : List UseItem) : ScopeData :=
    match items {
        List.empty => acc,
        List.cons item rest => apply_use_items (apply_use_item acc path item) path rest
    }

#[terminating item]
def apply_use_item (acc : ScopeData) (path : ModulePath) (item : UseItem) : ScopeData :=
    match item {
        UseItem.use_name n => alias_def acc (npath_extend (npath_of path) n) n,
        UseItem.use_rename n alias_name => alias_def acc (npath_extend (npath_of path) n) alias_name,
        UseItem.use_glob => acc,
        UseItem.use_sub n items => apply_use_items acc (path_extend path n) items,
        UseItem.use_sub_rename n _alias items => apply_use_items acc (path_extend path n) items,
    }

def build_scope_from_decls_go (decl_list : List Decl) (path : ModulePath) (acc : ScopeData) : ScopeData :=
    match decl_list {
        List.empty => acc,
        List.cons d ds =>
            let new_acc : ScopeData := build_scope_one_decl d path acc in
            build_scope_from_decls_go ds path new_acc
    }

def build_scope_one_decl (d : Decl) (path : ModulePath) (acc : ScopeData) : ScopeData :=
    match d {
        Decl.def_d df => build_scope_def df path acc,
        Decl.inductive_d ind => build_scope_inductive ind path acc,
        Decl.class_d cls => build_scope_class cls path acc,
        Decl.instance_d ins => scope_data_add_instance acc path ins,
        Decl.infix_d op name _vis => scope_data_add_infix acc op name,
        Decl.use_d _ _ _ => acc,
        Decl.open_d _ _ => acc,
        Decl.struct_d s => build_scope_struct s path acc,
        Decl.scoped_open_d _ _ inner => build_scope_one_decl inner path acc,
        // `def_macro_d`/`decl_gen_d`/`macro_call_d` (macro-expansion-
        // phase additions) are pre-expansion, unexpanded declarations —
        // scope has nothing real to register from them until an
        // expansion pass turns them into ordinary def_d/inductive_d/etc
        // decl_list first. No-op, matching use_d/open_d's own existing
        // convention above (this codebase has no static match-
        // exhaustiveness check — Monad's own `NonExhaustiveMatch` is a
        // RUNTIME-only error, rust/core/src/core_eval.rs — so leaving this
        // wildcard off would silently typecheck fine today and only
        // crash the instant a real decl of one of these 3 variants
        // reached this function).
        _ => acc,
    }

def build_scope_def (df : Def) (path : ModulePath) (acc : ScopeData) : ScopeData :=
    match df {
        Def.mk {name := defname, typ, term := term_, vis, params := decl_params, attrs := def_attrs, constraints := def_constraints, ..} =>
            let sd : ScopeDef := {
                name := defname,
                module := path,
                sig := Term.hole,
                body := Term.hole,
                vis := vis,
            } in
            let with_def : ScopeData := scope_data_add_def acc sd in
            // Additional, side-table registration -- `plans/
            // implementations/named-field-construction.md`'s Phase 6 --
            // deliberately does NOT touch `sig`/`body` above (still
            // unconditionally `Term.hole`, per this function's own
            // pre-existing doc comment: that sentinel is load-bearing for
            // dozens of existing call sites, changing it is out of
            // scope). `def_params_of_term` walks `term_`'s own `Lam`
            // chain (the def's real body, still fully available here even
            // though `sd.body` above discards it) to recover the def's
            // declared parameter (name, type) list for named-call
            // resolution to consult later.
            let params : List Param := match decl_params {
                List.empty => def_params_of_term term_,
                _ => decl_params,
            } in
            let with_params : ScopeData :=
                scope_data_add_def_params with_def defname (Checked.params_of_params params) in
            // `typ` (the def's own DECLARED signature, `Def.typ` -- e.g.
            // `CodegenCtx -> CtxStrPair` -- distinct from `term_`'s body
            // and never itself stored in `sd.sig` above) stripped down to
            // its final return type -- see `ScopeData.def_return_types`'s
            // own doc comment for why this side-table exists.
            let ret_typ : Term := strip_pi_chain_to_return_type typ in
            let with_ret : ScopeData := scope_data_add_def_return_type with_params defname ret_typ in
            // ... and UNSTRIPPED, too (`ScopeData.def_sigs`) -- the
            // checker's signature-driven application path
            // (`type_check_app`, `lang/typecheck/infer.mo`) needs the
            // implicit-binder and parameter types, not just the final
            // return type, to check arguments against their real
            // declared types and solve the signature's type variables.
            let with_sig : ScopeData := scope_data_add_def_sig with_ret defname typ in
            // ... and the CUBICAL MARKER, if there is one: a def carrying
            // `#[cubical "..."]` (the `with Cubical` block in
            // `init/src/prelude.mo`) gets its name
            // entered into `ScopeData.cubical_prims`, which is what the
            // checker consults to rewrite a resolved reference to that
            // name into the `Term.cubical` it is (`lang/typecheck/
            // infer.mo` -- `type_check_free_var` for a bare primitive,
            // `type_check_app`'s cubical probe for an applied one). No
            // marker, or a marker naming no known primitive, leaves the
            // def ordinary: binding is keyed off the MARKER, never the
            // bare spelling, so a user's own `def I : Type` is not
            // stolen.
            let with_prim : ScopeData := match cubical_marker_prim def_attrs {
                Option.some prim => scope_data_add_cubical_prim with_sig defname prim,
                Option.none => with_sig,
            } in
            // ... and the BODY, for delta reduction during conversion
            // checking (`ScopeData.def_bodies`, consumed by
            // `lang/typecheck/whnf.mo`) -- but NOT when the decl has no
            // body. A body-less def (`def f : T`, no `:=`) parses to a
            // `Term.lam` chain ending in `Term.hole` (the attribute-
            // agnostic `fail` arm of `def_body_block_or_none`,
            // lang/parser.mo), and registering that hole here would let
            // `whnf_delta` unfold the def's name to `Term.hole`, which
            // `unify_go` treats as matching anything -- so a body-less
            // declaration would convert against every type instead of
            // staying rigid. Rigidity is load-bearing for the cubical
            // primitives (body-less by design, the prelude's
            // `with Cubical` block)
            // and was a latent hole for `#[native "eq_rec"]` before
            // them. Skipping registration is strictly stricter: the
            // only programs newly rejected are the ones that were being
            // accepted by unfolding to top.
            let with_body : ScopeData := match def_body_is_real term_ {
                Bool.true => scope_data_add_def_body with_prim defname term_,
                Bool.false => with_prim,
            } in
            // ... and the def's declared `[Class V]` constraints: the
            // `#Named.Instance` hint checker validates a hint against the
            // callee's constraints, which `scope_find_def_constraints`
            // reads back from this table. The QUALIFYING subset -- the
            // ones Phase 3 turned into dict parameters -- is computed
            // here, once, from the same body and list Phase 3 reads
            // (`add_constraint_dict_params`), so the checker's call
            // reification never re-walks a callee body per call site.
            let with_constraints : ScopeData := scope_data_add_def_constraints with_body defname def_constraints in
            scope_data_add_def_dict_constraints with_constraints defname (qualifying_dict_constraints acc.dict_classes def_constraints typ term_)
    }

// --- The same build over the surface tree (S5.3) ----------------------
//
// The scope build's input becomes `DeclGroupS` in S5.3, so the pre-check
// pipeline no longer has to embed the whole tree just to feed it. The
// EMBED still happens, because every registration below stores core `Term`
// shapes (`ScopeData`'s tables are what the type checker reads) -- but it
// happens HERE, one declaration at a time, and only for a declaration the
// legacy registration actually looks at. A `use_ds`/`open_ds`/
// `scoped_open_ds`/macro-form declaration reaches `build_scope_one_decl`
// as its legacy twin and is skipped there, exactly as before.
//
// Pass 2 (`alias_decls_in_scope_s`) runs on the surface forms directly: a
// `use`/`open` is a path plus a filter in both trees, and the alias it
// registers is keyed by name, so there is nothing to embed. Keeping it on
// `DeclS` is what lets the caller run the alias pass without paying for a
// whole-tree embed on the side.
//
// The result is byte-identical to `build_scope_from_groups` over
// `surface_decls_to_legacy`'s output: pass 1 delegates to the same
// `build_scope_one_decl` after the same per-declaration embed, the group
// fold stamps each group's own path the same way, and the dict-class seed
// (`collect_dict_classes_s`) reads the same class declarations.

/// One module's surface declarations -- `build_scope_from_groups_s` with a
/// single group, the twin of `build_scope_from_decls`.
pub def build_scope_from_decls_s (path : ModulePath) (decl_list : List DeclS) : ScopeData :=
    build_scope_from_groups_s (List.cons (DeclGroupS.mk path decl_list) List.empty)

/// `build_scope_from_groups`'s surface twin. The overall order is the same
/// and load-bearing in the same places: seed the dict-class set from the
/// WHOLE flattened list, fold pass 1 group by group (each group's own path
/// stamped on its defs, so a cross-module qualified reference pair-matches
/// the owner), add the builtins, then run pass 2 once over the flat view.
pub def build_scope_from_groups_s (groups : List DeclGroupS) : ScopeData :=
    let all_decls : List DeclS := decl_groups_s_flatten groups in
    let empty : ScopeData := { scope_data_empty with dict_classes := collect_dict_classes_s all_decls } in
    let with_decls : ScopeData := build_scope_from_groups_s_go groups empty in
    let with_builtins : ScopeData := add_builtins with_decls in
    if decls_have_aliasable_decls_s all_decls
    then alias_groups_in_scope_s groups with_builtins
    else with_builtins

def build_scope_from_groups_s_go (groups : List DeclGroupS) (acc : ScopeData) : ScopeData :=
    match groups {
        List.empty => acc,
        List.cons g rest =>
            match g {
                DeclGroupS.mk gpath gdecls =>
                    build_scope_from_groups_s_go rest (build_scope_from_decls_s_go gdecls gpath acc),
            },
    }

def build_scope_from_decls_s_go (decl_list : List DeclS) (path : ModulePath) (acc : ScopeData) : ScopeData :=
    match decl_list {
        List.empty => acc,
        List.cons d ds =>
            let new_acc : ScopeData := build_scope_one_decl_s d path acc in
            build_scope_from_decls_s_go ds path new_acc,
    }

/// Register one surface declaration. The embed is per declaration, not one
/// up-front pass: `surface_decl_to_legacy` answers a LIST (a `with` block
/// is already spliced flat; a `scoped_open` fans out to one wrapped legacy
/// declaration per inner declaration, which the legacy registration then
/// unwraps), so the fold is over that list, in order.
def build_scope_one_decl_s (d : DeclS) (path : ModulePath) (acc : ScopeData) : ScopeData :=
    register_embedded_decls (surface_decl_to_legacy d) path acc

def register_embedded_decls (ds : List Decl) (path : ModulePath) (acc : ScopeData) : ScopeData :=
    match ds {
        List.empty => acc,
        List.cons d rest => register_embedded_decls rest path (build_scope_one_decl d path acc),
    }

/// Pass 2's cheap pre-check, over the surface tree: the same three forms
/// make a re-walk necessary, and everything else (including the macro-phase
/// forms) has nothing to alias.
def decls_have_aliasable_decls_s (decl_list : List DeclS) : Bool :=
    match decl_list {
        List.empty => false,
        List.cons d ds =>
            match d {
                DeclS.use_ds _ _ _ => true,
                DeclS.open_ds _ _ => true,
                DeclS.scoped_open_ds _ _ _ => true,
                _ => decls_have_aliasable_decls_s ds,
            },
    }

/// `alias_decls_in_scope`'s surface twin. `scoped_open_ds` recurses into
/// its one wrapped declaration, exactly like the legacy twin -- the
/// filter's aliases are applied BEFORE the inner declaration's own, so a
/// nested shadowing alias wins the same way.
def alias_decls_in_scope_s (module_ : ModulePath) (decl_list : List DeclS) (acc : ScopeData) : ScopeData :=
    match decl_list {
        List.empty => acc,
        List.cons d ds => alias_decls_in_scope_s module_ ds (alias_one_decl_s module_ d acc),
    }

def alias_one_decl_s (module_ : ModulePath) (d : DeclS) (acc : ScopeData) : ScopeData :=
    match d {
        DeclS.use_ds path filter _public => apply_use_filter acc path filter,
        DeclS.open_ds path filter => apply_open_filter acc module_ path filter,
        DeclS.scoped_open_ds path filter inner =>
            alias_one_decl_s module_ inner (apply_open_filter acc module_ path filter),
        _ => acc,
    }

def alias_groups_in_scope_s (groups : List DeclGroupS) (acc : ScopeData) : ScopeData :=
    match groups {
        List.empty => acc,
        List.cons g rest =>
            match g {
                DeclGroupS.mk path decls => alias_groups_in_scope_s rest (alias_decls_in_scope_s path decls acc),
            },
    }

/// `declared_type_names`'s surface twin: the same three declaration kinds
/// introduce a type name, keyed by the same tail segment.
def declared_type_names_s (decl_list : List DeclS) : List Identifier :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest => List.append (decl_type_names_s d) (declared_type_names_s rest),
    }

def decl_type_names_s (d : DeclS) : List Identifier :=
    match d {
        DeclS.inductive_ds i => List.cons (last_segment i.name) List.empty,
        DeclS.struct_ds s => List.cons s.name List.empty,
        DeclS.class_ds c => List.cons c.name List.empty,
        _ => List.empty,
    }

/// `refine_scope_instances`'s surface twin -- same whole-graph-only
/// contract as the legacy one (see its doc comment); the owner list comes
/// from `declared_type_names_s` over the same program.
pub def refine_scope_instances_s (decl_list : List DeclS) (sd : ScopeData) : ScopeData :=
    { sd with instances := refine_scope_instance_groups (declared_type_names_s decl_list) sd.instances }

/// Does a def body carry a real body, or is it a body-less declaration?
/// A def without `:=` parses to a parameter `Term.lam` chain ending in
/// `Term.hole`; this walks that chain and reports what it ends in.
/// `term_peel` at each step so a `Term.ctx` wrapper on a located build
/// cannot hide the shape -- the same discipline `unify` applies.
#[terminating]
def def_body_is_real (t : Term) : Bool :=
    match term_peel t {
        Term.lam _dbg _typ body => def_body_is_real body,
        Term.hole => false,
        _ => true,
    }

/// The `CubicalPrim` this def's `#[cubical "..."]` marker binds, if any.
/// The marker takes exactly one string argument (`#[cubical "ineg"]`); a
/// marker with no args, more than one, or a non-string one binds nothing
/// rather than guessing, and so does a string naming no known primitive
/// (`cubical_prim_of_name` answers `Option.none`). Every one of those
/// falls back to "ordinary def", the same answer as no marker at all:
/// the cost of a malformed marker is losing the binding (the name stops
/// being a primitive), never misbinding.
def cubical_marker_prim (attrs : List Attribute) : Option CubicalPrim :=
    match attr_args (Identifier.id "cubical") attrs {
        Option.some args => cubical_marker_prim_args args,
        Option.none => Option.none,
    }

/// `cubical_marker_prim`'s args half -- spelled as its own def because
/// the self-hosted parser has no NESTED patterns
/// (`List.cons (AttrArg.str m) List.empty` does not parse).
def cubical_marker_prim_args (args : List AttrArg) : Option CubicalPrim :=
    match args {
        List.empty => Option.none,
        List.cons hd rest =>
            match hd {
                AttrArg.str marker => if List.is_empty rest then cubical_prim_of_name marker else Option.none,
                _ => Option.none,
            },
    }

/// FALLBACK only, now that `Def.params` carries the real declared list:
/// a def's declared parameter list, in order, recovered from its own
/// BODY's leading `Term.lam` chain -- for the defs that arrive with no
/// declared list at all, i.e. macro-synthesized ones (`reify_d_def`,
/// `lang/typecheck/meta_reflect.mo`) and any decl whose `params` was
/// never populated. `Term.lam` carries no default/multiplicity/attrs
/// slot (unlike the reference compiler's own
/// `Term::Lam{param: Par::P(Param)}`, a full `Param`), so `param_many`
/// supplies multiplicity `many` with no default and no attrs -- which
/// is exactly what a param written without `:=` means. Stops at the
/// first non-`Lam` node (the def's real body).
#[terminating]
def def_params_of_term (t : Term) : List Param :=
    match t {
        Term.lam dbg typ body =>
            List.cons (param_many (scope_debug_name_to_id (binder_name dbg)) typ) (def_params_of_term body),
        _ => List.empty,
    }

/// Local copy of `lang/typecheck/infer.mo`'s own `debug_name_to_id` --
/// can't import it from there (`infer.mo` itself depends on `lang.scope`,
/// so the reverse dependency would be circular) -- small enough to just
/// duplicate rather than restructure module boundaries for it.
def scope_debug_name_to_id (dbg : DebugName) : Identifier :=
    match dbg {
        DebugName.named id => id,
        DebugName.unnamed => Identifier.id "_",
    }

/// Register `name -> params` into `sd.def_params`, ADDITIONAL to (never
/// replacing) `scope_data_add_def`'s own `def_refs` registration.
def scope_data_add_def_params (sd : ScopeData) (name : NamePath) (params : List Checked.Param) : ScopeData :=
    { sd with def_params := name_map_insert name params sd.def_params }

/// Strips a def's own declared signature (`Def.typ`, a `Term.pi`
/// chain) down to its final, non-binder return type --
/// e.g. `CodegenCtx -> CtxStrPair` (`Term.pi CodegenCtx (Term.pi ... )`
/// -- actually `Term.pi CodegenCtx CtxStrPair` for a single-arg def)
/// strips to `CtxStrPair`. Mirrors `codegen/emit.mo`'s own
/// `strip_db_lams`/the checker's general "strip leading binders" idiom.
#[terminating]
def strip_pi_chain_to_return_type (t : Term) : Term :=
    match t {
        Term.pi _b _arg ret => strip_pi_chain_to_return_type ret,
        _ => t,
    }

/// Register `name -> return_type` into `sd.def_return_types`, ADDITIONAL
/// to (never replacing) `scope_data_add_def`'s own `def_refs`
/// registration -- see `ScopeData.def_return_types`'s own doc comment.
def scope_data_add_def_return_type (sd : ScopeData) (name : NamePath) (ret_typ : Term) : ScopeData :=
    { sd with def_return_types := name_map_insert name ret_typ sd.def_return_types }

/// Register `name -> sig` (the def's own FULL declared signature,
/// `Def.typ` -- implicit binders and parameter types included, unlike
/// `scope_data_add_def_return_type`'s stripped form) into
/// `sd.def_sigs` -- see `ScopeData.def_sigs`'s own doc comment.
def scope_data_add_def_sig (sd : ScopeData) (name : NamePath) (sig : Term) : ScopeData :=
    { sd with def_sigs := name_map_insert name sig sd.def_sigs }

def scope_data_add_def_body (sd : ScopeData) (name : NamePath) (body : Term) : ScopeData :=
    { sd with def_bodies := name_map_insert name body sd.def_bodies }

/// Register `name -> prim` into `sd.cubical_prims` -- the write half of
/// the cubical name-binding (`build_scope_def` calls it for a def whose
/// `#[cubical "..."]` marker names a primitive). Same side-table shape
/// as `scope_data_add_def_body` just above.
def scope_data_add_cubical_prim (sd : ScopeData) (name : NamePath) (prim : CubicalPrim) : ScopeData :=
    { sd with cubical_prims := name_map_insert name prim sd.cubical_prims }

/// Register `name -> constraints` into `sd.def_constraints` -- the
/// `#Named.Instance` hint checker reads them back via
/// `scope_find_def_constraints`.
def scope_data_add_def_constraints (sd : ScopeData) (name : NamePath) (constraints : List TypeConstraint) : ScopeData :=
    { sd with def_constraints := name_map_insert name constraints sd.def_constraints }

/// Register `name -> qualifying constraints` into
/// `sd.def_dict_constraints` -- the checker's call reification reads
/// them back via `scope_find_def_dict_constraints`, so each call site
/// does not re-walk the callee's body.
def scope_data_add_def_dict_constraints (sd : ScopeData) (name : NamePath) (constraints : List TypeConstraint) : ScopeData :=
    { sd with def_dict_constraints := name_map_insert name constraints sd.def_dict_constraints }

/// Registers `ind` two ways: into `.inductives` (constructor/arity
/// lookups — `scope_find_inductive` and friends) *and*, like
/// `add_builtins`' own `add_builtin_type` does for the hardcoded
/// `Type` pseudo-type just below, as a plain `ScopeDef` for the
/// inductive's own NAME. That second registration used to be missing
/// here — `scope_resolve_name`/`resolve_name_in_scope` only ever
/// search `.def_refs` (never `.inductives`), so a type name referenced
/// as an ordinary term (e.g. a `def`'s own parameter type annotation,
/// checked via `type_check_lam`'s infer-mode branch in
/// `lang/typecheck/infer.mo`) fell through to `TypeError.unknown_var`
/// even though the type genuinely exists in scope — this is the
/// self-hosted-typechecker gap documented at length in
/// `lang/module.mo`'s `check_module_with_scope` (any parameterized
/// `def` spuriously failing on its own parameter's type, hitting
/// `Color`-style user types *and* `String`/`U8`-style native types
/// alike, since `init/prelude.mo` declares native primitive types as
/// ordinary zero-constructor `type X {}` inductives that go through
/// this exact same path). `sig`/`body` both `Term.hole`, matching
/// `add_builtin_type`'s own placeholder values — nothing downstream
/// inspects a type-name `ScopeDef`'s signature today, only that the
/// lookup succeeds.
def build_scope_inductive (ind : Inductive) (path : ModulePath) (acc : ScopeData) : ScopeData :=
    let with_ind : ScopeData := scope_data_add_inductive acc ind in
    match ind {
        mk name _ _ constructors _ vis =>
            let type_sd : ScopeDef := {
                name := name,
                module := path,
                sig := Term.hole,
                body := Term.hole,
                vis := vis,
            } in
            let with_type_def : ScopeData := scope_data_add_def with_ind type_sd in
            // Constructors are as visible as the type they belong to --
            // visibility is declared on the inductive, never per
            // constructor (visibility-declarations.md).
            add_constructors_as_defs with_type_def constructors path vis
    }

def add_constructors_as_defs (acc : ScopeData) (cns : List InductConstructor) (path : ModulePath) (vis : Visibility) : ScopeData :=
    add_constructors_go acc cns path vis

#[terminating cns]
def add_constructors_go (acc : ScopeData) (cns : List InductConstructor) (path : ModulePath) (vis : Visibility) : ScopeData :=
    match cns {
        List.empty => acc,
        List.cons cn rest =>
            match cn {
                mk cnname _ _ =>
                    let sd : ScopeDef := {
                        name := cnname,
                        module := path,
                        sig := Term.hole,
                        body := Term.hole,
                        vis := vis,
                    } in
                    let new_acc : ScopeData := scope_data_add_def acc sd in
                    add_constructors_go new_acc rest path vis
            }
    }

/// The struct sibling of `build_scope_inductive` above, fixing the same
/// class of gap for `struct Foo { ... }` declarations, which used to add
/// NOTHING to scope at all (`Decl.struct_d _ => acc`) — so a struct
/// used as an ordinary type name (a parameter annotation) failed with
/// `unknown_var` for the same reason `Color`-style inductives did before
/// `build_scope_inductive`'s own fix, and matching on a struct's
/// implicit `mk` constructor got no real arity/completeness validation
/// at all (`find_inductive_for_cases`/`validate_cases_against_inductive`
/// in `lang.typecheck.infer` only consult `.inductives`, and structs
/// were never in it — `validate_match_constructors`'s own doc comment
/// says as much: "Returns ok if valid or if no inductive found (skip
/// validation)", i.e. this was silently un-validated, not a hard error).
///
/// Fixed by registering the struct's own name as a `ScopeDef` (mirroring
/// `build_scope_inductive`) *and* synthesizing a one-constructor
/// `Inductive` (name `mk`, one `Param` per `StructField`, in field
/// order) and adding THAT into `.inductives` too — this reuses the
/// existing inductive-validation machinery as-is for structs' implicit
/// constructor, rather than teaching that machinery a second, parallel
/// notion of "struct." A struct's fields have no useful `typ` of their
/// own to give the synthetic `Inductive`, so `Term.hole` stands in,
/// matching `add_builtin_type`'s and the constructor registrations
/// above's own placeholder convention (nothing downstream inspects it).
def build_scope_struct (s : Struct) (path : ModulePath) (acc : ScopeData) : ScopeData :=
    let type_np : NamePath := NamePath.mk (List.cons s.name List.empty) in
    let type_sd : ScopeDef := {
        name := type_np,
        module := path,
        sig := Term.hole,
        body := Term.hole,
        vis := s.vis,
    } in
    let with_type_def : ScopeData := scope_data_add_def acc type_sd in
    scope_data_add_inductive with_type_def (struct_synthetic_inductive s)

/// The one-constructor inductive a struct stands for: `mk` over its fields.
/// `attrs` is load-bearing: `#[linear]`/`#[proof]` on a struct must survive
/// into the synthetic inductive, or `type_kinds.mo` classifies the struct as
/// an ordinary type and every rule that keys on the kind silently stops
/// applying.
pub def struct_synthetic_inductive (s : Struct) : Inductive :=
    let type_np : NamePath := NamePath.mk (List.cons s.name List.empty) in
    let mk_np : NamePath := NamePath.mk (List.cons (Identifier.id "mk") List.empty) in
    let mk_params : List Param := struct_fields_to_params s.fields in
    let mk_con : InductConstructor := InductConstructor.mk mk_np mk_params Term.hole in
    // A struct has no kind clause and lives at `Sort 1`, like a `type`
    // declaration that omits one. The kind is what `free_var_declared_typ`
    // reports for a bare type name and what the inductive-application rule
    // checks arguments against; a hole here made every `Point`/`Lens Point A`
    // annotation look like a non-type.
    let struct_kind : Term := Term.sort (SortLevel.concrete 1) in
    Inductive.mk type_np List.empty struct_kind (List.cons mk_con List.empty) s.attrs s.vis

def struct_fields_to_params (fields : List StructField) : List Param :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                StructField.mk fname ftyp fdefault fmult =>
                    let no_attrs : List Attribute := List.empty in
                    List.cons (Param.mk fname ftyp fmult fdefault no_attrs) (struct_fields_to_params rest)
            }
    }

def build_scope_class (cls : Class) (path : ModulePath) (acc : ScopeData) : ScopeData :=
    match cls {
        mk clsname _ _ methods _vis _sort _ =>
            let name_list : List Identifier := List.cons clsname List.empty in
            let cls_np : NamePath := NamePath.mk name_list in
            let with_cls : ScopeData := scope_data_add_class acc cls in
            // The dictionary type (D5): registered beside the class so the
            // checker's dictionary projection is an `Elim` over a real
            // inductive and can be re-checked. See `dict_synthetic_inductive`.
            let with_dict : ScopeData := scope_data_add_inductive with_cls (dict_synthetic_inductive cls) in
            add_class_methods with_dict methods cls_np
    }

/// The type an instance dictionary inhabits (D5). The projection's `Elim`
/// names it back, so the two spellings must come from this one function.
///
/// The BARE class name, deliberately: a loaded class arrives module-qualified
/// (`prelude::Div`) while a source one does not, and the name is a single
/// `Identifier` (not a `NamePath` segment), so letting `::` through would
/// make the two spellings disagree wherever the name is re-split.
///
/// The cost is that two classes with the same bare name share one
/// `__Dict_<Cls>` (the corpus has two `class Show A`). That is safe only
/// while their METHOD LISTS have the same length -- the projection's minor
/// has one binder per method, and `elim_arms_in` peels that many -- and a
/// mismatch fails loudly there ("minor with fewer lambdas"), never silently.
/// Keying on the qualified name instead is not available here: the
/// dictionary parameter's placeholder is built from a `TypeConstraint`'s
/// spelling, which need not be resolvable.
pub def dict_type_name (cls : Class) : NamePath :=
    match cls {
        { name := clsname, .. } =>
            NamePath.mk (List.cons
                (Identifier.id (String.concat "__Dict_" (unqualify_def_name (show_identifier clsname))))
                List.empty),
    }

/// The synthetic inductive a class's dictionary stands for: one constructor
/// `mk` with one hole-typed field per class method, in the class's declared
/// order -- the shape `struct_synthetic_inductive` gives a struct. Field
/// types are holes for the same reason a struct's are (nothing downstream
/// reads them); the METHODS stay reachable through the class itself.
pub def dict_synthetic_inductive (cls : Class) : Inductive :=
    let mk_np : NamePath := NamePath.mk (List.cons (Identifier.id "mk") List.empty) in
    let mk_params : List Param := dict_field_params (class_method_names cls) in
    let mk_con : InductConstructor := InductConstructor.mk mk_np mk_params Term.hole in
    match cls {
        { vis, .. } =>
            Inductive.mk (dict_type_name cls) List.empty (Term.sort (SortLevel.concrete 1))
                (List.cons mk_con List.empty) List.empty vis,
    }

#[partial]
def dict_field_params (names : List Identifier) : List Param :=
    match names {
        List.empty => List.empty,
        List.cons n rest => List.cons (param_many n Term.hole) (dict_field_params rest),
    }

def add_class_methods (acc : ScopeData) (methods : List ClassDef) (cls_np : NamePath) : ScopeData :=
    add_methods_go acc methods cls_np

#[terminating methods]
def add_methods_go (acc : ScopeData) (methods : List ClassDef) (cls_np : NamePath) : ScopeData :=
    match methods {
        List.empty => acc,
        List.cons m rest =>
            match m {
                mk method_name _ _ =>
                    match cls_np {
                        NamePath.mk cls_ids =>
                            let method_id_list : List Identifier := List.cons method_name List.empty in
                            let method_ids : List Identifier := List.append cls_ids method_id_list in
                            let full_name : NamePath := NamePath.mk method_ids in
                            let scd : ScopeClassDef := {
                                class_name := cls_np,
                                full_name := full_name,
                                name := method_name,
                                sig := Term.hole,
                            } in
                            let new_acc : ScopeData := scope_data_add_class_def acc scd in
                            add_methods_go new_acc rest cls_np
                    }
            }
    }

// --- scope_globals: extract ScopeData from Scope ---

pub def scope_globals (s : Scope) : ScopeData := s.scope

// ---- scope_find_inductive ---

pub def scope_find_inductive (name : NamePath) (s : Scope) : Result ScopeError Inductive :=
    let g : ScopeData := scope_globals s in
    match scope_data_find_inductive g name {
        Option.some ind => ok ind,
        Option.none =>
            // Last resort: a per-module `open` type alias. The lookup is
            // deliberately last so an existing exact/unique owner wins and
            // an open cannot steal a `use` or declaration binding.
            match type_alias_map_lookup (show_module_path s.module_id) (show_name_path name) g.type_aliases {
                Option.some target =>
                    match name_map_lookup target g.inductives {
                        Option.some ind => ok ind,
                        Option.none => err (ScopeError.inductive_not_found name),
                    },
                Option.none => err (ScopeError.inductive_not_found name)
            }
    }

/// Look an inductive up under a `::`-qualified spelling whose module half
/// may be a SUFFIX of the declaring module (`a::AType` for
/// `atypes.a::AType`), with the same unique-only rule
/// `resolve_def_in_scope_by_module` applies to defs.
///
/// Separate from `scope_find_inductive` because a `let` cannot sit inside a
/// `match … with { … }` arm; the caller re-splits and calls this.
pub def scope_find_inductive_qualified (qn : QualifiedName) (g : ScopeData) : Result ScopeError Inductive :=
    match find_inductives_by_module_suffix (name_map_values g.inductives) qn {
        List.empty =>
            err (ScopeError.inductive_not_found
                (NamePath.mk (List.append (module_ids_of qn.qmod) (npath_ids_of qn.qname)))),
        List.cons only more =>
            match more {
                List.empty => ok only,
                List.cons _ _ =>
                    err (ScopeError.ambiguous_name (NameRef.nqn qn)
                        (List.map inductive_name_of (List.cons only more))),
            },
    }

#[partial]
def find_inductives_by_module_suffix (inds : List Inductive) (qn : QualifiedName) : List Inductive :=
    match inds {
        List.empty => List.empty,
        List.cons ind rest =>
            match ind {
                Inductive.mk { name, .. } =>
                    let hit := if String.beq (show_name_path name) (show_name_path qn.qname)
                        && inductive_module_is_suffix qn.qmod name
                        then List.cons ind List.empty
                        else List.empty in
                    List.append hit (find_inductives_by_module_suffix rest qn),
            },
    }

/// Whether `name`'s leading segments (everything but the final name
/// segment) end with `short`. `Inductive.name` is the full path the
/// inductive registered under.
def inductive_module_is_suffix (short : ModulePath) (name : NamePath) : Bool :=
    match name {
        NamePath.mk ids =>
            match ids {
                List.empty => false,
                List.cons _ _ =>
                    let mod_ids : List Identifier := npath_init_of ids in
                    module_path_is_suffix short (ModulePath.mk mod_ids),
            },
    }

#[partial]
def module_ids_of (mp : ModulePath) : List Identifier :=
    match mp { ModulePath.mk ids => ids }

#[partial]
def npath_ids_of (np : NamePath) : List Identifier :=
    match np { NamePath.mk ids => ids }

/// Every segment but the last, in order.
#[partial]
def npath_init_of (ids : List Identifier) : List Identifier :=
    match ids {
        List.empty => List.empty,
        List.cons _ rest => match rest {
            List.empty => List.empty,
            List.cons _ _ => List.cons (list_head_of ids) (npath_init_of rest),
        },
    }

#[partial]
def list_head_of (ids : List Identifier) : Identifier :=
    match ids { List.empty => Identifier.id "", List.cons hd _ => hd }

#[partial]
def inductive_name_of (ind : Inductive) : NamePath :=
    match ind { Inductive.mk { name, .. } => name }

// --- scope_find_class: the real `Class` (params/constraints/ordered
// methods), by name -- distinct from `scope_find_class_def_by_name`
// below, which finds one already-flattened `ScopeClassDef` (a single
// method's own signature), not the class as a whole. Needed by
// `lang/typecheck/infer.mo`'s `resolve_class_method` to recover a
// class's own declared params (for skolemization, `module.mo`'s
// `locals_with_class_typevars`) and ordered method-name list (for D5
// dict-field-projection, `build_dict_field_projection`) -- neither is
// recoverable from a `ScopeClassDef` alone. ---

def scope_data_classes (sd : ScopeData) : List Class :=
    sd.classes

pub def scope_data_class_index (sd : ScopeData) : ClassIndex :=
    sd.class_index

/// The whole-graph dictionary-class set (`collect_dict_classes`), read
/// back by the checker's D4 resolution so `emitted_dict_constraints`
/// answers with the same predicate Phase 3 used.
def scope_data_dict_classes (sd : ScopeData) : NameSet :=
    sd.dict_classes

pub def scope_find_class (name : NamePath) (s : Scope) : Option Class :=
    let g : ScopeData := scope_globals s in
    match class_index_find (scope_data_class_index g) name {
        Option.some cls => Option.some cls,
        Option.none =>
            match type_alias_map_lookup (show_module_path s.module_id) (show_name_path name) g.type_aliases {
                Option.some target => class_index_find (scope_data_class_index g) target,
                Option.none => Option.none,
            },
    }

// --- scope_find_inductive_by_constructor ---

pub def scope_find_inductive_by_constructor (con_name : NamePath) (s : Scope) : Option Inductive :=
    let g : ScopeData := scope_globals s in
    scope_data_find_inductive_by_constructor g con_name

// `inds` is a `NameMap Inductive` (see `ScopeData`'s own doc comment) --
// there's no by-CONSTRUCTOR index, only by-type-name, so this still has
// to scan every entry; `name_map_values` walks the buckets once to get
// there. Track C (self-hosted-compiler-perf.md) measured this specific
// path as unreached in the corpus it tested, so it's kept as a scan
// rather than given its own index preemptively.
def scope_data_find_inductive_by_constructor (sd : ScopeData) (con_name : NamePath) : Option Inductive :=
    find_inductive_by_constructor_in_pairs (name_map_values sd.inductives) con_name

def find_inductive_by_constructor_in_pairs (inds : List Inductive) (con_name : NamePath) : Option Inductive :=
    match inds {
        List.empty => Option.none,
        List.cons ind rest =>
            if inductive_has_constructor ind con_name
            then Option.some ind
            else find_inductive_by_constructor_in_pairs rest con_name,
    }

// --- scope_find_all_inductives_by_constructor: EVERY inductive with a
// matching constructor, not just the first -- used by `lang/typecheck/
// infer.mo`'s `find_inductive_for_cases_by_constructor` to detect a
// genuine ambiguity (>1 match) and fail loudly instead of silently
// picking whichever hash-bucket order happens to find first. `struct`'s
// auto-generated constructor is always named `mk` (`build_scope_struct`
// below), so this scan is ambiguous between ANY two structs in the
// whole loaded corpus the moment a match's scrutinee type isn't known
// via a more precise path -- confirmed to silently return the WRONG
// field's value, not just fail to compile (a minimal 2-struct repro,
// matching directly on a bare function call's own result with no outer
// annotation, reproduced it). ---

def scope_data_find_all_inductives_by_constructor (sd : ScopeData) (con_name : NamePath) : List Inductive :=
    match sd {
        // Field syntax, not positional. This match used to bind one `_`
        // per ScopeData field, so every field added to the struct had to
        // widen the pattern by hand or every call failed at RUNTIME with
        // "expected N constructor fields, got N+1" -- an abort with no
        // location, which took down the whole self-hosted check run
        // rather than reporting a diagnostic, and no static arity check
        // catches it (`mk _ _ _ x _ _ _ _ _ _` typechecked fine against
        // an 11-field struct). The `{ field, .. }` spelling cannot go
        // stale; it is why the 12th field (`cubical_prims`, the cubical
        // name-binding table) needed no edit here.
        // `test_find_all_inductives_by_constructor_matches_scope_data_arity`
        // below still calls this against a real `ScopeData`, so a runtime
        // arity failure of any future re-edit stays caught.
        { inductives := inds, .. } => find_all_inductives_by_constructor_in_pairs (name_map_values inds) con_name
    }

def scope_find_all_inductives_by_constructor (con_name : NamePath) (s : Scope) : List Inductive :=
    let g : ScopeData := scope_globals s in
    scope_data_find_all_inductives_by_constructor g con_name

def find_all_inductives_by_constructor_in_pairs (inds : List Inductive) (con_name : NamePath) : List Inductive :=
    match inds {
        List.empty => List.empty,
        List.cons ind rest =>
            if inductive_has_constructor ind con_name
            then List.cons ind (find_all_inductives_by_constructor_in_pairs rest con_name)
            else find_all_inductives_by_constructor_in_pairs rest con_name,
    }

def inductive_has_constructor (ind : Inductive) (con_name : NamePath) : Bool :=
    match ind {
        mk _ _ _ constructors _ _ =>
            match constructors {
                List.empty => false,
                List.cons cn rest =>
                    match cn {
                        mk cn_mp _ _ =>
                            if npath_eq cn_mp con_name
                            then true
                            else inductive_has_constructor_rest rest con_name
                    }
            }
    }

#[terminating]
def inductive_has_constructor_rest (cns : List InductConstructor) (con_name : NamePath) : Bool :=
    match cns {
        List.empty => false,
        List.cons cn rest =>
            match cn {
                mk cn_mp _ _ =>
                    if npath_eq cn_mp con_name
                    then true
                    else inductive_has_constructor_rest rest con_name
            }
    }

// --- Find a constructor by name in an inductive, return the constructor ---

def find_constructor_in_inductive (ind : Inductive) (con_name : NamePath) : Option InductConstructor :=
    match ind {
        mk _ _ _ constructors _ _ => find_constructor_in_list constructors con_name
    }

#[terminating]
def find_constructor_in_list (cns : List InductConstructor) (con_name : NamePath) : Option InductConstructor :=
    match cns {
        List.empty => Option.none,
        List.cons cn rest =>
            match cn {
                mk cn_mp params typ =>
                    if npath_eq cn_mp con_name
                    then Option.some cn
                    else find_constructor_in_list rest con_name
            }
    }

// --- scope_find_class_def_by_name: search by simple method name (last segment) ---

def scope_find_class_def_by_name (method_name : Identifier) (s : Scope) : Result ScopeError ScopeClassDef :=
    let g : ScopeData := scope_globals s in
    let result : Option ScopeClassDef := scope_data_find_class_def_by_name g method_name in
    match result {
        Option.some cd => ok cd,
        Option.none =>
            let np : NamePath := NamePath.mk (List.cons method_name List.empty) in
            err (ScopeError.class_not_found np)
    }

def scope_data_find_class_def_by_name (sd : ScopeData) (name : Identifier) : Option ScopeClassDef :=
    find_class_def_by_name_in_list sd.class_defs name

def find_class_def_by_name_in_list (cds : List ScopeClassDef) (name : Identifier) : Option ScopeClassDef :=
    match cds {
        List.empty => Option.none,
        List.cons cd rest =>
            match cd {
                mk _class_name _full_name cd_name _ =>
                    if Similar.similar cd_name name
                    then Option.some cd
                    else find_class_def_by_name_in_list rest name
            }
    }

// --- scope_push_local ---

def scope_push_local (lv : LocalVar) (ls : LocalScope) : LocalScope :=
    let some_ls : Option LocalScope := Option.some ls in
    {
        vars := List.cons lv List.empty,
        parent := some_ls,
    }

// --- scope_find_local ---

#[terminating]
def scope_find_local (name : Identifier) (ls : LocalScope) : Option LocalVar :=
    match ls {
        mk vars parent => find_local_in_list vars name parent
    }

#[terminating]
def find_local_in_list (vars : List LocalVar) (name : Identifier) (parent : Option LocalScope) : Option LocalVar :=
    match vars {
        List.empty =>
            match parent {
                Option.none => Option.none,
                Option.some p => scope_find_local name p
            },
        List.cons lv rest =>
            match lv {
                mk lvname _ _ =>
                    if Similar.similar lvname name
                    then Option.some lv
                    else find_local_in_list rest name parent
            }
    }

// --- scope_resolve_name ---

pub def scope_resolve_name (nref : NameRef) (s : Scope) (locals : LocalScope) : Result ScopeError ScopeDef :=
    let local_result : Option ScopeDef := resolve_name_in_locals nref locals in
    match local_result {
        Option.some d => ok d,
        Option.none => resolve_name_in_scope nref s
    }

def resolve_name_in_locals (nref : NameRef) (locals : LocalScope) : Option ScopeDef :=
    match nref {
        NameRef.nid i =>
            let lv_opt : Option LocalVar := scope_find_local i locals in
            match lv_opt {
                Option.none => Option.none,
                Option.some lv =>
                    match lv {
                        LocalVar.mk lvname lvtyp _ =>
                            let empty_id_list : List Identifier := List.empty in
                            let lv_np : NamePath := NamePath.mk (List.cons lvname empty_id_list) in
                            let empty_mp : ModulePath := ModulePath.mk empty_id_list in
                            let sd : ScopeDef := {
                                name := lv_np,
                                module := empty_mp,
                                sig := lvtyp,
                                body := Term.hole,
                                // A local binding, not a declaration --
                                // it never crosses a module boundary for
                                // visibility to mean anything.
                                vis := Visibility.package_private,
                            } in
                            Option.some sd
                    }
            },
        NameRef.nnp _ => Option.none,
        NameRef.nqn _ => Option.none,
        NameRef.nop _ => Option.none
    }

/// Index just past the LAST `::` in `s`, or -1 if there is none.
///
/// Deliberately ignores `.`: the name half of a qualified reference may
/// itself be dotted (`std::io::IO.println`), and that half must survive
/// intact. `text_after_last_sep` cuts at the last `.` OR `::`, which is
/// the right rule for a bare constructor name and the wrong one here.
///
/// `s` is `Shared String`, not `String` -- the experiment's real B1
/// conversion (M2.5), chosen
/// over the first candidate tried (`alias_map_insert`) because THAT one
/// turned out to have two more callers in `codegen/qualify.mo`'s
/// hot per-declared-name pass (~3,172 names) that a corpus-wide grep
/// caught before it shipped -- exactly the danger this experiment's own
/// sketch flagged for an unerased `Shared`. This function has exactly
/// one external caller (`split_qualified_identifier` below, verified
/// corpus-wide), and its OWN recursion costs nothing extra: every
/// recursive call passes `s` straight through UNCHANGED -- no new
/// `Shared.of` inside the loop, only cheap `Shared.get` field-reads at
/// the four places this function actually inspects a byte -- so the
/// whole scan allocates exactly once (at the single call site), not
/// once per character.
#[partial]
def last_colon_colon (s : String) (i : I64) (best : I64) : I64 :=
    if i + 1 < String.length (s) then
        match String.get (s) i {
            Option.some b =>
                if U8.beq b 58u8 then
                    match String.get (s) (i + 1) {
                        Option.some b2 =>
                            if U8.beq b2 58u8
                            then last_colon_colon s (i + 2) (i + 2)
                            else last_colon_colon s (i + 1) best,
                        Option.none => best,
                    }
                else last_colon_colon s (i + 1) best,
            Option.none => best,
        }
    else best

/// Re-split a `::`-written name path into its module and name halves.
///
/// `split_qualified_identifier`'s `NamePath` twin. The name path is ONE
/// segment holding the whole `a::AType` spelling (a parsed `NameRef.nqn` is
/// rendered flat before it reaches the checker), so this delegates that
/// single segment; a genuinely multi-segment path was never `::`-written and
/// yields `Option.none`.
///
/// Lives here, beside the splitter it delegates to, so the flattened-name
/// helpers stay in their one documented home (`debug_name_flattened` in
/// `scripts/style-baseline.txt`).
pub def split_qualified_npath (np : NamePath) : Option QualifiedName :=
    match np {
        NamePath.mk ids =>
            npath_only_segment ids,
    }

/// The single-segment form of a name path, or `Option.none` for any other
/// length -- the guard `split_qualified_npath` needs before delegating.
#[partial]
def npath_only_segment (ids : List Identifier) : Option QualifiedName :=
    match ids {
        List.empty => Option.none,
        List.cons only rest =>
            match rest {
                List.empty => split_qualified_text (show_identifier only),
                List.cons _ _ => Option.none,
            },
    }

/// Split a `mod::name` spelling back into a `QualifiedName`.
///
/// The parser builds a real `NameRef.nqn`, but `lower_parse.mo` renders
/// it to a flat `DebugName` string and every checker call site rebuilds
/// it as a bare `nid` -- so the `nqn` arm below was unreachable and a
/// qualified reference always reported `unknown variable`. Recovering
/// the structure here makes that arm live for all of them at once
/// (`infer.mo`'s four sites, `lower_core_ir.mo`, `module.mo`).
pub def split_qualified_identifier (i : Identifier) : Option QualifiedName :=
    split_qualified_text (show_identifier i)

/// The splitter's body, over the raw `mod::name` text. Factored out so
/// `split_qualified_npath` (a `NamePath` that already holds its one
/// segment) reaches the same rule without a second entry point into the
/// flattened-name helpers.
def split_qualified_text (text : String) : Option QualifiedName :=
    let cut : I64 := last_colon_colon (text) 0 (0 - 1) in
    if cut < 3 then Option.none
    else
        // `String.slice` takes a LENGTH, not an end index; `cut` is the
        // index just past the `::`, so the module half is `cut - 2` long.
        let module_text : String := String.slice text 0 (cut - 2) in
        let name_text : String := String.drop cut text in
        if String.beq module_text "" then Option.none
        else if String.beq name_text "" then Option.none
        else
            let qmod : ModulePath := ModulePath.mk (split_ids module_text 58u8 true) in
            let qname : NamePath := NamePath.mk (split_ids name_text 46u8 false) in
            // Annotated local, NOT a bare `Option.some { .. }`: a struct
            // literal in argument position never desugars to a
            // constructor and silently compiles to a void placeholder
            // (`le_surface_form_survived` rejects it outright).
            let qn : QualifiedName := { qmod := qmod, qname := qname } in
            Option.some qn

/// Split `s` on a single-byte separator (`.`) or a `::` pair, into
/// `Identifier`s. Written here rather than reused because the corpus has
/// no general string-splitting helper at all.
#[partial]
def split_ids (s : String) (sep : U8) (pair : Bool) : List Identifier :=
    split_ids_go s sep pair 0 0 List.empty

#[partial]
def split_ids_go (s : String) (sep : U8) (pair : Bool) (i : I64) (start : I64) (acc : List Identifier) : List Identifier :=
    if i < String.length s then
        match String.get s i {
            Option.some b =>
                if U8.beq b sep then
                    let width : I64 := if pair then 2 else 1 in
                    let seg : String := String.slice s start (i - start) in
                    split_ids_go s sep pair (i + width) (i + width) (List.cons (Identifier.id seg) acc)
                else split_ids_go s sep pair (i + 1) start acc,
            Option.none => finish_split_ids s start acc,
        }
    else finish_split_ids s start acc

#[partial]
def finish_split_ids (s : String) (start : I64) (acc : List Identifier) : List Identifier :=
    let seg : String := String.drop start s in
    List.reverse (List.cons (Identifier.id seg) acc)

def resolve_name_in_scope (nref : NameRef) (s : Scope) : Result ScopeError ScopeDef :=
    match nref {
        // A `::` in the spelling MAY be a `NameRef.nqn` that the parse
        // lowering flattened to a string -- but it may equally be a
        // compiler-MINTED name (`with_module_prefix` mangles a promoted
        // instance method to `codegen.ctors::BEq_I64_beq`), which
        // is registered under that whole string as its own key. So try
        // the plain lookup FIRST and only fall back to re-splitting:
        // re-splitting eagerly sent minted instance methods down the
        // qualified path and broke class resolution
        // (`no instance found for BEq.beq`).
        NameRef.nid i =>
            let name : NamePath := NamePath.mk (List.cons i List.empty) in
            match resolve_def_in_scope_by_name name s {
                Result.ok d => Result.ok d,
                Result.err e =>
                    match split_qualified_identifier i {
                        Option.some qn => resolve_qualified_in_scope qn s,
                        Option.none => Result.err e,
                    },
            },
        NameRef.nnp np =>
            resolve_def_in_scope_by_name np s,
        // A module-qualified ref is always a global. First flatten
        // `mod::name` to the same `.`-rendered key a dotted-declared
        // def registers under (`IO.file_exists` in `std/io.mo`); when
        // that misses (the common cross-module case, where the def's
        // own name carries no prefix), match on the pair instead --
        // registered name == `qn.qname` and owning module == `qn.qmod`.
        NameRef.nqn qn => resolve_qualified_in_scope qn s,
        NameRef.nop _ =>
            err (ScopeError.name_not_found nref)
    }

/// Resolve a `QualifiedName`: first flatten `mod::name` to the same
/// `.`-rendered key a dotted-declared def registers under
/// (`IO.file_exists` in `std/io.mo`); when that misses (the common
/// cross-module case, where the def's own name carries no prefix),
/// match on the pair instead -- registered name == `qn.qname` and
/// owning module == `qn.qmod`.
def resolve_qualified_in_scope (qn : QualifiedName) (s : Scope) : Result ScopeError ScopeDef :=
    match resolve_def_in_scope_by_name (qualified_name_to_name_path qn) s {
        Result.ok d => Result.ok d,
        Result.err _ => resolve_def_in_scope_by_module qn s,
    }

/// `mod::name` flattened to the `.`-rendered `NamePath` key a
/// dotted-declared def registers under.
pub def qualified_name_to_name_path (qn : QualifiedName) : NamePath :=
    match qn {
        mk qmod qname =>
            match qmod {
                ModulePath.mk mids =>
                    match qname {
                        NamePath.mk nids => NamePath.mk (list_append mids nids),
                    },
            },
    }

def resolve_def_in_scope_by_module (qn : QualifiedName) (s : Scope) : Result ScopeError ScopeDef :=
    let g : ScopeData := scope_globals s in
    match find_def_by_module_and_name (name_map_values g.def_refs) qn {
        Option.some d => ok d,
        Option.none => resolve_by_module_suffix (name_map_values g.def_refs) qn,
    }

/// The suffix tier of `resolve_def_in_scope_by_module`. Split out because
/// a `match … with { … }` arm cannot carry a `let` of its own here.
///
/// The module half of a qualified reference may be a SUFFIX of the real
/// path: `a::AType` is how a caller names `atypes::a`'s `AType`, and a
/// qualified constructor pattern (`a::AType.mk`) inherits the same
/// spelling. Requiring the exact path made the short spelling "unknown
/// variable" while the long one worked, so two same-named types could be
/// declared but not referred to by the name the source writes.
///
/// Unique-only, deliberately: two motes both exporting `a::x` make the
/// suffix genuinely ambiguous, and guessing one would be a silent
/// wrong-target resolution -- the exact failure mode the by-module tier
/// exists to prevent. An ambiguous suffix reports the candidates.
def resolve_by_module_suffix (defs : List ScopeDef) (qn : QualifiedName) : Result ScopeError ScopeDef :=
    match find_defs_by_module_suffix defs qn {
        List.empty => err (ScopeError.name_not_found (NameRef.nqn qn)),
        List.cons only more =>
            match more {
                List.empty => ok only,
                List.cons _ _ =>
                    err (ScopeError.ambiguous_name (NameRef.nqn qn)
                        (List.map scope_def_module_npath (List.cons only more))),
            },
    }

/// A module path in `NamePath` form, for the ambiguity candidates (the
/// error type carries `NamePath`s, not module paths).
def scope_def_module_npath (d : ScopeDef) : NamePath :=
    match d {
        { module := mp, .. } => match mp { ModulePath.mk ids => NamePath.mk ids },
    }

#[partial]
def npath_last_identifier (np : NamePath) : Option Identifier :=
    match np {
        NamePath.mk ids => list_last_identifier_of ids,
    }

#[partial]
def list_last_identifier_of (ids : List Identifier) : Option Identifier :=
    match ids {
        List.empty => Option.none,
        List.cons hd rest => match rest {
            List.empty => Option.some hd,
            List.cons _ _ => list_last_identifier_of rest,
        },
    }

/// A module path is a SUFFIX of another when it is a proper tail of it:
/// `[a]` of `[atypes, a]`, `[atypes, a]` of itself. Not "equal", because
/// the exact case is `find_def_by_module_and_name`'s tier.
def module_path_is_suffix (short : ModulePath) (long_ : ModulePath) : Bool :=
    match short {
        ModulePath.mk sids =>
            match long_ {
                ModulePath.mk lids =>
                    let slen := List.length sids in
                    let llen := List.length lids in
                    if I64.gt slen llen
                    then false
                    else identifier_lists_suffix sids lids (llen - slen),
            },
    }

/// Whether `sids` appears as the TAIL of `lids`, starting `offset`
/// segments in. Written by walking both lists rather than `List.drop`
/// (which this prelude does not have) and comparing, so it costs one pass.
#[partial]
def identifier_lists_suffix (sids : List Identifier) (lids : List Identifier) (offset : I64) : Bool :=
    if I64.lt offset 1
    then identifiers_equal sids lids
    else match lids {
        List.empty => false,
        List.cons _ rest => identifier_lists_suffix sids rest (offset - 1),
    }

#[partial]
def identifiers_equal (a : List Identifier) (b : List Identifier) : Bool :=
    match a {
        List.empty => match b { List.empty => true, List.cons _ _ => false },
        List.cons ah at => match b {
            List.empty => false,
            List.cons bh bt => if String.beq (show_identifier ah) (show_identifier bh)
                then identifiers_equal at bt
                else false,
        },
    }

/// Every def whose (module, name) matches `qn`, with the module matched by
/// SUFFIX (see `resolve_def_in_scope_by_module`).
///
/// The name half compares on the LAST segment, because a registered name is
/// the module-QUALIFIED spelling (`m::a::only_here`, from
/// `qualify_modules`) while a reference's name half is the bare
/// `only_here`. The exact-path tier above compares rendered paths and is
/// reached first; this tier exists for the short MODULE half, so it must not
/// also require the long NAME half.
#[partial]
def find_defs_by_module_suffix (defs : List ScopeDef) (qn : QualifiedName) : List ScopeDef :=
    match defs {
        List.empty => List.empty,
        List.cons sd rest =>
            let here := if scope_def_name_matches sd qn
                && module_path_is_suffix qn.qmod sd.module
                then List.cons sd List.empty
                else List.empty in
            List.append here (find_defs_by_module_suffix rest qn),
    }

/// Whether a registered def's name ends with the reference's name half,
/// compared on the LAST segment (`m::a::only_here` vs `only_here`).
def scope_def_name_matches (sd : ScopeDef) (qn : QualifiedName) : Bool :=
    match sd {
        { name := np, .. } =>
            match npath_last_identifier np {
                Option.none => String.beq (show_name_path sd.name) (show_name_path qn.qname),
                Option.some last_ =>
                    match npath_last_identifier qn.qname {
                        Option.none => String.beq (show_name_path sd.name) (show_name_path qn.qname),
                        Option.some want => String.beq (show_identifier last_) (show_identifier want),
                    },
            },
    }

/// Linear scan over the rendered-key entries -- the flat-scope model
/// has no by-module index (`ScopeData` keeps each def's `.module`
/// separately from its key), and qualified refs are rare enough that
/// the scan is only paid where the flattened-key lookup above missed.
///
/// Both halves compare RENDERED (`.`-joined) strings, not segments. The
/// name half is the reason: a DECLARED name is built by `dotted_def_name`
/// -> `Identifier.id` -> `NamePath.mk [id]` (lang/parser.mo's
/// `def_kw`), so `pub def String.concat` is ONE segment holding an
/// embedded dot, while a ref's name half is `split_ids`-split per dot
/// into `[String; concat]` -- two segments. `name_path_similar` is
/// element-wise (`id_list_similar`), so the pair could never match and
/// every cross-module qualified ref with a DOTTED name half
/// (`init::string::String.concat`, `std::io::IO.println`) reported
/// `unknown variable` while a single-segment one resolved. Comparing
/// the rendering is exactly the canonical spelling this model keys defs
/// by (`qualified_name_to_name_path` above flattens to the same string),
/// and it is a strict superset of the segment-wise test: equal segments
/// always render equally. The module half keeps its rendering because
/// `show_module_path` is what the key is built from.
def find_def_by_module_and_name (defs : List ScopeDef) (qn : QualifiedName) : Option ScopeDef :=
    match defs {
        List.empty => Option.none,
        List.cons sd rest =>
            if String.beq (show_name_path sd.name) (show_name_path qn.qname) && String.beq (show_module_path sd.module) (show_module_path qn.qmod)
            then Option.some sd
            else find_def_by_module_and_name rest qn,
    }

def resolve_def_in_scope_by_name (name : NamePath) (s : Scope) : Result ScopeError ScopeDef :=
    let g : ScopeData := scope_globals s in
    let result : Option ScopeDef := scope_data_find_def g name in
    match result {
        Option.some d => ok d,
        Option.none => err (ScopeError.name_not_found (NameRef.nnp name))
    }

// --- ScopeData: find a ScopeDef by ModulePath in def_refs ---
//
// `def_refs` is a `HashMap ModulePath ScopeDef` (see `bench/scope_lookup.mo`
// for why: at realistic scope sizes, `HashMap` clearly outperforms both
// `List`+linear-scan and `BTreeMap` for this lookup-heavy access pattern) —
// uses `npath_map_lookup` (this file's own bypass of `Map.lookup`'s
// typeclass dispatch, see that function's own doc comment above for why:
// this function being monomorphic over the call SITE's own types doesn't
// make `Map.lookup`/`HashMap`'s own generic body immune to the
// evaluator's documented "first-registered-instance-wins" limitation --
// confirmed as a real, live bug via a direct repro, not just a
// theoretical risk).

/// Item 5.1's bare-miss fallback, applied to defs: a bare reference sitting in
/// a `typ` position is never rewritten to its qualified form
/// (`resolve_open_alias_decl` deliberately leaves type fields alone), so after
/// qualification the exact lookup misses and the name resolves to nothing.
/// That single miss has two consequences, both measured on 2026-11-01:
/// `locals_with_def_typevars` binds the UNRESOLVED name as a local typevar,
/// and `whnf_delta` then refuses to unfold a def shadowed by a local -- so
/// `Sigma.fst` in `sigma_snd`'s motive stayed stuck and the Elim minor
/// comparison rejected a correct proof. Same policy and same O(1) map consult
/// as `scope_data_find_inductive`: the one owner `bare_aliases` records
/// resolves (`scope_data_add_def` already notes the bare key), zero or 2+
/// owners is a genuine miss.
def scope_data_find_def (sd : ScopeData) (name : NamePath) : Option ScopeDef :=
    match name_map_lookup name sd.def_refs {
        Option.some d => Option.some d,
        Option.none =>
            match bare_name_map_lookup (bare_alias_key name) sd.bare_aliases {
                Option.some owners =>
                    match owners {
                        List.cons only rest =>
                            match rest {
                                List.empty => name_map_lookup only sd.def_refs,
                                List.cons _ _ => Option.none,
                            },
                        List.empty => Option.none,
                    },
                Option.none => Option.none,
            },
    }

// --- ScopeData: find a def's own declared param (name, type) list ---
// (`plans/implementations/named-field-construction.md`'s Phase 6.)

def scope_data_find_def_params (sd : ScopeData) (name : NamePath) : Option (List Checked.Param) :=
    name_map_lookup name sd.def_params

/// Top-level `Scope`-based wrapper, mirroring `scope_find_inductive_by_
/// constructor`'s own plain-`Option` shape (not `Result`, unlike `scope_
/// find_inductive`/`scope_find_class_def`) -- "not found" naturally means
/// "this SHAPE doesn't apply, fall through to a different interpretation"
/// for named-call resolution's own def-target branch, not a hard error.
def scope_find_def_params (name : NamePath) (s : Scope) : Option (List Checked.Param) :=
    let g : ScopeData := scope_globals s in
    scope_data_find_def_params g name

// --- ScopeData: find a def's own declared RETURN type ---
// (see `ScopeData.def_return_types`'s own doc comment.)

def scope_data_find_def_return_type (sd : ScopeData) (name : NamePath) : Option Term :=
    name_map_lookup name sd.def_return_types

/// Top-level `Scope`-based wrapper, same shape as `scope_find_def_params`.
pub def scope_find_def_return_type (name : NamePath) (s : Scope) : Option Term :=
    let g : ScopeData := scope_globals s in
    scope_data_find_def_return_type g name

// --- ScopeData: find a def's own FULL declared signature ---

def scope_data_find_def_sig (sd : ScopeData) (name : NamePath) : Option Term :=
    name_map_lookup name sd.def_sigs

// --- ScopeData: a def's BODY (delta reduction) ---

def scope_data_find_def_body (sd : ScopeData) (name : NamePath) : Option Term :=
    name_map_lookup name sd.def_bodies

/// Top-level `Scope`-based wrapper, same shape as `scope_find_def_sig`.
/// Globals only (`scope_globals`), which is the point: delta unfolds
/// top-level `def`s, never local bindings.
pub def scope_find_def_body (name : NamePath) (s : Scope) : Option Term :=
    let g : ScopeData := scope_globals s in
    scope_data_find_def_body g name

/// Top-level `Scope`-based wrapper, same shape as
/// `scope_find_def_return_type`.
pub def scope_find_def_sig (name : NamePath) (s : Scope) : Option Term :=
    let g : ScopeData := scope_globals s in
    scope_data_find_def_sig g name

// --- ScopeData: a def's CUBICAL MARKER binding ---

def scope_data_find_cubical_prim (sd : ScopeData) (name : NamePath) : Option CubicalPrim :=
    name_map_lookup name sd.cubical_prims

/// Top-level `Scope`-based wrapper, same shape as `scope_find_def_sig`/
/// `scope_find_def_body`: globals only, because the binding is written by
/// `build_scope_def` at DECLARATION time and a local that shadows the name
/// must not inherit the primitive (the checker's rewrite sites each have
/// their own shadow guard, `lang/typecheck/infer.mo`).
pub def scope_find_cubical_prim (name : NamePath) (s : Scope) : Option CubicalPrim :=
    let g : ScopeData := scope_globals s in
    scope_data_find_cubical_prim g name

// --- ScopeData: a def's declared [Class V] constraints ---

def scope_data_find_def_constraints (sd : ScopeData) (name : NamePath) : Option (List TypeConstraint) :=
    name_map_lookup name sd.def_constraints

/// Globals only, same shape as `scope_find_def_sig` -- the constraints
/// are a property of the DECLARATION, so a local shadowing the name
/// does not inherit them.
pub def scope_find_def_constraints (name : NamePath) (s : Scope) : Option (List TypeConstraint) :=
    let g : ScopeData := scope_globals s in
    scope_data_find_def_constraints g name

// --- ScopeData: the subset that became dictionary parameters ---

def scope_data_find_def_dict_constraints (sd : ScopeData) (name : NamePath) : Option (List TypeConstraint) :=
    name_map_lookup name sd.def_dict_constraints

/// Globals only, same shape as `scope_find_def_constraints`.
pub def scope_find_def_dict_constraints (name : NamePath) (s : Scope) : Option (List TypeConstraint) :=
    let g : ScopeData := scope_globals s in
    scope_data_find_def_dict_constraints g name

// --- ScopeData: find an Inductive by ModulePath ---

/// Item 5.1: a bare reference to a type sitting in a `typ` position
/// (a param/return-type annotation, e.g. `OpenAlias` in
/// `mk_open_alias`'s own declared return type) is NEVER rewritten to
/// its qualified form by `resolve_open_alias_decl` -- that function
/// deliberately never touches `typ` fields (see its own doc comment,
/// `emit_type_head_is_io`'s literal-spelling need). Qualifying
/// `Inductive`/`Struct`/`Class` declarations (item 5.1's own change)
/// means the exact-match lookup below now misses for exactly this
/// shape, so a bare miss consults `bare_aliases` (noted at
/// registration, `scope_data_note_bare`) for the one qualified key
/// whose bare spelling is this name -- a unique owner resolves; zero
/// or 2+ owners is a genuine miss/ambiguity, same "never guess" policy
/// `qualify.mo`'s own def-collision handling already uses
/// (`test_qualify_ambiguous_reference_is_an_error`). The fallback only
/// runs on a miss, so an already-exact or already-qualified lookup
/// (everything that worked before item 5.1) stays the O(1) hashmap hit
/// it always was -- and so is the fallback itself, which is why it is
/// a map consult and not the per-miss key scan this originally was
/// (a scan over every inductive per miss was a measured ~20x blowup of
/// `elaborate_module_decls`, misses being the common case
/// post-qualification).
def scope_data_find_inductive (sd : ScopeData) (name : NamePath) : Option Inductive :=
    match name_map_lookup name sd.inductives {
        Option.some ind => Option.some ind,
        Option.none =>
            match bare_name_map_lookup (bare_alias_key name) sd.bare_aliases {
                Option.some owners =>
                    match owners {
                        List.cons only rest =>
                            match rest {
                                List.empty => name_map_lookup only sd.inductives,
                                List.cons _ _ => Option.none,
                            },
                        List.empty => Option.none,
                    },
                Option.none => Option.none,
            },
    }

// --- Instance handling helpers ---

def scope_data_add_instance (sd : ScopeData) (owner : ModulePath) (ins : Instance) : ScopeData :=
    match ins {
        mk _ cname _ _ _ _ _ =>
            // One registration path (`scope_add_instances_to_group`),
            // so candidate order is decided in exactly one place. The
            // declaring module travels with the instance: the visibility
            // rule compares it against the consumer's mote.
            { sd with instances := scope_add_instances_to_group sd.instances cname owner [ins] }
    }

def scope_data_add_infix (sd : ScopeData) (op : Operator) (name : NamePath) : ScopeData :=
    let inf : Infix := { operator := op, name := name } in
    { sd with infixes := List.cons inf sd.infixes }

def scope_data_add_class (sd : ScopeData) (cls : Class) : ScopeData :=
    { sd with classes := List.cons cls sd.classes, class_index := class_index_add cls sd.class_index }

def scope_data_add_class_def (sd : ScopeData) (cd : ScopeClassDef) : ScopeData :=
    { sd with class_defs := List.cons cd sd.class_defs }

// --- Builtins ---

// `Type`/`Prop` were registered here but `Sort`/`Pred` weren't -- a
// straight 2-of-3 incomplete port from the native compiler, which
// registers all three as real def_refs entries (`rust/core/src/term/
// module.rs`'s own `"Type"`/`"Prop"`/`"Pred"` insertions). Confirmed as
// the direct cause of `unknown variable 'Sort'`/`'Pred'` in
// `init/tests.mo`'s own Sort-universe/Pred-as-value tests
// (`type_check_free_var`, `lang/typecheck/infer.mo`, whose `err` arm
// after a failed `scope_resolve_name` is exactly `TypeError.unknown_
// var`). Note: the self-hosted parser has no dedicated `Sort N` literal
// syntax at all (unlike native's own `sort_parser`), so registering
// `"Sort"` here makes it resolve as an ordinary `Term.hole`-signatured
// free variable, same permissive mechanism `Type`/`Prop` already use --
// not a real Sort-universe judgment. That's enough for these tests
// (which only need the checker to accept the file), not a claim that
// full Sort-universe semantics now exist.
def add_builtins (sd : ScopeData) : ScopeData :=
    let sd_with_type : ScopeData := add_builtin_type sd in
    let sd_with_prop : ScopeData := add_builtin_prop sd_with_type in
    let sd_with_sort : ScopeData := add_builtin_sort sd_with_prop in
    add_builtin_pred sd_with_sort

def add_builtin_type (sd : ScopeData) : ScopeData :=
    let type_id : Identifier := Identifier.id "Type" in
    let empty_id_list : List Identifier := List.empty in
    let type_name : NamePath := NamePath.mk (List.cons type_id empty_id_list) in
    let empty_params : List Param := List.empty in
    let empty_constructors : List InductConstructor := List.empty in
    let empty_attrs : List Attribute := List.empty in
    let type_ind : Inductive := Inductive.mk type_name empty_params Term.hole empty_constructors empty_attrs Visibility.package_private in
    let type_sd : ScopeDef := {
        name := type_name,
        module := ModulePath.mk empty_id_list,
        sig := Term.hole,
        body := Term.hole,
        vis := Visibility.pub_,
    } in
    let sd1 : ScopeData := scope_data_add_inductive sd type_ind in
    scope_data_add_def sd1 type_sd

def add_builtin_prop (sd : ScopeData) : ScopeData :=
    let prop_id : Identifier := Identifier.id "Prop" in
    let empty_id_list : List Identifier := List.empty in
    let prop_name : NamePath := NamePath.mk (List.cons prop_id empty_id_list) in
    let empty_params : List Param := List.empty in
    let empty_constructors : List InductConstructor := List.empty in
    let empty_attrs : List Attribute := List.empty in
    let prop_ind : Inductive := Inductive.mk prop_name empty_params Term.hole empty_constructors empty_attrs Visibility.package_private in
    let prop_sd : ScopeDef := {
        name := prop_name,
        module := ModulePath.mk empty_id_list,
        sig := Term.hole,
        body := Term.hole,
        vis := Visibility.pub_,
    } in
    let sd1 : ScopeData := scope_data_add_inductive sd prop_ind in
    scope_data_add_def sd1 prop_sd

def add_builtin_sort (sd : ScopeData) : ScopeData :=
    let sort_id : Identifier := Identifier.id "Sort" in
    let empty_id_list : List Identifier := List.empty in
    let sort_name : NamePath := NamePath.mk (List.cons sort_id empty_id_list) in
    let empty_params : List Param := List.empty in
    let empty_constructors : List InductConstructor := List.empty in
    let empty_attrs : List Attribute := List.empty in
    let sort_ind : Inductive := Inductive.mk sort_name empty_params Term.hole empty_constructors empty_attrs Visibility.package_private in
    let sort_sd : ScopeDef := {
        name := sort_name,
        module := ModulePath.mk empty_id_list,
        sig := Term.hole,
        body := Term.hole,
        vis := Visibility.pub_,
    } in
    let sd1 : ScopeData := scope_data_add_inductive sd sort_ind in
    scope_data_add_def sd1 sort_sd

def add_builtin_pred (sd : ScopeData) : ScopeData :=
    let pred_id : Identifier := Identifier.id "Pred" in
    let empty_id_list : List Identifier := List.empty in
    let pred_name : NamePath := NamePath.mk (List.cons pred_id empty_id_list) in
    let empty_params : List Param := List.empty in
    let empty_constructors : List InductConstructor := List.empty in
    let empty_attrs : List Attribute := List.empty in
    let pred_ind : Inductive := Inductive.mk pred_name empty_params Term.hole empty_constructors empty_attrs Visibility.package_private in
    let pred_sd : ScopeDef := {
        name := pred_name,
        module := ModulePath.mk empty_id_list,
        sig := Term.hole,
        body := Term.hole,
        vis := Visibility.pub_,
    } in
    let sd1 : ScopeData := scope_data_add_inductive sd pred_ind in
    scope_data_add_def sd1 pred_sd

// --- build_scope_from_modules: build ScopeData from loaded modules ---

/// `path` is the module being scoped -- the consumer. Every other
/// module's `priv` declarations are dropped on the way in.
def build_scope_from_modules (path : ModulePath) (loaded : ModuleRegistry) : ScopeData :=
    match loaded {
        mk modules =>
            let empty : ScopeData := scope_data_empty in
            build_scope_from_modules_go modules path empty
    }

def build_scope_from_modules_go (modules : List Module) (consumer : ModulePath) (acc : ScopeData) : ScopeData :=
    match modules {
        List.empty => acc,
        List.cons m rest =>
            let with_mod : ScopeData := build_scope_from_one_module m consumer acc in
            build_scope_from_modules_go rest consumer with_mod
    }

def build_scope_from_one_module (m : Module) (consumer : ModulePath) (acc : ScopeData) : ScopeData :=
    match m {
        mk _path _inductives defs infxs _instances =>
            let with_defs : ScopeData := add_module_defs acc consumer defs in
            let with_inds : ScopeData := add_module_inductives with_defs _inductives in
            let with_inst : ScopeData := add_module_instances with_inds _instances in
            add_module_infixes with_inst infxs
    }

/// `priv` means module-private: visible where it is declared and nowhere
/// else. The check is on the DEF's own owning module rather than on the
/// module currently being folded in, because a re-export can carry a def
/// from one module into another's entry list.
def scope_def_visible_to (consumer : ModulePath) (d : ScopeDef) : Bool :=
    match d.vis {
        Visibility.priv_ => String.beq (show_module_path d.module) (show_module_path consumer),
        _ => true
    }

#[terminating defs]
def add_module_defs (acc : ScopeData) (consumer : ModulePath) (defs : List ScopeDef) : ScopeData :=
    match defs {
        List.empty => acc,
        List.cons d rest =>
            if scope_def_visible_to consumer d
            then
                let new_acc : ScopeData := scope_data_add_def acc d in
                add_module_defs new_acc consumer rest
            else add_module_defs acc consumer rest
    }

#[terminating inds]
def add_module_inductives (acc : ScopeData) (inds : List Inductive) : ScopeData :=
    match inds {
        List.empty => acc,
        List.cons ind rest =>
            let new_acc : ScopeData := scope_data_add_inductive acc ind in
            add_module_inductives new_acc rest
    }

#[terminating insts]
def add_module_instances (acc : ScopeData) (insts : List ScopeInstance) : ScopeData :=
    match insts {
        List.empty => acc,
        List.cons si rest =>
            let new_acc : ScopeData := add_module_instance_group acc si in
            add_module_instances new_acc rest
    }

def add_module_instance_group (acc : ScopeData) (si : ScopeInstance) : ScopeData :=
    { acc with instances := scope_add_instance_group acc.instances si }

def scope_add_instance_group (insts : List ScopeInstance) (si : ScopeInstance) : List ScopeInstance :=
    match si {
        mk cn ins_list =>
            scope_add_owned_to_group insts cn ins_list
    }

/// Wrap a freshly-registered instance with the module that declared it.
#[partial]
def own_instances (owner : ModulePath) (ins_list : List Instance) : List OwnedInstance :=
    match ins_list {
        List.empty => List.empty,
        List.cons ins rest =>
            List.cons (OwnedInstance.mk owner ins) (own_instances owner rest),
    }

/// APPEND, never cons: a class group's list IS the matching candidate
/// order, and every matcher over it is first-match-wins -- declaration
/// order is the language's documented policy.
def scope_add_instances_to_group (insts : List ScopeInstance) (cls_name : NamePath) (owner : ModulePath) (ins_list : List Instance) : List ScopeInstance :=
    scope_add_owned_to_group insts cls_name (own_instances owner ins_list)

/// The same append with owners already attached -- the path
/// `scope_add_instance_group` takes when it re-adds a whole existing group.
def scope_add_owned_to_group (insts : List ScopeInstance) (cls_name : NamePath) (owned : List OwnedInstance) : List ScopeInstance :=
    match insts {
        List.empty =>
            let si : ScopeInstance := {
                class_name := cls_name,
                instances := owned,
            } in
            let empty_rest : List ScopeInstance := List.empty in
            List.cons si empty_rest,
        List.cons existing rest =>
            match existing {
                mk cn existing_list =>
                    if class_name_eq cn cls_name
                    then
                        let merged_list : List OwnedInstance := list_append existing_list owned in
                        let new_si : ScopeInstance := {
                            class_name := cn,
                            instances := merged_list,
                        } in
                        List.cons new_si rest
                    else List.cons existing (scope_add_owned_to_group rest cls_name owned)
            }
    }

def add_module_infixes (acc : ScopeData) (infxs : List Infix) : ScopeData :=
    match infxs {
        List.empty => acc,
        List.cons inf rest => { acc with infixes := List.cons inf acc.infixes },
    }

// ─── Infix operator resolution ─────────────────────────────────────
//
// `expr_climb_op_rhs_expr` (lang/parser.mo) preserves an operator
// symbol like `+`/`==`/a custom one as a `Term.var`'s own name
// (`DebugName.named (Identifier.id "+")`, a "fake identifier" that
// never arises from ordinary identifier parsing) instead of resolving
// it at parse time — parsing alone doesn't know what an operator maps
// to, only a built scope does (`infixes` above, populated from every
// loaded module's own `infix (op) := target` declarations). This is
// the resolution step: walk a decl_list's own Terms, and for every var
// whose name matches a registered operator symbol, replace it with a
// real reference to that operator's resolved target `ModulePath` —
// mirrors `lang.typecheck.macro_expand`'s `expand_term`/
// `lang.typecheck.macro_queue`'s `expand_decl_terms` shape exactly
// (same per-Decl-kind field coverage), reusing `term_map_children` as
// the shared generic structural-recursion primitive both use.
//
// Must run AFTER `infixes` is actually populated — wired into
// `codegen.emit`'s `compile_loaded_modules_to_ir` and
// `codegen.test_driver`'s `compile_loaded_modules_to_test_ir`,
// both of which already have a flat decl_list with every loaded
// module's own `infix` declarations in it by the time codegen runs
// (see `collect_infixes` below — no separately-built `Scope` needed
// there, just a scan of the same decl_list already in hand).
//
// Deliberately does NOT resolve a typeclass-routed operator (e.g. `==`
// -> `BEq.beq`) any further than producing a reference to that class
// method — actually DISPATCHING to a concrete instance's own
// implementation is `lang.typecheck.infer`'s `resolve_class_method`'s
// job, itself a separate, still-incomplete piece of work (see that
// function's own doc comment). An operator whose registered target
// IS a plain, direct function (e.g. `init/lib.mo`'s `infix (+) :=
// I64.add`) resolves and compiles all the way through; one whose only
// registered target is typeclass-routed surfaces as a normal
// unresolved-method situation downstream instead of a silent `void`.

#[partial]
def lookup_infix (infixes : List Infix) (op_str : String) : Option NamePath :=
    match infixes {
        List.empty => Option.none,
        List.cons inf rest =>
            match inf {
                Infix.mk op target =>
                    if String.beq (show_operator op) op_str
                    then Option.some target
                    else lookup_infix rest op_str,
            },
    }

#[partial]
def resolve_infix_term (infixes : List Infix) (t : Term) : Term :=
    match t {
        Term.var idx dbg =>
            match dbg {
                DebugName.named id =>
                    match lookup_infix infixes (show_identifier id) {
                        Option.some target => Term.var idx (DebugName.named (Identifier.id (show_name_path target))),
                        Option.none => t,
                    },
                DebugName.unnamed => t,
            },
        _ => term_map_children (resolve_infix_term infixes) t,
    }

#[partial]
def resolve_infix_opt_term (infixes : List Infix) (t : Option Term) : Option Term :=
    match t {
        Option.some x => Option.some (resolve_infix_term infixes x),
        Option.none => Option.none,
    }

#[partial]
def resolve_infix_terms (infixes : List Infix) (ts : List Term) : List Term :=
    match ts {
        List.empty => List.empty,
        List.cons x rest => List.cons (resolve_infix_term infixes x) (resolve_infix_terms infixes rest),
    }

#[partial]
def resolve_infix_param (infixes : List Infix) (p : Param) : Param :=
    match p {
        Param.mk pname typ mult default attrs =>
            Param.mk pname (resolve_infix_term infixes typ) mult (resolve_infix_opt_term infixes default) attrs,
    }

#[partial]
def resolve_infix_params (infixes : List Infix) (params : List Param) : List Param :=
    match params {
        List.empty => List.empty,
        List.cons p rest => List.cons (resolve_infix_param infixes p) (resolve_infix_params infixes rest),
    }

#[partial]
def resolve_infix_induct_constructor (infixes : List Infix) (ctor : InductConstructor) : InductConstructor :=
    match ctor {
        InductConstructor.mk cname params typ =>
            InductConstructor.mk cname (resolve_infix_params infixes params) (resolve_infix_term infixes typ),
    }

#[partial]
def resolve_infix_induct_constructors (infixes : List Infix) (ctors : List InductConstructor) : List InductConstructor :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest => List.cons (resolve_infix_induct_constructor infixes c) (resolve_infix_induct_constructors infixes rest),
    }

#[partial]
def resolve_infix_struct_field (infixes : List Infix) (f : StructField) : StructField :=
    match f {
        StructField.mk fname typ default mult =>
            StructField.mk fname (resolve_infix_term infixes typ) (resolve_infix_opt_term infixes default) mult,
    }

#[partial]
def resolve_infix_struct_fields (infixes : List Infix) (fields : List StructField) : List StructField :=
    match fields {
        List.empty => List.empty,
        List.cons f rest => List.cons (resolve_infix_struct_field infixes f) (resolve_infix_struct_fields infixes rest),
    }

#[partial]
def resolve_infix_class_def (infixes : List Infix) (cd : ClassDef) : ClassDef :=
    match cd {
        ClassDef.mk cname typ default => ClassDef.mk cname (resolve_infix_term infixes typ) (resolve_infix_opt_term infixes default),
    }

#[partial]
def resolve_infix_class_defs (infixes : List Infix) (cds : List ClassDef) : List ClassDef :=
    match cds {
        List.empty => List.empty,
        List.cons cd rest => List.cons (resolve_infix_class_def infixes cd) (resolve_infix_class_defs infixes rest),
    }

#[partial]
def resolve_infix_def (infixes : List Infix) (d : Def) : Def :=
    match d {
        Def.mk {name := dname, typ, term, constraints, attrs, vis, params, ..} =>
            Def.mk dname (resolve_infix_term infixes typ) (resolve_infix_term infixes term) constraints attrs vis params,
    }

#[partial]
def resolve_infix_inductive (infixes : List Infix) (ind : Inductive) : Inductive :=
    match ind {
        Inductive.mk iname params typ constructors attrs vis =>
            Inductive.mk iname (resolve_infix_params infixes params) (resolve_infix_term infixes typ)
                (resolve_infix_induct_constructors infixes constructors) attrs vis,
    }

#[partial]
def resolve_infix_struct (infixes : List Infix) (s : Struct) : Struct :=
    match s { Struct.mk sname fields attrs vis => Struct.mk sname (resolve_infix_struct_fields infixes fields) attrs vis }

#[partial]
def resolve_infix_class (infixes : List Infix) (cls : Class) : Class :=
    match cls {
        Class.mk clsname params constraints methods vis sort determined =>
            Class.mk clsname (resolve_infix_params infixes params) constraints (resolve_infix_class_defs infixes methods) vis sort determined,
    }

#[partial]
def resolve_infix_instance (infixes : List Infix) (ins : Instance) : Instance :=
    match ins {
        Instance.mk insname cls constraints args vis implicit_params defs =>
            Instance.mk insname cls constraints (resolve_infix_terms infixes args) vis (resolve_infix_params infixes implicit_params) (resolve_infix_defs_list infixes defs),
    }

/// Applies infix-operator resolution to every method `Def` in an
/// instance's own body (`Instance.defs`) -- mirrors
/// `resolve_infix_class_defs`'s identical role for `Class.methods`. An
/// instance method can itself use `+`/`==`/any user `infix` operator
/// (e.g. `Append (List A)`'s own `List.append` recursing via `++`), so
/// this must run the same as any other def body, not just the
/// instance's own `args`/`implicit_params`.
#[partial]
def resolve_infix_defs_list (infixes : List Infix) (defs : List Def) : List Def :=
    match defs {
        List.empty => List.empty,
        List.cons d rest => List.cons (resolve_infix_def infixes d) (resolve_infix_defs_list infixes rest),
    }

/// Applies infix-operator resolution to every `Term` field embedded in
/// one decl. `use_d`/`open_d`/`infix_d`/macro-related decls pass
/// through unchanged — none of them embed a `Term` that could contain
/// an unresolved operator reference. `scoped_open_d` recurses into its
/// own wrapped inner decl (mirrors `build_scope_one_decl`'s own
/// treatment of it).
#[partial]
def resolve_infix_decl (infixes : List Infix) (d : Decl) : Decl :=
    match d {
        Decl.def_d d_val => Decl.def_d (resolve_infix_def infixes d_val),
        Decl.inductive_d ind => Decl.inductive_d (resolve_infix_inductive infixes ind),
        Decl.struct_d s => Decl.struct_d (resolve_infix_struct infixes s),
        Decl.class_d cls => Decl.class_d (resolve_infix_class infixes cls),
        Decl.instance_d ins => Decl.instance_d (resolve_infix_instance infixes ins),
        Decl.scoped_open_d path filter inner => Decl.scoped_open_d path filter (resolve_infix_decl infixes inner),
        _ => d,
    }

/// Collects every `infix (op) := target` declaration already present
/// in `decl_list` — used by codegen's own entry points, which have a
/// flat, already-fully-loaded decl_list (every dependency module's own
/// decls included) but no separately-built `Scope` to read `.infixes`
/// from directly (unlike `lang.module`'s check/typecheck pipeline,
/// which already threads a real `Scope` through and should read its
/// own `ScopeData.infixes` instead of calling this).
#[partial]
def infix_from_decl (d : Decl) : Option Infix :=
    match d {
        // Annotated local, not `Option.some { ... }` -- the bare
        // struct-literal-in-argument-position pitfall
        // (`validate_no_surface_forms`'s own message): the
        // unannotated literal never desugars to `Infix.mk` and silently
        // compiles to a void placeholder, so EVERY infix operator
        // resolution would read garbage through this backend.
        Decl.infix_d op target _vis =>
            let fx : Infix := { operator := op, name := target } in
            Option.some fx,
        _ => Option.none,
    }

pub def collect_infixes (decl_list : List Decl) : List Infix :=
    List.filter_map infix_from_decl decl_list

/// Resolves infix operators across a whole decl_list at once —
/// `resolve_infix_decl` applied to every entry.
#[partial]
pub def resolve_infix_decls (infixes : List Infix) (decl_list : List Decl) : List Decl :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest => List.cons (resolve_infix_decl infixes d) (resolve_infix_decls infixes rest),
    }

/// `resolve_infix_decls` over each group. The rewrite is per-decl -- it
/// consults only the globally collected infix table, never another
/// declaration -- so carrying the owner alongside changes nothing about
/// the result: `decl_groups_flatten` of this is exactly the list the flat
/// version would have returned.
#[partial]
pub def resolve_infix_decl_groups (infixes : List Infix) (groups : List DeclGroup) : List DeclGroup :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            match g {
                DeclGroup.mk gpath gdecls =>
                    List.cons (DeclGroup.mk gpath (resolve_infix_decls infixes gdecls)) (resolve_infix_decl_groups infixes rest),
            },
    }

// --- The same resolution over the surface tree -------------------------
//
// C6: the pre-check passes run on `Surface`/`DeclS` before the embed, so
// infix resolution needs its own tree. `lookup_infix` is shared -- it is
// keyed on the operator spelling, not on the tree -- and each helper below
// mirrors its legacy twin case for case; any divergence would change the
// embedded tree and fail the golden-IR gate.

/// `decl_groups_flatten` over surface groups: every group's decls, in group
/// order, no embed.
#[partial]
pub def decl_groups_s_flatten (groups : List DeclGroupS) : List DeclS :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            match g {
                DeclGroupS.mk _ gdecls => list_append gdecls (decl_groups_s_flatten rest),
            },
    }

#[partial]
def resolve_infix_term_s (infixes : List Infix) (t : Surface) : Surface :=
    match t {
        Surface.var idx dbg =>
            match dbg {
                DebugName.named id =>
                    match lookup_infix infixes (show_identifier id) {
                        Option.some target => Surface.var idx (DebugName.named (Identifier.id (show_name_path target))),
                        Option.none => t,
                    },
                DebugName.unnamed => t,
            },
        _ => surface_map_children (resolve_infix_term_s infixes) t,
    }

def resolve_infix_opt_term_s (infixes : List Infix) (t : Option Surface) : Option Surface :=
    match t {
        Option.some x => Option.some (resolve_infix_term_s infixes x),
        Option.none => Option.none,
    }

#[partial]
def resolve_infix_terms_s (infixes : List Infix) (ts : List Surface) : List Surface :=
    match ts {
        List.empty => List.empty,
        List.cons x rest =>
            List.cons (resolve_infix_term_s infixes x) (resolve_infix_terms_s infixes rest),
    }

def resolve_infix_param_s (infixes : List Infix) (p : ParamS) : ParamS :=
    match p {
        ParamS.mk { name, type_, mult, default, attrs } =>
            ParamS.mk name (resolve_infix_term_s infixes type_) mult
                (resolve_infix_opt_term_s infixes default) attrs,
    }

#[partial]
def resolve_infix_params_s (infixes : List Infix) (params : List ParamS) : List ParamS :=
    match params {
        List.empty => List.empty,
        List.cons p rest =>
            List.cons (resolve_infix_param_s infixes p) (resolve_infix_params_s infixes rest),
    }

def resolve_infix_induct_constructor_s (infixes : List Infix) (ctor : InductConstructorS)
    : InductConstructorS :=
    match ctor {
        InductConstructorS.mk { name, params, typ } =>
            InductConstructorS.mk name (resolve_infix_params_s infixes params)
                (resolve_infix_term_s infixes typ),
    }

#[partial]
def resolve_infix_induct_constructors_s (infixes : List Infix) (ctors : List InductConstructorS)
    : List InductConstructorS :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest =>
            List.cons (resolve_infix_induct_constructor_s infixes c)
                (resolve_infix_induct_constructors_s infixes rest),
    }

def resolve_infix_struct_field_s (infixes : List Infix) (f : StructFieldS) : StructFieldS :=
    match f {
        StructFieldS.mk { name, typ, default, mult } =>
            StructFieldS.mk name (resolve_infix_term_s infixes typ)
                (resolve_infix_opt_term_s infixes default) mult,
    }

#[partial]
def resolve_infix_struct_fields_s (infixes : List Infix) (fields : List StructFieldS)
    : List StructFieldS :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            List.cons (resolve_infix_struct_field_s infixes f) (resolve_infix_struct_fields_s infixes rest),
    }

def resolve_infix_class_def_s (infixes : List Infix) (cd : ClassDefS) : ClassDefS :=
    match cd {
        ClassDefS.mk { name, typ, default } =>
            ClassDefS.mk name (resolve_infix_term_s infixes typ)
                (resolve_infix_opt_term_s infixes default),
    }

#[partial]
def resolve_infix_class_defs_s (infixes : List Infix) (cds : List ClassDefS) : List ClassDefS :=
    match cds {
        List.empty => List.empty,
        List.cons cd rest =>
            List.cons (resolve_infix_class_def_s infixes cd) (resolve_infix_class_defs_s infixes rest),
    }

def resolve_infix_def_s (infixes : List Infix) (d : DefS) : DefS :=
    match d {
        DefS.mk { name, typ, term, constraints, attrs, vis, params } =>
            DefS.mk name (resolve_infix_term_s infixes typ) (resolve_infix_term_s infixes term)
                constraints attrs vis params,
    }

def resolve_infix_inductive_s (infixes : List Infix) (ind : InductiveS) : InductiveS :=
    match ind {
        InductiveS.mk { name, params, typ, constructors, attrs, vis } =>
            InductiveS.mk name (resolve_infix_params_s infixes params) (resolve_infix_term_s infixes typ)
                (resolve_infix_induct_constructors_s infixes constructors) attrs vis,
    }

def resolve_infix_struct_s (infixes : List Infix) (s : StructS) : StructS :=
    match s {
        StructS.mk { name, fields, attrs, vis } =>
            StructS.mk name (resolve_infix_struct_fields_s infixes fields) attrs vis,
    }

def resolve_infix_class_s (infixes : List Infix) (cls : ClassS) : ClassS :=
    match cls {
        ClassS.mk { name, params, constraints, methods, vis, sort, determined } =>
            ClassS.mk name (resolve_infix_params_s infixes params) constraints
                (resolve_infix_class_defs_s infixes methods) vis sort determined,
    }

def resolve_infix_instance_s (infixes : List Infix) (ins : InstanceS) : InstanceS :=
    match ins {
        InstanceS.mk { name, cls, constraints, args, vis, implicit_params, defs } =>
            InstanceS.mk name cls constraints (resolve_infix_terms_s infixes args) vis
                (resolve_infix_params_s infixes implicit_params) (resolve_infix_defs_list_s infixes defs),
    }

#[partial]
def resolve_infix_defs_list_s (infixes : List Infix) (defs : List DefS) : List DefS :=
    match defs {
        List.empty => List.empty,
        List.cons d rest => List.cons (resolve_infix_def_s infixes d) (resolve_infix_defs_list_s infixes rest),
    }

/// `resolve_infix_decl` over `DeclS`. The parity surface is the same: only
/// `scoped_open_ds` recurses, and the macro decl forms pass through.
/// `infix_ds` also passes through -- the scope build still registers the
/// table, and the checked carrier drops it at the `DeclS -> Checked.Decl`
/// boundary (S5).
#[partial]
pub def resolve_infix_decl_s (infixes : List Infix) (d : DeclS) : DeclS :=
    match d {
        DeclS.def_ds d_val => DeclS.def_ds (resolve_infix_def_s infixes d_val),
        DeclS.inductive_ds ind => DeclS.inductive_ds (resolve_infix_inductive_s infixes ind),
        DeclS.struct_ds s => DeclS.struct_ds (resolve_infix_struct_s infixes s),
        DeclS.class_ds cls => DeclS.class_ds (resolve_infix_class_s infixes cls),
        DeclS.instance_ds ins => DeclS.instance_ds (resolve_infix_instance_s infixes ins),
        DeclS.scoped_open_ds path filter inner => DeclS.scoped_open_ds path filter (resolve_infix_decl_s infixes inner),
        _ => d,
    }

#[partial]
pub def resolve_infix_decls_s (infixes : List Infix) (decl_list : List DeclS) : List DeclS :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest => List.cons (resolve_infix_decl_s infixes d) (resolve_infix_decls_s infixes rest),
    }

#[partial]
pub def resolve_infix_decl_groups_s (infixes : List Infix) (groups : List DeclGroupS) : List DeclGroupS :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            match g {
                DeclGroupS.mk gpath gdecls =>
                    List.cons (DeclGroupS.mk gpath (resolve_infix_decls_s infixes gdecls))
                        (resolve_infix_decl_groups_s infixes rest),
            },
    }

def infix_from_decl_s (d : DeclS) : Option Infix :=
    match d {
        // Annotated local, matching `infix_from_decl`'s own reason: a bare
        // struct literal in argument position compiles to a void placeholder.
        DeclS.infix_ds op target _vis =>
            let fx : Infix := { operator := op, name := target } in
            Option.some fx,
        _ => Option.none,
    }

pub def collect_infixes_s (decl_list : List DeclS) : List Infix :=
    List.filter_map infix_from_decl_s decl_list

// --- Open/use alias resolution: rewrite a bare `open`/`use`-imported
// name reference to its real, fully qualified target -----------------
//
// `alias_def` (above, `apply_open_names`/`apply_use_item`) registers a
// bare-imported name (`open IO {file_exists}`, `use std.io {file_exists}`)
// as its OWN, separate `ScopeData` entry -- same signature/body as the
// real def, but under the BARE name, not the qualified one. That's
// exactly what the type checker needs to resolve a bare call's
// signature. But codegen (`codegen.emit`) never consults
// `ScopeData` at all -- it walks the raw, still-bare `Term`s directly,
// and a bare call's own `Term.var` still carries whatever bare name the
// SOURCE TEXT wrote, never rewritten to the real qualified path the way
// `resolve_infix_term` already does for operators. `compile_call_head`'s
// own fallback (the ordinary, non-native/non-constructor call path)
// mangles THAT bare name directly (`replace_dots_with_underscores`),
// producing a call to a global that was never actually compiled (the
// real one compiled under its qualified, mangled name instead) --
// `llc: undefined value '@file_exists'`, confirmed live compiling
// `cli/src/main.mo` itself (`lang/module.mo`'s own `open IO {file_exists,
// is_dir, list_dir, read_file}`, used bare throughout). `println` never
// exposed this: it's ALSO separately registered as a native fast-path
// name (`native_op_table`'s bare "println" key), so its bare calls are
// term-level-inlined before ever reaching `compile_call_head`'s
// fallback at all.
//
// Fixed the same way `resolve_infix_decls` fixes its own analogous
// "operator not yet resolved to its real target" gap: a dedicated pass,
// run once per compile over the flat, already-loaded decl_list, that
// finds every `open`/`use` alias declared anywhere in it and rewrites
// every bare `Term.var` reference matching one to the real, fully
// qualified name -- mirrors `resolve_infix_term`'s own recursion
// exactly (a blind, name-only `term_map_children` walk, no local-
// binder-shadowing check -- same tolerated risk `resolve_infix_term`
// already accepts, low in practice: none of `file_exists`/`is_dir`/
// `list_dir`/`read_file`/`write_file` collide with any local variable
// name anywhere in this corpus).
pub struct OpenAlias {
    bare_name : String,
    qualified_name : String,
}

#[partial]
def mk_open_alias (bare : String) (qualified : String) : OpenAlias :=
    { bare_name := bare, qualified_name := qualified }

#[partial]
def append_open_aliases (a : List OpenAlias) (b : List OpenAlias) : List OpenAlias :=
    match a {
        List.empty => b,
        List.cons x rest => List.cons x (append_open_aliases rest b),
    }

#[partial]
def open_aliases_from_names (path : NamePath) (names : List Identifier) : List OpenAlias :=
    match names {
        List.empty => List.empty,
        List.cons n rest =>
            List.cons (mk_open_alias (show_identifier n) (show_name_path (npath_extend path n))) (open_aliases_from_names path rest),
    }

#[partial]
def open_aliases_from_filter (path : NamePath) (filter : OpenFilter) : List OpenAlias :=
    match filter {
        OpenFilter.open_all => List.empty,
        OpenFilter.open_only names => open_aliases_from_names path names,
    }

#[partial]
def use_aliases_from_item (path : ModulePath) (item : UseItem) : List OpenAlias :=
    match item {
        UseItem.use_name n => List.cons (mk_open_alias (show_identifier n) (show_name_path (npath_extend (npath_of path) n))) List.empty,
        UseItem.use_rename n alias_name => List.cons (mk_open_alias (show_identifier alias_name) (show_name_path (npath_extend (npath_of path) n))) List.empty,
        UseItem.use_glob => List.empty,
        UseItem.use_sub n items => use_aliases_from_items (path_extend path n) items,
        UseItem.use_sub_rename n _alias items => use_aliases_from_items (path_extend path n) items,
    }

#[partial]
def use_aliases_from_items (path : ModulePath) (items : List UseItem) : List OpenAlias :=
    match items {
        List.empty => List.empty,
        List.cons item rest => append_open_aliases (use_aliases_from_item path item) (use_aliases_from_items path rest),
    }

#[partial]
def open_aliases_from_decl (d : Decl) : List OpenAlias :=
    match d {
        Decl.open_d path filter => open_aliases_from_filter path filter,
        Decl.scoped_open_d path filter inner =>
            append_open_aliases (open_aliases_from_filter path filter) (open_aliases_from_decl inner),
        Decl.use_d path filter _public =>
            match filter {
                UseFilter.use_bare => List.empty,
                UseFilter.use_items items => use_aliases_from_items path items,
            },
        _ => List.empty,
    }

/// Collects every `open`/`use` bare-name alias declared anywhere in
/// `decl_list` -- mirrors `collect_infixes`'s identical role/doc
/// comment for operators. These are CANDIDATES only -- see `filter_
/// valid_open_aliases`'s own doc comment for why the reconstructed
/// qualified name isn't always real, and must be validated against the
/// whole program's own known def names before being used to rewrite
/// anything.
#[partial]
pub def collect_open_aliases (decl_list : List Decl) : List OpenAlias :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest => append_open_aliases (open_aliases_from_decl d) (collect_open_aliases rest),
    }

#[partial]
def def_name_from_decl (d : Decl) : Option String :=
    match d {
        Decl.def_d dd => match dd { Def.mk {name, typ := _typ, term := _term, constraints := _constraints, attrs := _attrs, vis := _vis, ..} => Option.some (show_name_path name) },
        _ => Option.none,
    }

/// Every real, existing top-level `Def`'s own registered name in
/// `decl_list` -- used by `filter_valid_open_aliases` to validate a
/// candidate alias's reconstructed qualified name actually refers to
/// something real, not a guess. Mirrors `codegen.emit`'s own
/// `extract_defs` (`Decl.def_d` only -- promoted instance methods don't
/// exist as real `Def`s yet at the point this runs, before `promote_
/// instance_defs`, but a `use`/`open` alias targeting one specifically
/// is not a shape this corpus actually uses).
#[partial]
def collect_def_names (decl_list : List Decl) : List String :=
    List.filter_map def_name_from_decl decl_list

/// Filters `candidates` (from `collect_open_aliases`) down to the ones
/// whose RECONSTRUCTED qualified name (`path_extend`'s `use`/`open`
/// path prepended onto the bare imported name, then `show_module_path`)
/// actually matches a real, existing top-level `Def` somewhere in
/// `known_names` (the whole loaded program's own def names, gathered
/// once via `collect_def_names` across every loaded module -- a `use`/
/// `open`'s own `path` argument usually names a DIFFERENT file than the
/// one currently being resolved).
///
/// This reconstruction is only correct when the target def's OWN
/// declared name genuinely carries that dotted prefix (`IO.file_exists`,
/// declared exactly that way in `std/io.mo`) -- NOT for the far more
/// common cross-file `use some.file.path {bare_name}` shape, where the
/// real def is registered under its own plain, undotted name and
/// `path` merely names which FILE it lives in, no part of its own
/// identity. Confirmed as a real, severe regression via the full self-
/// compile: EVERY bare-imported, bare-called cross-file def (`use
/// lang.module {load_file_modules}`-style, the dominant import style
/// across this whole 51-module corpus) was being "resolved" to a bogus
/// qualified name matching no real def at all, dropping `Reachable
/// decl_list` from ~1925 to ~171 -- including `compile_loaded_modules_
/// to_ir` itself, `main`'s own entry point into codegen. A candidate
/// whose qualified name doesn't validate is simply dropped (not
/// rewritten at all) -- its bare form was already the term's real name
/// all along in that case, so leaving it alone is correct, matching
/// `alias_def`'s own conservative `Option.none => acc` fallback for the
/// type checker's identical situation.
#[partial]
def filter_valid_open_aliases (known_names : List String) (aliases : List OpenAlias) : List OpenAlias :=
    List.filter (fn (a : OpenAlias) => str_list_contains known_names a.qualified_name) aliases

/// Deliberately does NOT mirror `resolve_infix_term`'s family all the
/// way down into `Param`/`InductConstructor`/`StructField`/`ClassDef`
/// TYPE positions the way `resolve_infix_decl` does -- those are pure
/// type-level annotations, never "compiled as a call" the way
/// `compile_call_head`'s buggy fallback is, so they don't need this
/// fix. Rewriting them anyway is actively WRONG: `IO` itself is
/// routinely used unqualified (it is ambient, re-exported by
/// `init/src/lib.mo`, and written bare in an annotation), and `emit_type_
/// head_is_io` (`lang.scope`, used by `compile_db_def_ir_body`'s own
/// "does `main`'s `IO`-typed return value need unwrapping for the C
/// runtime's `int main()`" check) matches the type head by EXACT STRING
/// COMPARISON against literal `"IO"` -- rewriting a bare `IO` type
/// annotation to some qualified alternative breaks that match, leaving
/// `main`'s real computed value wrapped and an arbitrary tag/pointer
/// returned as the process exit code instead. Confirmed as a real
/// regression from an earlier, broader version of this same pass (which
/// did walk `Def.typ` too, mirroring `resolve_infix_def` exactly): every
/// `codegen/test/test_closure_capture_e2e.mo` test started failing
/// with a plausible-looking but wrong number (e.g. expected 15, got 16)
/// the moment it landed, all four sharing this exact "IO", used both as
/// an opened value name and a bare type annotation" shape. Restricted to
/// `Def.term` (and `Instance.defs`' own method bodies) only -- the two
/// places an executable `Term.var` naming a bare `open`/`use`d function
/// can actually reach `compile_call_head`'s fallback.
///
/// Unlike `resolve_infix_term` (whose blind, name-only rewrite this
/// pass originally mirrored exactly), this ALSO needs real local-binder
/// shadowing awareness, threaded as `bound` -- a plain-English bare
/// import name (`use std.path {Path}`, `use lang.types {content}`, ...)
/// coincides with an ordinary `let`-bound/lambda-param/match-arm local
/// variable name FAR more often than an operator symbol like `+` ever
/// would, and this codebase's own `Term` here is still name-based (not
/// yet lowered to real de Bruijn indices -- a synthesized reference at
/// this stage, e.g. `resolve_class_method`'s own `Term.var 0 (DebugName.
/// named ...)`, uses a placeholder index regardless of true binder
/// depth, so `idx` can't discriminate "genuinely local" from "genuinely
/// free" here either). Confirmed as a real regression from the
/// non-shadowing-aware version: the full `cli/src/main.mo` self-compile's
/// own `Reachable decl_list` collapsed from ~1925 to ~181 even after
/// alias collection/resolution was correctly scoped per-module --
/// because a `use`/`open` alias in one FUNCTION was still incorrectly
/// shadowing an unrelated local variable of the same bare name in a
/// DIFFERENT function within the very same module.
#[partial]
def resolve_open_alias_term (names : HashMap String String) (t : Term) : Term :=
    resolve_open_alias_term_scoped names List.empty t

#[partial]
def str_list_contains (xs : List String) (x : String) : Bool := match xs {
    List.empty => false,
    List.cons hd rest => if String.beq hd x then true else str_list_contains rest x,
}

#[partial]
def push_bound_dbg (bound : List String) (dbg : DebugName) : List String :=
    match dbg {
        DebugName.named id => List.cons (show_identifier id) bound,
        DebugName.unnamed => bound,
    }

#[partial]
def push_bound_names (bound : List String) (names : List Identifier) : List String :=
    match names {
        List.empty => bound,
        List.cons n rest => push_bound_names (List.cons (show_identifier n) bound) rest,
    }

#[partial]
def push_bound_field_pattern (bound : List String) (fp : Option FieldPattern) : List String :=
    match fp {
        Option.none => bound,
        Option.some pat => match pat {
            FieldPattern.mk entries _rest => push_bound_field_entries bound entries,
        },
    }

#[partial]
def push_bound_field_entries (bound : List String) (entries : List FieldPatternEntry) : List String :=
    match entries {
        List.empty => bound,
        List.cons e rest =>
            match e {
                FieldPatternEntry.mk _field binder => push_bound_field_entries (List.cons (show_identifier binder) bound) rest,
            },
    }

#[partial]
def resolve_open_alias_term_scoped (names : HashMap String String) (bound : List String) (t : Term) : Term :=
    match t {
        Term.var idx dbg =>
            match dbg {
                DebugName.named id =>
                    let name := show_identifier id in
                    if str_list_contains bound name
                    then t
                    else match alias_map_lookup name names {
                        Option.some qualified => Term.var idx (DebugName.named (Identifier.id qualified)),
                        Option.none => t,
                    },
                DebugName.unnamed => t,
            },
        // The lam's annotation is the body-side twin of `Def.typ`'s
        // pi-chain (which `resolve_open_alias_def` deliberately never
        // rewrites), and item 5.1 renamed the types annotations name --
        // rewriting it here while `Def.typ` stays bare mints the
        // qualified-vs-bare mismatch that failed every match arm comparing
        // a param against a constructor or call.
        Term.lam dbg typ body =>
            Term.lam dbg typ (resolve_open_alias_term_scoped names (push_bound_dbg bound (binder_name dbg)) body),
        // The quantifier's own name enters scope only inside its BODY --
        // which is what the old `Term.forall` arm did and the old `Term.pi`
        // arm deliberately did not, since an arrow's binder name is
        // error-message metadata and never identity. Both flavours arrive
        // in this one arm now, so `binder_is_explicit` splits them.
        Term.pi b dom cod =>
            if binder_is_explicit b
            then
                Term.pi b
                    (resolve_open_alias_term_scoped names bound dom)
                    (resolve_open_alias_term_scoped names bound cod)
            else
                Term.pi b
                    (resolve_open_alias_term_scoped names bound dom)
                    (resolve_open_alias_term_scoped names (push_bound_dbg bound (binder_name b)) cod),
        Term.app fun_ arg =>
            Term.app (resolve_open_alias_term_scoped names bound fun_) (resolve_open_alias_term_scoped names bound arg),
        Term.lit value => Term.lit (resolve_open_alias_literal_scoped names bound value),
        Term.ntv n => Term.ntv (native_map_children (resolve_open_alias_term_scoped names bound) n),
        Term.con c => Term.con (con_map_children (resolve_open_alias_term_scoped names bound) c),
        // Identity: a sort names nothing to resolve.
        Term.sort level => Term.sort level,
        Term.hole => Term.hole,
        Term.quote_ inner => Term.quote_ (resolve_open_alias_term_scoped names bound inner),
        Term.var_macro idx dbg => Term.var_macro idx dbg,
        // Preserving: this rewrites names in place and must not drop a
        // position while doing it.
        Term.ctx loc inner => Term.ctx loc (resolve_open_alias_term_scoped names bound inner),
        Term.cubical c =>
            let rewritten : List Term := resolve_open_alias_terms_scoped names bound c.args in
            Term.cubical { c with args := rewritten },
        // `params`/`indices`/`motive`/`minors`/`scrutinee` are all
        // rewritten under the SAME `bound` -- none of them is where a new
        // name enters scope relative to this walk (a minor's own binders
        // are `Term.lam` nodes inside it, already handled by the `lam` arm
        // above when this recurses in).
        Term.proj ctor idx inner => Term.proj ctor idx (resolve_open_alias_term_scoped names bound inner),
        Term.elim e =>
            // `inductive` is a NAME PATH, not a term child: item 5.1 renames
            // an inductive's own declaration, so leaving this field bare
            // makes `type_check_elim`'s scrutinee-type check compare the
            // qualified spelling its motive/scrutinee now carry
            // (`prelude::Sigma`) against a bare `Sigma` and reject a
            // dependent match at COMPILE time that checked before
            // qualification (measured 2026-11-01: `sigma_snd` failed
            // `compile_loaded_modules_to_ir` only).
            let rewritten_inductive : NamePath :=
                match alias_map_lookup (show_name_path e.inductive) names {
                    Option.some qualified => NamePath.mk (List.cons (Identifier.id qualified) List.empty),
                    Option.none => e.inductive,
                } in
            let rewritten_params : List Term := resolve_open_alias_terms_scoped names bound e.params in
            let rewritten_indices : List Term := resolve_open_alias_terms_scoped names bound e.indices in
            let rewritten_motive : Term := resolve_open_alias_term_scoped names bound e.motive in
            let rewritten_minors : List Minor := map_minors (fn (t : Term) => resolve_open_alias_term_scoped names bound t) e.minors in
            let rewritten_scrutinee : Term := resolve_open_alias_term_scoped names bound e.scrutinee in
            Term.elim
                { e with
                    inductive := rewritten_inductive,
                    params := rewritten_params,
                    indices := rewritten_indices,
                    motive := rewritten_motive,
                    minors := rewritten_minors,
                    scrutinee := rewritten_scrutinee },
    }

#[partial]
def resolve_open_alias_terms_scoped (names : HashMap String String) (bound : List String)
    (ts : List Term) : List Term :=
    match ts {
        List.empty => List.empty,
        List.cons x rest =>
            let here : Term := resolve_open_alias_term_scoped names bound x in
            List.cons here (resolve_open_alias_terms_scoped names bound rest),
    }

#[partial]
def resolve_open_alias_literal_scoped (names : HashMap String String) (bound : List String) (l : Literal) : Literal :=
    match l {
        Literal.str v => Literal.str v,
        Literal.char v => Literal.char v,
        Literal.num n suf => Literal.num n suf,
        Literal.flt txt suf => Literal.flt txt suf,
        Literal.if_ a b c =>
            Literal.if_ (resolve_open_alias_term_scoped names bound a) (resolve_open_alias_term_scoped names bound b) (resolve_open_alias_term_scoped names bound c),
        Literal.match_ scrut cases =>
            Literal.match_ (resolve_open_alias_term_scoped names bound scrut) (resolve_open_alias_match_cases names bound cases),
        Literal.struct_lit fields type_name =>
            Literal.struct_lit (resolve_open_alias_struct_lit_fields names bound fields) (resolve_open_alias_opt_term_scoped names bound type_name),
        Literal.struct_update base fields =>
            Literal.struct_update (resolve_open_alias_term_scoped names bound base) (resolve_open_alias_struct_lit_fields names bound fields),
    }

#[partial]
def resolve_open_alias_opt_term_scoped (names : HashMap String String) (bound : List String) (t : Option Term) : Option Term :=
    match t {
        Option.some x => Option.some (resolve_open_alias_term_scoped names bound x),
        Option.none => Option.none,
    }

#[partial]
def resolve_open_alias_struct_lit_fields (names : HashMap String String) (bound : List String) (fields : List StructLitField) : List StructLitField :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                StructLitField.mk name value =>
                    List.cons (StructLitField.mk name (resolve_open_alias_term_scoped names bound value)) (resolve_open_alias_struct_lit_fields names bound rest),
            },
    }

#[partial]
def resolve_open_alias_match_cases (names : HashMap String String) (bound : List String) (cases : List MatchCase) : List MatchCase :=
    match cases {
        List.empty => List.empty,
        List.cons c rest => List.cons (resolve_open_alias_match_case names bound c) (resolve_open_alias_match_cases names bound rest),
    }

#[partial]
def resolve_open_alias_match_case (names : HashMap String String) (bound : List String) (c : MatchCase) : MatchCase :=
    match c {
        MatchCase.mk name args body fp typ_name =>
            let bound1 := push_bound_names bound args in
            let bound2 := push_bound_field_pattern bound1 fp in
            MatchCase.mk name args (resolve_open_alias_term_scoped names bound2 body) fp typ_name,
    }

#[partial]
def resolve_open_alias_def (names : HashMap String String) (d : Def) : Def :=
    match d {
        Def.mk {name := dname, typ, term, constraints, attrs, vis, params, ..} =>
            Def.mk dname typ (resolve_open_alias_term names term) constraints attrs vis params,
    }

#[partial]
def resolve_open_alias_defs_list (names : HashMap String String) (defs : List Def) : List Def :=
    match defs {
        List.empty => List.empty,
        List.cons d rest => List.cons (resolve_open_alias_def names d) (resolve_open_alias_defs_list names rest),
    }

#[partial]
def resolve_open_alias_instance (names : HashMap String String) (ins : Instance) : Instance :=
    match ins {
        Instance.mk insname cls constraints args vis implicit_params defs =>
            Instance.mk insname cls constraints args vis implicit_params (resolve_open_alias_defs_list names defs),
    }

#[partial]
def resolve_open_alias_decl (names : HashMap String String) (d : Decl) : Decl :=
    match d {
        Decl.def_d d_val => Decl.def_d (resolve_open_alias_def names d_val),
        Decl.instance_d ins => Decl.instance_d (resolve_open_alias_instance names ins),
        Decl.scoped_open_d path filter inner => Decl.scoped_open_d path filter (resolve_open_alias_decl names inner),
        // A struct field's DEFAULT and a class method's DEFAULT are
        // executable terms that reach codegen like any other body: the
        // checker splices a field default into every struct literal that
        // omits that field. `lang/types.mo`'s `ScopeData.def_params`
        // defaults to `HashMap.map HashMap.empty_buckets`, so leaving it
        // alone while `HashMap.empty_buckets` was renamed made every
        // `ScopeData` literal fail to elaborate with "unknown variable"
        // -- and, because codegen elaboration is best-effort, that
        // surfaced only as `scope_data_empty` tripping the
        // surface-form gate, several stages later.
        //
        // Only the DEFAULTS are walked. A field's/method's `typ` stays
        // untouched for the same reason `resolve_open_alias_def` skips
        // `Def.typ` -- see this module's own note about
        // `emit_type_head_is_io`'s literal `"IO"` match.
        Decl.struct_d st => Decl.struct_d (resolve_open_alias_struct names st),
        Decl.class_d cls => Decl.class_d (resolve_open_alias_class names cls),
        _ => d,
    }

#[partial]
def resolve_open_alias_struct (names : HashMap String String) (st : Struct) : Struct :=
    match st {
        Struct.mk name fields attrs vis => Struct.mk name (resolve_open_alias_struct_field_defaults names fields) attrs vis,
    }

#[partial]
def resolve_open_alias_struct_field_defaults (names : HashMap String String) (fields : List StructField) : List StructField :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                StructField.mk fname typ default mult =>
                    List.cons (StructField.mk fname typ (resolve_open_alias_opt_term_scoped names List.empty default) mult)
                        (resolve_open_alias_struct_field_defaults names rest),
            },
    }

#[partial]
def resolve_open_alias_class (names : HashMap String String) (cls : Class) : Class :=
    match cls {
        Class.mk name params constraints methods vis sort determined =>
            Class.mk name params constraints (resolve_open_alias_class_defs names methods) vis sort determined,
    }

#[partial]
def resolve_open_alias_class_defs (names : HashMap String String) (methods : List ClassDef) : List ClassDef :=
    match methods {
        List.empty => List.empty,
        List.cons m rest =>
            match m {
                ClassDef.mk mname typ default =>
                    List.cons (ClassDef.mk mname typ (resolve_open_alias_opt_term_scoped names List.empty default))
                        (resolve_open_alias_class_defs names rest),
            },
    }

/// Resolves open/use names across a whole decl_list at once --
/// `resolve_open_alias_decl` applied to every entry. Wired in right
/// alongside `resolve_infix_decls` (`codegen.emit`'s
/// `compile_loaded_modules_to_ir`).
#[partial]
pub def resolve_open_alias_decls (names : HashMap String String) (decl_list : List Decl) : List Decl :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest => List.cons (resolve_open_alias_decl names d) (resolve_open_alias_decls names rest),
    }

// --- S5.1: the same alias rewriting over the surface tree --------------
//
// The `_s` twin of `resolve_open_alias_term_scoped` and its declaration
// family. Qualification has to run BEFORE the surface pre-check chain --
// promotion derives an instance's owning module from its QUALIFIED name --
// so the pass must be expressible on `DeclS`; there is no Term -> Surface
// inverse. Every arm mirrors the legacy walker, including its two
// deliberate omissions: a lambda's ANNOTATION and `DefS.typ` keep their
// bare names (see the legacy comments above).
//
// `Surface` has no `ntv`/`elim`/cubical (only elaboration produces those)
// and its `lit` holds immediates only, so the recursion is smaller than
// the legacy one; `con` recurses into promotion's constructor arguments.

def resolve_open_alias_var_s (names : HashMap String String) (bound : List String)
    (idx : I64) (dbg : DebugName) : Surface :=
    match dbg {
        DebugName.named id =>
            let name := show_identifier id in
            if str_list_contains bound name
            then Surface.var idx dbg
            else match alias_map_lookup name names {
                Option.some qualified => Surface.var idx (DebugName.named (Identifier.id qualified)),
                Option.none => Surface.var idx dbg,
            },
        DebugName.unnamed => Surface.var idx dbg,
    }

pub def resolve_open_alias_term_s (names : HashMap String String) (t : Surface) : Surface :=
    resolve_open_alias_term_scoped_s names List.empty t

#[partial]
def resolve_open_alias_term_scoped_s (names : HashMap String String) (bound : List String)
    (t : Surface) : Surface :=
    match t {
        Surface.var idx dbg => resolve_open_alias_var_s names bound idx dbg,
        Surface.var_macro idx dbg => Surface.var_macro idx dbg,
        Surface.lam b typ body =>
            Surface.lam b typ
                (resolve_open_alias_term_scoped_s names
                    (push_bound_dbg bound (binder_name b)) body),
        Surface.pi b dom cod =>
            if binder_is_explicit b
            then Surface.pi b
                (resolve_open_alias_term_scoped_s names bound dom)
                (resolve_open_alias_term_scoped_s names bound cod)
            else Surface.pi b
                (resolve_open_alias_term_scoped_s names bound dom)
                (resolve_open_alias_term_scoped_s names
                    (push_bound_dbg bound (binder_name b)) cod),
        Surface.app fun_ arg =>
            Surface.app (resolve_open_alias_term_scoped_s names bound fun_)
                (resolve_open_alias_term_scoped_s names bound arg),
        Surface.lit value => Surface.lit value,
        Surface.sort level => Surface.sort level,
        Surface.quote_ inner => Surface.quote_ (resolve_open_alias_term_scoped_s names bound inner),
        Surface.ctx loc inner => Surface.ctx loc (resolve_open_alias_term_scoped_s names bound inner),
        Surface.hole => Surface.hole,
        Surface.match_ v cases =>
            Surface.match_ (resolve_open_alias_term_scoped_s names bound v)
                (resolve_open_alias_match_cases_s names bound cases),
        Surface.if_ a b c =>
            Surface.if_ (resolve_open_alias_term_scoped_s names bound a)
                (resolve_open_alias_term_scoped_s names bound b)
                (resolve_open_alias_term_scoped_s names bound c),
        Surface.struct_lit fields type_name =>
            Surface.struct_lit (resolve_open_alias_struct_lit_fields_s names bound fields)
                (resolve_open_alias_opt_term_s names bound type_name),
        Surface.struct_update base fields =>
            Surface.struct_update (resolve_open_alias_term_scoped_s names bound base)
                (resolve_open_alias_struct_lit_fields_s names bound fields),
        Surface.con c => Surface.con (resolve_open_alias_con_s names bound c),
    }

def resolve_open_alias_con_s (names : HashMap String String) (bound : List String)
    (c : SCon) : SCon :=
    match c {
        SCon.mk { name, typ_name, num_args, args } =>
            SCon.mk name typ_name num_args (resolve_open_alias_opts_s names bound args),
    }

#[partial]
def resolve_open_alias_opts_s (names : HashMap String String) (bound : List String)
    (ts : List (Option Surface)) : List (Option Surface) :=
    match ts {
        List.empty => List.empty,
        List.cons t rest =>
            List.cons (resolve_open_alias_opt_term_s names bound t)
                (resolve_open_alias_opts_s names bound rest),
    }

def resolve_open_alias_opt_term_s (names : HashMap String String) (bound : List String)
    (t : Option Surface) : Option Surface :=
    match t {
        Option.some x => Option.some (resolve_open_alias_term_scoped_s names bound x),
        Option.none => Option.none,
    }

#[partial]
def resolve_open_alias_struct_lit_fields_s (names : HashMap String String) (bound : List String)
    (fields : List SStructLitField) : List SStructLitField :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                SStructLitField.mk { name, value } =>
                    List.cons (SStructLitField.mk name
                        (resolve_open_alias_term_scoped_s names bound value))
                        (resolve_open_alias_struct_lit_fields_s names bound rest),
            },
    }

#[partial]
def resolve_open_alias_match_cases_s (names : HashMap String String) (bound : List String)
    (cases : List SMatchCase) : List SMatchCase :=
    match cases {
        List.empty => List.empty,
        List.cons c rest =>
            List.cons (resolve_open_alias_match_case_s names bound c)
                (resolve_open_alias_match_cases_s names bound rest),
    }

#[partial]
def resolve_open_alias_match_case_s (names : HashMap String String) (bound : List String)
    (c : SMatchCase) : SMatchCase :=
    match c {
        SMatchCase.mk { name, args, body, field_pattern, typ_name } =>
            let bound1 := push_bound_names bound args in
            let bound2 := push_bound_field_pattern bound1 field_pattern in
            SMatchCase.mk name args (resolve_open_alias_term_scoped_s names bound2 body)
                field_pattern typ_name,
    }

def resolve_open_alias_def_s (names : HashMap String String) (d : DefS) : DefS :=
    match d {
        DefS.mk { name := dn, typ, term, constraints, attrs, vis, params } =>
            DefS.mk dn typ (resolve_open_alias_term_s names term) constraints attrs vis params,
    }

#[partial]
def resolve_open_alias_defs_s (names : HashMap String String) (ds : List DefS) : List DefS :=
    match ds {
        List.empty => List.empty,
        List.cons d rest =>
            List.cons (resolve_open_alias_def_s names d) (resolve_open_alias_defs_s names rest),
    }

def resolve_open_alias_instance_s (names : HashMap String String) (ins : InstanceS) : InstanceS :=
    match ins {
        InstanceS.mk { name, cls, constraints, args, vis, implicit_params, defs } =>
            InstanceS.mk name cls constraints args vis implicit_params
                (resolve_open_alias_defs_s names defs),
    }

def resolve_open_alias_struct_s (names : HashMap String String) (st : StructS) : StructS :=
    match st {
        StructS.mk { name, fields, attrs, vis } =>
            StructS.mk name (resolve_open_alias_struct_field_defaults_s names fields) attrs vis,
    }

#[partial]
def resolve_open_alias_struct_field_defaults_s (names : HashMap String String)
    (fields : List StructFieldS) : List StructFieldS :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                StructFieldS.mk { name, typ, default, mult } =>
                    List.cons (StructFieldS.mk name typ
                        (resolve_open_alias_opt_term_s names List.empty default) mult)
                        (resolve_open_alias_struct_field_defaults_s names rest),
            },
    }

def resolve_open_alias_class_s (names : HashMap String String) (cls : ClassS) : ClassS :=
    match cls {
        ClassS.mk { name, params, constraints, methods, vis, sort, determined } =>
            ClassS.mk name params constraints (resolve_open_alias_class_defs_s names methods)
                vis sort determined,
    }

#[partial]
def resolve_open_alias_class_defs_s (names : HashMap String String)
    (methods : List ClassDefS) : List ClassDefS :=
    match methods {
        List.empty => List.empty,
        List.cons m rest =>
            match m {
                ClassDefS.mk { name, typ, default } =>
                    List.cons (ClassDefS.mk name typ
                        (resolve_open_alias_opt_term_s names List.empty default))
                        (resolve_open_alias_class_defs_s names rest),
            },
    }

#[partial]
pub def resolve_open_alias_decl_s (names : HashMap String String) (d : DeclS) : DeclS :=
    match d {
        DeclS.def_ds def_ => DeclS.def_ds (resolve_open_alias_def_s names def_),
        DeclS.instance_ds ins => DeclS.instance_ds (resolve_open_alias_instance_s names ins),
        DeclS.scoped_open_ds path filter inner =>
            DeclS.scoped_open_ds path filter (resolve_open_alias_decl_s names inner),
        DeclS.struct_ds st => DeclS.struct_ds (resolve_open_alias_struct_s names st),
        DeclS.class_ds cls => DeclS.class_ds (resolve_open_alias_class_s names cls),
        _ => d,
    }

#[partial]
pub def resolve_open_alias_decls_s (names : HashMap String String)
    (decl_list : List DeclS) : List DeclS :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            List.cons (resolve_open_alias_decl_s names d) (resolve_open_alias_decls_s names rest),
    }

def open_aliases_from_decl_s (d : DeclS) : List OpenAlias :=
    match d {
        DeclS.open_ds path filter => open_aliases_from_filter path filter,
        DeclS.scoped_open_ds path filter inner =>
            append_open_aliases (open_aliases_from_filter path filter)
                (open_aliases_from_decl_s inner),
        DeclS.use_ds path filter _public =>
            match filter {
                UseFilter.use_bare => List.empty,
                UseFilter.use_items items => use_aliases_from_items path items,
            },
        _ => List.empty,
    }

/// `collect_open_aliases` over the surface tree: the same CANDIDATE alias
/// set (the caller still validates it against the program's real names),
/// for the passes that read a module before it is embedded.
#[partial]
pub def collect_open_aliases_s (decl_list : List DeclS) : List OpenAlias :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            append_open_aliases (open_aliases_from_decl_s d) (collect_open_aliases_s rest),
    }

/// `decl_def_name`'s surface twin: the name a decl DECLARES, for the
/// owners/ambiguity analysis. Same four kinds, same reason (one bare-name
/// namespace).
pub def decl_def_name_s (d : DeclS) : Option NamePath :=
    match d {
        DeclS.def_ds dd => Option.some dd.name,
        DeclS.inductive_ds ind => Option.some ind.name,
        DeclS.struct_ds st => Option.some (NamePath.mk (List.cons st.name List.empty)),
        DeclS.class_ds cls => Option.some (NamePath.mk (List.cons cls.name List.empty)),
        _ => Option.none,
    }

// --- Phase 2 (dictionary-passing plan, see
// plans/bootstrapping/self-hosted-compiler.md): promote instance
// methods to real top-level defs, and synthesize one dictionary VALUE
// def per instance. Mirrors `collect_infixes`'s own "flat decl_list
// scan, no Scope needed" style (this runs at the same pre-Scope
// codegen-entry-point stage, and has the same acknowledged limitation:
// a Class/Instance buried inside a `scoped_open_d` wrapper isn't found
// either, matching `collect_infixes`'s own existing gap).
//
// No `Decl.inductive_d` is synthesized here for a "dictionary type": the
// promoted value def stays a plain `Term.con` of its own minted name, and
// `compile_con_ir` handles it structurally (`is_dict_value_con`,
// `lang/lower_core_ir.mo`). What IS registered, in `build_scope_class`, is
// the per-CLASS `__Dict_<Cls>` inductive: it exists so the checker's
// dictionary projection is an `Elim` over a real inductive and can be
// re-checked, not so the value def has a type to inhabit. The two names are
// distinct (per-instance `__Dict_<Cls>_<args>` vs per-class `__Dict_<Cls>`),
// and the value def's own declared type stays `Sort 1`.
// (A `dict_tag_placeholder` sentinel constant existed here for this doc
// comment to point at, but was never actually wired to anything -- removed
// as dead code 2026-08-25.)

/// Flat scan for every top-level Class declaration.
#[partial]
def class_from_decl (d : Decl) : Option Class :=
    match d {
        Decl.class_d cls => Option.some cls,
        _ => Option.none,
    }

pub def collect_classes (decl_list : List Decl) : List Class :=
    List.filter_map class_from_decl decl_list

/// Flat scan for every top-level Instance declaration.
#[partial]
def instance_from_decl (d : Decl) : Option Instance :=
    match d {
        Decl.instance_d ins => Option.some ins,
        _ => Option.none,
    }

def collect_instances (decl_list : List Decl) : List Instance :=
    List.filter_map instance_from_decl decl_list

/// The ordered list of method names a class declares -- load-bearing:
/// this exact order is the dictionary's own field order, used both when
/// BUILDING a dict value here (Phase 2) and when PROJECTING a field
/// back out of one (Phase 4) -- the two must agree, and both derive it
/// from this same function so they can't drift apart.
def class_method_names (cls : Class) : List Identifier :=
    class_defs_names cls.methods

#[partial]
def class_defs_names (cds : List ClassDef) : List Identifier :=
    match cds {
        List.empty => List.empty,
        List.cons cd rest =>
            match cd {
                ClassDef.mk name _ _ => List.cons name (class_defs_names rest),
            },
    }

/// Class-name equality, tolerant of the TWO spellings the same class
/// arrives in:
///
///   * the class DECL's own name is ONE joined identifier -- `class
///     Json.Deserializer (D : Type)` is recorded as the single segment
///     `"Json.Deserializer"`, because `Class.name` is an `Identifier` and
///     the elaborated dotted name is `show_name_path`-joined into it
///     (`class_own_name` below re-wraps it the same way);
///   * every REFERENCE to that class is a genuine multi-segment
///     `NamePath` -- `instance Json.Deserializer Bool { ... }`'s head is
///     parsed by `name_path_parser` into `[Json, Deserializer]`.
///
/// `npath_eq` is `name_path_similar` (types.mo), element-wise with
/// `String.beq` per segment, so the two spellings DISAGREE despite
/// `show_name_path` rendering both as `Json.Deserializer`: every dotted
/// class name found zero instances and zero declared signatures, and
/// `lang/src/json.mo`'s `Json.Deserializer.deserialize` calls reported
/// `no instance found` however concrete the carrier (measured: the
/// `filter_instances_by_class` result was empty while the same file's
/// four `Json.Deserializer` instances were right there).
///
/// Render before comparing. `join_identifiers` is `.`-joined and an
/// Identifier cannot contain `.` (see `BOrd Identifier`, types.mo), so
/// equal renders mean the same name and nothing else; a module-qualified
/// spelling (`json::Json.Deserializer`) still renders differently and
/// stays distinct, where a last-segment comparison would coarsen the two
/// apart.
/// Item 5.1 addendum: also tolerant of ONE side being module-qualified
/// (`prelude::Monad`) while the other is the bare source spelling
/// (`Monad`) -- `qualify_one_decl_name` renames a `class_d`'s own
/// declaration, but `Instance.cls`/`TypeConstraint.class` (REFERENCES
/// to that class, sitting in a position `resolve_open_alias_decl`
/// deliberately never rewrites -- see `scope_data_find_inductive`'s own
/// doc comment for the full story) stay bare. Comparing via
/// `unqualify_def_name` on whichever side has a qualifier is exactly
/// the same "strip one qualifier prefix, compare the WHOLE remainder"
/// `unqualify_def_name` already does elsewhere -- not the "last segment
/// only" coarsening the comment above warns against; `json::Json.
/// Deserializer` still only matches `Json.Deserializer`, never bare
/// `Deserializer`. Safe to leave this loose (no separate ambiguity
/// check here, unlike `scope_data_find_inductive`'s own fallback):
/// `qualify.mo`'s own ambiguity detection already covers class/struct/
/// inductive declarations (since item 5.0/5.1) and hard-errors the
/// whole build BEFORE `build_scope_from_decls` ever runs, so a
/// genuinely ambiguous bare class name never reaches this comparison.
/// Comparing via `string_matches_bare` (the no-allocation twin of
/// `unqualify_def_name` + `String.beq`, `codegen/symbols.mo`) --
/// this runs per instance/class comparison in
/// `resolve_class_calls_decls`, and a slice per compared byte per
/// comparison was a measured ~10x blowup of that stage.
#[partial]
pub def class_name_eq (a : NamePath) (b : NamePath) : Bool :=
    let ra := show_name_path a in
    let rb := show_name_path b in
    if String.beq ra rb
    then true
    else if string_matches_bare ra rb
    then true
    else string_matches_bare rb ra

/// `find_class_by_name` over the one bucket that can hold a match: the
/// same predicate in the same order, without scanning every class.
pub def class_index_find (idx : ClassIndex) (cls_name : NamePath) : Option Class :=
    find_class_by_name (class_index_bucket (unqualify_def_name (show_name_path cls_name)) idx) cls_name

/// Finds the `Class` an instance's own `cls : NamePath` field names,
/// among a flat `List Class` (`collect_classes`'s output). Every single-
/// segment class in the corpus (`BEq`, `Append`, ...) matches under
/// either spelling, which is why `npath_eq` served here for so long;
/// `class_name_eq` is what the dotted ones (`Json.Deserializer`) need,
/// and (since item 5.1) what a module-qualified-vs-bare mismatch needs
/// too -- see its own comment for both.
#[partial]
def find_class_by_name (classes : List Class) (cls_name : NamePath) : Option Class :=
    match classes {
        List.empty => Option.none,
        List.cons cls rest =>
            match cls {
                Class.mk cname _ _ _ _ _ _ =>
                    if class_name_eq (NamePath.mk (List.cons cname List.empty)) cls_name
                    then Option.some cls
                    else find_class_by_name rest cls_name,
            },
    }

/// Finds a method Def in an instance's own body (`Instance.defs`) by
/// bare name (the last segment of the Def's own, possibly-mangled-by-
/// the-parser `ModulePath` name -- instance methods are parsed with
/// their own bare name, e.g. "beq", not yet qualified, confirmed via
/// `instance_method_single`/`instance_method_name`, lang/parser.mo).
#[partial]
def find_instance_method (defs : List Def) (method_name : Identifier) : Option Def :=
    match defs {
        List.empty => Option.none,
        List.cons d rest =>
            match d {
                Def.mk {name := dname, ..} =>
                    if instance_method_name_matches dname method_name
                    then Option.some d
                    else find_instance_method rest method_name,
            },
    }

#[partial]
def instance_method_name_matches (dname : NamePath) (method_name : Identifier) : Bool :=
    match dname {
        NamePath.mk ids =>
            match ids {
                List.cons only_id rest =>
                    match rest {
                        List.empty => Similar.similar only_id method_name,
                        List.cons _ _ => false,
                    },
                List.empty => false,
            },
    }

/// A short, readable (not formally unique-guaranteed for pathological
/// input, but sufficient for this corpus's actual instance args --
/// concrete `Var`s or `App` chains of them, per the corpus-reality-check
/// in plans/bootstrapping/self-hosted-compiler.md) slug for one instance
/// type argument, used by `mangle_instance_method_name` below.
#[partial]
def term_to_slug (t : Term) : String :=
    match t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => show_identifier id,
                DebugName.unnamed => "T",
            },
        // `String.concat`, not `++` (`Append.append`) chained with a
        // recursive call as the outermost RHS -- same shallow-carrier-
        // inference gap `mangle_instance_method_name` (this function's
        // own caller) hits, see its doc comment.
        Term.app f a => String.concat (String.concat (term_to_slug f) "_") (term_to_slug a),
        _ => "T",
    }

#[partial]
def terms_to_slug (args : List Term) : String :=
    match args {
        List.empty => "",
        List.cons t rest =>
            match rest {
                List.empty => term_to_slug t,
                _ => String.concat (String.concat (term_to_slug t) "_") (terms_to_slug rest),
            },
    }

/// The module an instance was declared in, taken from its own
/// (qualified) name -- `""` when the instance carries no qualifier,
/// which is the case for one synthesized in a test fixture.
#[partial]
def instance_module_prefix (insname : Identifier) : String :=
    let s := show_identifier insname in
    let idx := find_qualifier_sep s 0 (String.length s) in
    if I64.beq idx (0 - 1) then "" else String.slice s 0 idx

/// The instance's own name with any `module::` qualifier stripped -- the
/// identifier as declared in its own module.
pub def instance_bare_name (insname : Identifier) : String :=
    let s := show_identifier insname in
    let idx := find_qualifier_sep s 0 (String.length s) in
    if I64.beq idx (0 - 1) then s else String.slice s (idx + 2) (String.length s - idx - 2)

#[partial]
def find_qualifier_sep (s : String) (i : I64) (n : I64) : I64 :=
    if I64.gt (i + 2) n then (0 - 1)
    else if String.beq (String.slice s i 2) "::" then i
    else find_qualifier_sep s (i + 1) n

/// Prepend an instance's declaring module to a synthesized name, in the
/// same `module::name` form `codegen.emit`'s `qualified_def_name`
/// uses for source defs.
///
/// Needed because the slug is built from the instance's type ARGS by
/// their bare names: two modules each declaring `instance Show MyType`
/// for their OWN distinct `MyType` both mint `Show_MyType_show`, and
/// one of them is then silently dropped. The class+type pair is only
/// unique per module, not program-wide.
#[partial]
def with_module_prefix (prefix : String) (full : String) : String :=
    if String.is_empty prefix then full else String.concat prefix (String.concat "::" full)

/// The mangled top-level name a promoted instance method gets. A
/// single-segment `ModulePath` (not dotted) -- `filter_reachable_decls`/
/// reachability matching is a string-based walk over already-flat
/// names, so single-segment sidesteps any dot-vs-underscore ambiguity
/// there, the same reasoning `28d98dc`'s infix-resolution pass already
/// established for its own resolved names.
///
/// The name is additionally prefixed with the instance's declaring
/// module (`instance_module_prefix`) -- see `with_module_prefix` for
/// why the class+type pair alone is not unique program-wide.
///
/// A NAMED instance (`instance ShowA : Show I64`) also appends its own
/// name: two named instances of the same class+carrier mint distinct
/// promoted methods (the hint feature's whole selection target), where
/// the bare class+type mangling gave both the same name. An anonymous
/// instance keeps the historical name.
#[partial]
pub def mangle_instance_method_name (insname : Identifier) (cls_name : NamePath) (ins_args : List Term) (method_name : Identifier) : NamePath :=
    let cls_str := unqualify_def_name (show_name_path cls_name) in
    let args_str := terms_to_slug ins_args in
    let sep_args := if String.is_empty args_str then "" else "_" ++ args_str in
    // `++` (`Append.append`) chained 3+ deep, with neither operand of
    // the OUTERMOST call a literal/bare-var/constructor once the inner
    // ones are already resolved (both are opaque already-resolved
    // calls), defeats `infer_carrier_from_args`'s shallow, one-level
    // syntactic guess -- same root cause class as `Append_append`
    // (`lang/module.mo`'s `load_file_modules`, fixed via `List.append`
    // instead of `++`) and `2026-08-29-show-show-unresolved-carrier-
    // in-nested-match-arm.md`, but NOT fixed by that fix's env/
    // ctor_owners threading (the args here are already-resolved calls,
    // not bare local vars). `String.concat` is the same idiom already
    // used elsewhere to sidestep this class of gap entirely.
    let full0 := String.concat (String.concat cls_str sep_args) (String.concat "_" (show_identifier method_name)) in
    let ins_str := instance_bare_name insname in
    let full := if String.beq ins_str "_" then full0 else String.concat full0 (String.concat "_" ins_str) in
    NamePath.mk (List.cons (Identifier.id (with_module_prefix (instance_module_prefix insname) full)) List.empty)

/// The mangled name of an instance's own dictionary VALUE def. A NAMED
/// instance (`instance ShowA : Show I64`) appends its own name: two named
/// instances of the same class+carrier would otherwise mint the SAME
/// `__Dict_<Cls>_<args>` def -- the exact shape the `#Named.Instance`
/// hint selects between -- and collide. An anonymous instance keeps the
/// historical name.
pub def mangle_instance_dict_name (insname : Identifier) (cls_name : NamePath) (ins_args : List Term) : NamePath :=
    let cls_str := unqualify_def_name (show_name_path cls_name) in
    let args_str := terms_to_slug ins_args in
    let sep_args := if String.is_empty args_str then "" else "_" ++ args_str in
    let ins_str := instance_bare_name insname in
    let full :=
        if String.beq ins_str "_"
        then String.concat (String.concat "__Dict_" cls_str) sep_args
        else String.concat (String.concat (String.concat "__Dict_" cls_str) sep_args) (String.concat "_" ins_str) in
    NamePath.mk (List.cons (Identifier.id (with_module_prefix (instance_module_prefix insname) full)) List.empty)

/// Builds one instance's promoted method Decls (real top-level defs,
/// renamed via `mangle_instance_method_name`) plus its own dictionary
/// VALUE Decl (a `Term.con` whose fields are `Term.var` references to
/// those just-minted methods, in `cls`'s own declared method order --
/// boxed correctly as callable closures by Phase 0's `Term.var`
/// handling). `Option.none` only when `defs` omits a method the class
/// declares AND the class has no default for it.
#[partial]
def promote_instance (cls : Class) (ins : Instance) : Option (List Decl) :=
    match ins {
        Instance.mk insname cls_name ins_constraints ins_args _ _ defs =>
            let method_names := class_method_names cls in
            match build_dict_fields cls insname cls_name ins_args defs method_names {
                Option.some field_terms =>
                    // `ins_constraints` (the instance's own `[Add A]` in
                    // e.g. `instance [Add A] HAdd A A A { ... }`) is
                    // threaded onto EVERY promoted method's own
                    // `Def.constraints` -- a method's `def add := ...`
                    // clause inside the instance body has no `[...]`
                    // clause of its own; the constraint genuinely lives
                    // on the instance, but Phase 3's own
                    // `add_constraint_dict_params` only ever looks at a
                    // Def's own `.constraints` (it can't see the
                    // enclosing Instance at all once promoted to a
                    // flat top-level Def) -- without this, the generic-
                    // instance-forwarding case (this exact HAdd/Add
                    // shape) would never gain the dict param its own
                    // body (`Add.add a b`) needs.
                    let method_decls := promote_methods cls insname cls_name ins_args ins_constraints defs method_names in
                    let dict_name := mangle_instance_dict_name insname cls_name ins_args in
                    let dict_con := Con.mk (Identifier.id "mk") dict_name (List.length field_terms) (options_of field_terms) in
                    let dict_def := Def.mk dict_name (Term.sort (SortLevel.concrete 1)) (Term.con dict_con)
                        ([] : List TypeConstraint) ([] : List Attribute) Visibility.package_private List.empty in
                    Option.some (List.cons (Decl.def_d dict_def) method_decls),
                Option.none => Option.none,
            },
    }

/// One `Decl.def_d` per method in `method_names`, each a renamed copy
/// of the matching entry in `defs` (found by bare name via
/// `find_instance_method`) -- everything but the name is copied
/// unchanged, mirroring how `28d98dc`'s infix-resolution pass and
/// Phase 0's own boxing both leave a Def's own shape otherwise alone.
#[partial]
def promote_methods (cls : Class) (insname : Identifier) (cls_name : NamePath) (ins_args : List Term) (ins_constraints : List TypeConstraint) (defs : List Def) (method_names : List Identifier) : List Decl :=
    match method_names {
        List.empty => List.empty,
        List.cons mname rest =>
            match find_instance_method defs mname {
                Option.some d =>
                    match d {
                        Def.mk {typ, term := term_, constraints := own_constraints, attrs, vis, params, ..} =>
                            let new_name := mangle_instance_method_name insname cls_name ins_args mname in
                            // `ins_constraints` prepended ahead of the
                            // method's own (usually empty) constraints --
                            // see promote_instance's own doc comment on
                            // why this is here.
                            let all_constraints := List.append ins_constraints own_constraints in
                            let renamed := Def.mk new_name typ term_ all_constraints attrs vis params in
                            List.cons (Decl.def_d renamed) (promote_methods cls insname cls_name ins_args ins_constraints defs rest),
                    },
                Option.none =>
                    // Omitted by the instance: splice the class's own
                    // default, with the class's params replaced by this
                    // instance's args. The class's superclass constraints
                    // are NOT carried over -- with the carrier concrete
                    // they are discharged by ordinary instance resolution
                    // inside the body; only the instance's own constraints
                    // (which may mention its type variables) are kept.
                    match class_method_default cls mname {
                        Option.none => promote_methods cls insname cls_name ins_args ins_constraints defs rest,
                        Option.some cd =>
                            match cd {
                                ClassDef.mk _ ctyp cdefault =>
                                    match cdefault {
                                        Option.none => promote_methods cls insname cls_name ins_args ins_constraints defs rest,
                                        Option.some body =>
                                            let new_name := mangle_instance_method_name insname cls_name ins_args mname in
                                            let new_typ := subst_class_params cls ins_args ctyp in
                                            let new_body := subst_class_params cls ins_args body in
                                            let synthesized := Def.mk new_name new_typ new_body ins_constraints List.empty Visibility.package_private List.empty in
                                            List.cons (Decl.def_d synthesized) (promote_methods cls insname cls_name ins_args ins_constraints defs rest),
                                    },
                            },
                    },
            },
    }

/// The class's own `ClassDef` for `mname`, if it declares one.
def class_method_default (cls : Class) (mname : Identifier) : Option ClassDef :=
    class_def_by_name cls.methods mname

#[partial]
def class_def_by_name (cds : List ClassDef) (mname : Identifier) : Option ClassDef :=
    match cds {
        List.empty => Option.none,
        List.cons cd rest =>
            match cd {
                ClassDef.mk n _ _ => if id_eq n mname then Option.some cd else class_def_by_name rest mname,
            },
    }

/// Replaces each of the class's own params, in order, by the matching
/// instance arg. The class's params are free by-name references inside a
/// `ClassDef` (`Term.var` with a `named` debug name), which is exactly
/// what `name_subst_term` rewrites.
def subst_class_params (cls : Class) (ins_args : List Term) (t : Term) : Term :=
    subst_params_by_args cls.params ins_args t

/// Two passes so the substitution is simultaneous: renaming every param
/// to a placeholder first keeps an instance arg that happens to share a
/// later param's name (`instance Foo B A` for `class Foo A B`) from being
/// substituted a second time.
#[partial]
def subst_params_by_args (params : List Param) (args : List Term) (t : Term) : Term :=
    subst_placeholders_by_args params args (rename_params_to_placeholders params t)

#[partial]
def param_placeholder (pname : Identifier) : Identifier :=
    Identifier.id (String.concat "__class_param_" (show_identifier pname))

#[partial]
def rename_params_to_placeholders (params : List Param) (t : Term) : Term :=
    match params {
        List.empty => t,
        List.cons p prest =>
            match p {
                Param.mk pname _ _ _ _ =>
                    rename_params_to_placeholders prest
                        (name_subst_term pname (Term.var (0 - 1) (DebugName.named (param_placeholder pname))) t),
            },
    }

#[partial]
def subst_placeholders_by_args (params : List Param) (args : List Term) (t : Term) : Term :=
    match params {
        List.empty => t,
        List.cons p prest =>
            match p {
                Param.mk pname _ _ _ _ =>
                    match args {
                        List.empty => t,
                        List.cons a arest =>
                            subst_placeholders_by_args prest arest (name_subst_term (param_placeholder pname) a t),
                    },
            },
    }

/// Builds the dict value's own field terms, in `method_names` order --
/// each field is a bare `Term.var` reference (in VALUE position, so
/// Phase 0's `alloc_closure` boxing applies) to that method's own
/// mangled name. `Option.none` (propagated by the caller as a hard
/// failure) the moment a declared method is neither in `defs` nor
/// defaulted by the class.
#[partial]
def build_dict_fields (cls : Class) (insname : Identifier) (cls_name : NamePath) (ins_args : List Term) (defs : List Def) (method_names : List Identifier) : Option (List Term) :=
    match method_names {
        List.empty => Option.some List.empty,
        List.cons mname rest =>
            if Bool.not (method_available cls defs mname)
            then Option.none
            else
                match build_dict_fields cls insname cls_name ins_args defs rest {
                    Option.none => Option.none,
                    Option.some rest_terms =>
                        let mangled := mangle_instance_method_name insname cls_name ins_args mname in
                        // Sentinel (`-1`), not `Term.var 0` -- `mangled`
                        // is always a globally-unique mangled name,
                        // NEVER a real local binding at whatever depth
                        // this dict VALUE's own field ends up embedded
                        // at, so this must use the checker/evaluator's
                        // real free-variable convention (see
                        // `build_dict_field_projection_checked`'s own
                        // doc comment for the general rule this
                        // follows) -- confirmed load-bearing via direct
                        // repro: `lang/lower_core_ir.mo`'s own de-Bruijn-
                        // index-driven lowering (unlike codegen's NAME-
                        // driven `compile_db_term_ir`, which tolerates
                        // any index for a `DebugName.named` var) reads
                        // `Term.var 0` here as "the innermost real
                        // local," not a global reference, whenever this
                        // dict value's own body is lowered by
                        // `reflect_type_info!`'s meta-eval
                        // (`lang/typecheck/meta_eval.mo`).
                        let method_ref := Term.var (0 - 1) (DebugName.named (mangled_to_identifier mangled)) in
                        Option.some (List.cons method_ref rest_terms),
                },
    }

/// Does `mname` have a body for this instance: written in the instance,
/// or defaulted by the class?
#[partial]
def method_available (cls : Class) (defs : List Def) (mname : Identifier) : Bool :=
    match find_instance_method defs mname {
        Option.some _ => true,
        Option.none =>
            match class_method_default cls mname {
                Option.none => false,
                Option.some cd =>
                    match cd {
                        ClassDef.mk _ _ cdefault =>
                            match cdefault { Option.none => false, Option.some _ => true },
                    },
            },
    }

/// A single-segment `ModulePath` (as every `mangle_instance_*_name`
/// above always produces) back down to the bare `Identifier` a
/// `Term.var`'s `DebugName.named` needs.
#[partial]
def mangled_to_identifier (np : NamePath) : Identifier :=
    match np {
        NamePath.mk ids =>
            match ids {
                List.cons only_id rest =>
                    match rest {
                        List.empty => only_id,
                        List.cons _ _ => Identifier.id "__mangle_error",
                    },
                List.empty => Identifier.id "__mangle_error",
            },
    }

#[partial]
def options_of (ts : List Term) : List (Option Term) :=
    match ts {
        List.empty => List.empty,
        List.cons t rest => List.cons (Option.some t) (options_of rest),
    }

/// Top-level Phase 2 driver: scans `decl_list` for every `Decl.instance_d`,
/// looks up its own class (skipping it, silently, if not found -- a
/// dangling instance with no registered class is out of scope for this
/// pass, same "leave unresolved rather than guess" fallback style used
/// throughout this codebase), and APPENDS its promoted decls
/// (non-destructive -- the original `instance_d` stays in place,
/// ignored by reachability filtering exactly like an infix declaration
/// already is).
#[partial]
pub def promote_instance_defs (decl_list : List Decl) : List Decl :=
    let classes := class_index_of (collect_classes decl_list) in
    let instances := collect_instances decl_list in
    List.append decl_list (promote_all_instances classes instances)

#[partial]
def promote_all_instances (classes : ClassIndex) (instances : List Instance) : List Decl :=
    match instances {
        List.empty => List.empty,
        List.cons ins rest =>
            match ins {
                Instance.mk _ cls_name _ _ _ _ _ =>
                    match class_index_find classes cls_name {
                        Option.some cls =>
                            match promote_instance cls ins {
                                Option.some new_decls => List.append new_decls (promote_all_instances classes rest),
                                Option.none => promote_all_instances classes rest,
                            },
                        Option.none => promote_all_instances classes rest,
                    },
            },
    }

/// `promote_instance_defs`, grouped -- and deliberately NOT a per-group
/// application of it.
///
/// `promote_instance_defs` collects its class table from its OWN argument,
/// so promoting each module's decls in isolation would skip every
/// instance whose class is declared in a different module (`std`'s
/// instances of `init`'s classes, for one) -- a silent drop that would
/// surface much later as a symbol codegen never emitted.
///
/// So the class table is still collected GLOBALLY, from the flattened
/// view, and the promoted decls are appended as their own per-owner
/// groups AFTER every original group. That reproduces the flat result
/// exactly -- every original decl in order, then every promotion in order
/// -- while attributing each promotion to the module that owns its
/// instance. (The instance walk order matches too: groups are held in the
/// same order the flat list holds their decls.)
#[partial]
pub def promote_instance_decl_groups (groups : List DeclGroup) : List DeclGroup :=
    let all_decls : List Decl := decl_groups_flatten groups in
    let classes : ClassIndex := class_index_of (collect_classes all_decls) in
    List.append groups (promote_instance_decl_groups_tail groups classes)

/// One appended group per input group, holding that group's own promoted
/// decls (empty when none of its instances needed promoting).
#[partial]
def promote_instance_decl_groups_tail (groups : List DeclGroup) (classes : ClassIndex) : List DeclGroup :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            match g {
                DeclGroup.mk gpath gdecls =>
                    let promoted : List Decl := promote_all_instances classes (collect_instances gdecls) in
                    List.cons (DeclGroup.mk gpath promoted) (promote_instance_decl_groups_tail rest classes),
            },
    }

// --- The same promotion over the surface tree (S4 C7) -----------------
//
// Byte identity forces a `Surface.con`: promotion mints a dictionary VALUE
// whose body is `Term.con`, and `Surface.app` over `Surface.var` embeds to
// `Term.app`, not `Term.con`. Everything else here mirrors its legacy twin
// case for case -- the names it mints are emitted symbols, so a slug or an
// ordering divergence is a golden-IR failure, not a cosmetic one.

def class_from_decl_s (d : DeclS) : Option ClassS :=
    match d {
        DeclS.class_ds cls => Option.some cls,
        _ => Option.none,
    }

pub def collect_classes_s (decl_list : List DeclS) : List ClassS :=
    List.filter_map class_from_decl_s decl_list

def instance_from_decl_s (d : DeclS) : Option InstanceS :=
    match d {
        DeclS.instance_ds ins => Option.some ins,
        _ => Option.none,
    }

def collect_instances_s (decl_list : List DeclS) : List InstanceS :=
    List.filter_map instance_from_decl_s decl_list

def class_method_names_s (cls : ClassS) : List Identifier :=
    class_defs_names_s cls.methods

#[partial]
def class_defs_names_s (cds : List ClassDefS) : List Identifier :=
    match cds {
        List.empty => List.empty,
        List.cons cd rest =>
            match cd {
                ClassDefS.mk { name, .. } => List.cons name (class_defs_names_s rest),
            },
    }

/// The bucketless twin: promotion runs once per build and the class set is
/// small, so a linear scan is the same answer without a second hash index.
#[partial]
def find_class_by_name_s (classes : List ClassS) (cls_name : NamePath) : Option ClassS :=
    match classes {
        List.empty => Option.none,
        List.cons cls rest =>
            match cls {
                ClassS.mk { name, .. } =>
                    if class_name_eq (NamePath.mk (List.cons name List.empty)) cls_name
                    then Option.some cls
                    else find_class_by_name_s rest cls_name,
            },
    }

#[partial]
def find_instance_method_s (defs : List DefS) (method_name : Identifier) : Option DefS :=
    match defs {
        List.empty => Option.none,
        List.cons d rest =>
            match d {
                DefS.mk { name := dname, .. } =>
                    if instance_method_name_matches dname method_name
                    then Option.some d
                    else find_instance_method_s rest method_name,
            },
    }

/// The slug twin: `var`/`app` only, everything else `"T"`. It must NOT peel
/// `ctx` -- the legacy `term_to_slug` does not, and a located argument
/// would otherwise slug differently.
#[partial]
def surface_term_to_slug (t : Surface) : String :=
    match t {
        Surface.var _ dbg =>
            match dbg {
                DebugName.named id => show_identifier id,
                DebugName.unnamed => "T",
            },
        Surface.app f a =>
            String.concat (String.concat (surface_term_to_slug f) "_") (surface_term_to_slug a),
        _ => "T",
    }

#[partial]
def surface_terms_to_slug (args : List Surface) : String :=
    match args {
        List.empty => "",
        List.cons t rest =>
            match rest {
                List.empty => surface_term_to_slug t,
                _ => String.concat (String.concat (surface_term_to_slug t) "_") (surface_terms_to_slug rest),
            },
    }

pub def mangle_instance_method_name_s (insname : Identifier) (cls_name : NamePath)
    (ins_args : List Surface) (method_name : Identifier) : NamePath :=
    let cls_str := unqualify_def_name (show_name_path cls_name) in
    let args_str := surface_terms_to_slug ins_args in
    let sep_args := if String.is_empty args_str then "" else "_" ++ args_str in
    let full0 := String.concat (String.concat cls_str sep_args) (String.concat "_" (show_identifier method_name)) in
    let ins_str := instance_bare_name insname in
    let full := if String.beq ins_str "_" then full0 else String.concat full0 (String.concat "_" ins_str) in
    NamePath.mk (List.cons (Identifier.id (with_module_prefix (instance_module_prefix insname) full)) List.empty)

pub def mangle_instance_dict_name_s (insname : Identifier) (cls_name : NamePath)
    (ins_args : List Surface) : NamePath :=
    let cls_str := unqualify_def_name (show_name_path cls_name) in
    let args_str := surface_terms_to_slug ins_args in
    let sep_args := if String.is_empty args_str then "" else "_" ++ args_str in
    let ins_str := instance_bare_name insname in
    let full :=
        if String.beq ins_str "_"
        then String.concat (String.concat "__Dict_" cls_str) sep_args
        else String.concat (String.concat (String.concat "__Dict_" cls_str) sep_args) (String.concat "_" ins_str) in
    NamePath.mk (List.cons (Identifier.id (with_module_prefix (instance_module_prefix insname) full)) List.empty)

def promote_instance_s (cls : ClassS) (ins : InstanceS) : Option (List DeclS) :=
    match ins {
        InstanceS.mk { name := insname, cls := cls_name, constraints := ins_constraints, args := ins_args, defs, .. } =>
            let method_names := class_method_names_s cls in
            match build_dict_fields_s cls insname cls_name ins_args defs method_names {
                Option.some field_terms =>
                    let method_decls : List DeclS :=
                        promote_methods_s cls insname cls_name ins_args ins_constraints defs method_names in
                    let dict_name := mangle_instance_dict_name_s insname cls_name ins_args in
                    let dict_con : SCon :=
                        SCon.mk (Identifier.id "mk") dict_name (List.length field_terms)
                            (options_of_s field_terms) in
                    let dict_def := DefS.mk dict_name (Surface.sort (SortLevel.concrete 1)) (Surface.con dict_con)
                        ([] : List TypeConstraint) ([] : List Attribute) Visibility.package_private List.empty in
                    Option.some (List.cons (DeclS.def_ds dict_def) method_decls),
                Option.none => Option.none,
            },
    }

#[partial]
def promote_methods_s (cls : ClassS) (insname : Identifier) (cls_name : NamePath)
    (ins_args : List Surface) (ins_constraints : List TypeConstraint) (defs : List DefS)
    (method_names : List Identifier) : List DeclS :=
    match method_names {
        List.empty => List.empty,
        List.cons mname rest =>
            match find_instance_method_s defs mname {
                Option.some d =>
                    match d {
                        DefS.mk { typ, term := term_, constraints := own_constraints, attrs, vis, params, .. } =>
                            let new_name := mangle_instance_method_name_s insname cls_name ins_args mname in
                            let all_constraints := list_append ins_constraints own_constraints in
                            let renamed := DefS.mk new_name typ term_ all_constraints attrs vis params in
                            List.cons (DeclS.def_ds renamed)
                                (promote_methods_s cls insname cls_name ins_args ins_constraints defs rest),
                    },
                Option.none =>
                    match class_method_default_s cls mname {
                        Option.none => promote_methods_s cls insname cls_name ins_args ins_constraints defs rest,
                        Option.some cd =>
                            match cd {
                                ClassDefS.mk { typ := ctyp, default := cdefault, .. } =>
                                    match cdefault {
                                        Option.none =>
                                            promote_methods_s cls insname cls_name ins_args ins_constraints
                                                defs rest,
                                        Option.some body =>
                                            let new_name : NamePath :=
                                                mangle_instance_method_name_s insname cls_name ins_args
                                                    mname in
                                            let new_typ := subst_class_params_s cls ins_args ctyp in
                                            let new_body := subst_class_params_s cls ins_args body in
                                            let synthesized : DefS :=
                                                DefS.mk new_name new_typ new_body ins_constraints List.empty
                                                    Visibility.package_private List.empty in
                                            List.cons (DeclS.def_ds synthesized)
                                                (promote_methods_s cls insname cls_name ins_args ins_constraints
                                                    defs rest),
                                    },
                            },
                    },
            },
    }

def class_method_default_s (cls : ClassS) (mname : Identifier) : Option ClassDefS :=
    class_def_by_name_s cls.methods mname

#[partial]
def class_def_by_name_s (cds : List ClassDefS) (mname : Identifier) : Option ClassDefS :=
    match cds {
        List.empty => Option.none,
        List.cons cd rest =>
            match cd {
                ClassDefS.mk { name := n, .. } =>
                    if id_eq n mname then Option.some cd else class_def_by_name_s rest mname,
            },
    }

def subst_class_params_s (cls : ClassS) (ins_args : List Surface) (t : Surface) : Surface :=
    subst_params_by_args_s cls.params ins_args t

def subst_params_by_args_s (params : List ParamS) (args : List Surface) (t : Surface) : Surface :=
    subst_placeholders_by_args_s params args (rename_params_to_placeholders_s params t)

#[partial]
def rename_params_to_placeholders_s (params : List ParamS) (t : Surface) : Surface :=
    match params {
        List.empty => t,
        List.cons p prest =>
            match p {
                ParamS.mk { name := pname, .. } =>
                    rename_params_to_placeholders_s prest
                        (surface_name_subst_term pname
                            (Surface.var (0 - 1) (DebugName.named (param_placeholder pname))) t),
            },
    }

#[partial]
def subst_placeholders_by_args_s (params : List ParamS) (args : List Surface) (t : Surface) : Surface :=
    match params {
        List.empty => t,
        List.cons p prest =>
            match p {
                ParamS.mk { name := pname, .. } =>
                    match args {
                        List.empty => t,
                        List.cons a arest =>
                            subst_placeholders_by_args_s prest arest
                                (surface_name_subst_term (param_placeholder pname) a t),
                    },
            },
    }

#[partial]
def build_dict_fields_s (cls : ClassS) (insname : Identifier) (cls_name : NamePath)
    (ins_args : List Surface) (defs : List DefS) (method_names : List Identifier)
    : Option (List Surface) :=
    match method_names {
        List.empty => Option.some List.empty,
        List.cons mname rest =>
            if Bool.not (method_available_s cls defs mname)
            then Option.none
            else
                match build_dict_fields_s cls insname cls_name ins_args defs rest {
                    Option.none => Option.none,
                    Option.some rest_terms =>
                        let mangled := mangle_instance_method_name_s insname cls_name ins_args mname in
                        // Sentinel `-1`, exactly as the legacy builder: the
                        // mangled name is always global, never a local.
                        let method_ref := Surface.var (0 - 1) (DebugName.named (mangled_to_identifier mangled)) in
                        Option.some (List.cons method_ref rest_terms),
                },
    }

def method_available_s (cls : ClassS) (defs : List DefS) (mname : Identifier) : Bool :=
    match find_instance_method_s defs mname {
        Option.some _ => true,
        Option.none =>
            match class_method_default_s cls mname {
                Option.none => false,
                Option.some cd =>
                    match cd {
                        ClassDefS.mk { default := cdefault, .. } =>
                            match cdefault { Option.none => false, Option.some _ => true },
                    },
            },
    }

#[partial]
def options_of_s (ts : List Surface) : List (Option Surface) :=
    match ts {
        List.empty => List.empty,
        List.cons t rest => List.cons (Option.some t) (options_of_s rest),
    }

pub def promote_instance_defs_s (decl_list : List DeclS) : List DeclS :=
    let classes : List ClassS := collect_classes_s decl_list in
    let instances : List InstanceS := collect_instances_s decl_list in
    list_append decl_list (promote_all_instances_s classes instances)

#[partial]
def promote_all_instances_s (classes : List ClassS) (instances : List InstanceS) : List DeclS :=
    match instances {
        List.empty => List.empty,
        List.cons ins rest =>
            match ins {
                InstanceS.mk { cls := cls_name, .. } =>
                    match find_class_by_name_s classes cls_name {
                        Option.some cls =>
                            match promote_instance_s cls ins {
                                Option.some new_decls => list_append new_decls (promote_all_instances_s classes rest),
                                Option.none => promote_all_instances_s classes rest,
                            },
                        Option.none => promote_all_instances_s classes rest,
                    },
            },
    }

pub def promote_instance_decl_groups_s (groups : List DeclGroupS) : List DeclGroupS :=
    let all_decls : List DeclS := decl_groups_s_flatten groups in
    let classes : List ClassS := collect_classes_s all_decls in
    list_append groups (promote_instance_decl_groups_tail_s groups classes)

#[partial]
def promote_instance_decl_groups_tail_s (groups : List DeclGroupS) (classes : List ClassS) : List DeclGroupS :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            match g {
                DeclGroupS.mk gpath gdecls =>
                    let promoted : List DeclS := promote_all_instances_s classes (collect_instances_s gdecls) in
                    List.cons (DeclGroupS.mk gpath promoted) (promote_instance_decl_groups_tail_s rest classes),
            },
    }

// --- Phase 3 (dictionary-passing plan, see
// plans/bootstrapping/self-hosted-compiler.md): a constrained def gains
// one leading dictionary parameter per single-var constraint whose class
// carries a dictionary (`qualifying_dict_constraints`) (a new outer Term.pi on .typ and
// a matching outer Term.lam on .term). Mirrors the Rust reference's
// `elaborate_constrained_type` (core_check_module.rs), done here as a
// plain structural AST rewrite (not through the real bidirectional type
// checker, which the `compile` pipeline never runs at all -- confirmed
// while investigating this plan's own Phase 0/1). A def's `.typ`/
// `.term` don't encode a `[Constraint]` as a real Pi/Lam the way the
// Rust reference's elaborated term does (`TypeConstraint` is separate
// metadata on `Def.constraints`) -- this pass is what closes that gap,
// specifically for codegen's own purposes.
//
// The new dict parameter's own `typ` annotation is never actually
// consulted by codegen (confirmed: every param is compiled as a plain
// boxed i64 regardless of its declared type, `build_llvm_params_db`) --
// it's a documentation-only placeholder (`dict_param_type_placeholder`),
// not load-bearing.

/// Every class that carries a DICTIONARY, keyed by its bare name: a class
/// with at least one method. `Copy` is one (`WriterT.listen` calls
/// `Copy.copy` on its abstract `W`); a method-less marker class is not.
/// A set, not a map: every consumer only asks whether a class is present.
def collect_dict_classes (decl_list : List Decl) : NameSet :=
    collect_dict_classes_go decl_list name_set_empty

#[partial]
def collect_dict_classes_go (decl_list : List Decl) (acc : NameSet) : NameSet :=
    match decl_list {
        List.empty => acc,
        List.cons d rest =>
            match d {
                Decl.class_d cls =>
                    let key : Identifier := Identifier.id (identifier_tail cls.name) in
                    if List.is_empty cls.methods
                    then collect_dict_classes_go rest acc
                    else collect_dict_classes_go rest (name_set_insert key acc),
                _ => collect_dict_classes_go rest acc,
            },
    }

#[partial]
def is_bound_var_term (t : Term) (vars : List Identifier) : Bool :=
    match t {
        Term.ctx _ inner => is_bound_var_term inner vars,
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => spelled_in_ids (show_identifier id) vars,
                DebugName.unnamed => false,
            },
        _ => false,
    }

#[partial]
def spelled_in_ids (s : String) (ids : List Identifier) : Bool :=
    match ids {
        List.empty => false,
        List.cons x rest => String.beq (show_identifier x) s || spelled_in_ids s rest,
    }

/// The constraints that become dictionary PARAMETERS: every
/// single-variable constraint whose class carries a dictionary
/// (`collect_dict_classes`), on a def that has a real body and does not
/// return a type. Decided from the DECLARATION alone, never from the
/// body: a def's arity is part of its ABI, so the callee and every call
/// site (`def_dict_constraints`, `emitted_dict_constraints`) must reach
/// the same answer without re-reading a body that elaboration may have
/// rewritten -- and whether the body uses the dictionary is a resolution
/// fact (`x + x` reaches `Add` only through `[Add A] HAdd A A A`) that no
/// syntactic scan can see. The Rust reference applies the same rule
/// (`elaborate_constrained_type`, core_check_module.rs).
///
/// The exemptions are the shapes a dictionary cannot be threaded into: a
/// body-less `#[native]`/`#[extern]` declaration has a fixed native
/// arity, and a TYPE-level def (`Lens [Functor F] ... : Type`) is
/// expanded where it is used, as a type, not called.
#[partial]
pub def qualifying_dict_constraints (dict_classes : NameSet) (constraints : List TypeConstraint) (typ : Term) (body : Term) : List TypeConstraint :=
    if def_body_is_real body && Bool.not (returns_sort typ)
    then dict_bearing_constraints dict_classes constraints
    else List.empty

#[partial]
def dict_bearing_constraints (dict_classes : NameSet) (constraints : List TypeConstraint) : List TypeConstraint :=
    match constraints {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                TypeConstraint.mk cls vars =>
                    let single_var : Bool := match vars { List.cons _ v_rest => List.is_empty v_rest, List.empty => false, } in
                    let carries : Bool := name_set_member
                        (Identifier.id (identifier_tail (last_segment cls))) dict_classes in
                    if single_var && carries
                    then List.cons c (dict_bearing_constraints dict_classes rest)
                    else dict_bearing_constraints dict_classes rest,
            },
    }

/// Whether a declared signature's final codomain is a sort (`... : Type`).
#[partial]
def returns_sort (typ : Term) : Bool :=
    match term_peel typ {
        Term.pi _b _arg ret => returns_sort ret,
        Term.sort _ => true,
        _ => false,
    }

/// The dictionary parameter's own `typ` annotation -- genuinely non-load-
/// bearing: codegen never consults it (every param compiles as a plain
/// boxed i64 regardless of its declared type, `build_llvm_params_db`),
/// and the checker treats it as an unknown type. This MUST be `Term.hole`
/// (which `type_check` always succeeds on, returning `expected_type`)
/// rather than a bound `Term.var 0`: `check_def_with_scope` checks a def's
/// body against `Term.hole`, so `type_check_lam`'s non-`pi` branch
/// (`lang.typecheck.infer`) re-checks each lambda's OWN written param
/// type against the current `local_types` stack -- and the outermost
/// dict lambda is checked with that stack EMPTY, so a `Term.var 0`
/// placeholder reported a spurious out-of-range `bound_var` for the one
/// real corpus case: a promoted instance method that both carries a
/// constraint and forwards to that constraint's own class method
/// (`instance [Add A] HAdd A A A`'s own `add` -> `Add.add a b`, the
/// `HAdd_A_A_A_add` self-hosted-check gap). The dict parameter's binding
/// NAME -- load-bearing for Phase 4's D5 forwarding -- is separate
/// (`dict_param_name` below); this annotation never participates in
/// resolution. `Term.hole` mirrors the Rust reference's own dictionary /
/// projected-method placeholder (`CoreTerm::Hole`, `core_check_module`).
def dict_param_type_placeholder (_c : TypeConstraint) : Term :=
    Term.hole

/// One dict param per qualifying constraint, prepended in constraint-
/// list order (the first constraint becomes the first/outermost new
/// parameter) -- both `.typ` (a new leading Pi) and `.term` (a matching
/// new leading Lam) grow together, keeping the def's own arity/param-
/// count agreement intact.
#[partial]
def prepend_dict_pis (constraints : List TypeConstraint) (typ : Term) : Term :=
    match constraints {
        List.empty => typ,
        List.cons c rest => Term.pi binder_anon (dict_param_type_placeholder c) (prepend_dict_pis rest typ),
    }

#[partial]
def prepend_dict_lams (constraints : List TypeConstraint) (term_ : Term) : Term :=
    match constraints {
        List.empty => term_,
        List.cons c rest =>
            match c {
                TypeConstraint.mk cls _ =>
                    let dbg := DebugName.named (Identifier.id (dict_param_name cls)) in
                    Term.lam (binder_explicit dbg) (dict_param_type_placeholder c) (prepend_dict_lams rest term_),
            },
    }

/// The bound NAME a dict parameter gets in the term (distinct from its
/// TYPE placeholder above, though built from the same class name) --
/// Phase 4's own D5 (genuine-polymorphism) resolution reads this same
/// name back out of its threaded environment to forward an already-
/// bound dict to a nested call, so the naming scheme here is load-
/// bearing for that phase, not just cosmetic.
#[partial]
pub def dict_param_name (cls : NamePath) : String :=
    "__dict_" ++ show_name_path cls

/// Adds one leading dictionary parameter per qualifying constraint (see
/// `qualifying_dict_constraints`) to a single Def. A no-op (returns `d`
/// unchanged) when no constraint qualifies -- the overwhelmingly common
/// case (an ordinary, unconstrained def).
#[partial]
def add_constraint_dict_params (dict_classes : NameSet) (d : Def) : Def :=
    match d {
        Def.mk {name, typ, term := term_, constraints, attrs, vis, params, ..} =>
            let qualifying := qualifying_dict_constraints dict_classes constraints typ term_ in
            match qualifying {
                List.empty => d,
                List.cons _ _ =>
                    let new_typ := prepend_dict_pis qualifying typ in
                    let new_term := prepend_dict_lams qualifying term_ in
                    Def.mk name new_typ new_term constraints attrs vis params,
            },
    }

/// Applies `add_constraint_dict_params` to every `Decl.def_d` in a flat
/// decl list -- other decl kinds pass through unchanged (an instance's
/// own promoted methods, from Phase 2, are ordinary concrete defs with
/// no constraints of their own to add a param for -- except the one
/// real corpus case, `instance [Add A] HAdd A A A`'s own `add` method,
/// which DOES carry the instance's own `[Add A]` constraint through to
/// its promoted Def -- `promote_methods`, Phase 2, copies `constraints`
/// from the original method Def unchanged, so this pass reaches it the
/// same as any other constrained def).
#[partial]
pub def add_constraint_dict_params_decls (decl_list : List Decl) : List Decl :=
    // The class set over the WHOLE list, exactly as
    // `build_scope_from_groups` seeds it: every half of the ABI decision
    // must read the same program-wide facts.
    add_constraint_dict_params_decls_go (collect_dict_classes decl_list) decl_list

#[partial]
def add_constraint_dict_params_decls_go (dict_classes : NameSet) (decl_list : List Decl) : List Decl :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                Decl.def_d def_ => List.cons (Decl.def_d (add_constraint_dict_params dict_classes def_)) (add_constraint_dict_params_decls_go dict_classes rest),
                _ => List.cons d (add_constraint_dict_params_decls_go dict_classes rest),
            },
    }

/// `add_constraint_dict_params_decls` over each group. Like the infix
/// pass, this rewrites one declaration at a time (`add_constraint_dict_
/// params` takes a `Def` and nothing else), so the owner travelling
/// alongside is irrelevant to the result.
#[partial]
pub def add_constraint_dict_params_decl_groups (groups : List DeclGroup) : List DeclGroup :=
    // One class set across ALL groups, not one per module: a def is
    // routinely constrained on a class declared in another module (the
    // prelude's), and a module-local set would miss it -- the callee and
    // its callers would then disagree on its arity.
    add_constraint_dict_params_decl_groups_go (collect_dict_classes (decl_groups_flatten groups)) groups

#[partial]
def add_constraint_dict_params_decl_groups_go (dict_classes : NameSet) (groups : List DeclGroup) : List DeclGroup :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            match g {
                DeclGroup.mk gpath gdecls =>
                    List.cons (DeclGroup.mk gpath (add_constraint_dict_params_decls_go dict_classes gdecls)) (add_constraint_dict_params_decl_groups_go dict_classes rest),
            },
    }

// --- The same dict-param insertion over the surface tree (S4 C8) ------
//
// Purely structural, exactly like the legacy twin: only a def's `typ` and
// `term` grow a leading Pi/Lam per qualifying constraint; every other
// `DeclS` passes through. The class set is collected once over the whole
// flattened list (the ABI decision must read program-wide facts).

#[partial]
def collect_dict_classes_s_go (decl_list : List DeclS) (acc : NameSet) : NameSet :=
    match decl_list {
        List.empty => acc,
        List.cons d rest =>
            match d {
                DeclS.class_ds cls =>
                    let key : Identifier := Identifier.id (identifier_tail cls.name) in
                    if List.is_empty cls.methods
                    then collect_dict_classes_s_go rest acc
                    else collect_dict_classes_s_go rest (name_set_insert key acc),
                _ => collect_dict_classes_s_go rest acc,
            },
    }

def collect_dict_classes_s (decl_list : List DeclS) : NameSet :=
    collect_dict_classes_s_go decl_list name_set_empty

#[partial]
def returns_sort_s (typ : Surface) : Bool :=
    match surface_strip_ctx typ {
        Surface.pi _b _arg ret => returns_sort_s ret,
        Surface.sort _ => true,
        _ => false,
    }

#[partial]
def def_body_is_real_s (t : Surface) : Bool :=
    match surface_strip_ctx t {
        Surface.lam _b _typ body => def_body_is_real_s body,
        Surface.hole => false,
        _ => true,
    }

def qualifying_dict_constraints_s (dict_classes : NameSet) (constraints : List TypeConstraint)
    (typ : Surface) (body : Surface) : List TypeConstraint :=
    if def_body_is_real_s body && Bool.not (returns_sort_s typ)
    then dict_bearing_constraints dict_classes constraints
    else List.empty

#[partial]
def prepend_dict_pis_s (constraints : List TypeConstraint) (typ : Surface) : Surface :=
    match constraints {
        List.empty => typ,
        List.cons _c rest => Surface.pi binder_anon Surface.hole (prepend_dict_pis_s rest typ),
    }

#[partial]
def prepend_dict_lams_s (constraints : List TypeConstraint) (term_ : Surface) : Surface :=
    match constraints {
        List.empty => term_,
        List.cons c rest =>
            match c {
                TypeConstraint.mk cls _ =>
                    let dbg := DebugName.named (Identifier.id (dict_param_name cls)) in
                    Surface.lam (binder_explicit dbg) Surface.hole (prepend_dict_lams_s rest term_),
            },
    }

def add_constraint_dict_params_s (dict_classes : NameSet) (d : DefS) : DefS :=
    match d {
        DefS.mk { name, typ, term := term_, constraints, attrs, vis, params } =>
            let qualifying := qualifying_dict_constraints_s dict_classes constraints typ term_ in
            match qualifying {
                List.empty => d,
                List.cons _ _ =>
                    let new_typ := prepend_dict_pis_s qualifying typ in
                    let new_term := prepend_dict_lams_s qualifying term_ in
                    DefS.mk name new_typ new_term constraints attrs vis params,
            },
    }

#[partial]
def add_constraint_dict_params_decls_s_go (dict_classes : NameSet) (decl_list : List DeclS) : List DeclS :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                DeclS.def_ds def_ =>
                    List.cons (DeclS.def_ds (add_constraint_dict_params_s dict_classes def_))
                        (add_constraint_dict_params_decls_s_go dict_classes rest),
                _ => List.cons d (add_constraint_dict_params_decls_s_go dict_classes rest),
            },
    }

pub def add_constraint_dict_params_decls_s (decl_list : List DeclS) : List DeclS :=
    add_constraint_dict_params_decls_s_go (collect_dict_classes_s decl_list) decl_list

#[partial]
def add_constraint_dict_params_decl_groups_s_go (dict_classes : NameSet) (groups : List DeclGroupS)
    : List DeclGroupS :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            match g {
                DeclGroupS.mk gpath gdecls =>
                    List.cons (DeclGroupS.mk gpath (add_constraint_dict_params_decls_s_go dict_classes gdecls))
                        (add_constraint_dict_params_decl_groups_s_go dict_classes rest),
            },
    }

pub def add_constraint_dict_params_decl_groups_s (groups : List DeclGroupS) : List DeclGroupS :=
    add_constraint_dict_params_decl_groups_s_go
        (collect_dict_classes_s (decl_groups_s_flatten groups)) groups

// --- Phase 4 (D4/D5, dictionary-passing plan, see
// plans/bootstrapping/self-hosted-compiler.md): the core resolution
// pass. At every class-method-shaped call site (`Class.method arg1
// ...`), either (D4) rewrites it into a direct call to the resolved
// concrete instance's own promoted method -- recursively supplying any
// dict ARGUMENT that method's own constraints require (the ONE real
// corpus case, `[Add A] HAdd A A A`'s own `add` forwarding to
// `Add.add`, needs exactly this: `HAdd.add 2 3` becomes a direct call
// to the promoted `HAdd`-instance's own `add`, with `Add I64`'s dict
// VALUE spliced in as its own leading arg) -- or (D5) rewrites it into
// a field projection on an already-bound dict parameter, when we're
// inside a still-polymorphic function that itself received this exact
// dictionary (Phase 3's own added parameter) and the carrier type is
// the function's own abstract type variable, not a concrete type at
// all. D5 is checked FIRST when a bound dict for the class exists in
// scope -- inside a generic body, a class-method call on the body's own
// type parameter should always use ITS OWN dict parameter, not attempt
// (impossible, since the type is abstract here) a fresh concrete
// lookup; this ordering sidesteps needing to disambiguate "concrete
// carrier that happens to shadow an outer bound dict" cases which have
// no real corpus need today.

/// One local variable's own declared type, as literally written at its
/// binding site (a `Term.lam`'s own `typ` field) -- threaded down
/// through the walk so a later reference to that variable can recover
/// its type for carrier inference.
pub type LocalTypeBinding {
    mk (var_id : Identifier) (declared_type : Term),
}

/// One already-bound dictionary parameter currently in scope, keyed by
/// its own class -- threaded down the same way, extended whenever the
/// walk descends into one of Phase 3's own dict-binding `Term.lam`s
/// (recognized by `dict_param_name`'s own naming scheme).
pub type DictBinding {
    mk (cls : NamePath) (dict_id : Identifier),
}

/// One 0-arg constructor's own owning inductive type -- e.g. `true`/
/// `false` both owned by `Bool` -- needed for carrier inference on a
/// bare constructor reference like `true` in `true == false`.
pub type CtorOwner {
    mk (ctor_name : Identifier) (owner : NamePath),
}

/// One top-level `def`'s own declared `.typ`, verbatim -- lets
/// `infer_carrier_type`'s `Term.app` arm (below) recover a carrier from
/// the DECLARED return type of a called function, when the operand is
/// itself a computed call (`I64.to_string x`) rather than a literal/
/// bare-var/constructor -- exactly the shape the self-hosted test
/// driver's own synthesized summary line produces
/// (`codegen/test_driver.mo`'s `synthesize_test_driver_source`),
/// and the root cause of the `Append_append` self-compile bug this
/// table exists to close. Deliberately reads `Def.typ` directly from the
/// decl list rather than going through `scope_resolve_name`: `ScopeData`
/// registers every def's own `ScopeDef.sig` as `Term.hole`
/// unconditionally (`build_scope_def`'s own doc comment -- a load-
/// bearing sentinel for dozens of other call sites, not something to
/// change) -- confirmed via direct debugging that this is genuinely why
/// `lang.typecheck.infer`'s own type-checker-based dictionary resolution
/// (Stage 2 of `bootstrapping/unify-check-compile-test-elaboration.md`)
/// can't recover a real return type for an ordinary function call in
/// pure-infer mode. This syntactic pass, unlike the type checker, reads
/// straight from the parsed decl list and isn't affected by that gap.
pub type DefTypeEntry {
    mk (name : NamePath) (typ : Term),
}

/// The table `lookup_def_type` reads, built ONCE per
/// `resolve_class_calls_decls` rather than scanned per call site.
///
/// This was a `List DefTypeEntry` walked linearly, and `lookup_def_type`
/// fires on every `Term.app` node in the whole decl graph -- so at
/// self-compile scale (4,020 defs) it was ~4,020 steps per application
/// node, each step rendering a `ModulePath` via `show_module_path`.
/// Measured: `resolve_class_calls_decls` was 424646ms of a 953084ms
/// self-compile (45%), against 81ms of 2399ms (3.4%) for
/// `examples/hello.mo`'s 349 defs -- a 5242x blow-up for an 11.5x input.
/// Same disease and same cure as `filter_reachable_decls` (AGENTS.md,
/// `2026-08-29-filter-reachable-perf.md`): index it.
///
/// **Keyed under BOTH forms, first-wins, to preserve the linear scan's
/// exact answer.** The scan matched an entry when its full dotted name
/// equalled the query OR its bare last segment did (see
/// `lookup_def_type`'s own doc comment for why both are needed), and
/// returned the FIRST such entry in decl order. Inserting each entry
/// under both keys, earlier entries winning, reproduces that exactly: if
/// entry 5 matches by last segment and entry 50 by full name, key
/// "foo" still resolves to entry 5, as the scan did. Both predicates are
/// plain string equality -- `Similar.similar` on `Identifier` is
/// `String.beq` of the two strings (`lang/types.mo`), and
/// `show_identifier` is a pass-through -- so no comparison semantics
/// change, only how many times they run.
///
/// **Every registered type is `elaborate_def`-wrapped** (`registered_def_type`
/// below). Both consumers of this table read a signature's own type
/// variables off its LEADING quantifier binders -- `call_arg_hints`'s
/// def branch via `collect_forall_names`, `instantiate_def_carrier` via the
/// same call -- and both document the invariant that `elaborate_def`
/// supplies them. Codegen's
/// pipeline never ran it: it elaborates its whole-graph decl list with
/// `elaborate_module_decls_best_effort`, whose `elaborate_def_with_scope`
/// re-checks each def's BODY against its declared type without touching the
/// type itself, and `elaborate_def_typs` is called only on the `check`
/// path's own `target_decls` (`lang/module.mo`). So until this wrap existed,
/// every def reached by codegen carried a type with free variables and no
/// binders, `collect_forall_names` answered `List.empty` for all of them,
/// and the two consumers degraded in the two measured ways those doc
/// comments describe.
#[partial]
def collect_def_types (known_names : List Identifier) (decl_list : List Decl) : HashMap String Term :=
    collect_def_types_go known_names decl_list str_map_empty

/// The type `collect_def_types` registers for one def: its declared type
/// with every free type variable wrapped in a quantifier binder, exactly
/// the shape `elaborate_def_typs` (`lang/module.mo:2802`) gives the `check`
/// path's decls. See `collect_def_types`'s own doc comment for what reading
/// it unwrapped cost.
///
/// The subtraction is what makes this idempotent. `free_vars`
/// (`lang/elaborate.mo`) does not track binder scope -- it reports a bound
/// `A` inside a `Forall A. ...` as free all over again -- so re-wrapping an
/// already-elaborated decl list would nest `forall A. forall A. ...`. That
/// is not hypothetical: `cli/src/main.mo`'s compile path hands
/// `resolve_class_calls_decls` a list whose target-module defs were already
/// wrapped by `elaborate_loaded_modules`. Adding the already-bound names to
/// `known_names` suppresses exactly the re-wrap and nothing else.
///
/// The whole-`Def` call rather than `elaborate_type typ constraints ...` so
/// that the constraint-only variables (`F` in `def F.map [Functor F]
/// (x : F A)`, whose `{F : Type -> Type}` clause the parser drops) are
/// re-introduced the same way the check path does -- `elaborate_def`'s whole
/// job.
#[partial]
def registered_def_type (df : Def) (known_names : List Identifier) : Term :=
    match df {
        Def.mk {typ, ..} =>
            let bound : List Identifier := collect_forall_names typ in
            match elaborate_def df (List.append bound known_names) {
                Def.mk {typ := wrapped, ..} => wrapped,
            },
    }

/// First-wins insert: an existing key is left alone, matching the scan's
/// "first entry in decl order that matches" semantics. `str_map_insert`
/// on its own REPLACES, which would give last-wins.
#[partial]
def def_type_insert_first (key : String) (typ : Term) (m : HashMap String Term) : HashMap String Term :=
    match str_map_lookup key m {
        Option.some _ => m,
        Option.none => str_map_insert key typ m,
    }

#[partial]
def collect_def_types_go (known_names : List Identifier) (decl_list : List Decl) (acc : HashMap String Term) : HashMap String Term :=
    match decl_list {
        List.empty => acc,
        List.cons d rest =>
            match d {
                Decl.def_d def_ =>
                    match def_ {
                        Def.mk {name := dname, ..} =>
                            let dtyp : Term := registered_def_type def_ known_names in
                            let with_full : HashMap String Term :=
                                def_type_insert_first (show_name_path dname) dtyp acc in
                            let with_last : HashMap String Term :=
                                def_type_insert_first (show_identifier (last_segment dname)) dtyp with_full in
                            collect_def_types_go known_names rest with_last,
                    },
                _ => collect_def_types_go known_names rest acc,
            },
    }

/// `ename`'s own `last_segment` used to be the ONLY comparison against
/// `name` -- correct for an UNQUALIFIED call site (`open IO {println};
/// println "x"`, `name = "println"`, matching `IO.println`'s own
/// registered entry via its bare last segment,
/// `test_lookup_def_type_finds_dotted_own_name_def_by_bare_query`'s own
/// coverage) but WRONG for a QUALIFIED one (`String.length a`, `name =
/// "String.length"` -- the call site's own full dotted text, per
/// `show_identifier`'s trivial pass-through -- never matches `ename`'s
/// bare last segment `"length"`), so `infer_carrier_type`'s `Term.app`
/// case (looking up a called def's own declared return type to infer a
/// class-method carrier from it, e.g. `String.length a - String.length
/// b`'s own `Sub.sub`/`HAdd.add`) silently never fired for any QUALIFIED
/// dotted call -- confirmed via `bootstrap compile cli/src/main.mo monad`:
/// `lang/parser.mo`'s `string_find_last` hit exactly this
/// (`String.length haystack - String.length needle`). Both spellings are
/// KEYS IN THE TABLE, not two attempts made here: `collect_def_types_go`
/// registers every def under its full dotted name (`show_name_path`) AND
/// under its bare last segment, first-wins, so this lookup stays a single
/// `str_map_lookup` of the call site's own text and covers the qualified
/// and the unqualified case alike -- see the table's own doc comment
/// ("Keyed under BOTH forms, first-wins") for why that reproduces the
/// linear scan it replaced.
///
#[partial]
def lookup_def_type (entries : HashMap String Term) (name : Identifier) : Option Term :=
    str_map_lookup (show_identifier name) entries

/// Strip `n` leading `Term.pi` binders (skipping any NON-EXPLICIT binder met
/// at each step -- a quantified type variable or a universe level, neither of
/// which corresponds to an applied value argument), returning the final
/// codomain. A promoted, constrained instance method's own declared type can
/// interleave Phase 3's prepended dict-parameter Pis with surviving
/// quantifiers, hence re-checking before every single Pi strip, not just once
/// up front.
#[partial]
def return_type_after_n_args (typ : Term) (n : I64) : Term :=
    if I64.lt n 1 then typ
    else
        match typ {
            Term.pi b _arg ret =>
                if binder_is_explicit b then return_type_after_n_args ret (n - 1)
                else return_type_after_n_args ret n,
            _ => typ,
        }

/// Local copy of `lang.typecheck.infer`'s own `type_head_name` -- can't
/// import it: `infer.mo` already `use`s `lang.scope`, so importing back
/// would be a module cycle. Same dodge as this module's other small,
/// deliberately-duplicated helpers.
///
/// The `Term.ctx` arm is part of the contract, not a local nicety: this
/// function has to agree with its `infer.mo` twin on every input, and a
/// wrapper the twin sees through but this one does not would make a
/// carrier resolve on one side of the pipeline and not the other. R10
/// (plans/type-system/core-term-simplification.md) is what makes that
/// agreement structural.
#[partial]
def type_head_name_local (t : Term) : Option Identifier :=
    match t {
        Term.ctx _loc inner => type_head_name_local inner,
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => Option.some id,
                DebugName.unnamed => Option.none,
            },
        Term.app f _ => type_head_name_local f,
        _ => Option.none,
    }

/// One constructor's own declared field types, positionally -- lets a
/// `match p { Ctor a b => ... }` arm recover `a`/`b`'s real types from
/// `Ctor`'s own declared params, the same way `Term.lam` already
/// registers a lambda param's declared type into `env` (see
/// `resolve_class_call_term`'s `Literal.match_` case below). `ctor_name`
/// is the constructor's bare name (`last_segment`), matching
/// `CtorOwner`'s own convention -- `MatchCase.mk`'s own `name` field is
/// bare too, with no type-qualification available structurally at this
/// syntactic pass.
/// `owner` -- the owning inductive's own name path -- is what makes the
/// table usable at all: EVERY `struct`'s own constructor is named `mk`,
/// so a whole-program table holds one `mk` entry per struct in the
/// corpus, and a name-only lookup hands a match arm whichever struct was
/// declared first. See `lookup_ctor_field_types_owned`.
/// `owner_params` -- the OWNING inductive's own declared type-param
/// identifiers (e.g. `[A, B]` for `type Pair A B { pair (fst:A) (snd:B) }`)
/// -- in the same order `field_types` references them. Needed because a
/// generic constructor's own declared field types are the ABSTRACT type
/// params, not any particular use site's concrete instantiation (`Pair
/// String Json`'s `fst`/`snd` are declared `A`/`B` in `Pair`'s own decl,
/// not `String`/`Json`) -- `match_arm_env` below substitutes using the
/// scrutinee's own concrete type args once it has both pieces.
pub type CtorFieldTypes {
    mk (ctor_name : Identifier) (owner : NamePath) (owner_params : List Identifier) (field_types : List Term),
}

#[partial]
def collect_ctor_field_types (decl_list : List Decl) : List CtorFieldTypes :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                Decl.inductive_d ind =>
                    match ind {
                        Inductive.mk owner params _ constructors _ _ =>
                            List.append (ctor_field_types_of owner (param_names_of params) constructors) (collect_ctor_field_types rest),
                    },
                Decl.struct_d s => List.append (ctor_field_types_of_struct s) (collect_ctor_field_types rest),
                _ => collect_ctor_field_types rest,
            },
    }

/// A `struct` decl's own single `mk` constructor. `struct` is a distinct
/// decl kind all the way through this pass -- `struct_to_inductive`
/// (`lang/typecheck/meta_reflect.mo`) is what the meta-eval side uses --
/// so a table that read only `Decl.inductive_d` had NO entry for ANY
/// struct. MEASURED on `lang/src/json.mo`: `match p { mk name age => ... }`
/// with `p : Person` fell back to whichever other struct's `mk` the decl
/// order put first (`Param`'s `(Identifier, Term)` fields), so `name`
/// bound as `Identifier` and `Json.Serializer.serialize name` resolved to
/// no instance at all -- an undefined `@Json.Serializer.serialize` in the
/// driver's IR. `Struct` carries no type params of its own (a generic
/// record is a `type` decl), so `owner_params` is empty.
#[partial]
def ctor_field_types_of_struct (s : Struct) : List CtorFieldTypes :=
    match s {
        Struct.mk name fields _attrs _vis =>
            let owner : NamePath := NamePath.mk (List.cons name List.empty) in
            let field_types : List Term := param_types_of (struct_fields_to_params fields) in
            List.cons (CtorFieldTypes.mk (Identifier.id "mk") owner List.empty field_types) List.empty,
    }

#[partial]
def ctor_field_types_of (owner : NamePath) (owner_params : List Identifier) (constructors : List InductConstructor) : List CtorFieldTypes :=
    match constructors {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                InductConstructor.mk cname params _ =>
                    List.cons (CtorFieldTypes.mk (last_segment cname) owner owner_params (param_types_of params)) (ctor_field_types_of owner owner_params rest),
            },
    }

#[partial]
def param_types_of (params : List Param) : List Term :=
    match params {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Param.mk _name typ_ _mult _default _attrs => List.cons typ_ (param_types_of rest),
            },
    }

#[partial]
def param_names_of (params : List Param) : List Identifier :=
    match params {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Param.mk name_ _typ _mult _default _attrs => List.cons name_ (param_names_of rest),
            },
    }

#[partial]
def lookup_ctor_field_types (entries : List CtorFieldTypes) (ctor_name : Identifier) : Option CtorFieldTypes :=
    match entries {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                CtorFieldTypes.mk ename _ _ _ =>
                    if Similar.similar ename ctor_name
                    then Option.some e
                    else lookup_ctor_field_types rest ctor_name,
            },
    }

/// `ctor_name`'s entry whose OWNER is `head` -- the scrutinee's own
/// declared type head (`Person` for `match p { mk name age => ... }`,
/// `p : Person`). Needed because every `struct`'s own constructor is
/// named `mk`: the table holds one `mk` entry per struct in the whole
/// program (`Attribute`, `ParseParam`, `ParseMatchCase`, `Person`, ...),
/// and matching on the NAME alone hands the arm whichever struct the
/// decl order put first. Measured on `lang/src/json.mo`: the arm for
/// `Person` picked up `ParseMatchCase`'s fields (`Identifier`, `List
/// Identifier`), so `Json.Serializer.serialize name` derived the carrier
/// `Identifier`, no instance matched it, and the driver's IR kept a
/// reference to a `Json.Serializer.serialize` that was never emitted.
/// Two spellings again: the decl's `owner` is module-stamped
/// (`json.Person`) while the env's own annotation is as written
/// (`Person`), and `last_segment` splits a single joined dotted segment
/// -- so `owner_head_match` compares both renderings.
#[partial]
def lookup_ctor_field_types_owned (entries : List CtorFieldTypes) (ctor_name : Identifier) (head : Identifier) : Option CtorFieldTypes :=
    match entries {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                CtorFieldTypes.mk ename owner _ _ =>
                    if Similar.similar ename ctor_name && owner_head_match owner head
                    then Option.some e
                    else lookup_ctor_field_types_owned rest ctor_name head,
            },
    }

/// The decl's `owner` (`json.Person`) against the scrutinee's own
/// annotation (`Person`): equal full renderings first, else equal last
/// segments. `bare_ctor_name` on the head mirrors what `last_segment`
/// does to the owner for a joined `Module.Type` identifier.
///
/// A module-qualified owner (whole-program qualification stores the
/// owner as ONE identifier, `loom.warp::Warp`) defeats both of those
/// comparisons when the head is anything but the identical full
/// rendering: `last_segment` dot-splits INSIDE the module half
/// (`warp::Warp`), which is neither the full rendering nor the bare
/// name -- so `Warp.warp [...] 41`'s carrier fell back to the bare
/// owner head and a class-method call against it bound none of the
/// signature's variables (`warp_tests.mo`'s `Comonad.extend`). The
/// third comparison strips the `::` qualifier on BOTH sides -- the same
/// tolerance `class_name_eq` gives class names, safe for the same
/// reason: qualify's ambiguity gate errors a bare reference with two
/// whole-program owners before this table is ever consulted.
#[partial]
def owner_head_match (owner : NamePath) (head : Identifier) : Bool :=
    String.beq (show_name_path owner) (show_identifier head)
        || String.beq (show_identifier (last_segment owner)) (show_identifier (bare_ctor_name head))
        || String.beq (unqualify_def_name (show_name_path owner)) (unqualify_def_name (show_identifier head))

/// Position of `id` within `owner_params` (0-indexed), if present --
/// used to find which of the scrutinee's own concrete type args a bare
/// type-param reference in a field type should substitute to.
#[partial]
def index_of_ident (owner_params : List Identifier) (id : Identifier) (i : I64) : Option I64 :=
    match owner_params {
        List.empty => Option.none,
        List.cons p rest =>
            if Similar.similar p id then Option.some i else index_of_ident rest id (i + 1),
    }

#[partial]
def nth_term (ts : List Term) (i : I64) : Option Term :=
    match ts {
        List.empty => Option.none,
        List.cons t rest => if I64.beq i 0 then Option.some t else nth_term rest (i - 1),
    }

/// A field type's own concrete instantiation. Two cases:
/// - The field's declared type is a BARE reference to one of the owning
///   inductive's own type params (`fst : A` in `Pair A B`) -- substitute
///   the scrutinee's own concrete arg at that position (`String` for
///   `fst` on a `Pair String Json` scrutinee). Needed so an ELEMENT
///   field's carrier is the real concrete type, not the abstract param
///   name itself (a bare "A" matches no real instance).
/// - The field's declared type is an APPLICATION whose own head is
///   something OTHER than one of `owner_params` (`left : BTreeMap K V`
///   in `type BTreeMap K V { node ... (left: BTreeMap K V) ... }`,
///   `xs : List A` in a `Cons`-like constructor) -- pass it through
///   UNCHANGED rather than attempting full substitution of its own
///   nested args. Sound because carrier inference only ever needs the
///   HEAD (`infer_carrier_type`'s `type_head_name_local` reduction,
///   downstream of whatever `env` entry this produces) and the head
///   here is ALREADY a concrete type constructor name regardless of
///   what its own type arguments reference -- confirmed load-bearing by
///   `std/map.mo`'s `instance [BOrd K] Map BTreeMap`'s own `lookup`:
///   `match m { BTreeMap.node k v left right _ => ... Map.lookup key
///   left ... }`'s `left`/`right` need exactly this to recover
///   "BTreeMap" as their own recursive `Map.lookup` call's carrier.
/// A field type matching NEITHER shape (an unnamed/anonymous var, the
/// only remaining possibility) yields no substitution, leaving that one
/// pattern var out of `env` -- the existing, safe "no carrier found"
/// outcome.
#[partial]
def subst_field_type (owner_params : List Identifier) (concrete_args : List Term) (field_type : Term) : Option Term :=
    match field_type {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id =>
                    match index_of_ident owner_params id 0 {
                        Option.some i => nth_term concrete_args i,
                        Option.none => Option.some field_type,
                    },
                DebugName.unnamed => Option.none,
            },
        Term.app _ _ => Option.some field_type,
        _ => Option.none,
    }

/// Zip a match arm's own pattern-bound variable names (`MatchCase.args`)
/// against the matched constructor's declared field types, substituting
/// each field's abstract type param for the scrutinee's own concrete
/// arg (`subst_field_type`) -- a field whose substitution doesn't
/// resolve (a non-bare-var field type, e.g. `List A`, or a mismatched
/// arity) is simply left out of `env`, not guessed at.
#[partial]
def extend_env_with_ctor_fields (env : List LocalTypeBinding) (owner_params : List Identifier) (concrete_args : List Term) (arg_names : List Identifier) (field_types : List Term) : List LocalTypeBinding :=
    match arg_names {
        List.empty => env,
        List.cons a arest =>
            match field_types {
                List.empty => env,
                List.cons t trest =>
                    let rest_env := extend_env_with_ctor_fields env owner_params concrete_args arest trest in
                    match subst_field_type owner_params concrete_args t {
                        Option.some concrete_typ => List.cons (LocalTypeBinding.mk a concrete_typ) rest_env,
                        Option.none => rest_env,
                    },
            },
    }

#[partial]
def collect_ctor_owners (decl_list : List Decl) : List CtorOwner :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                Decl.inductive_d ind =>
                    match ind {
                        Inductive.mk owner _ _ constructors _ _ =>
                            List.append (ctor_owners_of owner constructors) (collect_ctor_owners rest),
                    },
                Decl.struct_d s => List.append (struct_ctor_owners s) (collect_ctor_owners rest),
                _ => collect_ctor_owners rest,
            },
    }

/// A `struct` decl's own `mk` owner -- same decl-kind blindness as
/// `ctor_field_types_of_struct` above, and the same fix: without it
/// `Person.mk "Alice" 30` in argument position has no owner to resolve a
/// carrier from.
#[partial]
def struct_ctor_owners (s : Struct) : List CtorOwner :=
    match s {
        Struct.mk name _fields _attrs _vis =>
            List.cons (CtorOwner.mk (Identifier.id "mk") (NamePath.mk (List.cons name List.empty))) List.empty,
    }

/// Collects EVERY constructor's owner, not just the 0-arg ones: a
/// carrier must be inferable from a constructor APPLICATION in
/// argument position too (`Foldable.foldl f 0 (some 42)` -- `some`
/// takes a param, so the old params-only-empty filter left it out and
/// the whole `Option` carrier went missing, failing resolution with
/// "no instance found for Foldable.foldl"; confirmed via direct
/// repro, `init/src/foldable_tests.mo`'s `test_foldl_option_some`).
/// Keyed by the ctor's bare name component (`bare_ctor_name` below,
/// which also strips a dotted/`::`-qualified prefix) -- the same shape
/// `lookup_ctor_owner`'s callers pass after normalizing a call-site
/// reference.
#[partial]
def ctor_owners_of (owner : NamePath) (constructors : List InductConstructor) : List CtorOwner :=
    match constructors {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                InductConstructor.mk cname _params _ =>
                    // `last_segment` first: `cname` is a `ModulePath`,
                    // and for a single-segment dotted name ("Option.some")
                    // that split is what isolates "some"; `bare_ctor_name`
                    // then strips any '::' prefix the same segment carries.
                    List.cons (CtorOwner.mk (bare_ctor_name (last_segment cname)) owner) (ctor_owners_of owner rest),
            },
    }

/// The bare component of a possibly-qualified name -- `some`,
/// `Option.some`, `prelude::Option::some` all give `some`. A
/// constructor's OWNER is what a carrier inference needs, and a
/// call-site reference may spell the ctor with any prefix its module
/// chain allows; `lookup_ctor_owner` compares the WHOLE identifier
/// string (`Similar.similar` on `Identifier` is a full `String.beq`),
/// so an unnormalized qualified reference matches nothing. Splits at
/// the last `.` and at the last `::` -- the two joiners this codebase
/// mints (`qualified_def_name_str` uses `::`, source-dotted names
/// like `Option.some` keep their `.`).
#[partial]
def bare_ctor_name (id : Identifier) : Identifier :=
    Identifier.id (text_after_last_sep (show_identifier id) 0 (0 - 1) (0 - 1))

/// Scan for the last separator: `dot`/`colon` track the index AFTER the
/// most recent `.` (single byte) or `::` (two bytes) seen so far,
/// `-1` meaning none. Bytes, not chars -- identifiers are ASCII here
/// by construction (parser-generated or `::`-joined), matching the
/// byte-level `last_dot_index` scan beside it.
///
/// One scanner serves both directions of the split -- `bare_ctor_name`
/// wants what FOLLOWS the last separator, `qualifier_of` what precedes
/// it -- so the recursion returns the INDEX and the two wrappers below
/// cut the string.
#[partial]
def last_separator_cut (s : String) (i : I64) (dot : I64) (colon : I64) : I64 :=
    if i < String.length s then
        match String.get s i {
            Option.some b =>
                if U8.beq b 46u8 then last_separator_cut s (i + 1) (i + 1) colon
                else if U8.beq b 58u8 then
                    // ':' is only a separator as a "::" PAIR -- check the
                    // next byte before claiming it.
                    match String.get s (i + 1) {
                        Option.some b2 =>
                            if U8.beq b2 58u8 then last_separator_cut s (i + 2) dot (i + 2)
                            else last_separator_cut s (i + 1) dot colon,
                        Option.none => finish_separator_cut dot colon,
                    }
                else last_separator_cut s (i + 1) dot colon,
            Option.none => finish_separator_cut dot colon,
        }
    else finish_separator_cut dot colon

#[partial]
def finish_separator_cut (dot : I64) (colon : I64) : I64 :=
    if colon > dot then colon else dot

#[partial]
def text_after_last_sep (s : String) (i : I64) (dot : I64) (colon : I64) : String :=
    let cut := last_separator_cut s i dot colon in
    if cut < 1 then s else String.drop cut s

/// The component BEFORE a possibly-qualified reference's last separator
/// -- `BTreeMap` for `BTreeMap.empty`, `prelude::List` for
/// `prelude::List::empty`, and `Option.none` for a bare `empty` (a
/// reference with no separator carries no qualifier, so there is
/// nothing to check an owner against). Callers that need the single
/// OWNER component rather than the whole prefix run the result through
/// `bare_ctor_name`, exactly as they do with a ctor name.
#[partial]
def qualifier_of (id : Identifier) : Option Identifier :=
    let s := show_identifier id in
    let cut := last_separator_cut s 0 (0 - 1) (0 - 1) in
    if cut < 1 then Option.none
    else
        // `cut` is the index PAST the separator, so the separator's own
        // bytes end at `cut - 1`; a `::` pair is two bytes, and
        // `last_separator_cut` only advances past one when both colons
        // were seen adjacent -- so a ':' at `cut - 2` means the pair.
        let sep_len :=
            if cut < 2 then 1
            else match String.get s (cut - 2) {
                Option.some b => if U8.beq b 58u8 then 2 else 1,
                Option.none => 1,
            } in
        let qlen := cut - sep_len in
        if qlen < 1 then Option.none else Option.some (Identifier.id (String.slice s 0 qlen))

#[partial]
def last_segment (np : NamePath) : Identifier :=
    match np {
        NamePath.mk ids => last_segment_of ids,
    }

#[partial]
def last_segment_of (ids : List Identifier) : Identifier :=
    match ids {
        List.empty => Identifier.id "",
        List.cons only_id rest =>
            match rest {
                // A single remaining segment can itself be a DOTTED name:
                // `def IO.println (...)` parses its own declared name as
                // ONE joined Identifier "IO.println" (`def_to_decl`,
                // `lang/parser.mo`, wraps it as a single-element
                // ModulePath), not two separate ModulePath segments -- so
                // "last list element" alone isn't the same as "last
                // dotted component". Split on the segment's own trailing
                // '.' too (mirroring `class_method_ref`'s identical
                // string-level `method_suffix_of` split for a call-site
                // reference) before returning it. Confirmed as a real
                // gap: `lookup_def_type`'s carrier-inference caller
                // silently failed to find `IO.println`'s declared return
                // type this way (matching bare query "println" against
                // the UNSPLIT "IO.println" and never equal), leaving a
                // do-notation `Monad.bind` call over it unresolved at
                // codegen time (undefined `@Monad_bind` at link time).
                List.empty =>
                    match method_suffix_of (show_identifier only_id) {
                        Option.some suffix => Identifier.id suffix,
                        Option.none => only_id,
                    },
                List.cons _ _ => last_segment_of rest,
            },
    }

#[partial]
def lookup_local_type (env : List LocalTypeBinding) (id : Identifier) : Option Term :=
    match env {
        List.empty => Option.none,
        List.cons b rest =>
            match b {
                LocalTypeBinding.mk bid btyp =>
                    if Similar.similar bid id
                    then Option.some btyp
                    else lookup_local_type rest id,
            },
    }

#[partial]
def lookup_ctor_owner (owners : List CtorOwner) (id : Identifier) : Option NamePath :=
    match owners {
        List.empty => Option.none,
        List.cons o rest =>
            match o {
                CtorOwner.mk cname owner =>
                    if Similar.similar cname id
                    then Option.some owner
                    else lookup_ctor_owner rest id,
            },
    }

/// `lookup_ctor_owner` for a possibly-QUALIFIED reference: when `id`
/// carries a qualifier it names the owner outright, so the lookup must
/// match on both the bare name and that owner before it may fall back
/// to a name-only match (which is all an unqualified `some` can offer).
///
/// Matching the bare name alone is what made
/// `Map.insert "a" 1 BTreeMap.empty` resolve against the class's
/// DEFAULT carrier and crash on a tag mismatch. `empty` names `List`'s
/// first constructor as well as `BTreeMap`'s (`init/src/prelude.mo:313`,
/// `std/src/map.mo:26`), so the name-only lookup answered `List` for a
/// `BTreeMap` value -- a wrong carrier, and never repaired downstream:
/// nothing else in the call revealed `BTreeMap`, so the instance search
/// fell through to `HashMap` and the emitted call became
/// `Map_HashMap_insert(..., alloc_constructor(5, 0))`, a `BTreeMap` tag
/// handed to `HashMap`'s dictionary. Same collision class as the
/// bare-`mk` one `CtorFieldTypes.owner` closed; the qualifier is what
/// distinguishes them.
#[partial]
def lookup_ctor_owner_for (owners : List CtorOwner) (id : Identifier) : Option NamePath :=
    match qualifier_of id {
        Option.some qualifier =>
            match lookup_ctor_owner_owned owners (bare_ctor_name id) qualifier {
                Option.some owner => Option.some owner,
                // The qualifier matched no owner -- still better to try
                // the name alone than to report nothing (a ctor reached
                // through an import alias the owners map spells
                // differently, say).
                Option.none => lookup_ctor_owner owners (bare_ctor_name id),
            },
        Option.none => lookup_ctor_owner owners (bare_ctor_name id),
    }

#[partial]
def lookup_ctor_owner_owned (owners : List CtorOwner) (cname : Identifier) (qualifier : Identifier) : Option NamePath :=
    match owners {
        List.empty => Option.none,
        List.cons o rest =>
            match o {
                CtorOwner.mk oname owner =>
                    if Similar.similar oname cname && owner_head_match owner qualifier
                    then Option.some owner
                    else lookup_ctor_owner_owned rest cname qualifier,
            },
    }

#[partial]
def lookup_dict_binding (dict_env : List DictBinding) (cls_name : NamePath) : Option Identifier :=
    match dict_env {
        List.empty => Option.none,
        List.cons b rest =>
            match b {
                DictBinding.mk bcls bid =>
                    if class_name_eq bcls cls_name
                    then Option.some bid
                    else lookup_dict_binding rest cls_name,
            },
    }

/// A concrete type-name `Term` for a numeric literal's own suffix, in
/// the same bare-identifier shape `find_class_by_name`/instance
/// matching already expects (`Term.var _ (DebugName.named (Identifier.id
/// "I64"))`, ...). Unsuffixed literals default to I64 at parse time
/// (verified against the parser's own numeric-literal default).
#[partial]
def numsuffix_carrier_name (suffix : NumSuffix) : String :=
    match suffix {
        NumSuffix.i8 => "I8", NumSuffix.i16 => "I16", NumSuffix.i32 => "I32", NumSuffix.i64 => "I64",
        NumSuffix.u8 => "U8", NumSuffix.u16 => "U16", NumSuffix.u32 => "U32", NumSuffix.u64 => "U64",
        NumSuffix.f32 => "F32", NumSuffix.f64 => "F64",
    }

#[partial]
def carrier_var (name : String) : Term :=
    Term.var 0 (DebugName.named (Identifier.id name))

/// `typ` with its head replaced by the bare `carrier_var` naming it --
/// the same normalization every branch of `infer_carrier_type` does, but
/// keeping the ARGUMENTS the head is applied to (`BTreeMap I64 I64`
/// stays applied: those arguments are the information
/// `method_sig_bindings`/`carrier_bindings` bind a class's own type
/// variables from, and dropping them is what left `Map`'s `[BOrd K]`
/// with nothing to resolve against).
///
/// A qualified head (`map::BTreeMap`) is normalized to its bare spelling
/// the same way the bare-carrier branch already did: an instance's own
/// declared arg is bare, and `Similar.similar` does not see through a
/// qualifier.
#[partial]
def carrier_with_normalized_head (head_name : String) (typ : Term) : Term :=
    match typ {
        Term.app f a => Term.app (carrier_with_normalized_head head_name f) a,
        Term.var _ _ => carrier_var head_name,
        _ => typ,
    }

/// Is `typ` a PLACEHOLDER -- a type that says nothing at all about what
/// the value is, so it can never be a carrier? A sort (`Type`/`Sort n`
/// written in source, or a type binder's omitted-kind default) and a
/// `Term.hole` both qualify.
///
/// Every OTHER uninformative shape at least CONSTRAINS something: a bare
/// `List` still says the value is a list, a bare type variable still says
/// which instance's parameter it stands for. A placeholder constrains
/// nothing, so `term_matches_carrier` matches it against EVERY instance --
/// the same "wrong answer rather than a weak one" shape
/// `find_specific_matching_carrier` documents for `Monad.pure`. Handing
/// one to a first-that-wins search is therefore worse than handing that
/// search nothing at all -- unless it is the ONLY thing on offer, which is
/// why its callers DEMOTE it rather than drop it.
///
/// MEASURED (`std/src/list_tests3a.mo`, the B3 SIGSEGV): the carrier that
/// WON the `BEq.beq` resolution is a fully CONCRETE `List I64` -- whose
/// argument is the named variable `I64`, not a placeholder and not a
/// still-generic `List A` -- so this predicate is not what closed B3; the
/// fix is `find_constraint_bound_carrier_any`, which resolves the
/// constraint's own variable at that concrete carrier. The predicate is
/// kept because a placeholder IS an argument-derived candidate in other
/// shapes, and `term_matches_carrier` cannot fail against one, so it
/// silently outranks every real carrier behind it in a first-that-wins
/// search. See `infer_carrier_type`'s `Term.var` arm for why it must be
/// DEMOTED and never dropped.
///
/// Mirrors `lang.typecheck.infer`'s `is_uninformative_carrier`, which
/// screens exactly these shapes; kept local rather than imported so
/// this file keeps its existing import set.
///
/// The arm matches a SORT -- and having exactly one such arm is the whole
/// of the W1.1 lesson recorded here. `lower_parse_kind`
/// (`lang/parser/lower_parse.mo`) lowers every level the grammar produces
/// to `Term.sort (concrete n)`, so a param written `(A : Type)` arrives
/// that way; while a second spelling of a sort still existed, an arm
/// matching only the other one stopped seeing it entirely, which is the
/// same missed arm `expected_carrier_of` below had -- found there by
/// bisecting a segfault. There is one spelling now, so one arm covers it.
/// The consequence is still the one this comment already describes: a
/// placeholder that is not DEMOTED sits first in a first-that-wins search
/// (`demote_uninformative_carriers`) and cannot fail against any instance,
/// so it silently outranks every real carrier behind it.
def placeholder_carrier (typ : Term) : Bool :=
    match term_peel typ {
        Term.hole => true,
        Term.sort _ => true,
        _ => false,
    }

/// `cs` less every `placeholder_carrier` -- see
/// `demote_uninformative_carriers`.
#[partial]
def informative_carriers (cs : List Term) : List Term :=
    match cs {
        List.empty => List.empty,
        List.cons c rest =>
            if placeholder_carrier c
            then informative_carriers rest
            else List.cons c (informative_carriers rest),
    }

/// Just the `placeholder_carrier` members of `cs`, order preserved -- the
/// tail `demote_uninformative_carriers` appends.
#[partial]
def uninformative_carriers (cs : List Term) : List Term :=
    match cs {
        List.empty => List.empty,
        List.cons c rest =>
            if placeholder_carrier c
            then List.cons c (uninformative_carriers rest)
            else uninformative_carriers rest,
    }

/// The carrier of a `(value : T)` ASCRIPTION, which the self-hosted
/// parser desugars to the identity function at `T` applied to `value`
/// (`paren_ann_value`, `lang/parser.mo`). `T` is the value's type --
/// WITH its arguments, which is the point (`(List.empty : List I64)`
/// must answer `List I64`, so that `BEq.beq`'s own `A` binds to `I64`).
///
/// The IDENTITY test is what keeps this from swallowing the language's
/// other `app (lam ...) value` shape, an annotated binding (`let x : T :=
/// value in body`, `DoStmt.let_s`): that application's result type is
/// `body`'s, not `T`, so reading `T` for it would hand a call site a
/// carrier its argument does not have.
#[partial]
def ann_lambda_carrier (bnd : Binder) (typ : Term) (body : Term) : Option Term :=
    match binder_name bnd {
        DebugName.named id =>
            match body {
                Term.var _ bdbg =>
                    match bdbg {
                        DebugName.named bid => if Similar.similar id bid then expected_carrier_of typ else Option.none,
                        DebugName.unnamed => Option.none,
                    },
                _ => Option.none,
            },
        DebugName.unnamed => Option.none,
    }

/// Narrow, deliberately conservative syntactic carrier-type guesser --
/// see this section's own top doc comment. Returns `Option.none` for
/// any shape not covered below (a nested `App` not a literal/known-
/// constructor/declared-param, an un-annotated bound var, `if`/`match`
/// scrutinees, ...) -- the caller (`resolve_class_call_term`) treats
/// that the same as "no matching instance", failing clean at link time
/// rather than guessing.
#[partial]
def infer_carrier_type (env : List LocalTypeBinding) (ctor_owners : List CtorOwner) (def_types : HashMap String Term) (ctor_field_types : List CtorFieldTypes) (t : Term) : Option Term :=
    // Peels. This reads a CALL'S ARGUMENTS, and placement rule R3
    // (`lang/parser/lower_parse.mo`) keeps wrappers out of a spine's HEAD
    // but deliberately puts one on every argument -- so every arm below
    // was dead for located input and every argument returned
    // `Option.none`, i.e. "no carrier", i.e. "no matching instance".
    //
    // That is how `monad compile cli/src/main.mo` -- the default invocation,
    // debug info being on by default -- died at `no instance found for
    // `Append.append``: `"lit" ++ e` offered no carrier, so nothing chose
    // `instance Append String`, the call kept its class-method name, and
    // `validate_no_unresolved_class_calls` reported it. It also cost two
    // reachable defs (the promoted instance method and its dictionary),
    // since an unresolved call names no `Def` the reachability walk can
    // follow.
    //
    // Worth knowing: the `Term.app` arm below was ADDED to fix exactly
    // this bug once before (see its own comment), and the wrapper made it
    // unreachable, reintroducing it. The type-checker cannot cover for
    // this shape -- that arm's comment says so explicitly.
    match term_peel t {
        // `Literal.if_`'s own two branches are the operand shape the
        // self-hosted test driver's own synthesized summary line
        // ACTUALLY produces (`synth_sum_expr`, codegen/test_driver.mo:
        // `(if test_one then 1 else 0) + (if test_two then 1 else 0)`) --
        // `literal_carrier_type` below only covers bare `num`/`str`
        // literals, so an if-expression operand fell through to `None`
        // (the same "no carrier found" outcome as a genuinely
        // uninformative shape), leaving THIS `HAdd.add` call unresolved
        // and, at codegen, naively dot-to-underscore-renamed into an
        // undefined `@HAdd_add` symbol -- confirmed as a real gap via
        // direct repro (`monad test` on a file with 2+ `#[test]` defs).
        // Recurse into both branches -- a well-typed if's THEN and ELSE
        // share the same type, so either one revealing a carrier is
        // sound and sufficient (mirrors `lang.elaborate`'s own `free_vars`
        // walking all three of an if's subterms).
        Term.lit v =>
            match v {
                Literal.if_ _cond then_ else_ =>
                    match infer_carrier_type env ctor_owners def_types ctor_field_types then_ {
                        Option.some c => Option.some c,
                        Option.none => infer_carrier_type env ctor_owners def_types ctor_field_types else_,
                    },
                _ => literal_carrier_type v,
            },
        Term.var _ dbg =>
            match dbg {
                DebugName.named id =>
                    match lookup_local_type env id {
                        // A local's own DECLARED type is often a fully-
                        // APPLIED type (e.g. `acc : BTreeMap String Json`,
                        // an App chain), not the bare type-constructor
                        // name a class carrier actually is (`BTreeMap`).
                        //
                        // This arm used to collapse that to the bare head,
                        // and had to: `term_matches_carrier` compared an
                        // instance's own bare declared arg structurally,
                        // so a fully-applied carrier NEVER matched a bare
                        // instance arg, and `examples/json.mo`'s
                        // `Map.insert k v acc` (`acc : BTreeMap String
                        // Json`) resolved nothing at all. The applied shape
                        // matches now (the bare-instance-arg-vs-applied-
                        // carrier arm), and collapsing to the head throws
                        // away the only thing that can answer a class's own
                        // PARAMETERS: `instance [BOrd K] Map BTreeMap`'s
                        // `K`/`V` come from `acc`'s `String`/`Json` (via
                        // `method_sig_bindings`), so a bare-head carrier
                        // leaves `[BOrd K]` unresolvable. MEASURED on
                        // `std/src/map_tests.mo`'s `int_map_has_all_keys`
                        // (`Map.lookup k m`, `m : BTreeMap I64 I64`, `k` an
                        // untyped lambda param with nothing to say): carrier
                        // inference contributed only `[<placeholder>;
                        // BTreeMap]`, no binding could be made from the
                        // bare head, and the call died at `no instance
                        // found for `Map.lookup_DICT__T_BTreeMap``.
                        //
                        // The head is still normalized (`carrier_with_
                        // normalized_head`), matching every other branch's
                        // own convention; only the arguments are kept.
                        Option.some typ =>
                            match type_head_name_local typ {
                                Option.some head_name =>
                                    match term_peel typ {
                                        Term.app _ _ => Option.some (carrier_with_normalized_head (show_identifier head_name) typ),
                                        _ => Option.some (carrier_var (show_identifier head_name)),
                                    },
                                // No head name at all. A placeholder (an un-annotated `let`'s binder)
                                // names nothing, so `term_matches_carrier` cannot fail against it and it
                                // matches ANY instance -- which is why every caller DEMOTES it behind a
                                // real carrier rather than dropping it (`demote_uninformative_carriers`;
                                // see `placeholder_carrier`'s own doc comment). It is handed on here
                                // because it is sometimes the only evidence a call has. MEASURED:
                                // refusing it here (answering `Option.none`) turned
                                // `init/src/foldable_tests.mo`'s own
                                // `Foldable.foldr (fn x acc => x + acc) 0 [] == 0` into `no instance
                                // found for `Foldable.foldr`` -- the un-annotated lambda's
                                // placeholder-typed binder is the only carrier candidate the empty `[]`
                                // leaves behind, so with it dropped nothing matched `instance Foldable
                                // List`, and the file STOPPED COMPILING while it was in. Every other
                                // headless shape (`A`, a `Pi`) constrains something and is kept
                                // verbatim.
                                Option.none => Option.some typ,
                            },
                        Option.none =>
                            // Normalized (`bare_ctor_name`) and
                            // qualifier-scoped (`lookup_ctor_owner_for`):
                            // a 0-arg ctor reference is often spelled
                            // qualified (`Map.empty`, `BTreeMap.empty`),
                            // and the owners map keys the bare component
                            // (`empty`) -- which every `empty`/`mk`/`map`
                            // ctor in the corpus shares, so the
                            // qualifier has to break the tie. See
                            // `lookup_ctor_owner_for` for the measured
                            // crash the name-only match caused.
                            match lookup_ctor_owner_for ctor_owners id {
                                Option.some owner => Option.some (carrier_var (show_name_path owner)),
                                // Not a ctor either -- a bare 0-arg
                                // DEF reference. The app arm below
                                // already recovers a computed operand's
                                // carrier from the called def's own
                                // DECLARED return type; a 0-arg def has
                                // no app to key on, so do the same
                                // lookup here. The load-bearing case:
                                // `[]` desugars to
                                // `FromListLiteral.empty`, inside-out
                                // resolution rewrites it to the
                                // promoted `FromListLiteral_List_empty`
                                // (whose own declared type -- the
                                // INSTANCE body's concrete `List A`,
                                // not the class's abstract `L A` -- is
                                // what makes the carrier a real
                                // `List`), and the enclosing
                                // `Foldable.foldr f 0 []` then has no
                                // other List-revealing arg to infer
                                // from.
                                Option.none =>
                                    match lookup_def_type def_types id {
                                        Option.some typ =>
                                            // UNQUANTIFIED first: this
                                            // table's values are
                                            // `elaborate_def`-wrapped
                                            // (`registered_def_type`'s own doc
                                            // comment), and a quantifier has no
                                            // head for `type_head_name_local`
                                            // to read -- so the wrapped value
                                            // answered NO carrier where the
                                            // raw one answered `List`.
                                            //
                                            // MEASURED, and this arm is
                                            // exactly where: the promoted
                                            // `FromListLiteral_List_empty`
                                            // this arm's comment above names
                                            // as its load-bearing case left
                                            // `Foldable.foldr (fn x acc => x +
                                            // acc) 0 []` reporting `no
                                            // instance found for
                                            // `Foldable.foldr``. The bare
                                            // empty-list literal was the
                                            // ONLY casualty -- `([] : List
                                            // I64)`, `List.empty`, a typed
                                            // `let`, `[1, 2, 3]` and bare
                                            // `none` all take other arms --
                                            // which is why the wrap's own
                                            // unit of blame is this HEAD read
                                            // and not the wrap.
                                            //
                                            // The sibling shape is
                                            // `return_type_after_n_args`'s
                                            // own `n < 1` early-out, which
                                            // returns a quantified type
                                            // verbatim; it is UNREACHABLE
                                            // today (every caller passes the
                                            // length of an app spine, and an
                                            // `App` always contributes at
                                            // least one argument), so it is
                                            // left alone rather than changed
                                            // on theory.
                                            match type_head_name_local (strip_foralls typ) {
                                                Option.some carrier_name => Option.some (carrier_var (show_identifier carrier_name)),
                                                Option.none => Option.none,
                                            },
                                        Option.none => Option.none,
                                    },
                            },
                    },
                DebugName.unnamed => Option.none,
            },
        // A constructed value's own `typ_name` names its owning type
        // directly -- more reliable than the `ctor_owners` name lookup
        // above (which only ever applies to a bare `Term.var` reference
        // to a constructor's own NAME, not an already-built
        // `Term.con` value like this one -- confirmed as a real gap via
        // a genuine crash: a call site passing an already-constructed
        // value (e.g. `show_twice mytrue` where `mytrue` reached this
        // point already as a `Term.con`, not a bare var) resolved NO
        // carrier at all and silently skipped dict-arg insertion,
        // producing a real arity-mismatched call and a runtime segfault).
        Term.con c =>
            match c { Con.mk _ typ_name _ _ => Option.some (carrier_var (show_name_path typ_name)) },
        // A COMPUTED operand (a call, not a literal/bare-var/constructor)
        // -- e.g. `I64.to_string x` inside `I64.to_string x ++ y` -- look
        // up the called function's own DECLARED return type. This is the
        // exact shape the self-hosted test driver's own synthesized
        // summary line produces (`codegen/test_driver.mo`), and the
        // root cause of the `Append_append` self-compile bug: previously
        // this fell through to the wildcard below and failed clean
        // rather than resolving. See `DefTypeEntry`'s own doc comment for
        // why this reads the declared type directly rather than relying
        // on `lang.typecheck.infer`'s own (structurally unable, for this
        // shape) type-checker-based resolution.
        Term.app _ _ =>
            match flatten_call_spine t {
                CallSpine.mk head args =>
                    match head {
                        // `(value : T)` -- the parser's identity-lambda
                        // desugaring of an ascription (`ann_lambda_carrier`
                        // above). Checked BEFORE the def/ctor lookups below
                        // because the head here is a lambda, which none of
                        // them can key on: without this the whole argument
                        // reported no carrier, and `std/src/list_tests2.mo`'s
                        // `BEq.beq ([] : List I64) ([] : List I64)` had
                        // nothing to infer `BEq (List A)`'s own `A := I64`
                        // from (both args are ascribed empties).
                        Term.lam ldbg ltyp lbody => ann_lambda_carrier ldbg ltyp lbody,
                        Term.var _ dbg =>
                            match dbg {
                                DebugName.named id =>
                                    match lookup_def_type def_types id {
                                        Option.some typ =>
                                            // Try the callee's own binders
                                            // first: with an argument that
                                            // reveals a carrier, the
                                            // instantiated return type
                                            // (`List I64`) says strictly more
                                            // than its bare head (`List`) --
                                            // see `instantiate_def_carrier`'s
                                            // own section comment. Falling
                                            // back keeps every call whose
                                            // arguments determine nothing on
                                            // today's behavior verbatim.
                                            match instantiate_def_carrier env ctor_owners def_types ctor_field_types typ args {
                                                Option.some carrier => Option.some carrier,
                                                // Nothing to instantiate -- the callee
                                                // has no type variable at all
                                                // (`get_obj : I64 -> IO Obj`) or its
                                                // arguments reveal none -- so its own
                                                // declared return type IS the answer,
                                                // ARGUMENTS AND ALL: the same applied
                                                // shape the local-variable arm above
                                                // returns, and the same one
                                                // `full_return_carrier` documents.
                                                //
                                                // Collapsing it to the bare head (what
                                                // this arm used to do) throws away
                                                // exactly what the callee-signature
                                                // hint channel needs: a parameter
                                                // shape like `M A` binds `M := IO`
                                                // only against an APPLIED `IO Obj`,
                                                // and against a bare `IO` it binds
                                                // nothing, so `concrete_hint` drops
                                                // the whole parameter hint, the
                                                // enclosing lambda's body expectation
                                                // stays the class's abstract `M B`,
                                                // and every class call inside that
                                                // lambda is left unresolved.
                                                //
                                                // MEASURED: `Monad.bind (get_obj 1)
                                                // (fn o => Monad.bind (f o) (fn r =>
                                                // IO.pure r))` reports `no instance
                                                // found for `Monad.bind`` -- while the
                                                // byte-for-byte same call with
                                                // `IO.pure obj` or `IO.io obj` in that
                                                // argument position resolves. The only
                                                // difference is whether the
                                                // argument's carrier came back applied.
                                                Option.none =>
                                                    let ret_typ : Term := return_type_after_n_args typ (List.length args) in
                                                    match type_head_name_local ret_typ {
                                                        Option.some carrier_name => Option.some (carrier_with_normalized_head (show_identifier carrier_name) ret_typ),
                                                        Option.none => Option.none,
                                                    },
                                            },
                                        // The head isn't a def -- it may be
                                        // a CONSTRUCTOR application
                                        // (`some 42`, `Option.some 42`):
                                        // the ctor's owning inductive IS the
                                        // carrier (`Option`). Both spellings
                                        // normalize via `bare_ctor_name`.
                                        // This is the bare-ctor-in-argument-
                                        // position case: an annotated local
                                        // (`let o : Option I64 := ...`) and
                                        // a `List` literal both already
                                        // resolved, only a bare ctor
                                        // application fell through.
                                        //
                                        // The carrier is the ctor's own
                                        // APPLIED owner (`Option I64`), not
                                        // the bare one, whenever the field
                                        // types can be bound from the
                                        // arguments -- see
                                        // `ctor_app_carrier`'s own doc
                                        // comment for the measured gap the
                                        // bare owner leaves.
                                        Option.none =>
                                            match lookup_ctor_owner_for ctor_owners id {
                                                Option.some owner =>
                                                    Option.some (ctor_app_carrier env ctor_owners def_types ctor_field_types (bare_ctor_name id) owner args),
                                                // Not a def and not a ctor -- so the
                                                // head is a LOCAL: a lambda
                                                // parameter or a `let`-bound
                                                // variable whose declared type
                                                // is in `env`. Its return type
                                                // after `args` is the callee's
                                                // own answer, exactly as for the
                                                // def arm above, and it must be
                                                // kept APPLIED for the same
                                                // reason that arm's fallback
                                                // keeps it applied.
                                                //
                                                // MEASURED (2026-09-21) on
                                                // `std/src/concurrent/combine.mo`'s
                                                // `scoped (f : Scope -> IO A)`:
                                                // the inner `Monad.bind (f s)
                                                // (fn r => ...)` reported `no
                                                // instance found for `Monad.bind``.
                                                // `f s`'s head is the def's own
                                                // parameter, so it is in NEITHER
                                                // `def_types` nor `ctor_owners`,
                                                // and this arm returned
                                                // `Option.none` for the whole
                                                // argument -- leaving the enclosing
                                                // `bind` with no argument-derived
                                                // carrier to resolve `IO` from. The
                                                // other two binds in the same def
                                                // (`scope_new`, `scope_drop s`)
                                                // are named defs and always had
                                                // one, which is why only this
                                                // shape fails and why the
                                                // do-block spelling and the
                                                // hand-written nest fail
                                                // identically.
                                                Option.none =>
                                                    match lookup_local_type env id {
                                                        Option.some local_typ =>
                                                            let ret_typ : Term := return_type_after_n_args local_typ (List.length args) in
                                                            match type_head_name_local ret_typ {
                                                                Option.some head_name => Option.some (carrier_with_normalized_head (show_identifier head_name) ret_typ),
                                                                Option.none => Option.none,
                                                            },
                                                        Option.none => Option.none,
                                                    },
                                            },
                                    },
                                DebugName.unnamed => Option.none,
                            },
                        _ => Option.none,
                    },
            },
        _ => Option.none,
    }

#[partial]
def literal_carrier_type (v : Literal) : Option Term :=
    match v {
        Literal.num _ suffix => Option.some (carrier_var (numsuffix_carrier_name suffix)),
        // A FLOAT literal's carrier comes from its suffix exactly as an
        // integer's does. This arm was missing until the F64 backend
        // landed, and the consequence was the class default: measured on
        // `let s : F64 := 0.1 + 0.2 in ...` and `(5.0 * 2.0) + 0.5 ==
        // 10.5`, both of which resolved `Add`/`BEq` to `I64` and
        // reported "type mismatch: `F64` vs. `I64`". Nothing could have
        // depended on the old outcome -- a float literal in a class-call
        // position was an error before this, not a resolution -- and it
        // only ever changes the carrier of an expression whose own
        // literal says `F32`/`F64` outright. The suffix is read rather
        // than assumed `f64`, so an `F32` literal keeps its own answer.
        Literal.flt _ suffix => Option.some (carrier_var (numsuffix_carrier_name suffix)),
        Literal.str _ => Option.some (carrier_var "String"),
        _ => Option.none,
    }

/// The names an instance's own `args` may match ANYTHING against --
/// both explicit `{A : Type}` binders (`implicit_params`) AND
/// constraint-only binders (`[Add A]` on `instance [Add A] HAdd A A A`,
/// which has no `implicit_params` entry for its own `A` at all).
///
/// A THIRD source reaches `implicit_params` by the time an instance list
/// is matched against: the unquantified type variables of the instance's
/// own args, recovered by `refine_instance_wildcards` -- see the section
/// comment below.
#[partial]
def instance_wildcard_names (ins : Instance) : List Identifier :=
    match ins {
        Instance.mk _ _ constraints _ _ implicit_params _ =>
            List.append (param_names implicit_params) (constraint_vars constraints),
    }

// ─── Unquantified instance type variables ───────────────────────────
//
// `instance Monad (Protocol I I)` (`examples/indexed_monads.mo`) and
// `instance Monad (State S)` (`examples/state_monad.mo`) write a type
// variable in their own args WITHOUT declaring it: no `{I : Type}`
// binder and no `[C I]` constraint, so `implicit_params` and
// `constraints` are both empty and `instance_wildcard_names` names
// nothing at all.
//
// The Rust reference resolves such an instance by SUBSTITUTION -- its
// args are patterns, and a bare name in one is a pattern variable, so
// `Monad (State S)` matches the `State I64` carrier and binds `S :=
// I64`. That is the language's behavior, not a host quirk: both example
// files run their tests on the Rust runner today.
// `term_matches_carrier` instead asks whether the name is in
// `instance_wildcard_names`, and with an empty set the leaf falls to
// `Similar.similar S I64` and fails, leaving the call unresolved
// (`no instance found for `Monad.pure``).
//
// So the unbound names of an instance's args are added to its
// `implicit_params`, which is exactly what they are. The filter matters
// as much as the recovery: `instance Json.Deserializer Bool`,
// `instance BEq (BTreeMap String Json)` and `instance Show Json.Number`
// name real types in the same position, and treating one of those as a
// variable would make its instance match ANY carrier -- a silent
// dispatch to the wrong dictionary, not a resolution failure. A name is
// kept only when it is not the tail of any type the program declares.
//
// Filtering by TAIL (`last_segment_of`) rather than by the whole
// spelling, because the two sides are spelled differently in general:
// a decl's own name can be qualified (`json::Number`, the module-
// qualified spelling `qualify.mo` mints) while a reference to it is
// written `Json.Number` or bare, and `Similar.similar` does not see
// through a qualifier.
//
// Fail-closed by construction: a name this pass cannot prove is a
// variable leaves its instance exactly as concrete as it was before, so
// no instance that resolves today resolves differently.
//
// A QUALIFIED name is never a variable, whatever the `known` set says --
// see `filter_unknown_types`. Without that rule `instance Copy Cubical.I`
// is recovered as a wildcard (a cubical primitive is a `def`, and
// `declared_type_names` lists only inductives/structs/classes), which cost
// the interval its `Copy` instance and with it every cubical combinator that
// applies two paths at the same dimension.

/// Every type name the program's own decls introduce, as tail segments --
/// the set `filter_unknown_types` rules an instance arg's names against.
/// Classes count: a class name is a real name in this position too, and
/// keeping one out of the variable set is the fail-closed direction.
#[partial]
def declared_type_names (decl_list : List Decl) : List Identifier :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest => List.append (decl_type_names d) (declared_type_names rest),
    }

#[partial]
def decl_type_names (d : Decl) : List Identifier :=
    match d {
        Decl.inductive_d i => match i { Inductive.mk nm _p _t _c _a _v => List.cons (last_segment nm) List.empty },
        Decl.struct_d s => match s { Struct.mk nm _f _a _v => List.cons nm List.empty },
        Decl.class_d c => List.cons c.name List.empty,
        _ => List.empty,
    }

/// The names an instance's own args mention as types: each arg's own
/// bare name when the whole arg IS a name (`A` in `instance Foo A`), plus
/// every name in an application's argument position inside it
/// (`Protocol I I` -> `I`, `BTreeMap K V` -> `K`, `V`). The head of an
/// application is NOT collected -- it names the type being applied, which
/// `declared_type_names` already accounts for.
#[partial]
def instance_arg_free_names (args : List Term) : List Identifier :=
    match args {
        List.empty => List.empty,
        List.cons a rest =>
            List.append (bare_type_var_name a) (List.append (collect_app_arg_names a) (instance_arg_free_names rest)),
    }

/// `ids` minus every name whose tail segment is one of `known`'s, and minus
/// every QUALIFIED name -- see the section comment above.
///
/// The spelling is the discriminator between the two meanings a name can
/// have here: a type VARIABLE is always a bare identifier (`I` in `instance
/// Monad (Protocol I I)`), while a qualified reference (`Cubical.I`,
/// `Toml.Value`, `json::Number`) can only name something that exists. Treating
/// a qualified name as a variable is what made `instance Copy Cubical.I`
/// unusable: `Cubical.I` is a `#[cubical "interval"] def`, which
/// `declared_type_names` does not know (it lists inductives, structs and
/// classes), so the name was recovered as a wildcard, the instance stopped
/// being fully concrete, `keep_admissible` (`lang/typecheck/copy_class.mo`)
/// dropped it, and a dimension used twice stayed affine (measured 2026-11-02).
///
/// The alternative -- teaching `decl_type_names` about cubical defs -- is
/// REJECTED: that set is compared by TAIL, so registering `I` would stop every
/// bare `I` in an instance arg from being a variable and break dispatch for the
/// whole `instance Monad (Protocol I I)` family.
#[partial]
def filter_unknown_types (ids : List Identifier) (known : List Identifier) : List Identifier :=
    match ids {
        List.empty => List.empty,
        List.cons hd rest =>
            if identifier_is_qualified hd || tail_member hd known
            then filter_unknown_types rest known
            else List.cons hd (filter_unknown_types rest known),
    }

/// Does `id` name something qualified -- a dotted path (`Cubical.I`,
/// `Toml.Value`) or a `::` path (`json::Number`)? Such a spelling is a
/// reference, never a bindable type variable.
def identifier_is_qualified (id : Identifier) : Bool :=
    let s : String := show_identifier id in
    String.contains s "." || String.contains s "::"

#[partial]
def tail_member (id : Identifier) (known : List Identifier) : Bool :=
    match known {
        List.empty => false,
        List.cons k rest =>
            if String.beq (identifier_tail id) (identifier_tail k)
            then true
            else tail_member id rest,
    }

/// Index AFTER the last `::` in `s`, or -1 when none -- a qualified
/// name reaches this file as ONE segment (`method_suffix_of` splits
/// on `.` only).
#[partial]
def last_colon_colon_index (s : String) (i : I64) (found : I64) : I64 :=
    if i + 1 < String.length s then
        match String.get s i {
            Option.some b =>
                if U8.beq b 58u8 then
                    match String.get s (i + 1) {
                        Option.some b2 => if U8.beq b2 58u8 then last_colon_colon_index s (i + 1) (i + 1) else last_colon_colon_index s (i + 1) found,
                        Option.none => last_colon_colon_index s (i + 1) found,
                    }
                else last_colon_colon_index s (i + 1) found,
            Option.none => found,
        }
    else found

/// A name's last dotted/colon-separated component (`Json.Number` ->
/// `Number`, `json::Number` -> `Number`), through the same splitting
/// `last_segment_of` already does for a decl's own name-path, plus a
/// `::` strip -- without it, `refine_instance_wildcards` compares a
/// bare instance arg (`I64`) against qualified declared types
/// (`prelude::I64`) and classes every concrete arg as a wildcard.
/// Also read by `lang.typecheck.infer`'s `inductive_bare_name`, which
/// faces the same bare-vs-qualified split for type heads it
/// synthesizes.
#[partial]
pub def identifier_tail (id : Identifier) : String :=
    let seg : String := show_identifier (last_segment_of (List.cons id List.empty)) in
    let idx : I64 := last_colon_colon_index seg 0 (0 - 1) in
    if idx < 0 then seg else String.drop (idx + 1) seg

/// One `implicit_params` entry per recovered name -- `{A : Type}`'s own
/// shape (`params_for_names`, `lang/parser.mo`), so everything that reads
/// `implicit_params` sees the same thing it would have seen had the
/// instance spelled its binders out.
#[partial]
def params_of_ids (ids : List Identifier) : List Param :=
    match ids {
        List.empty => List.empty,
        List.cons id rest =>
            List.cons (Param.mk id (Term.sort (SortLevel.concrete 1)) Multiplicity.many Option.none List.empty) (params_of_ids rest),
    }

#[partial]
def add_unquantified_instance_vars (known_types : List Identifier) (ins : Instance) : Instance :=
    match ins {
        Instance.mk nm cls constraints args vis implicit_params defs =>
            let extra := params_of_ids (filter_unknown_types (instance_arg_free_names args) known_types) in
            Instance.mk nm cls constraints args vis (List.append implicit_params extra) defs,
    }

#[partial]
def refine_instance_wildcards (known_types : List Identifier) (instances : List Instance) : List Instance :=
    match instances {
        List.empty => List.empty,
        List.cons ins rest =>
            List.cons (add_unquantified_instance_vars known_types ins) (refine_instance_wildcards known_types rest),
    }

#[partial]
def param_names (params : List Param) : List Identifier :=
    match params {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                mk pname _ _ _ _ => List.cons pname (param_names rest),
            },
    }

#[partial]
def constraint_vars (constraints : List TypeConstraint) : List Identifier :=
    match constraints {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                TypeConstraint.mk _ vars => List.append vars (constraint_vars rest),
            },
    }

#[partial]
def id_in_list (id : Identifier) (ids : List Identifier) : Bool :=
    match ids {
        List.empty => false,
        List.cons hd rest => if Similar.similar hd id then true else id_in_list id rest,
    }

/// Whether `t` is one of the class's own type parameters -- the
/// match-anything leaves `term_matches_carrier` is built around. Used to
/// decide whether an APPLIED instance arg stands for its head alone
/// (`Show (List A)`: `A` is the class's parameter, so the arg constrains
/// nothing), as opposed to a genuinely concrete one (`Show (Option I64)`,
/// whose `I64` must not be waved through).
#[partial]
def term_is_wildcard (wildcard_names : List Identifier) (t : Term) : Bool :=
    match term_peel t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => id_in_list id wildcard_names,
                DebugName.unnamed => false,
            },
        _ => false,
    }

/// Qualifier-tolerant identifier equality for instance-carrier
/// matching: the instance's declared arg gets rewritten to its
/// module-qualified spelling (`I64` -> `prelude::I64`) while a carrier
/// taken from a def `typ` stays bare (`typ`s are deliberately never
/// rewritten -- `resolve_open_alias_decl`'s policy), so a strict
/// compare fails on every cross-module instance. Same shape as
/// `class_name_eq`: exact first, then tolerate a qualifier on either
/// side (via the no-allocation `string_matches_bare` -- this runs per
/// instance-carrier comparison); two DIFFERENT qualified spellings
/// stay unequal.
def carrier_id_eq (a : Identifier) (b : Identifier) : Bool :=
    let ra := show_identifier a in
    let rb := show_identifier b in
    if String.beq ra rb then true
    else if string_matches_bare ra rb then true
    else string_matches_bare rb ra

/// Structural match between one instance-declared type arg and a
/// concrete carrier, treating any leaf `Var` in `wildcard_names` as a
/// match-anything hole. Handles nested shapes (`Append (List A)`'s own
/// `App (Var "List") (Var "A")` against a carrier `App (Var "List")
/// (Var "I64")`) via ordinary structural recursion.
#[partial]
def term_matches_carrier (wildcard_names : List Identifier) (ins_term : Term) (carrier : Term) : Bool :=
    // Peels BOTH sides. The instance side is R1-bare by construction
    // (`Instance.args` lowers through `lower_parse_term_bare`), but the
    // CARRIER is not always: `class_default_carrier` takes it from a class
    // parameter's `default`, and a param default lowers as a VALUE
    // (`lower_parse_opt` -> `lower_parse_term`), so it is located.
    //
    // Unpeeled, a located carrier fell to the `_ => false` arms below and
    // matched nothing. That broke `class FromListLiteral (L : Type := List)`
    // (`init/prelude.mo`) -- i.e. EVERY list literal and `Map.empty`, since
    // those desugar to `FromListLiteral.cons`/`.empty` and have no argument
    // to infer a carrier from, so the class default is the only source.
    // Surfaced as `no instance found for `FromListLiteral.empty`` the moment
    // located terms reached every path.
    //
    // Peeling at entry also covers the `Term.app` recursion below, whose
    // sub-terms can be wrapped on the carrier side for the same reason.
    match term_peel ins_term {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id =>
                    if id_in_list id wildcard_names
                    then true
                    else match term_peel carrier {
                        Term.var _ cdbg =>
                            match cdbg {
                                DebugName.named cid => carrier_id_eq id cid,
                                DebugName.unnamed => false,
                            },
                        // An APPLIED carrier against a BARE instance arg
                        // -- `instance FromListLiteral List` (the head
                        // alone, as `lower_parse_term_bare` lowers it)
                        // meeting the `List (List U8)` `List.flatten`
                        // returns. The instance's arg names the head and
                        // says nothing about the parameters (those are
                        // the class's own wildcards, checked at the top
                        // of this arm), so asking the same question one
                        // level down is exactly right: match the head,
                        // ignore what the carrier applies it to. Without
                        // this arm a bare-head instance can only ever
                        // match a bare-head carrier, so `Show`/`BEq`/
                        // `FromListLiteral` on any APPLIED type report
                        // `no instance found` however concrete the
                        // carrier is (live: `std/src/sha256.mo`'s
                        // `List.flatten [Sha256.unpack_word a, ...]`).
                        Term.app chead _ => term_matches_carrier wildcard_names ins_term chead,
                        _ => false,
                    },
                DebugName.unnamed => false,
            },
        Term.app _ _ =>
            match term_peel carrier {
                Term.app _ _ => spine_matches wildcard_names (flatten_call_spine ins_term) (flatten_call_spine carrier),
                // A BARE carrier against an APPLIED instance arg -- the
                // mirror of the arm above, and the shape the carrier
                // guesser actually produces: `infer_carrier_type`
                // deliberately normalizes to the bare HEAD
                // (`type_head_name_local`, `List I64` -> `List`), because
                // that is all the call site's own arguments reveal. So
                // `instance [Show A] Show (List A)` never matched the
                // carrier of `Show.show [42]`, and every class method on a
                // list literal reported `no instance found` however
                // concrete the list was. The instance arg's own parameters
                // are its class's wildcards (`A` here), which constrain
                // nothing the carrier could answer, so the arg stands for
                // its head alone -- exactly the arm above, one level in.
                // A CONCRETE applied arg (`Show (Option I64)`) is NOT a
                // wildcard and must keep failing here: the bare carrier
                // says nothing about its element type.
                _ =>
                    all_args_are_wildcards wildcard_names (spine_args (flatten_call_spine ins_term))
                        && term_matches_carrier wildcard_names (spine_head (flatten_call_spine ins_term)) carrier,
            },
        _ => Similar.similar ins_term carrier,
    }

/// The carrier answers the class's FIRST parameter, so only the first
/// arg is compared. The rest are determined by it: `instance MonadState
/// (State I64) I64` fixes `S` once `M` is known, and `HAdd A A A`'s later
/// `A`s are the same wildcard.
#[partial]
def instance_args_match_carrier (ins : Instance) (carrier : Term) : Bool :=
    match ins.args {
        List.empty => false,
        List.cons first _ => term_matches_carrier (instance_wildcard_names ins) first carrier,
    }

#[partial]
def instance_is_fully_concrete (ins : Instance) : Bool :=
    match ins {
        Instance.mk _ _ _ args _ _ _ =>
            let wildcards := instance_wildcard_names ins in
            not (any_arg_is_wildcard wildcards args),
    }

#[partial]
def any_arg_is_wildcard (wildcards : List Identifier) (args : List Term) : Bool :=
    match args {
        List.empty => false,
        List.cons a rest =>
            (term_contains_wildcard wildcards a) || any_arg_is_wildcard wildcards rest,
    }

#[partial]
def term_contains_wildcard (wildcards : List Identifier) (t : Term) : Bool :=
    match t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => id_in_list id wildcards,
                DebugName.unnamed => false,
            },
        Term.app f a => term_contains_wildcard wildcards f || term_contains_wildcard wildcards a,
        _ => false,
    }

/// The type-variable bindings a MATCHED instance's own head implies for
/// the call site: walk the instance's declared args against the carrier
/// the call resolved with, recording every position where the instance's
/// arg is one of its own class's wildcards (`instance_wildcard_names` --
/// `A` in `instance [Show A] Show (List A)`) and the carrier has a
/// concrete subterm there (`List I64` binds `A := I64`).
///
/// This is the piece `resolve_dict_arg`'s own doc comment says was
/// missing: the instance's constraint (`[Show A]`) names its WILDCARD,
/// and with no binding the only carrier that resolution had was the
/// whole call-site carrier (`List I64`), which matches the very instance
/// being expanded (`Show (List A)`) -- so the element dict came back as
/// the instance's OWN dictionary (`__Dict_Show_List_A`, a self-
/// reference) and was applied to each element instead of the element
/// instance's (`__Dict_Show_I64`).
///
/// Every arg is walked against the SAME carrier: a multi-param class's
/// instance (`instance [Add A] HAdd A A A`) names its wildcard in several
/// positions, all of which the one carrier answers, and a concrete later
/// arg (`I64` in `MonadState (State I64) I64`) binds nothing.
#[partial]
def carrier_bindings (wildcards : List Identifier) (ins_args : List Term) (carrier : Term) : List (Pair Identifier Term) :=
    match ins_args {
        List.empty => List.empty,
        List.cons a rest =>
            bind_term_vars wildcards a carrier (carrier_bindings wildcards rest carrier),
    }

/// Record `wildcards`-named leaves of an instance's declared arg `shape`
/// against the concrete `actual` carrier subterm at that position.
/// Structural, mirroring `term_matches_carrier`'s own walk: a bare
/// wildcard leaf binds the whole `actual` subterm, an applied shape
/// descends into the matching applied carrier (so
/// `(List A)` against `List I64` binds `A := I64`), and anything else
/// records nothing -- a non-wildcard leaf (`List` in `instance
/// FromListLiteral List`) constrains no variable of its own.
///
/// An applied shape pairs with the applied `actual` through
/// `head_carrier`/`shape_arg_carriers`. Pairing from the OUTSIDE instead
/// (what this arm used to do, one `Term.app` level per recursion) bound
/// `M := I64` for `StateT S M` against `StateT I64 Id I64`: `[Monad M]`
/// then resolved its dictionary at `I64`, where only prelude's
/// wildcard-headed bridge (`instance {I : Type} [IndexedMonad M] Monad
/// (M I I)`) matches, so the promoted method got the bridge's dictionary
/// and the closure died on entry (`transformers_tests.mo`, driver exited
/// -1).
#[partial]
def bind_term_vars (wildcards : List Identifier) (shape : Term) (actual : Term) (bindings : List (Pair Identifier Term)) : List (Pair Identifier Term) :=
    match term_peel shape {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id =>
                    if id_in_list id wildcards
                    then List.cons (Pair.pair id actual) bindings
                    else bindings,
                DebugName.unnamed => bindings,
            },
        Term.app _ _ =>
            match term_peel actual {
                Term.app _ _ =>
                    match flatten_call_spine (term_peel shape) {
                        CallSpine.mk shead sargs =>
                            match flatten_call_spine (term_peel actual) {
                                CallSpine.mk ahead aargs =>
                                    let via_head := bind_term_vars wildcards shead (head_carrier wildcards shead ahead sargs aargs) bindings in
                                    bind_spine_args wildcards sargs (shape_arg_carriers wildcards shead sargs aargs) via_head,
                            },
                    },
                _ => bindings,
            },
        _ => bindings,
    }

/// The subterm a shape's spine HEAD stands for. A hole head names a type
/// CONSTRUCTOR -- `M A` against `StateT I64 Id I64` means `M` is a unary
/// constructor, i.e. the carrier's head already applied to the params the
/// shape's own arg doesn't name (`M := StateT I64 Id`) -- so a hole head
/// takes the carrier's LEADING args and its args pair with the TRAILING
/// ones (`shape_arg_carriers`). A head naming the carrier outright
/// (`StateT S M`) denotes no parameters of its own and takes none: its
/// args pair with the carrier's LEADING ones, `args_prefix_match`'s walk.
/// Equal arities coincide, so only a partial application can tell them
/// apart. A hole head with MORE args than the carrier binds the whole
/// carrier and no arg -- a case the corpus's one hole-headed instance
/// (`prelude`'s `M I I` bridge) cannot reach.
#[partial]
def head_carrier (wildcards : List Identifier) (shead : Term) (ahead : Term) (sargs : List Term) (aargs : List Term) : Term :=
    if term_is_wildcard wildcards shead
    then rebuild_call ahead (args_first (I64.sub (List.length aargs) (List.length sargs)) aargs)
    else ahead

/// Which of the carrier's args the shape's own args pair with -- see
/// `head_carrier`.
#[partial]
def shape_arg_carriers (wildcards : List Identifier) (shead : Term) (sargs : List Term) (aargs : List Term) : List Term :=
    if term_is_wildcard wildcards shead
    then args_beyond (I64.sub (List.length aargs) (List.length sargs)) aargs
    else aargs

/// `args` from the left, keeping the leading `n`.
#[partial]
def args_first (n : I64) (args : List Term) : List Term :=
    match args {
        List.empty => List.empty,
        List.cons a rest => if I64.beq n 0 then List.empty else List.cons a (args_first (n - 1) rest),
    }

/// `bind_term_vars`' own argument pairing: the shape's args against the
/// actual's, first to first (`args_prefix_match`'s walk, binding what it
/// tests), stopping at whichever list ends first.
#[partial]
def bind_spine_args (wildcards : List Identifier) (sargs : List Term) (aargs : List Term) (bindings : List (Pair Identifier Term)) : List (Pair Identifier Term) :=
    match sargs {
        List.empty => bindings,
        List.cons s srest =>
            match aargs {
                List.empty => bindings,
                List.cons a arest => bind_spine_args wildcards srest arest (bind_term_vars wildcards s a bindings),
            },
    }

/// `args` without its leading `n` -- the carrier's args a hole-headed
/// shape's own args pair with.
#[partial]
def args_beyond (n : I64) (args : List Term) : List Term :=
    match args {
        List.empty => List.empty,
        List.cons _ rest => if I64.beq n 0 then args else args_beyond (n - 1) rest,
    }

/// What `id` was bound to by `carrier_bindings`, if anything.
#[partial]
def lookup_binding (bindings : List (Pair Identifier Term)) (id : Identifier) : Option Term :=
    match bindings {
        List.empty => Option.none,
        List.cons b rest =>
            match b {
                Pair.pair bid bterm =>
                    if Similar.similar bid id
                    then Option.some bterm
                    else lookup_binding rest id,
            },
    }

/// The carrier a single constraint's own type VARIABLE is bound to by
/// the matched instance's head -- `[Show A]` with `A := I64`. `Option.
/// none` when no variable this constraint names was bound (the `Map`
/// case: `instance [BOrd K] Map BTreeMap`'s `K` comes from the method's
/// own signature, not from the instance's args), which leaves the caller
/// on the pre-existing whole-carrier order.
#[partial]
def bound_constraint_carrier (bindings : List (Pair Identifier Term)) (vars : List Identifier) : Option Term :=
    match vars {
        List.empty => Option.none,
        List.cons v rest =>
            match lookup_binding bindings v {
                Option.some t => Option.some t,
                Option.none => bound_constraint_carrier bindings rest,
            },
    }

/// The carrier candidate list a constraint resolves its dict against:
/// the bound variable's own concrete type FIRST (that is what the
/// constraint is actually about), then the whole call-site carrier
/// (the pre-existing behavior, kept as the fallback so an instance whose
/// binding doesn't itself have the constrained instance still resolves
/// exactly as it used to).
#[partial]
def constraint_carriers (bindings : List (Pair Identifier Term)) (vars : List Identifier) (carrier : Term) : List Term :=
    match bound_constraint_carrier bindings vars {
        Option.some bound => List.cons bound (List.cons carrier List.empty),
        Option.none => List.cons carrier List.empty,
    }

/// A bare type variable that IS one of the constraint's own variables --
/// the constraint's `M` itself, never solved at the call site. Such a
/// candidate is not a carrier at all: it is the question, not an answer,
/// and any instance matching it is a catch-all. See `resolve_dict_arg`'s
/// own doc comment for the measured failure this guards.
def carrier_is_constraint_var (t : Term) (vars : List Identifier) : Bool :=
    match term_peel t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => id_in_list id vars,
                DebugName.unnamed => false,
            },
        _ => false,
    }

// ─── Callee-signature instantiation ─────────────────────────────────
//
// `infer_carrier_type`'s `Term.app` arm reduces the called def's own
// DECLARED return type to its bare HEAD (`return_type_after_n_args`
// then `type_head_name_local`) -- all a call site's arguments were
// assumed to be able to justify. That is enough to PICK an instance but
// not enough to say what the instance's own type parameters are: a list
// literal desugars to `FromListLiteral.cons`, whose promoted declared
// type `A -> List A -> List A` reveals `List` and drops the element type
// entirely, so `Show.show [1, 2, 3]` matched `instance [Show A] Show
// (List A)` and then had no `A` to resolve the instance's own `[Show A]`
// dictionary against (see `carrier_bindings`' own doc comment) -- the
// self-referential `__Dict_Show_List_A` applied to each element.
//
// The fix is to instantiate the callee's own binders against the
// carriers its ARGUMENTS reveal, exactly as a type checker would:
// `FromListLiteral.cons`'s `A` meets the literal `1`'s own carrier
// `I64`, and the applied return type becomes `List I64` -- precise
// enough both to match and to bind (`carrier_bindings (List I64)`
// against `(List A)` is what turns `[Show A]` into `__Dict_Show_I64`).
//
// Deliberately conservative in three ways, each of which leaves the
// pre-existing bare-head behavior completely untouched:
//
//   * only quantifier-bound names are bindable (`collect_forall_names`), so
//     a monomorphic def's declared type (`I64.add`'s) records nothing
//     and this path is skipped for it;
//   * nothing bound at all (`List.empty` bindings) means `Option.none`,
//     and the caller falls back to today's head reduction verbatim;
//   * an argument whose own carrier is `Option.none` records nothing
//     for its position, so an under-determined call resolves as before.
//
// An APPLIED carrier is a strictly better answer than a bare head
// wherever both are available -- `term_matches_carrier` accepts either
// shape against an applied instance arg (its bare-head mirror arm) --
// so the only dispatches that can move are ones that were resolving
// with a carrier that said strictly less.

/// The names a declared type's own leading quantifier binders introduce --
/// exactly the set `bind_params_against_args` may bind. `wrap_forall`
/// (`lang/elaborate.mo`) puts every free type variable at the FRONT, so
/// this only ever needs to walk binders, but it keeps walking defensively
/// rather than assuming.
///
/// A LEVEL binder is skipped: `wrap_level_forall` (`lang/elaborate.mo`)
/// binds one per free level variable in the SAME chain, and a level
/// variable is not a type variable -- binding `u` against a call
/// argument's carrier would hand a universe level to a term-level
/// unifier. This is the third of the three sites that open a binder
/// chain and must tell the two apart, alongside
/// `forall_chain_binder_names` (`lang/module.mo`) and `sig_tvars_go`
/// (`lang/typecheck/infer.mo`).
#[partial]
def collect_forall_names (typ : Term) : List Identifier :=
    match term_peel typ {
        // Three-way. `explicit` (an ordinary arrow) is a NEW case here: it
        // used to reach the catch-all, and it must keep doing so -- an
        // arrow names no bindable type variable, and descending into it
        // would collect names from a function's domain that this never
        // used to see.
        Term.pi b _dom body =>
            if binder_is_explicit b
            then List.empty
            else if binder_is_level b
            then collect_forall_names body
            else match binder_name b {
                DebugName.named id => List.cons id (collect_forall_names body),
                DebugName.unnamed => collect_forall_names body,
            },
        _ => List.empty,
    }

/// The names a declared type with NO quantifier binder at all still leaves
/// standing for its own parameters -- the mirror `collect_forall_names`
/// needs for the one shape `elaborate_def` (`lang/elaborate.mo`) never
/// runs on: a promoted INSTANCE METHOD.
///
/// `instance FromListLiteral List { def cons (a : A) (l : List A) : List A }`
/// registers `FromListLiteral_List_cons` with the type `A -> List A -> List A`
/// (`promote_methods` copies the instance method's own `Def` verbatim), and
/// `A` is bound by the instance HEAD, not by the def -- so no quantifier is ever
/// added and `collect_forall_names` correctly reports that the def's own
/// type binds nothing. Left at that, the ONE call shape whose whole point
/// is the element type -- `[42]`, `[1, 2, 3]` -- is exactly the one that
/// never gets instantiated: its carrier stays the bare head `List`, the
/// `Show (List A)` instance matches, and its `[Show A]` dictionary has no
/// `A` to resolve against.
///
/// Both halves of the set are load-bearing, and each rules out a real
/// misbinding rather than a hypothetical one:
///
///   * a name must appear as a STANDALONE parameter type (`A` in
///     `A -> List A -> List A`) -- the position a caller's own argument
///     determines directly. A name that only ever appears inside an
///     application (`I64` in `I64.add`'s `I64 -> I64 -> I64`, itself
///     reached here because a concrete type names no free variable either)
///     is a type being NAMED, not a parameter, and binding it would rewrite
///     the return type of every call to that def -- `I64.add x 1` would
///     stop reporting `I64` and start reporting whatever the first
///     argument's own carrier inference said.
///   * a name must ALSO appear as an application's own argument (`A` in
///     `List A`) -- i.e. somewhere a type VARIABLE legitimately stands.
///     Without this, `instance Foo Bar { def m (x : Bar) : Bar }` registers
///     `Bar -> Bar`, whose only name is the very type being dispatched on:
///     binding it would replace a correct carrier with an inferred one.
///
/// No ordinary def is reachable: `collect_def_types` registers every def
/// type `elaborate_def`-wrapped (`registered_def_type`'s own doc comment),
/// so `collect_forall_names` is non-empty for it and this set is never
/// consulted -- `instantiate_def_carrier` only falls back here when that set
/// is empty.
#[partial]
def collect_free_param_names (typ : Term) : List Identifier :=
    keep_ids_present (collect_bare_param_names typ) (collect_app_arg_names typ)

/// Names standing alone as a Pi chain's own parameter types -- see
/// `collect_free_param_names`.
#[partial]
def collect_bare_param_names (typ : Term) : List Identifier :=
    match term_peel typ {
        // Merged, and inert on the folded flavour: a quantifier's domain is
        // a `Term.sort`, and `bare_type_var_name` answers `List.empty` for
        // one, so the old arm's "skip the kind, walk the body" is exactly
        // what "append nothing, walk the codomain" does here.
        Term.pi _b ptyp ret => List.append (bare_type_var_name ptyp) (collect_bare_param_names ret),
        _ => List.empty,
    }

/// Every name sitting in an application's own argument position anywhere
/// in a type (`A` in `List A`) -- see `collect_free_param_names`.
#[partial]
def collect_app_arg_names (t : Term) : List Identifier :=
    match term_peel t {
        Term.app f a => List.append (bare_type_var_name a) (List.append (collect_app_arg_names f) (collect_app_arg_names a)),
        Term.lam _ _ body => collect_app_arg_names body,
        // Merged; inert for the same reason as `collect_bare_param_names`
        // above -- a quantifier's domain is a sort and contributes no name.
        Term.pi _b ptyp ret => List.append (collect_app_arg_names ptyp) (collect_app_arg_names ret),
        _ => List.empty,
    }

/// A bare `Term.var` type's own name, if it has one.
#[partial]
def bare_type_var_name (t : Term) : List Identifier :=
    match term_peel t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => List.cons id List.empty,
                DebugName.unnamed => List.empty,
            },
        _ => List.empty,
    }

/// `ids` filtered down to those that also occur in `keep` -- the
/// intersection `collect_free_param_names` needs. (`types.mo`'s own
/// `union_ids`/`id_member` are the union/membership pair; nothing there
/// intersects, and `filter_known` is the difference, not this.)
#[partial]
def keep_ids_present (ids : List Identifier) (keep : List Identifier) : List Identifier :=
    match ids {
        List.cons hd rest =>
            if id_member hd keep
            then List.cons hd (keep_ids_present rest keep)
            else keep_ids_present rest keep,
        List.empty => List.empty,
    }

/// A class's own declared type parameters, as names -- the wildcard set
/// `bind_term_vars`/`concrete_hint` may treat as variables inside that
/// class's own method signatures.
///
/// A class's methods are written in terms of its parameters (`def beq : A
/// -> A -> Bool` for `class [BEq A] BEq A`), so the declaration itself is
/// exactly the set of names in them that stand for a TYPE VARIABLE rather
/// than a type being named -- and it is read off the declaration because
/// shape cannot tell the two apart: `I64 -> I64 -> I64` (`I64.add`) and `A
/// -> A -> Bool` (`BEq.beq`) have the same shape, and a PROMOTED instance
/// method is fully monomorphic -- `number::BEq_I64_beq`, what an infix
/// `==` against an `I64` sibling is rewritten to before this walk even
/// runs (`promote_instance_defs`), has domains that ARE the concrete
/// `I64`, written as a bare name.
///
/// MEASURED, not reasoned: reading the names off the SIGNATURE instead (a
/// union of `collect_bare_param_names`/`collect_app_arg_names`) bound `I64
/// := DefaultValue` while solving `Default.default == 1i64` against the
/// promoted `number::BEq_I64_beq : I64 -> I64 -> Bool`, which turned that
/// call's own first parameter -- concretely `I64` -- into the expected
/// carrier `DefaultValue`: the one carrier no `Default` instance has. (For
/// `A -> A -> Bool` the same union is correct, which is why the class-side
/// branch of the hint channel keeps it; there `A` really is a parameter.)
///
/// An over-inclusive set here is worse than useless, because a name is
/// only ever used to read a sibling argument's carrier into a candidate
/// list the ordinary resolution then tries and rejects on its own
/// (`sig_arg_bindings`, `concrete_hint`): it adds no authority, it just
/// renames the type it was supposed to reveal.
def class_param_names (cls : Class) : List Identifier :=
    param_names cls.params

/// The bare names standing as a Pi chain's own parameter types that ALSO
/// occur somewhere else in the same signature -- as an application's
/// argument, or as the signature's own RESULT type.
///
/// This is the set `class_method_var_names` was missing. A class method's
/// own implicit parameters are not all reachable by "argument applied to a
/// class parameter": `class Foldable (T : Type -> Type) { def foldr (f : A
/// -> B -> B) (z : B) (t : T A) : B }` names its element type `A` only
/// inside `T A` (found), but its ACCUMULATOR type `B` stands bare as the
/// second domain and as the result -- and a name no caller-side walk can
/// attribute to a class parameter is still a type variable.
///
/// MEASURED, not reasoned: with `B` outside the set, `Foldable.foldl (fn
/// acc x => acc + x) 0 [1, 2, 3]` could not solve `B` from the `0`
/// argument (`sig_arg_bindings` refuses to bind a name it does not
/// recognize as a variable), so the lambda's own accumulator binder stayed
/// the leaked signature variable `B`; carrier inference then read `B` off
/// `acc`, `B` matched the prelude's wildcard-headed `instance [HAdd A A A]
/// Add A`, and the generated dictionary self-recursed forever
/// (`HAdd_A_A_A_add (__Dict_Add_A ())`) -- the driver died with `-1` while
/// the Rust evaluator ran the same program fine.
///
/// Both guards rule out a real misbinding, the same way
/// `collect_free_param_names`'s own pair does:
///
///   * the name must stand ALONE as a domain (`z : B`), never merely
///     inside a Pi (`f : A -> B -> B` names `A`/`B` but as the SHAPE of a
///     function argument, not as a parameter a single call argument
///     determines).
///   * it must recur somewhere else in the signature (`B -> B`, `: B`) --
///     so a concrete type a class method merely takes (`def parse (s :
///     String) : A`) stays out: it appears once, as a domain, and names a
///     type rather than a variable.
#[partial]
def collect_recurring_domain_names (typ : Term) : List Identifier :=
    keep_ids_present (collect_bare_param_names typ) (List.append (collect_app_arg_names typ) (bare_type_var_name (final_result_type typ)))

/// The type a Pi chain ultimately returns -- the innermost `ret` of a
/// (possibly quantifier-prefixed) function type. See
/// `collect_recurring_domain_names`.
#[partial]
def final_result_type (typ : Term) : Term :=
    match term_peel typ {
        Term.pi _b _dom ret => final_result_type ret,
        _ => term_peel typ,
    }

/// The variable names of a CLASS's own method signature: the class's
/// declared parameters (`class_param_names`) plus every name standing as
/// an argument to one of them -- the method's own implicit parameters --
/// plus the bare domains `collect_recurring_domain_names` recovers.
///
/// A class parameter can itself be a type-level FUNCTION, and its
/// signature's own Pi binds the arguments applied to it:
/// `class Map (M : (K : Type) -> (V : Type) -> Type := HashMap)` declares
/// `empty : M K V`, so `K` and `V` are variables too -- bound by `M`'s
/// declared Pi, not by the parameter list -- and `instance [BOrd K] Map
/// BTreeMap`'s `[BOrd K]` can only be resolved against the call's carrier
/// (a `BTreeMap I64 String` pins `K := I64`) if this set contains `K`.
///
/// MEASURED, not reasoned: with the class's parameters alone, `let m :
/// BTreeMap I64 String := Map.empty` matched its instance (the expected
/// carrier reached it -- the annotated binding's own channel) and then
/// failed with only `M` bound (`..._DICT_M=BTreeMap,_BTreeMap_I64_String`
/// under a temporary diagnostic), i.e. exactly the `[BOrd K]` dict
/// argument the class-side signature is here to answer for.
///
/// Restricted to names applied to a CLASS PARAMETER deliberately, rather
/// than every name in argument position anywhere (`collect_app_arg_names`,
/// the wider half of `collect_free_param_names`): a class-side signature
/// can also mention a concrete type inside an application (`def bar (x :
/// List I64) : A`), and that `I64` names a TYPE, not a variable. The
/// class param's own Pi is what makes its arguments variables.
#[partial]
def class_method_var_names (cls : Class) (sig : Term) : List Identifier :=
    let params := class_param_names cls in
    union_ids (union_ids params (collect_param_app_arg_names params sig)) (collect_recurring_domain_names sig)

/// Every name standing as an argument to an application whose own head
/// chain bottoms out in one of `params` -- see `class_method_var_names`.
#[partial]
def collect_param_app_arg_names (params : List Identifier) (t : Term) : List Identifier :=
    match term_peel t {
        Term.app f a =>
            let here := if app_head_is_param params f then bare_type_var_name a else List.empty in
            union_ids here (union_ids (collect_param_app_arg_names params f) (collect_param_app_arg_names params a)),
        Term.pi _b p r => union_ids (collect_param_app_arg_names params p) (collect_param_app_arg_names params r),
        Term.lam _ ty body => union_ids (collect_param_app_arg_names params ty) (collect_param_app_arg_names params body),
        _ => List.empty,
    }

/// Does this application head chain bottom out in one of `params`?
#[partial]
def app_head_is_param (params : List Identifier) (t : Term) : Bool :=
    match term_peel t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => id_in_list id params,
                DebugName.unnamed => false,
            },
        Term.app f _ => app_head_is_param params f,
        _ => false,
    }

/// Strip every leading QUANTIFIER -- the shape a signature's own body has to
/// be in before anything can be matched against a carrier (`term_peel` itself
/// only ever peels `Term.ctx`, so a bare `bind_term_vars` on a
/// quantifier-wrapped type would match nothing).
///
/// "Quantifier" means `BinderInfo.binder` or `BinderInfo.level`, the two
/// flavours `Term.forall` used to spell. An EXPLICIT binder stops the walk:
/// it is a real value parameter, and stripping it would make a function type
/// look like its own codomain.
#[partial]
def strip_foralls (typ : Term) : Term :=
    match term_peel typ {
        Term.pi b _dom ret =>
            if binder_is_explicit b then term_peel typ else strip_foralls ret,
        _ => term_peel typ,
    }

/// A class's own declared signature for one of its methods -- `ClassDef.
/// typ` (`M K V` for `Map.empty`, wrapped in the class's own type-param
/// binders by `elaborate_class_def`, `lang/elaborate.mo`). This is the
/// CLASS-SIDE answer to "what shape is this method's carrier", and it
/// says things no call site's arguments can: `Map.empty` has no
/// arguments at all.
def class_method_declared_type (cls : Class) (method_name : Identifier) : Option Term :=
    class_defs_type_of cls.methods method_name

#[partial]
def class_defs_type_of (defs : List ClassDef) (method_name : Identifier) : Option Term :=
    match defs {
        List.empty => Option.none,
        List.cons d rest =>
            match d {
                ClassDef.mk name typ _default =>
                    if Similar.similar name method_name then Option.some typ else class_defs_type_of rest method_name,
            },
    }

/// The applied shapes inside a declared signature that can describe a
/// CARRIER: every Pi domain that is an application, then the return type
/// if it is one. See `method_sig_bindings` on why a bare domain is
/// skipped.
#[partial]
def carrier_shape_candidates (typ : Term) : List Term :=
    match term_peel typ {
        Term.pi _b dom ret =>
            let here := match term_peel dom {
                Term.app _ _ => List.cons dom List.empty,
                _ => List.empty,
            } in
            List.append here (carrier_shape_candidates ret),
        // Merged with the arm above, and inert on the folded flavour: a
        // quantifier's domain is a `Term.sort`, `term_peel` of one is not an
        // application, so `here` is empty and the walk goes straight to the
        // codomain exactly as the old strip arm did.
        Term.app _ _ => List.cons typ List.empty,
        _ => List.empty,
    }

#[partial]
def bind_shape_candidates (names : List Identifier) (shapes : List Term) (carrier : Term) (acc : List (Pair Identifier Term)) : List (Pair Identifier Term) :=
    match shapes {
        List.empty => acc,
        List.cons s rest => bind_shape_candidates names rest carrier (bind_term_vars names s carrier acc),
    }

/// Walk a declared signature's Pi chain in lockstep with a call's own
/// argument list, recording what each parameter's declared SHAPE binds
/// against the carrier that argument reveals: `A -> List A -> List A`
/// against `[42]` records `A := I64` at the first Pi, and stops at the
/// end of the (usually shorter) argument list -- so a def applied to
/// fewer arguments than it declares still instantiates everything the
/// written arguments determine.
///
/// The arguments' carriers come from `infer_carrier_type` itself, which
/// is what makes this mutual: an argument that is itself a call has its
/// own signature instantiated first, so `[[1]]` binds `A := List I64`
/// rather than `List`. The recursion is structural on the argument's own
/// subterm, so it terminates.
#[partial]
def bind_params_against_args (env : List LocalTypeBinding) (ctor_owners : List CtorOwner) (def_types : HashMap String Term) (ctor_field_types : List CtorFieldTypes) (wildcards : List Identifier) (typ : Term) (args : List Term) (bindings : List (Pair Identifier Term)) : List (Pair Identifier Term) :=
    match term_peel typ {
        // A quantifier does not consume an argument, so the guard here is
        // load-bearing: without it the first argument would be bound against
        // a quantified type variable's KIND, and every later argument would
        // be matched to the wrong parameter.
        Term.pi b ptyp ret =>
            if Bool.not (binder_is_explicit b)
            then bind_params_against_args env ctor_owners def_types ctor_field_types wildcards ret args bindings
            else
                match args {
                    List.empty => bindings,
                    List.cons a rest =>
                        let inner := match infer_carrier_type env ctor_owners def_types ctor_field_types a {
                            Option.some actual => bind_term_vars wildcards ptyp actual bindings,
                            Option.none => bindings,
                        } in
                        bind_params_against_args env ctor_owners def_types ctor_field_types wildcards ret rest inner,
                },
        _ => bindings,
    }

/// Substitute a binding list throughout a type -- the same walk
/// `lang.typecheck.name_subst`'s `name_subst_term` does (that module
/// isn't reachable from here: `lang.typecheck.infer` imports THIS file,
/// not the reverse), built on the `term_map_children` this file already
/// imports. A bound name is replaced wholesale with the concrete carrier
/// recorded for it, and everything else is ordinary structural
/// recursion -- including `Term.ctx` wrappers, which `term_map_children`
/// rebuilds. Names are matched by string equality (`lookup_binding`'s
/// `Similar.similar`), the same convention `bind_term_vars` records them
/// with.
#[partial]
def subst_carrier_bindings (bindings : List (Pair Identifier Term)) (t : Term) : Term :=
    match t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id =>
                    match lookup_binding bindings id {
                        Option.some bound => bound,
                        Option.none => t,
                    },
                DebugName.unnamed => t,
            },
        _ => term_map_children (subst_carrier_bindings bindings) t,
    }

/// A called def's declared return type with its own binders instantiated
/// from the call's arguments -- `FromListLiteral.cons` applied to a
/// literal and an empty list yields `List I64`, not `List A`.
///
/// `Option.none` means "this def's arguments determine nothing" (no
/// Forall binders at all, or none of them met a carrier-revealing
/// argument), which is exactly the case the caller's bare-head fallback
/// still handles. Also `Option.none` when the instantiated type's own
/// head isn't a plain name (a `Term.hole`-headed type, say): a carrier
/// nothing can match is worse than the head reduction, which at least
/// says `Option.none` itself and fails clean.
#[partial]
def instantiate_def_carrier (env : List LocalTypeBinding) (ctor_owners : List CtorOwner) (def_types : HashMap String Term) (ctor_field_types : List CtorFieldTypes) (typ : Term) (args : List Term) : Option Term :=
    // The def's binders: its own `Forall` names when it has any (every
    // ordinary def -- `registered_def_type` runs `elaborate_def` over every
    // type `collect_def_types` registers, which is what makes its own doc
    // comment's original claim true), and otherwise the names a promoted
    // instance method's forall-free signature still leaves standing
    // (`collect_free_param_names`'s own doc comment:
    // `FromListLiteral_List_cons`'s `A`). The second set is never consulted
    // for a def that has the first.
    //
    // Which set is consulted DID change for ordinary defs when the wrap
    // landed, deliberately: `collect_free_param_names` answers `List.empty`
    // for a signature whose variables never stand alone as a parameter
    // (`List.filter`'s `(A -> Bool) -> List A -> List A`), so a call whose
    // result was bound to a bare `let` kept the unsolved `List A` as its
    // carrier instead of the element type its arguments reveal. That is the
    // `std/src/list_tests3a.mo` SIGSEGV.
    let binders := collect_forall_names typ in
    let wildcards :=
        match binders {
            List.empty => collect_free_param_names typ,
            List.cons _ _ => binders,
        } in
    let bindings := bind_params_against_args env ctor_owners def_types ctor_field_types wildcards typ args List.empty in
    match bindings {
        List.empty => Option.none,
        List.cons _ _ =>
            let substituted := subst_carrier_bindings bindings (return_type_after_n_args typ (List.length args)) in
            match type_head_name_local substituted {
                Option.some _ => Option.some substituted,
                Option.none => Option.none,
            },
    }

/// The carrier of a CONSTRUCTOR APPLICATION -- `some 42`, `Option.some 42`,
/// `FromListLiteral.cons 1 rest`. The ctor's own declared FIELD TYPES are
/// bound positionally against the call's argument carriers, substituted
/// into the owning inductive's declared type parameters, and applied to
/// the owner: `List.cons 42 rest` answers `List I64`, not `List`.
///
/// Why the bare owner isn't enough: a bare carrier says nothing any
/// class's own parameters can be solved from, and the callee-signature
/// hint channel is ALL-OR-NOTHING (`concrete_hint`) -- so one signature
/// variable that only a constructor's field types could bind drops the
/// ENTIRE hint for the call. `Foldable.foldr (fn x acc => x + acc) 0
/// [1, 2, 3]` is exactly that: `foldr`'s element type `A` is said by the
/// literal's own `cons` field types and by nothing else, the lambda
/// argument gets no expected type, its `x` stays abstract, and `HAdd.add`
/// picks the mutually-recursive generic `instance [Add A] HAdd A A A`
/// (init/src/prelude.mo) whose `__Dict_Add_A` self-recurses --
/// `driver exited -1`, measured on `init/src/foldable_tests.mo` and
/// `init/src/foldable_tests_fold.mo`. MEASURED discriminator: the SAME
/// call with an ascription, `... 0 ([1, 2, 3] : List I64)`, already
/// resolved correctly, via `ann_lambda_carrier`'s own `List I64`; this is
/// that same carrier, recovered from the constructor itself instead of
/// from the ascription.
///
/// Falls back to the bare owner in every case that isn't a clean
/// instantiation (unknown ctor, nothing bound, a parameter left
/// unsubstituted), which is today's answer verbatim -- so no call that
/// resolves today resolves differently.
#[partial]
def ctor_app_carrier (env : List LocalTypeBinding) (ctor_owners : List CtorOwner) (def_types : HashMap String Term) (ctor_field_types : List CtorFieldTypes) (ctor_name : Identifier) (owner : NamePath) (args : List Term) : Term :=
    let fallback : Term := carrier_var (show_name_path owner) in
    // Owner-scoped: the caller already HAS the ctor's owner
    // (`lookup_ctor_owner`), and `mk` names every struct's own
    // constructor -- a name-only lookup here reads a different struct's
    // fields, the same collision `match_arm_env` had.
    match lookup_ctor_field_types_owned ctor_field_types ctor_name (last_segment owner) {
        Option.none => fallback,
        Option.some entry =>
            match entry {
                CtorFieldTypes.mk _ _ owner_params field_types =>
                    match bind_field_types_against_args env ctor_owners def_types ctor_field_types owner_params field_types args List.empty {
                        List.empty => fallback,
                        List.cons b rest =>
                            let bindings : List (Pair Identifier Term) := List.cons b rest in
                            let applied : Term := apply_carrier_params fallback (carrier_params_of bindings owner_params) in
                            // A parameter the arguments never bound (a
                            // phantom one, or a field type mentioning one
                            // at a position no argument reached) leaves the
                            // carrier half-applied: a wildcard wearing a
                            // concrete head, which is the guess this pass
                            // must not make. The bare owner is at least an
                            // answer it already gave.
                            if type_mentions_any owner_params applied
                            then fallback
                            else applied,
                    },
            },
    }

/// The owning inductive's own declared type parameters as a carrier's
/// ARGUMENTS: each parameter's own name, except where the field types
/// bound it to something concrete (`ctor_app_carrier`'s binding list).
/// A `List Identifier`, not a `Term` -- which is why this cannot be
/// `subst_carrier_bindings` (that substitutes inside a type, and a
/// parameter LIST is not one).
#[partial]
def carrier_params_of (bindings : List (Pair Identifier Term)) (owner_params : List Identifier) : List Term :=
    match owner_params {
        List.empty => List.empty,
        List.cons p rest =>
            match lookup_binding bindings p {
                Option.some bound => List.cons bound (carrier_params_of bindings rest),
                Option.none => List.cons (carrier_var (show_identifier p)) (carrier_params_of bindings rest),
            },
    }

/// Bind a constructor's declared FIELD TYPES positionally against a
/// call's own argument carriers: `List.cons`'s `[A, List A]` against
/// `[42, rest]` records `A := I64`. The same walk
/// `bind_params_against_args` does for a def's Pi chain -- which is
/// exactly the shape a constructor's own fields are NOT: they are the
/// inductive declaration's flat parameter list, already in
/// constructor-argument order. The wildcard set is the OWNER's declared
/// parameters, the only names a field type is written in terms of.
#[partial]
def bind_field_types_against_args (env : List LocalTypeBinding) (ctor_owners : List CtorOwner) (def_types : HashMap String Term) (ctor_field_types : List CtorFieldTypes) (owner_params : List Identifier) (field_types : List Term) (args : List Term) (acc : List (Pair Identifier Term)) : List (Pair Identifier Term) :=
    match field_types {
        List.empty => acc,
        List.cons ft rest =>
            match args {
                List.empty => acc,
                List.cons a arest =>
                    let inner := match infer_carrier_type env ctor_owners def_types ctor_field_types a {
                        Option.some actual => bind_term_vars owner_params ft actual acc,
                        Option.none => acc,
                    } in
                    bind_field_types_against_args env ctor_owners def_types ctor_field_types owner_params rest arest inner,
            },
    }

/// `head` applied to `params`, left to right -- `List` and `[I64]` give
/// `List I64`, the shape a class carrier carries its own arguments in.
#[partial]
def apply_carrier_params (head : Term) (params : List Term) : Term :=
    match params {
        List.empty => head,
        List.cons p rest => apply_carrier_params (Term.app head p) rest,
    }

/// Finds the best-matching instance for `cls_name` against a concrete
/// `carrier` -- fully-concrete candidates preferred over wildcard-
/// matching ones (specificity preference), first-match-wins within each
/// tier (mirrors `first_matching_instance`'s own existing "first match,
/// not exhaustive/best match" precedent). No hard ambiguity error --
/// `Option.none` (fail clean at link time) if nothing matches at all.
#[partial]
def find_matching_instance (instances : List Instance) (cls_name : NamePath) (carrier : Term) : Option Instance :=
    let candidates := filter_instances_by_class instances cls_name in
    let concrete := filter_concrete candidates in
    match first_instance_matching concrete carrier {
        Option.some ins => Option.some ins,
        Option.none =>
            // Third tier: head-concrete before the catch-alls. See
            // `filter_head_concrete` for the catch-all this exists to
            // lose to a specific instance.
            let headed := filter_head_concrete candidates in
            match first_instance_matching headed carrier {
                Option.some ins => Option.some ins,
                Option.none => first_instance_matching candidates carrier,
            },
    }

/// Filters a flat `List Instance` (`collect_instances`'s output) down
/// to those naming `cls_name` -- distinct from `find_instances_by_class`
/// just below, which operates on the `Scope`-registry's own
/// `ScopeInstance` grouping (a different, pre-existing structure this
/// pre-Scope pass has no access to, same reasoning `collect_infixes`'s
/// own doc comment already gives for why this pass can't use `Scope`).
#[partial]
def filter_instances_by_class (instances : List Instance) (cls_name : NamePath) : List Instance :=
    List.filter (fn (ins : Instance) => class_name_eq ins.cls cls_name) instances

#[partial]
def filter_concrete (instances : List Instance) : List Instance :=
    List.filter instance_is_fully_concrete instances

/// The middle specificity tier `find_matching_instance` falls back to
/// before it will consider a catch-all: instances whose every declared
/// arg's own HEAD is concrete -- no wildcard in head position.
///
/// `instance_is_fully_concrete` above is the first tier, and it is not
/// enough on its own: a wildcard at an ARGUMENT position is ordinary
/// genericity (`instance Monad (State S)`, whose `S` the carrier
/// supplies), but a wildcard at the HEAD is a catch-all that matches
/// every carrier whatsoever. `init/src/prelude.mo`'s bridge
/// `instance {I : Type} [IndexedMonad M] Monad (M I I)` is exactly that
/// shape: its own head `M` is unquantified, so `refine_instance_wildcards`
/// adds it to the wildcard set and the arg matches ANY carrier -- even a
/// bare `Unit` (measured). It sits FIRST in the instance list (prelude
/// decls precede every consumer's), so `first_instance_matching`'s
/// first-match-wins picked it over the specific instance the call site
/// meant: the call then resolved to a `Monad` dictionary whose
/// `IndexedMonad M` constraint cannot resolve, and the class-call pass
/// reported `no instance found for `Monad.pure`` in
/// `examples/indexed_monads.mo` and `examples/state_monad.mo` although the
/// right instance was declared in the same file.
#[partial]
def filter_head_concrete (instances : List Instance) : List Instance :=
    List.filter instance_head_is_concrete instances

#[partial]
def instance_head_is_concrete (ins : Instance) : Bool :=
    match ins {
        Instance.mk _ _ _ args _ _ _ =>
            let wildcards := instance_wildcard_names ins in
            not (any_arg_head_is_wildcard wildcards args),
    }

#[partial]
def any_arg_head_is_wildcard (wildcards : List Identifier) (args : List Term) : Bool :=
    match args {
        List.empty => false,
        List.cons a rest =>
            term_is_wildcard wildcards (spine_head (flatten_call_spine a)) || any_arg_head_is_wildcard wildcards rest,
    }

#[partial]
def first_instance_matching (instances : List Instance) (carrier : Term) : Option Instance :=
    match instances {
        List.empty => Option.none,
        List.cons ins rest =>
            if instance_args_match_carrier ins carrier
            then Option.some ins
            else first_instance_matching rest carrier,
    }

/// A flat call spine (`f a b c` -> head `f`, args `[a, b, c]`) -- local
/// to this pass (emit.mo's own `AppSpine` isn't reachable from here
/// without a circular module dependency, since emit.mo itself already
/// `use`s this module).
pub type CallSpine {
    mk (head : Term) (args : List Term),
}

// Was `List.append args [a]` per level -- O(arity) per step, O(n^2)
// total for an n-arg call spine (a real, if usually small-in-practice,
// algorithmic smell flagged in the 2026-08-25 review refresh). Fixed by
// prepending onto an accumulator as the recursion unwinds instead:
// since `Term.app f a` peels off its OUTERMOST (last-applied) arg first
// and recurses into `f` (the remaining, earlier applications) before
// this level's own `a` gets consed on, the accumulator naturally ends
// up in left-to-right declared-argument order with no final reverse
// needed -- `f a b c` visits `c` innermost-recursion-first, consing
// `[c]` -> `[b,c]` -> `[a,b,c]`, each step O(1).
#[partial]
def flatten_call_spine (t : Term) : CallSpine :=
    flatten_call_spine_go t List.empty

#[partial]
def flatten_call_spine_go (t : Term) (acc : List Term) : CallSpine :=
    // Peels. A wrapper between two `app`s of a spine would end the flatten
    // early, and the head this returns would be an `app` rather than the
    // `var` `class_method_ref` needs -- so the class call silently fails to
    // resolve and the link fails with `undefined @Monad_bind`. Placement
    // rule R3 keeps wrappers out of head position; this covers the rest.
    match term_peel t {
        Term.app f a => flatten_call_spine_go f (List.cons a acc),
        _ => CallSpine.mk (term_peel t) acc,
    }

#[partial]
def rebuild_call (head : Term) (args : List Term) : Term :=
    match args {
        List.empty => head,
        List.cons a rest => rebuild_call (Term.app head a) rest,
    }

#[partial]
def spine_head (s : CallSpine) : Term := match s { CallSpine.mk h _ => h }

#[partial]
def spine_args (s : CallSpine) : List Term := match s { CallSpine.mk _ a => a }

/// Structural match of two APPLIED shapes, LEFT-ALIGNED over the length
/// they share: heads first (each side's head alone, so the bare-vs-
/// applied head rule the arms below encode keeps working), then the
/// arguments pairwise from the first.
///
/// The two sides routinely have different arities, because an instance's
/// own arg is a PARTIAL application of the carrier's head -- `instance
/// Monad (Protocol I I)` names two of `Protocol`'s three parameters --
/// while the carrier at a call site is fully applied
/// (`Protocol Init Init I64`). Comparing the two chains in lockstep from
/// the OUTSIDE (what the previous `Term.app`/`Term.app` arm did, one
/// level per recursion) pairs the instance's LAST arg against the
/// carrier's outermost one: `Init` against `I64`, always false. The
/// instance could then only ever match through a wildcard at that
/// position, which is why `instance Monad (Protocol Init Init)` -- every
/// argument concrete -- matched nothing at all, and why the prelude's
/// wildcard-headed bridge got the call in `examples/indexed_monads.mo`.
///
/// Arguments the INSTANCE names beyond the carrier's own must all be
/// wildcards (`all_args_are_wildcards` below), which is the pre-existing
/// `instance [Show A] Show (List A)` against a bare `List` case; what the
/// carrier applies the head to BEYOND the instance's own args is not
/// constrained by that instance at all.
#[partial]
def spine_matches (wildcard_names : List Identifier) (i : CallSpine) (c : CallSpine) : Bool :=
    term_matches_carrier wildcard_names (spine_head i) (spine_head c)
        && args_prefix_match wildcard_names (spine_args i) (spine_args c)

#[partial]
def args_prefix_match (wildcard_names : List Identifier) (iargs : List Term) (cargs : List Term) : Bool :=
    match iargs {
        List.empty => true,
        List.cons ia irest =>
            match cargs {
                List.empty => all_args_are_wildcards wildcard_names iargs,
                List.cons ca crest => term_matches_carrier wildcard_names ia ca && args_prefix_match wildcard_names irest crest,
            },
    }

#[partial]
def all_args_are_wildcards (wildcard_names : List Identifier) (args : List Term) : Bool :=
    match args {
        List.empty => true,
        List.cons a rest => term_is_wildcard wildcard_names a && all_args_are_wildcards wildcard_names rest,
    }

/// If `id`'s own text is a dotted reference into a known class AND that
/// class DECLARES the named method (`"Show.show"` for a registered class
/// `Show`), returns that class and the bare method name (`"show"`).
/// `Option.none` for any other var (an ordinary global, a local, an
/// unrelated dotted path) -- including a dotted name whose qualifier IS a
/// class but whose suffix is not one of its methods (`"Map.get"`: `class
/// Map` declares `empty`/`insert`/`lookup`/`delete` and no `get`).
///
/// The membership test is not a nicety, it is what makes every consumer of
/// this predicate SOUND. Resolution rewrites a hit to a concrete mangled
/// name (`mangle_instance_method_name`: `std.map::Map_BTreeMap_get`), and
/// every such name is built from the class's DECLARED method list
/// (`class_method_names` drives both `promote_methods` and
/// `build_dict_fields`) -- so a hit on an undeclared method is a name no
/// definition can ever carry, and `validate_no_unresolved_class_calls`
/// (which can only see refs that were never resolved at all) cannot catch
/// it: it trusts "resolution succeeded" to imply "a definition exists",
/// and this arm is the premise that made that trust false. What the
/// caller got instead was a dangling symbol at `llc`, or -- through
/// `ref_names_class_method`'s mirrored loose test, whose `err` arm falls
/// back to scanning EVERY class for the bare suffix -- a silently typed
/// term. `Map.get` is now `unknown variable 'Map.get'`, which is what an
/// undefined name deserves.
///
/// `HashMap.get_bucket` (`std/src/map.mo`) is unaffected and is the one
/// plausible blast radius: its qualifier is an INDUCTIVE, so
/// `find_class_by_name` already misses and this arm is never reached.
#[partial]
def class_method_ref (classes : ClassIndex) (id : Identifier) : Option ClassMethodRef :=
    let text := show_identifier id in
    match class_prefix_of text {
        Option.none => Option.none,
        Option.some cls_str =>
            match class_index_find classes (NamePath.mk (List.cons (Identifier.id cls_str) List.empty)) {
                Option.none => Option.none,
                Option.some cls =>
                    match method_suffix_of text {
                        Option.none => Option.none,
                        Option.some method_str =>
                            let method := Identifier.id method_str in
                            if id_member method (class_method_names cls)
                            then Option.some (ClassMethodRef.mk cls method)
                            else Option.none,
                    },
            },
    }

/// The class-method entry a reference names. A QUALIFIED reference
/// (`Monad.bind`) is decided by its qualifier -- the bare-name scan
/// answers with the last-declared class that has a method of that name
/// (`IndexedMonad.bind`, for `Monad.bind`), which no instance of the named
/// class ever matches.
#[partial]
pub def scope_find_class_def_for_ref (id : Identifier) (bare_id : Identifier) (s : Scope) : Result ScopeError ScopeClassDef :=
    match class_method_ref (scope_data_class_index (scope_globals s)) id {
        Option.none => scope_find_class_def_by_name bare_id s,
        Option.some ref =>
            match ref {
                ClassMethodRef.mk cls method =>
                    let g : ScopeData := scope_globals s in
                    match cls {
                        Class.mk cname _ _ _ _ _ _ =>
                            match find_class_def_of (NamePath.mk (List.cons cname List.empty)) method g.class_defs {
                                Option.some cd => ok cd,
                                Option.none => scope_find_class_def_by_name bare_id s,
                            },
                    },
            },
    }

#[partial]
def find_class_def_of (cls_np : NamePath) (method : Identifier) (cds : List ScopeClassDef) : Option ScopeClassDef :=
    match cds {
        List.empty => Option.none,
        List.cons cd rest =>
            match cd {
                mk cd_cls _ cd_name _ =>
                    if class_name_eq cd_cls cls_np && Similar.similar cd_name method
                    then Option.some cd
                    else find_class_def_of cls_np method rest,
            },
    }

pub type ClassMethodRef {
    mk (cls : Class) (method_name : Identifier),
}

#[partial]
def last_dot_index (s : String) (i : I64) (found : I64) : I64 :=
    if i < String.length s then
        match String.get s i {
            Option.some b => if U8.beq b 46u8 then last_dot_index s (i + 1) i else last_dot_index s (i + 1) found,
            Option.none => found,
        }
    else found

#[partial]
def class_prefix_of (s : String) : Option String :=
    let idx := last_dot_index s 0 (0 - 1) in
    if idx < 0 then Option.none else Option.some (String.slice s 0 idx)

#[partial]
def method_suffix_of (s : String) : Option String :=
    let idx := last_dot_index s 0 (0 - 1) in
    if idx < 0 then Option.none else Option.some (String.drop (idx + 1) s)

// `f #Named.Instance args`'s lowered marker arguments.
//
// The hint lowers to `Term.var sentinel (named "__hint_<name>")` and rides
// the application spine as its FIRST argument -- the position dictionary
// arguments resolve to. Markers only ever parse directly after the callee
// (`dict_hint_term`, lang/parser.mo), so every marker sits at the spine's
// head; one found mid-spine is left for the checker to reject.

/// Is this term one lowered `#Named.Instance` marker? Answers the
/// instance name it carries.
pub def dict_hint_name (t : Term) : Option String :=
    match term_peel t {
        Term.var idx dbg =>
            match dbg {
                DebugName.named id =>
                    let text := show_identifier id in
                    let plen : I64 := String.length dict_hint_marker_prefix in
                    if Bool.and (I64.beq idx sentinel) (String.starts_with dict_hint_marker_prefix text)
                    then Option.some (String.slice text plen (String.length text - plen))
                    else Option.none,
                DebugName.unnamed => Option.none,
            },
        _ => Option.none,
    }

/// Peel a call spine's LEADING `#` markers: the hint grammar
/// (`dict_hint_term`, lang/parser.mo) only ever parses one directly
/// after the callee, so every marker sits at the spine's head. Later
/// markers cannot occur, and a marker found mid-spine is left in place
/// for the checker's catch-all (`type_check_app`'s marker guard) to
/// reject loudly rather than silently dropping a hint the writer
/// expected to take effect.
pub def strip_dict_hint_args (args : List Term) : Pair (List String) (List Term) :=
    strip_dict_hint_args_go args List.empty

#[partial]
def strip_dict_hint_args_go (args : List Term) (hints : List String) : Pair (List String) (List Term) :=
    match args {
        List.empty => Pair.pair (List.reverse hints) List.empty,
        List.cons a rest =>
            match dict_hint_name a {
                Option.some h => strip_dict_hint_args_go rest (List.cons h hints),
                Option.none => Pair.pair (List.reverse hints) args,
            },
    }

/// Re-synthesize the marker terms for a hint list -- the checker peels
/// markers before checking a call and re-attaches them to its rebuilt
/// term, so the hint still reaches the codegen dict pass.
#[partial]
pub def dict_hint_marker_terms (hints : List String) : List Term :=
    match hints {
        List.empty => List.empty,
        List.cons h rest => List.cons (Term.var sentinel (DebugName.named (Identifier.id (String.concat dict_hint_marker_prefix h)))) (dict_hint_marker_terms rest),
    }

/// The instance named `hint` in a flat instance list. Instance names are
/// stored as the JOINED dotted string (`instance_try_named`,
/// lang/parser.mo) -- the same spelling the hint carries -- and an
/// anonymous instance (`Identifier.id "_"`) is never hintable.
#[partial]
def instance_named (instances : List Instance) (hint : String) : Option Instance :=
    match instances {
        List.empty => Option.none,
        List.cons ins rest =>
            match ins {
                Instance.mk nm _ _ _ _ _ _ =>
                    if String.beq (show_identifier nm) hint then Option.some ins
                    else instance_named rest hint,
            },
    }

/// The first hint naming an instance OF `cls_name` -- the instance that
/// overrides auto-resolution for a call to that class. Hints naming
/// instances of other classes are skipped here; they stay for the call's
/// other constraints to consume.
#[partial]
def dict_hinted_instance (instances : List Instance) (cls_name : NamePath) (hints : List String) : Option Instance :=
    match hints {
        List.empty => Option.none,
        List.cons h rest =>
            match instance_named instances h {
                Option.some ins =>
                    match ins {
                        Instance.mk _ ins_cls _ _ _ _ _ =>
                            if class_name_eq ins_cls cls_name
                            then Option.some ins
                            else dict_hinted_instance instances cls_name rest,
                    },
                Option.none => dict_hinted_instance instances cls_name rest,
            },
    }

/// Flatten the scope's per-class instance groups for a by-name lookup.
#[partial]
def scope_find_instance_by_name_go (consumer : ModulePath) (groups : List ScopeInstance) (hint : String) : Option Instance :=
    match groups {
        List.empty => Option.none,
        List.cons g rest =>
            match instance_named (visible_owned_instances consumer g.instances) hint {
                Option.some ins => Option.some ins,
                Option.none => scope_find_instance_by_name_go consumer rest hint,
            },
    }

/// The instance named `hint` anywhere in the scope's globals, as seen from
/// the scope's own module (a hidden instance is not a candidate).
pub def scope_find_instance_by_name (s : Scope) (hint : String) : Option Instance :=
    let sd : ScopeData := scope_globals s in
    scope_find_instance_by_name_go s.module_id sd.instances hint

/// Can the callee USE a hint for class `ins_cls`? Yes when the callee is
/// that class's own method (`Ord.compare` hints an `Ord` instance), or
/// when the callee's own declared constraints mention the class
/// (`sort [Ord A]`).
def hint_class_usable (classes : ClassIndex) (callee : Identifier) (resolved : Option NamePath) (ins_cls : NamePath) (s : Scope) : Bool :=
    let method_class := match class_method_ref classes callee {
        Option.some ref =>
            match ref {
                ClassMethodRef.mk cls _ => Option.some (class_own_name cls),
            },
        Option.none => Option.none,
    } in
    match method_class {
        Option.some cname => class_name_eq cname ins_cls,
        Option.none =>
            match resolved {
                Option.some r => hint_class_in_constraints r ins_cls s,
                Option.none => false,
            },
    }

#[partial]
def hint_class_in_constraints (resolved : NamePath) (ins_cls : NamePath) (s : Scope) : Bool :=
    match scope_find_def_constraints resolved s {
        Option.none => false,
        Option.some constraints => hint_class_in_constraints_go constraints ins_cls,
    }

def hint_class_in_constraints_go (constraints : List TypeConstraint) (ins_cls : NamePath) : Bool :=
    match constraints {
        List.empty => false,
        List.cons c rest =>
            match c {
                TypeConstraint.mk cls _ =>
                    if class_name_eq cls ins_cls then true else hint_class_in_constraints_go rest ins_cls,
            },
    }

/// Validate a call's `#Named.Instance` hints: each must name a declared
/// instance, and the callee must be able to use it (its class's method,
/// or one of its own constraints). Answers the first failure as a
/// `TypeError.custom` naming the hint; `Option.none` accepts.
pub def validate_dict_hints (callee : Identifier) (resolved : Option NamePath) (hints : List String) (s : Scope) : Option TypeError :=
    match hints {
        List.empty => Option.none,
        List.cons h rest =>
            match scope_find_instance_by_name s h {
                Option.none => Option.some (TypeError.custom (String.concat "no instance named '" (String.concat h "'"))),
                Option.some ins =>
                    match ins {
                        Instance.mk _ ins_cls _ _ _ _ _ =>
                            if hint_class_usable (scope_data_class_index (scope_globals s)) callee resolved ins_cls s
                            then validate_dict_hints callee resolved rest s
                            else Option.some (TypeError.custom (String.concat "instance '" (String.concat h "' is not usable by this call"))),
                    },
            },
    }

/// Class name's own `Identifier` -> the `Class`'s own declared name.
def class_own_name (cls : Class) : NamePath :=
    NamePath.mk (List.cons cls.name List.empty)

#[partial]
def find_matching_instance_any (instances : List Instance) (cls_name : NamePath) (carriers : List Term) : Option Instance :=
    match carriers {
        List.empty => Option.none,
        List.cons c rest =>
            match find_matching_instance instances cls_name c {
                Option.some ins => Option.some ins,
                Option.none => find_matching_instance_any instances cls_name rest,
            },
    }

/// Does the candidate carrier `c` mention any of the matched instance's
/// own wildcard type variables?
///
/// A candidate that does is a GENERIC instantiation of that instance:
/// `instance [BEq A] BEq (Option A)` matched at the candidate `Option A`
/// (which is what `List.get 0 [1, 2, 3]` -- a def-headed application
/// whose declared return still carries the callee's own binder --
/// reports as its carrier) says nothing about what `A` is, so the
/// instance's own `[BEq A]` constraint has no type to resolve against and
/// falls back onto the whole carrier, which re-matches the very instance
/// being expanded -- `__Dict_BEq_Option_A` handed to `__Dict_BEq_Option_A`'s
/// element slot, and unbounded recursion at the first element read. The
/// same candidate matched at `Option I64` (the other operand, `some 1`,
/// whose ctor application does bind its element) mentions no wildcard and
/// resolves the constraint to `__Dict_BEq_I64`.
def carrier_mentions_wildcards (wildcards : List Identifier) (c : Term) : Bool :=
    mentions_any_name (instance_arg_free_names (List.cons c List.empty)) wildcards

def mentions_any_name (names : List Identifier) (wildcards : List Identifier) : Bool :=
    match names {
        List.empty => false,
        List.cons n rest => if id_member n wildcards then true else mentions_any_name rest wildcards,
    }

#[partial]
def find_carrier_any_avoiding_wildcards (instances : List Instance) (cls_name : NamePath) (carriers : List Term) : Option (Pair Term Instance) :=
    match carriers {
        List.empty => Option.none,
        List.cons c rest =>
            match find_matching_instance instances cls_name c {
                Option.none => find_carrier_any_avoiding_wildcards instances cls_name rest,
                Option.some ins =>
                    if carrier_mentions_wildcards (instance_wildcard_names ins) c
                    then find_carrier_any_avoiding_wildcards instances cls_name rest
                    else Option.some (Pair.pair c ins),
            },
    }

/// The first candidate that both matches an instance AND makes the
/// constraint's own type variable CONCRETE -- the carrier the matched
/// instance's declared head binds that variable to (`List I64` against
/// `(List A)` binds `A := I64`, so `[BEq A]` resolves at `I64`, never at
/// the `List I64` that mentions it).
///
/// This is the missing half of `constraint_carriers`: that function can
/// only use a binding its CALLER already computed, and
/// `resolve_ordinary_constrained_call` has none to give (an ordinary
/// constrained def call has no instance head of its own -- see its own
/// comment), so `[BEq A]` was resolved against the WHOLE carrier. That
/// whole carrier `List I64` matches `instance [BEq A] BEq (List A)`, and
/// the dict name is mangled from the INSTANCE's declared args, so the
/// element slot of a `List I64` comparison received exactly the outer
/// `BEq (List A)` dict -- `__Dict_BEq_List_A` -- which the driver then
/// read as a raw `I64` and died in `monad_get_tag`. MEASURED: this is
/// `std/src/list_tests3a.mo`'s and `std/src/array.mo`'s B3 SIGSEGV.
///
/// The pre-existing screen cannot catch that shape either: the candidate
/// that wins is a fully concrete `List I64`, so `carrier_mentions_wildcards`
/// sees no wildcard in it. The bindings are fine; what is wrong is
/// resolving the constraint at the candidate at all. (An earlier attempt
/// at this fix screened candidates by whether they PIN the instance's own
/// variables. Measured inert here for exactly that reason, and removed
/// again rather than left in on a falsified theory.)
///
/// Candidates bound to a placeholder, or bound to themselves (no
/// progress: `A := A`, or `[Show A]` against `instance [Show A] Show A`),
/// are skipped, so a constraint whose evidence is only ever generic
/// resolves exactly as it did before this existed.
#[partial]
def find_constraint_bound_carrier_any (instances : List Instance) (cls_name : NamePath) (vars : List Identifier) (carriers : List Term) : Option (Pair Term Instance) :=
    match carriers {
        List.empty => Option.none,
        List.cons c rest =>
            match find_matching_instance instances cls_name c {
                Option.none => find_constraint_bound_carrier_any instances cls_name vars rest,
                Option.some ins =>
                    // A variable-headed instance (the prelude's
                    // `instance [IndexedMonad M] Monad (M I I)` bridge) is a
                    // CATCH-ALL: it matches any carrier, and reading the
                    // constraint variable out of that match binds it to the
                    // carrier's bare HEAD (`Holder` for `Holder IO I64`),
                    // which then re-matches the same catch-all and commits
                    // its dictionary. Such a match is no evidence at all --
                    // the same rule `dict_forwarding_override`
                    // (`lang/typecheck/infer.mo`) applies to a variable-headed
                    // instance. Skip it and let the plain first-match
                    // fallback answer from the candidate that named the
                    // class's own type (`IO`, whose instance is concrete).
                    if Bool.not (instance_head_is_concrete ins)
                    then find_constraint_bound_carrier_any instances cls_name vars rest
                    else
                    match ins {
                        Instance.mk _ _ _ ins_args _ _ _ =>
                            match bound_constraint_carrier (carrier_bindings (instance_wildcard_names ins) ins_args c) vars {
                                Option.some bound =>
                                    if placeholder_carrier bound
                                    then find_constraint_bound_carrier_any instances cls_name vars rest
                                    else if String.beq (term_to_slug bound) (term_to_slug c)
                                    then find_constraint_bound_carrier_any instances cls_name vars rest
                                    else Option.some (Pair.pair bound ins),
                                Option.none => find_constraint_bound_carrier_any instances cls_name vars rest,
                            },
                    },
            },
    }

/// The dict-value reference for the first candidate that matches
/// `cls_name` over `carriers`, in plain first-match order.
///
/// This is the FALLBACK for a constraint whose every candidate is
/// generic, self-bound or unrevealing -- the ones no bound carrier could
/// be read from -- so such a constraint resolves exactly as it did before
/// `find_constraint_bound_carrier_any` existed.
///
/// `constraints_resolve_without_cycle` guards the one failure mode this
/// fallback can walk into: a wildcard-headed instance (`instance [HAdd A
/// A A] Add A`) can itself need another wildcard-headed instance's dict
/// (`instance [Add A] HAdd A A A`), and when the carrier never becomes
/// concrete, the two have no base case -- each is a valid-looking match
/// for the other's constraint. Accepted, this compiles to two functions
/// calling each other unconditionally, which runs fine right up until it
/// overflows the stack (confirmed via `gdb bt`: `Add_A_add -> ... ->
/// HAdd_A_A_A_add -> Add_A_add -> ...`, repeating).
#[partial]
def resolve_dict_arg_plain (instances : List Instance) (cls_name : NamePath) (carriers : List Term) : Option Term :=
    match find_matching_instance_any instances cls_name carriers {
        Option.none => Option.none,
        Option.some ins =>
            match ins {
                // The matched instance's OWN `cls` (not the caller's
                // spelling) names the dict value def -- `promote_instance`
                // mangles that def with the same field, so the two sides
                // stay identical even when one spelling is qualified
                // (item 5.1) and the other (a constraint's class ref)
                // stays bare.
                Instance.mk found_insname found_cls ins_constraints ins_args _ _ _ =>
                    if constraints_resolve_without_cycle instances ins_constraints (List.cons cls_name List.empty)
                    then Option.some (Term.var (0 - 1) (DebugName.named (mangled_to_identifier (mangle_instance_dict_name found_insname found_cls ins_args))))
                    else Option.none,
            },
    }

/// Does every one of `constraints` lead somewhere, without looping back
/// to a class already in `seen`? Mirrors `resolve_dict_arg_plain`'s own
/// catch-all match (`find_matching_instance` against a representative
/// `Term.hole`, since a genuinely wildcard-headed instance matches any
/// carrier including one that carries no information at all) rather than
/// fully re-running dict resolution -- cheap, and this is the ONLY
/// caller, so cheap matters: every ordinary constrained call in the
/// corpus that reaches this fallback pays for it. `seen` only grows and
/// is checked before each expansion, so this terminates even though the
/// two recursions below (`rest`, and a DIFFERENT instance's own
/// constraints) are not on structurally smaller lists.
#[partial]
def constraints_resolve_without_cycle (instances : List Instance) (constraints : List TypeConstraint) (seen : List NamePath) : Bool :=
    match constraints {
        List.empty => true,
        List.cons c rest =>
            if Bool.not (constraints_resolve_without_cycle instances rest seen) then false
            else
                match c {
                    TypeConstraint.mk cname _ =>
                        if npath_member_any cname seen then false
                        else
                            match find_matching_instance instances cname Term.hole {
                                Option.none => true,
                                Option.some ins =>
                                    match ins {
                                        Instance.mk _ _ nested_constraints _ _ _ _ =>
                                            constraints_resolve_without_cycle instances nested_constraints (List.cons cname seen),
                                    },
                            },
                },
    }

#[partial]
def npath_member_any (target : NamePath) (names : List NamePath) : Bool :=
    match names {
        List.empty => false,
        List.cons n rest => if class_name_eq target n then true else npath_member_any target rest,
    }

/// Sibling of `find_matching_instance_any` that also returns WHICH
/// candidate carrier matched -- needed by `resolve_class_method_call_d4_
/// from_args` (unlike `resolve_dict_arg`'s own use of the `_any` form,
/// which only needs the instance itself; the OUTER call-site dispatch
/// also needs the matched carrier term to hand to `resolve_class_method_
/// call_with_instance`/`_with_dict_args` for THEIR OWN nested-constraint
/// resolution).
#[partial]
def find_matching_instance_carrier_any (instances : List Instance) (cls_name : NamePath) (carriers : List Term) : Option (Pair Term Instance) :=
    match carriers {
        List.empty => Option.none,
        List.cons c rest =>
            match find_matching_instance instances cls_name c {
                Option.some ins => Option.some (Pair.pair c ins),
                Option.none => find_matching_instance_carrier_any instances cls_name rest,
            },
    }

#[partial]
def find_matching_carrier_at_tier (instances : List Instance) (cls_name : NamePath) (carriers : List Term) (tier : I64) : Option (Pair Term Instance) :=
    match carriers {
        List.empty => Option.none,
        List.cons c rest =>
            match first_instance_matching (instance_tier_candidates instances cls_name tier) c {
                Option.some ins => Option.some (Pair.pair c ins),
                Option.none => find_matching_carrier_at_tier instances cls_name rest tier,
            },
    }

/// `find_matching_instance`'s tiers as a selectable list, so a search can
/// ask for one tier at a time (the catch-all tier is the full candidate
/// list, exactly as `find_matching_instance`'s own last fallback is).
#[partial]
def instance_tier_candidates (instances : List Instance) (cls_name : NamePath) (tier : I64) : List Instance :=
    let cands := filter_instances_by_class instances cls_name in
    if I64.beq tier 1 then filter_concrete cands
    else if I64.beq tier 2 then filter_head_concrete cands
    else cands

/// Resolves ONE dict argument a promoted method's own constraint
/// needs, given the concrete `carrier` already established at the outer
/// call site. Checks `dict_env` first (D5 forwarding, for completeness/
/// generality), then a fresh D4 lookup against `carrier` itself (the
/// common case: the constraint is on the SAME type variable as the
/// instance's own carrier, e.g. `instance [Show A] Foo A`'s own `A`).
///
/// `extra_carriers` is the fallback for the OTHER real corpus shape:
/// `instance [BOrd K] Map BTreeMap`'s `[BOrd K]` constrains `K` (the
/// map's KEY type), a DIFFERENT type variable than `Map`'s own carrier
/// (`M = BTreeMap`) -- `carrier` alone can never match a `BOrd`
/// instance (there is no `instance BOrd BTreeMap`), so this pass used
/// to give up on `Map.insert`/`Map.lookup`/... entirely (confirmed via
/// `examples/json.mo`'s `pairs_to_map_insert`). `extra_carriers` is the
/// call's own argument carriers (`infer_all_carriers_from_args_go`,
/// computed once per call site from the SAME `resolved_args` this
/// pass's carrier inference already reads) -- for `Map.insert k v acc`,
/// `k`'s own inferred carrier (`String`, once `match_arm_env` below can
/// see it) finds `instance BOrd String` here. Tried only after the
/// primary `carrier` fails, preserving the existing, already-correct
/// behavior for the common same-type-variable case.
/// `hints` is the call's `#Named.Instance` override list -- a hint naming
/// an instance OF THIS constraint's class wins over everything below,
/// including the dict_env binding: the hint is the writer's explicit
/// choice, and it pins the dict this constraint resolves to.
#[partial]
def resolve_dict_arg (classes : List Class) (instances : List Instance) (dict_env : List DictBinding) (hints : List String) (bindings : List (Pair Identifier Term)) (carrier : Term) (extra_carriers : List Term) (c : TypeConstraint) : Option Term :=
    match c {
        TypeConstraint.mk cls_name vars =>
            match dict_hinted_instance instances cls_name hints {
                Option.some ins =>
                    match ins {
                        // Same as `resolve_dict_arg_plain`: the matched
                        // instance's own `cls` is what `promote_instance`
                        // named the dict value def with.
                        Instance.mk found_insname found_cls _ ins_args _ _ _ =>
                            Option.some (Term.var (0 - 1) (DebugName.named (mangled_to_identifier (mangle_instance_dict_name found_insname found_cls ins_args)))),
                    },
                Option.none =>
                match concrete_constraint_dict instances cls_name (bound_constraint_carrier bindings vars) {
                    Option.some t => Option.some t,
                    Option.none =>
                    match lookup_dict_binding dict_env cls_name {
                        Option.some bound_id => Option.some (Term.var 0 (DebugName.named bound_id)),
                        Option.none =>
                        // The constraint's own type VARIABLE (`[Show A]`'s
                        // `A`), bound by the matched instance's head against
                        // the carrier (`instance [Show A] Show (List A)` with
                        // `A := I64`), is the RIGHT carrier for this dict --
                        // the whole call-site carrier (`List I64`) resolves
                        // straight back to the instance being expanded, which
                        // is how the self-referential `__Dict_Show_List_A`
                        // element dict was born. `constraint_carriers` keeps
                        // the old order (whole carrier, then `extra_carriers`)
                        // as its fallback for a constraint whose variable the
                        // instance head does not bind.
                        //
                        // The fallback is deliberately the PLAIN first-match
                        // order: its candidates are exactly the ones no bound
                        // carrier could be read from, so there is nothing to
                        // prefer between them. (Screening it instead -- a
                        // bare-head candidate `List` against `instance [BEq A]
                        // BEq (List A)` matched without reaching `A` -- was
                        // tried and measured inert on B3; see
                        // `find_constraint_bound_carrier_any`.)
                        let cands : List Term := constraint_carriers bindings vars carrier in
                        // A candidate that IS one of the constraint's own
                        // variables, still unresolved (`M` in `[Monad M]`
                        // when the call site never solved `M`), is not weak
                        // evidence but NO evidence: it names the very thing
                        // the constraint is asking for. A catch-all instance
                        // matches it regardless -- MEASURED
                        // (motes/tui/src/tests/tuit_tests.mo's do-notation at
                        // equal indices): the bind call's carrier came from
                        // its first argument's own polymorphic type
                        // (`TI M Rw Rw (Pair I64 I64)`, `M` free), the
                        // wrapper instance bound its `M` to that free var,
                        // and `[Monad M]` then resolved the bare `M` against
                        // the prelude's bridge `instance {I : Type}
                        // [IndexedMonad M] Monad (M I I)` -- whose pattern
                        // head is ALSO spelled `M` -- so the wrapper's
                        // promoted method was committed with the BRIDGE's
                        // dictionary and the compiled driver died on the
                        // mismatched dict layout. Dropped rather than demoted
                        // (the `demote_uninformative_carriers` treatment):
                        // a demoted self-variable still wins when it is the
                        // only candidate, and any instance it "matches" is
                        // a catch-all lie, not a resolution.
                        let searched : List Term :=
                        List.filter (fn (t : Term) => Bool.not (carrier_is_constraint_var t vars)) (List.append cands extra_carriers) in
                        // The constraint's own variable, bound by the matched
                        // instance's head against the candidate, is the RIGHT
                        // carrier -- and when the caller had no bindings to
                        // give (the ordinary constrained-def call path), this
                        // is the only place that binding can come from. See
                        // `find_constraint_bound_carrier_any`: without it the
                        // whole carrier answers for `[BEq A]`, re-matches the
                        // instance being expanded, and the `List A` dict lands
                        // in the element slot (B3's SIGSEGV).
                        //
                        // `extra_carriers` is deliberately NOT threaded into
                        // the recursive call: they are the arg-derived
                        // fallbacks for the ORIGINAL constraint, and
                        // re-supplying them re-offers the very candidate that
                        // sent us here (an unbounded refinement loop). A bound
                        // carrier is concrete by construction, so it needs no
                        // fallback.
                        match find_constraint_bound_carrier_any instances cls_name vars searched {
                            Option.some p =>
                            match p {
                                Pair.pair bound _matched_ins =>
                                    match resolve_dict_arg classes instances dict_env hints List.empty bound List.empty c {
                                        Option.some t => Option.some t,
                                        Option.none => resolve_dict_arg_plain instances cls_name searched,
                                    },
                            },
                            Option.none => resolve_dict_arg_plain instances cls_name searched,
                        },
                    },
                },
            },
    }

/// The dictionary of a CONCRETE, unconstrained instance for the type a
/// constraint's variable is bound to (`Add I64` when a bridge's `[Add
/// A]` binds `A := I64`), or `Option.none`. Checked before the caller's
/// bound dictionary: inside `def f [Add A] ...`, an `I64` addition that
/// goes through the `[Add A] HAdd A A A` bridge must get `Add I64`, not
/// the def's own `__dict_Add` (with `A := U8` that dictionary wraps
/// `200 + 100` to 44). A binding that is still a type variable matches
/// only wildcard-headed instances, which are refused here, so a
/// genuinely abstract constraint keeps forwarding the bound dictionary
/// exactly as before. A constrained instance (`BEq (List A)`) needs its
/// own dictionaries and is left to the paths below.
#[partial]
def concrete_constraint_dict (instances : List Instance) (cls_name : NamePath) (carrier : Option Term) : Option Term :=
    match carrier {
        Option.none => Option.none,
        Option.some c =>
            match find_matching_instance instances cls_name c {
                Option.none => Option.none,
                Option.some ins =>
                    match ins {
                        Instance.mk found_insname found_cls ins_constraints ins_args _ _ _ =>
                            if is_empty_constraints ins_constraints && Bool.not (instance_has_wildcard_head ins)
                            then Option.some (Term.var (0 - 1) (DebugName.named (mangled_to_identifier (mangle_instance_dict_name found_insname found_cls ins_args))))
                            else Option.none,
                    },
            },
    }

def is_empty_constraints (cs : List TypeConstraint) : Bool :=
    match cs {
        List.empty => true,
        List.cons _ _ => false,
    }

/// Whether the instance's first argument is one of its own type
/// variables (a bridge or other catch-all), or it has no arguments.
#[partial]
def instance_has_wildcard_head (ins : Instance) : Bool :=
    match ins.args {
        List.empty => true,
        List.cons a _ => is_wildcard_headed a (instance_wildcard_names ins),
    }

#[partial]
def is_wildcard_headed (t : Term) (wildcards : List Identifier) : Bool :=
    match t {
        Term.ctx _ inner => is_wildcard_headed inner wildcards,
        Term.app f _ => is_wildcard_headed f wildcards,
        _ => is_bound_var_term t wildcards,
    }

#[partial]
def resolve_dict_args (classes : List Class) (instances : List Instance) (dict_env : List DictBinding) (hints : List String) (bindings : List (Pair Identifier Term)) (carrier : Term) (extra_carriers : List Term) (constraints : List TypeConstraint) : Option (List Term) :=
    match constraints {
        List.empty => Option.some List.empty,
        List.cons c rest =>
            match resolve_dict_arg classes instances dict_env hints bindings carrier extra_carriers c {
                Option.none => Option.none,
                Option.some arg =>
                    match resolve_dict_args classes instances dict_env hints bindings carrier extra_carriers rest {
                        Option.none => Option.none,
                        Option.some rest_args => Option.some (List.cons arg rest_args),
                    },
            },
    }

/// The full field-name list a D5 field-projection match needs to bind
/// (even fields other than the one being projected -- match's own
/// field-binding is positional, `bind_match_fields`, so every field
/// needs a pattern var even when unused).
#[partial]
def dict_match_pattern_vars (method_names : List Identifier) (target : Identifier) : List Identifier :=
    match method_names {
        List.empty => List.empty,
        List.cons m rest =>
            let this_var := if Similar.similar m target then target else Identifier.id ("_unused_" ++ show_identifier m) in
            List.cons this_var (dict_match_pattern_vars rest target),
    }

/// Checker-facing sibling of `build_dict_field_projection` (D5 dict-
/// forwarding, see that function's own doc comment for the full
/// story). Both `Term.var` references use the checker's real
/// free-variable convention (`Term.var sentinel (DebugName.named _)`,
/// `sentinel = -1` -- `lang.typecheck.infer`'s own `type_check_var`
/// dispatches on this exact sentinel to resolve by NAME via
/// `scope_resolve_name`/`LocalScope`, the same path D4 and every
/// ordinary bound-var lookup already use successfully) -- so the
/// produced term re-typechecks correctly no matter what's already bound
/// in the surrounding `LocalScope` (`dict_id` resolves to the
/// already-bound dict parameter; the minor's own `method_name` binder
/// resolves like any other lambda-bound local). `-1` is inlined
/// directly (not imported from `infer.mo`'s own `sentinel` constant) to
/// avoid a circular module dependency -- `infer.mo` already imports
/// FROM `lang.scope`, not the reverse.
///
/// The projection is an `Elim` over `dict_synthetic_inductive`, not a
/// `Literal.match_`: that is what lets the checker re-check the term it
/// produced (`check` re-checks elaborated decls), and what makes "no
/// surface form survives checking" true for the dictionary path too.
#[partial]
def build_dict_field_projection_checked (cls : Class) (dict_id : Identifier) (method_name : Identifier)
    (real_args : List Term) (expected_type : Term) : Term :=
    let free_var_sentinel : I64 := 0 - 1 in
    let method_names := class_method_names cls in
    let pattern_vars := dict_match_pattern_vars method_names method_name in
    let call := rebuild_call (Term.var free_var_sentinel (DebugName.named method_name)) real_args in
    let body := dict_projection_minor pattern_vars call in
    // The result type is the call's own expected type: a projection is the
    // method reference itself, so the motive is constant. The domain is a
    // hole because the dict parameter's own annotation is one
    // (`dict_param_type_placeholder`).
    let motive : Term := Term.lam binder_anon Term.hole (term_shift 1 expected_type) in
    let e : Elim := Elim.mk (dict_type_name cls) List.empty List.empty List.empty motive
        (List.cons (Minor.case body) List.empty)
        (Term.var free_var_sentinel (DebugName.named dict_id)) in
    Term.elim e

/// The projection's single minor: one `binder_named` per class method, in
/// `dict_match_pattern_vars`'s order, with hole field types (the dictionary
/// inductive's fields are holes).
#[partial]
def dict_projection_minor (names : List Identifier) (body : Term) : Term :=
    match names {
        List.empty => body,
        List.cons n rest => Term.lam (binder_named n) Term.hole (dict_projection_minor rest body),
    }

/// Is `t` unusable as an expected carrier? A hole, or a bare sort -- the
/// same two shapes `is_uninformative_carrier` (`lang/typecheck/infer.mo`)
/// rejects. An un-annotated binding's
/// desugared lambda carries one of these as its parameter type and says
/// nothing about the value's carrier, so it must not be handed down as if
/// it did.
def expected_carrier_of (t : Term) : Option Term :=
    match t {
        Term.hole => Option.none,
        // The same placeholder as the hole above. W1.1's lowering flip
        // made the PARSER emit a sort where it had emitted the older
        // spelling of one, so an un-annotated lambda parameter arrives
        // this way -- and without this arm it reads as a real carrier,
        // which is exactly the regression the measurement above describes.
        Term.sort _ => Option.none,
        _ => Option.some t,
    }

/// A class's own first declared type parameter -- the position its
/// carrier stands in (`M` in `class Monad (M : Type -> Type)`, `D` in
/// `class Json.Deserializer (D : Type)`). The carrier is the first
/// parameter by the language's own convention, and it is the one
/// `method_carrier_hint` projects a full type hint through.
#[partial]
def first_param_name (params : List Param) : Option Identifier :=
    match params {
        List.empty => Option.none,
        List.cons p _rest => match p { Param.mk pname _t _m _d _a => Option.some pname },
    }

def class_first_param_name (cls : Class) : Option Identifier :=
    first_param_name cls.params

/// The carrier a call's own FULL type hint implies, by projecting that
/// hint through the callee's declared class signature.
///
/// Where the hint is a whole type -- an annotated binding's expected type
/// (`(Monad.pure 42 : State I64 I64)`), or the enclosing def's declared
/// return type (`def increment : State I64 I64 := MonadState.modify_get
/// ...`) -- the carrier it implies is not the type ITSELF. It is that
/// type with the class's own carrier parameter identified: `M A` against
/// `State I64 I64` puts the carrier at `M := State I64`, exactly the
/// shape an instance's own args are written in (`instance MonadState
/// (State I64)`). Handing the whole type over instead matches NOTHING,
/// which is why these two files report `no instance found` for a call
/// whose carrier is plainly written out in the enclosing annotation
/// (`lang/src/json.mo`'s `Json.Deserializer.deserialize`: `Result String
/// Person` against `instance Json.Deserializer Person`).
///
/// `bind_term_vars` over `final_result_type sig` is the projection, and
/// `class_method_var_names` its wildcard set -- both already exist for
/// the instance side (`method_sig_bindings`, `carrier_bindings`). The
/// lookup is for the CLASS'S FIRST PARAM, so a signature whose codomain
/// is not headed by that parameter (`Show.show : A -> String`) binds
/// nothing and yields `Option.none`: no candidate, no guess. That is the
/// soundness condition this channel rests on -- "the method's result type
/// IS the carrier applied to its arguments", which is precisely the
/// codomain case the args-derived channel cannot see.
///
/// Appended to the candidate list AFTER everything that channel already
/// produced, so a call that resolved before resolves to the same instance
/// it did.
#[partial]
def method_carrier_hint (cls : Class) (method_name : Identifier) (hint : Option Term) : Option Term :=
    match hint {
        Option.none => Option.none,
        Option.some full =>
            match class_method_declared_type cls method_name {
                Option.none => Option.none,
                Option.some sig =>
                    match class_first_param_name cls {
                        Option.none => Option.none,
                        Option.some carrier_name =>
                            lookup_binding (bind_term_vars (class_method_var_names cls sig) (final_result_type sig) full List.empty) carrier_name,
                    },
            },
    }

/// Is the method's result headed by the class's first parameter (`get : M
/// S`, `modify_get : (S -> Pair S A) -> M A`)? Then `method_carrier_hint`
/// reads exactly that parameter off an expected result type, whatever the
/// class's arity: `MonadState (M) (S)` resolves on `M` alone, while
/// `HAdd.add : A -> B -> C` (result `C`, not the first parameter) does not
/// qualify.
pub def method_result_headed_by_carrier (cls : Class) (method_name : Identifier) : Bool :=
    match class_method_declared_type cls method_name {
        Option.none => false,
        Option.some sig =>
            match class_first_param_name cls {
                Option.none => false,
                Option.some carrier_name => app_head_is_param [carrier_name] (final_result_type sig),
            },
    }

/// `method_carrier_hint`'s sibling for a method whose RESULT does not mention the
/// carrier (`Map.lookup : K -> M K V -> Option V`): the class's first parameter bound
/// against the whole signature, domain by domain, with `expected` walked as the same
/// Pi chain. A hole in `expected` binds nothing.
#[partial]
def method_sig_carrier (cls : Class) (method_name : Identifier) (expected : Term) : Option Term :=
    match class_method_declared_type cls method_name {
        Option.none => Option.none,
        Option.some sig =>
            match class_first_param_name cls {
                Option.none => Option.none,
                Option.some carrier_name =>
                    match lookup_binding (bind_sig_vars (class_method_var_names cls sig) sig expected List.empty) carrier_name {
                        Option.none => Option.none,
                        Option.some found => match found { Term.hole => Option.none, _ => Option.some found },
                    },
            },
    }

#[partial]
def bind_sig_vars (wildcards : List Identifier) (shape : Term) (actual : Term) (bindings : List (Pair Identifier Term)) : List (Pair Identifier Term) :=
    match term_peel shape {
        Term.pi _ s_arg s_ret =>
            match term_peel actual {
                Term.pi _ a_arg a_ret =>
                    bind_sig_vars wildcards s_ret a_ret (bind_term_vars wildcards s_arg a_arg bindings),
                _ => bindings,
            },
        _ => bindings,
    }

/// One expected-carrier hint per argument of a call spine, read off the
/// spine's own HEAD when it is a lambda. `Term.app (Term.lam _dbg T body)
/// value` is exactly what an annotated binding desugars to (`let x : T :=
/// value in body`, and its do-block equivalent), so `T` is the value's
/// expected carrier -- the same shape, read the same way, as
/// `app_arg_expected_type` reads it in the checker
/// (`lang/typecheck/infer.mo`). A curried head lines the hints up
/// positionally; anything else gets no hint at all, leaving every
/// existing resolution path exactly as it was.
#[partial]
def lam_param_hints (head : Term) (args : List Term) : List (Option Term) :=
    match args {
        List.empty => List.empty,
        List.cons _ rest =>
            match head {
                Term.lam _dbg typ body => List.cons (expected_carrier_of typ) (lam_param_hints body rest),
                _ => List.empty,
            },
    }

/// Every argument's own inferred carrier, POSITIONALLY -- index-aligned
/// with `args`, unlike `infer_all_carriers_from_args_go`, which DROPS the
/// ones that reveal nothing. The callee-signature channel below has to
/// know WHICH argument said nothing, because that is the one it answers
/// for.
#[partial]
def infer_carriers_each (env : List LocalTypeBinding) (ctor_owners : List CtorOwner) (def_types : HashMap String Term) (ctor_field_types : List CtorFieldTypes) (args : List Term) : List (Option Term) :=
    match args {
        List.empty => List.empty,
        List.cons a rest =>
            List.cons (infer_carrier_type env ctor_owners def_types ctor_field_types a) (infer_carriers_each env ctor_owners def_types ctor_field_types rest),
    }

/// Pass 1 of the callee-signature channel: walk a declared signature's Pi
/// chain in lockstep with the call's own argument carriers, recording what
/// each parameter's declared SHAPE binds. `BEq.beq`'s `A -> A -> Bool`
/// against `[<nothing>; Ordering]` binds `A := Ordering` -- off the
/// SIBLING argument, which is the whole point: the call's own
/// `Bounded.max_bound` argument has no argument list at all, so nothing
/// inside it can ever say what it is.
#[partial]
def sig_arg_bindings (sig : Term) (names : List Identifier) (each : List (Option Term)) (acc : List (Pair Identifier Term)) : List (Pair Identifier Term) :=
    match term_peel sig {
        // Same guard, same reason as `bind_params_against_args`: a quantifier
        // consumes no argument, so it is skipped without stepping `each`.
        Term.pi b ptyp ret =>
            if Bool.not (binder_is_explicit b)
            then sig_arg_bindings ret names each acc
            else
                match each {
                    List.empty => acc,
                    List.cons c rest =>
                        let inner := match c {
                            Option.some carrier => bind_term_vars names ptyp carrier acc,
                            Option.none => acc,
                        } in
                        sig_arg_bindings ret names rest inner,
                },
        _ => acc,
    }

/// Pass 2: one hint per declared parameter, in order -- that parameter's
/// own declared type with the pass-1 bindings substituted.
#[partial]
def sig_arg_hints (sig : Term) (names : List Identifier) (bindings : List (Pair Identifier Term)) : List (Option Term) :=
    match term_peel sig {
        // Pass 2 must emit one hint per VALUE parameter, so a quantifier --
        // which pass 1 also skipped -- emits nothing here either, or the two
        // passes would disagree on which position is which.
        Term.pi b ptyp ret =>
            if binder_is_explicit b
            then List.cons (concrete_hint ptyp names bindings) (sig_arg_hints ret names bindings)
            else sig_arg_hints ret names bindings,
        _ => List.empty,
    }

/// A declared parameter type as an expected carrier: substituted, and only
/// if it is CONCRETE afterwards -- no name the signature itself could bind
/// survives in it. An unbound `A` handed down as an expected carrier would
/// match the first instance whose head is a wildcard, which is a guess
/// dressed up as an inference. `Bounded.max_bound`'s parameter type here
/// is the bare `A`, and it is the sibling's `Ordering` being substituted in
/// that turns it into a hint at all; this check is what stops every OTHER
/// still-generic parameter from becoming one.
///
/// A LAMBDA-typed parameter (`Monad.bind`'s `A -> M B`) is split instead,
/// because the two halves of the arrow reach two different consumers and
/// only ONE of them needs its half to be name-free:
///
/// * the DOMAIN is the type `lam_binder_type` binds the lambda's own
///   parameter at, so it carries the hazard above by itself -- a generic
///   `A` there is exactly the foldr misresolution
///   `init/src/foldable_tests.mo` measured. A domain that still names a
///   signature variable is replaced by `Term.hole`, which is what the
///   parser writes for a binder the source never annotated: the hint then
///   says nothing about the binder, exactly as an omitted annotation does,
///   and `lam_binder_type` keeps whatever the lambda wrote (if anything).
/// * the CODOMAIN is a lambda BODY's expectation, and there the only thing
///   that matters is which type the class's carrier parameter lands on.
///   That projection goes through the class's own declared signature
///   (`method_carrier_hint`), so a leftover name beside the carrier cannot
///   become one: `Protocol Init Init B` against `Monad.pure : A -> M A`
///   binds `M := Protocol Init Init` and nothing else.
///
/// So a `B` that nothing binds -- the call's own result position, which the
/// expectation does not reach -- no longer throws the whole arrow away.
///
/// MEASURED (2026-09-21) on `examples/indexed_monads.mo`'s
/// `do_bind_result`: the do-block desugars to `Monad.bind e (fn x => return
/// (x + 1))`, whose second parameter is `A -> M B`. `M` is bound to
/// `Protocol Init Init` by the ascription's expected type, but `A` is
/// bound by NOTHING -- the sibling argument is `Protocol.protocol 42`,
/// whose own carrier comes back as the bare `Protocol` (its `I`/`J` indices
/// are phantom, so `ctor_app_carrier` refuses to guess them), and a bare
/// carrier binds no variable at all (`bind_term_vars`'s `Term.app` arm needs
/// an applied actual to descend into). Rejecting the arrow on that unbound
/// `A` left `Monad.pure` with only its own argument's `I64` to guess from
/// (`AD_I64`, no expected type at all), and `I64` has no `Monad` instance --
/// `no instance found for Monad.pure`. Annotating ONLY that argument
/// (`(Protocol.protocol 42 : Protocol Init Init I64)`) resolves the whole
/// file, which is what isolates this channel as the one missing.
///
/// Every hint the old check ACCEPTED is still accepted with the same value
/// (`hint_arrow_domain` returns the domain verbatim whenever it is usable),
/// so this only ever adds resolutions.
#[partial]
def concrete_hint (ptyp : Term) (names : List Identifier) (bindings : List (Pair Identifier Term)) : Option Term :=
    let sub := subst_carrier_bindings bindings ptyp in
    match term_peel sub {
        // Guarded (R2b): `concrete_hint` had `pi` and no `forall` arm, so
        // a quantifier-headed declared type took the catch-all below --
        // the "is it still generic?" test. The fold would otherwise
        // split it as if it were a lambda's arrow, which is the one
        // reading this file documents as the hazard it exists to stop.
        Term.pi b dom ret =>
            if binder_is_explicit b
            then
                match expected_carrier_of ret {
                    // A codomain of a hole or a bare universe placeholder says
                    // nothing about the body, so there is nothing to hand down.
                    Option.none => Option.none,
                    Option.some _ => Option.some (Term.pi b (hint_arrow_domain names dom) ret),
                }
            else if type_mentions_any names sub then Option.none else expected_carrier_of sub,
        _ => if type_mentions_any names sub then Option.none else expected_carrier_of sub,
    }

/// The domain an expected-carrier hint's arrow should carry: the declared
/// one when it is usable as a lambda parameter's type, else `Term.hole` --
/// the same value the parser writes for a binder the source left
/// un-annotated, so a hint with an unusable domain degrades to exactly the
/// information an omitted annotation carries (none) rather than to a guess.
#[partial]
def hint_arrow_domain (names : List Identifier) (dom : Term) : Term :=
    if type_mentions_any names dom then Term.hole
    else match expected_carrier_of dom {
        Option.some d => d,
        Option.none => Term.hole,
    }

/// Does any bare name in `names` occur anywhere in `t`?
#[partial]
def type_mentions_any (names : List Identifier) (t : Term) : Bool :=
    match term_peel t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => id_member id names,
                DebugName.unnamed => false,
            },
        Term.app f a => if type_mentions_any names f then true else type_mentions_any names a,
        // Merged; inert -- a quantifier's domain is a sort, and a sort holds
        // no name.
        Term.pi _b p ret => if type_mentions_any names p then true else type_mentions_any names ret,
        Term.lam _ ty body => if type_mentions_any names ty then true else type_mentions_any names body,
        _ => false,
    }

/// The number of value parameters a declared signature takes (its own Pi
/// chain, quantifier binders skipped -- they bind types, not values).
#[partial]
def pi_arity (sig : Term) : I64 :=
    match term_peel sig {
        Term.pi b _dom ret =>
            if binder_is_explicit b then 1 + pi_arity ret else pi_arity ret,
        _ => 0,
    }

#[partial]
def arg_count (args : List Term) : I64 :=
    match args {
        List.empty => 0,
        List.cons _ rest => 1 + arg_count rest,
    }

/// A class's own first declared type param's default value, if any
/// (e.g. `L` in `class FromListLiteral (L : Type -> Type := List)`,
/// `Param.default`). Only ever consulted as the LAST-resort fallback
/// above.
pub def class_default_carrier (cls : Class) : Option Term :=
    first_param_default cls.params

def first_param_default (params : List Param) : Option Term :=
    match params {
        List.empty => Option.none,
        List.cons p _rest => match p { Param.mk _name _typ _mult default_ _attrs => default_ },
    }

/// The instance constraints whose dictionary parameter the EMITTED
/// method actually carries -- `qualifying_dict_constraints` applied to
/// the same declaration `add_constraint_dict_params_decls` rewrites, so
/// that the dict arguments this call site prepends (one per constraint,
/// in constraint order -- `resolve_dict_args`) line up with the mangled
/// def's own leading parameters, count and order both. Since the rule
/// reads only the declaration, that is every dictionary-carrying
/// constraint of a method with a body: `instance [BOrd K] Map BTreeMap`'s
/// `empty` takes its `BOrd` dictionary even though `BTreeMap.empty`
/// never uses it, exactly as the call site supplies it.
///
/// `promote_methods` copies a method's `term` VERBATIM out of the
/// instance decl into the promoted `Def` (only the name and the
/// concatenated constraint list change), and `promote_instance_defs` is
/// non-destructive -- the original `Decl.instance_d` stays in the list
/// scope data is built from -- so the body read back out of the instance
/// here has a real body exactly when the emitted def does.
///
/// A method the instance omits is promoted from the CLASS's default
/// (`promote_methods`), so the same filter runs over that default's body.
/// With no default either, nothing was promoted (`build_dict_fields`
/// fails and `promote_instance` returns `Option.none`) and the list stays
/// unfiltered: the mangled name is a dangling global either way -- a
/// loud link-time undefined symbol, not a silent miscompile.
#[partial]
def emitted_dict_constraints (dict_classes : NameSet) (classes : ClassIndex) (ins : Instance) (method_name : Identifier) : List TypeConstraint :=
    match ins {
        Instance.mk _ cname ins_constraints _ _ _ defs =>
            match find_instance_method defs method_name {
                Option.none =>
                    match class_index_find classes cname {
                        Option.none => ins_constraints,
                        Option.some cls =>
                            match class_method_default cls method_name {
                                Option.none => ins_constraints,
                                Option.some cd =>
                                    match cd {
                                        ClassDef.mk _ _ cdefault =>
                                            match cdefault {
                                                Option.none => ins_constraints,
                                                Option.some body => qualifying_dict_constraints dict_classes ins_constraints Term.hole body,
                                            },
                                    },
                            },
                    },
                Option.some d =>
                    match d {
                        Def.mk {term := body, constraints := own_constraints, ..} =>
                            qualifying_dict_constraints dict_classes (List.append ins_constraints own_constraints) Term.hole body,
                    },
            },
    }

/// Carrier inference from a call spine's own args -- takes the first
/// one that resolves (see this section's own top doc comment on why
/// this doesn't require every arg to agree).
///
/// Both real callers (`resolve_class_method_call_d4_from_args`,
/// `resolve_ordinary_constrained_call`) now call `infer_carrier_from_args_go`
/// directly with the REAL `env`/`ctor_owners` threaded from
/// `resolve_class_call_term`'s own recursive walk, not an empty one --
/// see `2026-08-29-show-show-unresolved-carrier-in-nested-match-arm.md`.
/// A bare local-variable argument (`Show.show mp`, `mp` a plain
/// `let`-bound local, not itself a class-method call) is left completely
/// UNCHANGED by `resolve_class_call_terms`'s own recursive resolution of
/// `args` -- it's still just a name by the time carrier inference runs,
/// and only the real `env` can say what type that name was declared
/// with. An empty env silently failed to resolve every such call,
/// leaving it as an unrewritten reference that `llc` later rejected as
/// an undefined symbol.
/// Sibling of `infer_carrier_from_args_go` that collects EVERY arg's own
/// inferred carrier, not just the first -- used as the candidate list
/// for a NESTED instance constraint on a type variable different from
/// the outer call's own carrier (e.g. `instance [BOrd K] Map BTreeMap`'s
/// `K`, vs. `Map`'s own carrier `M = BTreeMap`) -- see
/// `resolve_dict_arg`'s own doc comment for the full story. The outer
/// carrier itself is still tried FIRST by `resolve_dict_arg` (the
/// existing, already-correct behavior for the common "same type
/// variable" case); this list is only consulted once that fails.
#[partial]
def infer_all_carriers_from_args_go (env : List LocalTypeBinding) (ctor_owners : List CtorOwner) (def_types : HashMap String Term) (ctor_field_types : List CtorFieldTypes) (args : List Term) : List Term :=
    match args {
        List.empty => List.empty,
        List.cons a rest =>
            match infer_carrier_type env ctor_owners def_types ctor_field_types a {
                Option.some t => List.cons t (infer_all_carriers_from_args_go env ctor_owners def_types ctor_field_types rest),
                Option.none => infer_all_carriers_from_args_go env ctor_owners def_types ctor_field_types rest,
            },
    }

#[partial]
def infer_carrier_from_args_go (env : List LocalTypeBinding) (ctor_owners : List CtorOwner) (def_types : HashMap String Term) (ctor_field_types : List CtorFieldTypes) (args : List Term) : Option Term :=
    match args {
        List.empty => Option.none,
        List.cons a rest =>
            match infer_carrier_type env ctor_owners def_types ctor_field_types a {
                Option.some t => Option.some t,
                Option.none => infer_carrier_from_args_go env ctor_owners def_types ctor_field_types rest,
            },
    }

/// Recognizes a Phase-3-added dict-binding lambda by
/// `dict_param_name`'s own naming scheme, recovering which class it's
/// for.
#[partial]
def dict_binding_class_of (id : Identifier) : Option NamePath :=
    let text := show_identifier id in
    if String.starts_with "__dict_" text
    then Option.some (NamePath.mk (List.cons (Identifier.id (String.drop (String.length "__dict_") text)) List.empty))
    else Option.none

/// `resolve_class_call_term`'s own resolution chain has a SILENT give-up
/// built in by design (`rebuild_call orig_head resolved_args`, used
/// throughout `resolve_class_method_call_with_carrier`/`_with_dict_args`/
/// `_d4_default_carrier`/`resolve_ordinary_constrained_call` whenever no
/// matching instance/carrier is found) -- it just leaves the ORIGINAL
/// `ClassName.method` reference in the term tree untouched, no error. That
/// silent survivor then gets dot-to-underscore-mangled by codegen into an
/// `@ClassName_method` global reference that was never compiled, caught
/// only by `llc`'s own "undefined value" check many pipeline stages (and,
/// in a real self-compile, minutes) later -- this is what the
/// `Append_append`/`Show_show` bug family (`6cf8da7`, `a47856c`, `855be99`)
/// all turned out to be, each requiring its own manual archaeology session
/// to even FIND which call was unresolved.
///
/// Fail fast instead -- but deliberately NOT inside `resolve_class_calls_
/// decls` itself: that pass runs on the FULL loaded decl graph, before
/// reachability filtering, so validating its own output directly would
/// fail a compile over a bug in dead code the program never actually
/// uses (confirmed via a direct repro: `std/list.mo`'s own unreachable
/// `test_length` def blocked `bootstrap compile cli/src/main.mo monad`,
/// exactly the "any codegen bug anywhere in the whole standard library,
/// reached or not, blocked compiling any program at all" problem
/// `filter_reachable_decls`'s own doc comment says THAT pass exists to
/// avoid). Callers that filter reachability should validate the
/// REACHABLE decls, after `filter_reachable_decls`, not the full ones --
/// see `compile_loaded_modules_to_ir`'s own use of this for the pattern.
///
/// Walk `decl_list` for any surviving `Term.var` that still matches
/// `class_method_ref classes` -- by construction, a successful resolution
/// always REWRITES such a reference to a concrete mangled name (no longer
/// matching `class_method_ref`), so any survivor found here is
/// unambiguously a real "no instance available" failure, reported with
/// the class/method/enclosing-def named directly instead of discovered
/// via a cryptic downstream `llc` error.
///
/// `classes` is taken as its own explicit param, NOT recomputed via
/// `collect_classes decl_list` -- `filter_reachable_decls`'s own output
/// (the intended `decl_list` here, see this def's own doc comment above)
/// contains ONLY `Decl.def_d`/`Decl.inductive_d` entries; `Decl.class_d`
/// is unconditionally dropped (never reachability-filtered at all, since
/// nothing downstream of `resolve_class_calls_decls` needs it), so
/// `collect_classes` on THAT decl_list always finds zero classes,
/// silently turning this whole check into a no-op. Callers must compute
/// `classes` from the PRE-filter decls (`collect_classes dispatched_decls`
/// -- confirmed via a direct repro, the same one that found the dead-code
/// false-positive above).
#[partial]
pub def validate_no_unresolved_class_calls
    (classes : List Checked.Class) (decl_list : List Checked.Decl) : Result String (List Checked.Decl) :=
    match find_unresolved_class_calls_decls classes decl_list {
        List.empty => Result.ok decl_list,
        List.cons msg _rest => Result.err msg,
    }

/// Walks every top-level def's own term looking for a `Term.var`
/// reference that still matches `class_method_ref classes` -- see
/// `resolve_class_calls_decls`'s own doc comment for why any such
/// survivor is unambiguously a real unresolved-instance failure.
///
/// The class index is built from the checked classes through
/// `Checked.class_to_class`, the one legacy-shaped helper it needs: its keys
/// are the same dotted spellings (`show_identifier` of the round-tripped
/// name), so the walk is unchanged.
pub def find_unresolved_class_calls_decls
    (classes : List Checked.Class) (decl_list : List Checked.Decl) : List String :=
    find_unresolved_class_calls_decls_in (class_index_of (List.map Checked.class_to_class classes)) decl_list

#[partial]
def find_unresolved_class_calls_decls_in
    (classes : ClassIndex) (decl_list : List Checked.Decl) : List String :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                Checked.Decl.def_cd def_ =>
                    let found := find_unresolved_class_calls_term classes def_.term List.empty in
                    List.append (format_unresolved_class_calls (show_name_path def_.name) found)
                        (find_unresolved_class_calls_decls_in classes rest),
                _ => find_unresolved_class_calls_decls_in classes rest,
            },
    }

#[partial]
def format_unresolved_class_calls (def_name : String) (refs : List ClassMethodRef) : List String :=
    match refs {
        List.empty => List.empty,
        List.cons r rest => List.cons (format_unresolved_class_call def_name r) (format_unresolved_class_calls def_name rest),
    }

#[partial]
def format_unresolved_class_call (def_name : String) (ref : ClassMethodRef) : String :=
    match ref {
        ClassMethodRef.mk cls method_name =>
            match cls {
                Class.mk cname _ _ _ _ _ _ =>
                    let cls_name := show_identifier cname in
                    let method_str := show_identifier method_name in
                    let call := String.concat cls_name (String.concat "." method_str) in
                    let prefix := String.concat "no instance found for `" call in
                    let suffix := String.concat "` (needed in `" (String.concat def_name "`)") in
                    String.concat prefix suffix
            }
    }

#[partial]
def find_unresolved_class_calls_term (classes : ClassIndex) (t : Term) (acc : List ClassMethodRef) : List ClassMethodRef := match t {
    Term.var _idx dbg =>
        match dbg {
            DebugName.named id =>
                match class_method_ref classes id {
                    Option.some ref => List.cons ref acc,
                    Option.none => acc,
                },
            DebugName.unnamed => acc,
        },
    Term.lam _dbg typ body => find_unresolved_class_calls_term classes body (find_unresolved_class_calls_term classes typ acc),
    // Merged; inert -- the domain of a folded quantifier is a sort, which
    // holds no variable reference.
    Term.pi _b arg ret => find_unresolved_class_calls_term classes ret (find_unresolved_class_calls_term classes arg acc),
    Term.app fun_ arg_ => find_unresolved_class_calls_term classes arg_ (find_unresolved_class_calls_term classes fun_ acc),
    Term.ntv native => find_unresolved_class_calls_native classes native acc,
    Term.con con_ => find_unresolved_class_calls_con classes con_ acc,
    Term.lit lit_ => find_unresolved_class_calls_lit classes lit_ acc,
    // A sort holds no class call.
    Term.sort _level => acc,
    Term.hole => acc,
    // Must recurse: an unresolved class call under a located term is still
    // unresolved, and this is what reports it.
    Term.ctx _loc inner => find_unresolved_class_calls_term classes inner acc,
    // Must recurse, same as `ctx`: an unresolved class call under a cubical
    // argument is still unresolved.
    Term.cubical c => match c { { prim := _, args := args } => find_unresolved_class_calls_terms classes args acc },
    // Must recurse: `quote_`'s wrapper persists through macro expansion
    // (`resolve_quote`, lang/typecheck/macro_expand.mo), so an unresolved
    // class call under a quoted sub-expression is still unresolved -- same
    // reason as `ctx`/`cubical` above.
    Term.quote_ inner => find_unresolved_class_calls_term classes inner acc,
    // A macro-template variable is never itself the rewrite target of
    // `class_method_ref`/dict-resolution (only `Term.var` is, per this
    // module's own doc comment above on that rewrite), so it carries no
    // new information.
    Term.var_macro _idx _dbg => acc,
    // Must recurse into every term-bearing field: an unresolved class
    // call under a dependent `motive`, one of the inductive's own
    // `params`/`indices`, a minor, or the scrutinee is still unresolved.
    Term.elim e =>
        find_unresolved_class_calls_term classes e.scrutinee
            (find_unresolved_class_calls_terms classes (minor_bodies e.minors)
                (find_unresolved_class_calls_term classes e.motive
                    (find_unresolved_class_calls_terms classes e.indices
                        (find_unresolved_class_calls_terms classes e.params acc)))),
    Term.proj _ctor _idx inner => find_unresolved_class_calls_term classes inner acc,
}

#[partial]
def find_unresolved_class_calls_terms (classes : ClassIndex) (ts : List Term)
    (acc : List ClassMethodRef) : List ClassMethodRef := match ts {
    List.empty => acc,
    List.cons x rest => find_unresolved_class_calls_terms classes rest (find_unresolved_class_calls_term classes x acc),
}

#[partial]
def find_unresolved_class_calls_lit (classes : ClassIndex) (l : Literal) (acc : List ClassMethodRef) : List ClassMethodRef := match l {
    Literal.num _n _suffix => acc,
    Literal.flt _text _suffix => acc,
    Literal.str _s => acc,
    Literal.char _c => acc,
    Literal.if_ cond then_ else_ => find_unresolved_class_calls_term classes else_ (find_unresolved_class_calls_term classes then_ (find_unresolved_class_calls_term classes cond acc)),
    Literal.match_ scrutinee cases => find_unresolved_class_calls_cases classes cases (find_unresolved_class_calls_term classes scrutinee acc),
    Literal.struct_lit fields _type_name => find_unresolved_class_calls_struct_fields classes fields acc,
    Literal.struct_update base fields => find_unresolved_class_calls_struct_fields classes fields (find_unresolved_class_calls_term classes base acc),
}

#[partial]
def find_unresolved_class_calls_struct_fields (classes : ClassIndex) (fields : List StructLitField) (acc : List ClassMethodRef) : List ClassMethodRef :=
    match fields {
        List.empty => acc,
        List.cons f rest =>
            match f {
                StructLitField.mk _name value => find_unresolved_class_calls_struct_fields classes rest (find_unresolved_class_calls_term classes value acc),
            }
    }

#[partial]
def find_unresolved_class_calls_cases (classes : ClassIndex) (cases : List MatchCase) (acc : List ClassMethodRef) : List ClassMethodRef := match cases {
    List.empty => acc,
    List.cons c rest =>
        match c {
            MatchCase.mk _name _args body _fp _typ_name => find_unresolved_class_calls_cases classes rest (find_unresolved_class_calls_term classes body acc),
        },
}

#[partial]
def find_unresolved_class_calls_native (classes : ClassIndex) (n : Native) (acc : List ClassMethodRef) : List ClassMethodRef := match n {
    Native.mk _name _num_args args => find_unresolved_class_calls_opt_list classes args acc,
}

#[partial]
def find_unresolved_class_calls_con (classes : ClassIndex) (c : Con) (acc : List ClassMethodRef) : List ClassMethodRef := match c {
    Con.mk _name _typ_name _num_args args => find_unresolved_class_calls_opt_list classes args acc,
}

#[partial]
def find_unresolved_class_calls_opt_list (classes : ClassIndex) (args : List (Option Term)) (acc : List ClassMethodRef) : List ClassMethodRef := match args {
    List.empty => acc,
    List.cons opt_ rest =>
        match opt_ {
            Option.some t => find_unresolved_class_calls_opt_list classes rest (find_unresolved_class_calls_term classes t acc),
            Option.none => find_unresolved_class_calls_opt_list classes rest acc,
        },
}

/// One ordinary (non-class-method) def's own constraints -- needed so a
/// CALL SITE to a constrained def (e.g. `show_twice 5`, where
/// `show_twice` itself carries `[Show A]`) can also gain the dict
/// argument(s) Phase 3 added a matching PARAMETER for on its
/// definition -- Phase 3 only ever rewrites the definition side; this
/// is the call-site half of the same mechanism, needed for genuine
/// polymorphism (D5) to have anything to actually supply at a call
/// site in the first place.
pub type DefConstraintEntry {
    mk (name : NamePath) (constraints : List TypeConstraint),
}

/// Strip EVERY leading `Term.pi` binder, all three flavours included
/// (unlike `return_type_after_n_args`, which strips a fixed `n` and stops at
/// a quantifier) -- used to find a top-level def's own ULTIMATE codomain
/// regardless of arity, for `full_return_carrier`'s do-notation fallback
/// (see `resolve_class_call_term`'s doc comment).
#[partial]
pub def strip_all_leading_binders (typ : Term) : Term :=
    match typ {
        Term.pi _b _dom ret => strip_all_leading_binders ret,
        _ => typ,
    }

/// May a module whose path is `consumer` use this instance?
///
/// The same rule a declaration's visibility gets: `pub` everywhere, `priv`
/// only in the module that declares it, the default (package-private) in
/// its own mote, and an empty consumer path (codegen and the unit harness
/// build whole-program scopes with one) sees everything. A hidden instance
/// is not a candidate at all, which is how the boundary is enforced:
/// `Copy` fails closed to affine, and dispatch reports `instance_not_found`.
pub def owned_instance_visible (consumer : ModulePath) (o : OwnedInstance) : Bool :=
    if module_path_is_empty consumer then true
    else
        match o {
            OwnedInstance.mk owner ins =>
                match ins {
                    Instance.mk _ _ _ _ vis _ _ =>
                        match vis {
                            Visibility.pub_ => true,
                            Visibility.priv_ => modpath_eq owner consumer,
                            Visibility.package_private =>
                                match module_mote_of consumer {
                                    Option.none => true,
                                    Option.some c =>
                                        match module_mote_of owner {
                                            Option.none => true,
                                            Option.some o_mote => String.beq o_mote c,
                                        },
                                },
                        },
                },
        }

/// The instance list, in REGISTRATION ORDER, minus everything the
/// consumer's module may not see. Order matters: every matcher over a
/// class's candidates is first-match-wins.
#[partial]
def visible_owned_instances (consumer : ModulePath) (owned : List OwnedInstance) : List Instance :=
    match owned {
        List.empty => List.empty,
        List.cons o rest =>
            match o {
                OwnedInstance.mk _ ins =>
                    if owned_instance_visible consumer o
                    then List.cons ins (visible_owned_instances consumer rest)
                    else visible_owned_instances consumer rest,
            },
    }

def no_consumer : ModulePath := ModulePath.mk List.empty

def scope_resolve_instance (class_name : NamePath) (instance_key : InstanceKey) (s : Scope) : Result ScopeError Instance :=
    let candidates : List Instance := scope_instance_candidates_in s class_name in
    first_matching_instance candidates instance_key

/// Candidates for `cls_name` as seen from `scope`'s own module.
pub def scope_instance_candidates_in (scope : Scope) (cls_name : NamePath) : List Instance :=
    let sd : ScopeData := scope_globals scope in
    find_instances_by_class_in scope.module_id sd.instances cls_name

/// Candidates with NO consumer: every instance, hidden or not. For callers
/// that have only a `ScopeData` (tests, the harness). The type checker uses
/// `scope_instance_candidates_in`.
pub def scope_instance_candidates (sd : ScopeData) (cls_name : NamePath) : List Instance :=
    find_instances_by_class_in no_consumer sd.instances cls_name

/// Every instance in scope, whatever its class -- what a CONSTRAINT of a
/// different class than the matched instance's own (`[Add A] HAdd A A A`) is resolved against.
pub def scope_all_instances (sd : ScopeData) : List Instance :=
    all_scope_instances_in no_consumer sd.instances

/// The same list as seen from `scope`'s module.
pub def scope_all_instances_in (scope : Scope) : List Instance :=
    let sd : ScopeData := scope_globals scope in
    all_scope_instances_in scope.module_id sd.instances

def all_scope_instances_in (consumer : ModulePath) (insts : List ScopeInstance) : List Instance :=
    match insts {
        List.empty => List.empty,
        List.cons si rest =>
            match si {
                mk _ ins_list =>
                    list_append (visible_owned_instances consumer ins_list)
                        (all_scope_instances_in consumer rest),
            },
    }

def find_instances_by_class_in (consumer : ModulePath) (insts : List ScopeInstance) (cls_name : NamePath) : List Instance :=
    match insts {
        List.empty => List.empty,
        List.cons si rest =>
            match si {
                mk cn ins_list =>
                    if class_name_eq cn cls_name
                    then
                        list_append (visible_owned_instances consumer ins_list)
                            (find_instances_by_class_in consumer rest cls_name)
                    else find_instances_by_class_in consumer rest cls_name
            }
    }

def first_matching_instance (candidates : List Instance) (key : InstanceKey) : Result ScopeError Instance :=
    match candidates {
        List.empty => err (ScopeError.instance_not_found key),
        List.cons ins rest =>
            if instance_key_matches ins key
            then ok ins
            else first_matching_instance rest key
    }

def instance_key_matches (ins : Instance) (key : InstanceKey) : Bool :=
    match ins {
        mk _ cls_name constraints ins_args _ _ _ =>
            match key {
                mk key_cls _ key_args =>
                    if class_name_eq cls_name key_cls
                    then term_args_match ins_args key_args
                    else false
            }
    }

/// Compare instance type args (List Term) against key type args (List Param).
/// Extracts type_ field from each Param and uses term_similar_pairwise.
def term_args_match (ins_args : List Term) (key_args : List Param) : Bool :=
    match ins_args {
        List.empty =>
            match key_args {
                List.empty => true,
                _ => false,
            },
        List.cons t rest_ins =>
            match key_args {
                List.empty => false,
                List.cons p rest_key =>
                    match p {
                        mk _ p_typ _ _ _ =>
                            if Similar.similar t p_typ
                            then term_args_match rest_ins rest_key
                            else false,
                    },
            },
    }

// --- list_append helper (prelude List.append is curried) ---
//
// `ys`-empty short-circuit, checked once rather than per recursive step
// -- see `lang/module.mo`'s own `list_append`/`merge_instances` doc
// comment for why this matters on `merge_scope_data`'s hot path.

def list_append {A : Type} (xs : List A) (ys : List A) : List A :=
    match ys {
        List.empty => xs,
        List.cons _ _ => list_append_go xs ys
    }

def list_append_go {A : Type} (xs : List A) (ys : List A) : List A :=
    match xs {
        List.empty => ys,
        List.cons x rest => List.cons x (list_append_go rest ys)
    }

// Exports
// infix (++) := list_append

// Regression test for the `unresolved global: Map.empty` evaluator
// limitation documented on `lang/types.mo`'s `use std.map {}` — verifies
// `scope_data_empty`'s `def_refs := Map.empty` actually resolves and
// round-trips through `scope_data_find_def` at runtime.
#[test]
def test_scope_data_empty_lookup_misses : Bool :=
    let sd := scope_data_empty in
    match scope_data_find_def sd (NamePath.mk List.empty) {
        Option.some _ => false,
        Option.none => true
    }

// Regression test for `scope_data_find_all_inductives_by_constructor`'s
// POSITIONAL `ScopeData` pattern: it binds one variable per field, so
// adding a field to `ScopeData` (`def_bodies` was the most recent) without
// widening that pattern makes every call fail at RUNTIME with "expected
// N constructor fields, got N+1" -- an abort with no location and no
// def name, which took down the whole self-hosted `check lang/scope.mo`
// (and `lang/module.mo`) run rather than reporting a diagnostic. No
// static arity check catches it: `mk _ _ _ x _ _ _ _ _ _` typechecks fine
// against an 11-field struct. This test calls the function against a
// REAL `ScopeData` (not just constructing one), which is exactly what
// the crashing path did.
#[test]
def test_find_all_inductives_by_constructor_matches_scope_data_arity : Bool :=
    let ind_name : NamePath := NamePath.mk (List.cons (Identifier.id "Pair2") List.empty) in
    let con_name : NamePath := NamePath.mk (List.cons (Identifier.id "both") List.empty) in
    let cn : InductConstructor := InductConstructor.mk con_name List.empty (Term.sort (SortLevel.concrete 1)) in
    let ind : Inductive := Inductive.mk ind_name List.empty (Term.sort (SortLevel.concrete 1))
        (List.cons cn List.empty) List.empty Visibility.package_private in
    let sd : ScopeData := scope_data_add_inductive scope_data_empty ind in
    match scope_data_find_all_inductives_by_constructor sd con_name {
        List.cons _ _ => true,
        List.empty => false,
    }

// Regression tests for `build_scope_one_decl`'s wildcard arm covering
// the 3 macro-expansion-phase `Decl` variants (def_macro_d/decl_gen_d/
// macro_call_d) — this codebase has no static match-exhaustiveness
// check, so a missing arm here would silently typecheck fine and only
// crash at RUNTIME the instant a real decl of one of these variants
// reached this function (which real corpus `.mo` files now do, once
// they successfully parse). These prove the fix is real: each
// constructs a real value of the new variant and confirms
// `build_scope_one_decl` handles it (a no-op — scope stays empty)
// without crashing.

def dummy_macro_call_decl : Decl :=
    let name : Identifier := Identifier.id "foo" in
    let no_args : List Term := List.empty in
    Decl.macro_call_d name no_args

def dummy_def_macro_decl : Decl :=
    let np : NamePath := NamePath.mk (List.cons (Identifier.id "foo") List.empty) in
    let no_constraints : List TypeConstraint := List.empty in
    let no_attrs : List Attribute := List.empty in
    Decl.def_macro_d (Def.mk np Term.hole Term.hole no_constraints no_attrs Visibility.package_private List.empty)

def dummy_decl_gen_decl : Decl :=
    let np : NamePath := NamePath.mk (List.cons (Identifier.id "foo") List.empty) in
    let no_params : List Param := List.empty in
    let no_decls : List Decl := List.empty in
    let no_attrs : List Attribute := List.empty in
    Decl.decl_gen_d np no_params no_decls no_attrs

#[test]
def test_build_scope_one_decl_macro_call_d_is_noop : Bool :=
    let sd := scope_data_empty in
    let path : ModulePath := ModulePath.mk List.empty in
    let sd2 := build_scope_one_decl dummy_macro_call_decl path sd in
    match scope_data_find_def sd2 (NamePath.mk (List.cons (Identifier.id "foo") List.empty)) {
        Option.some _ => false,
        Option.none => true
    }

#[test]
def test_build_scope_one_decl_def_macro_d_is_noop : Bool :=
    let sd := scope_data_empty in
    let path : ModulePath := ModulePath.mk List.empty in
    let sd2 := build_scope_one_decl dummy_def_macro_decl path sd in
    match scope_data_find_def sd2 (NamePath.mk (List.cons (Identifier.id "foo") List.empty)) {
        Option.some _ => false,
        Option.none => true
    }

#[test]
def test_build_scope_one_decl_decl_gen_d_is_noop : Bool :=
    let sd := scope_data_empty in
    let path : ModulePath := ModulePath.mk List.empty in
    let sd2 := build_scope_one_decl dummy_decl_gen_decl path sd in
    match scope_data_find_def sd2 (NamePath.mk (List.cons (Identifier.id "foo") List.empty)) {
        Option.some _ => false,
        Option.none => true
    }

// --- Infix operator resolution tests ---

def dummy_infixes : List Infix :=
    let plus : Infix := { operator := Operator.mk "+", name := NamePath.mk (List.cons (Identifier.id "I64") (List.cons (Identifier.id "add") List.empty)) } in
    List.cons plus List.empty

#[test]
def test_lookup_infix_found : Bool :=
    match lookup_infix dummy_infixes "+" {
        Option.some target => String.beq (show_name_path target) "I64.add",
        Option.none => false,
    }

#[test]
def test_lookup_infix_not_found : Bool :=
    match lookup_infix dummy_infixes "==" {
        Option.some _ => false,
        Option.none => true,
    }

#[test]
def test_resolve_infix_term_bare_op_var : Bool :=
    let op_var : Term := Term.var 0 (DebugName.named (Identifier.id "+")) in
    match resolve_infix_term dummy_infixes op_var {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => String.beq (show_identifier id) "I64.add",
                DebugName.unnamed => false,
            },
        _ => false,
    }

/// The actual shape `expr_climb_op_rhs_expr` produces for `n + 1`:
/// `app (app (var "+") n) one`. Only the operator var's own name
/// should change; `n`/`one` pass through untouched (structural
/// recursion via `term_map_children`).
#[test]
def test_resolve_infix_term_full_application : Bool :=
    let op_var : Term := Term.var 0 (DebugName.named (Identifier.id "+")) in
    let n_var : Term := Term.var 0 (DebugName.named (Identifier.id "n")) in
    let one_lit : Term := Term.lit (Literal.num 1 NumSuffix.i64) in
    let combined : Term := Term.app (Term.app op_var n_var) one_lit in
    match resolve_infix_term dummy_infixes combined {
        Term.app fun_outer arg_outer =>
            match arg_outer {
                Term.lit _ =>
                    match fun_outer {
                        Term.app fun_inner arg_inner =>
                            (match fun_inner {
                                Term.var _ dbg =>
                                    match dbg {
                                        DebugName.named id => String.beq (show_identifier id) "I64.add",
                                        DebugName.unnamed => false,
                                    },
                                _ => false,
                            }) &&
                            (match arg_inner {
                                Term.var _ dbg2 =>
                                    match dbg2 {
                                        DebugName.named id2 => String.beq (show_identifier id2) "n",
                                        DebugName.unnamed => false,
                                    },
                                _ => false,
                            }),
                        _ => false,
                    },
                _ => false,
            },
        _ => false,
    }

/// An ordinary named var that just happens NOT to be a registered
/// operator (e.g. a real function called "n") passes through
/// unchanged, not rewritten.
#[test]
def test_resolve_infix_term_non_operator_var_unchanged : Bool :=
    let n_var : Term := Term.var 0 (DebugName.named (Identifier.id "n")) in
    match resolve_infix_term dummy_infixes n_var {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => String.beq (show_identifier id) "n",
                DebugName.unnamed => false,
            },
        _ => false,
    }

#[test]
def test_collect_infixes_finds_declared_operator : Bool :=
    let op := Operator.mk "+" in
    let target := NamePath.mk (List.cons (Identifier.id "I64") (List.cons (Identifier.id "add") List.empty)) in
    let decl_list : List Decl := List.cons (Decl.infix_d op target Visibility.package_private) List.empty in
    match collect_infixes decl_list {
        List.cons inf rest =>
            (match inf { Infix.mk o _ => String.beq (show_operator o) "+" }) &&
            (match rest { List.empty => true, List.cons _ _ => false }),
        List.empty => false,
    }

#[test]
def test_collect_infixes_ignores_other_decls : Bool :=
    let decl_list : List Decl := List.cons dummy_macro_call_decl List.empty in
    match collect_infixes decl_list {
        List.empty => true,
        List.cons _ _ => false,
    }

#[test]
def test_resolve_infix_decls_rewrites_def_body : Bool :=
    let op_var : Term := Term.var 0 (DebugName.named (Identifier.id "+")) in
    let n_var : Term := Term.var 0 (DebugName.named (Identifier.id "n")) in
    let one_lit : Term := Term.lit (Literal.num 1 NumSuffix.i64) in
    let body : Term := Term.app (Term.app op_var n_var) one_lit in
    let name : NamePath := NamePath.mk (List.cons (Identifier.id "helper") List.empty) in
    let d := Def.mk name Term.hole body List.empty List.empty Visibility.package_private List.empty in
    let decl_list : List Decl := List.cons (Decl.def_d d) List.empty in
    match resolve_infix_decls dummy_infixes decl_list {
        List.cons resolved_decl _ =>
            match resolved_decl {
                Decl.def_d resolved_def =>
                    match resolved_def {
                        Def.mk {term := resolved_body, ..} =>
                            match resolved_body {
                                Term.app fun_outer _ =>
                                    match fun_outer {
                                        Term.app fun_inner _ =>
                                            match fun_inner {
                                                Term.var _ dbg =>
                                                    match dbg {
                                                        DebugName.named id => String.beq (show_identifier id) "I64.add",
                                                        DebugName.unnamed => false,
                                                    },
                                                _ => false,
                                            },
                                        _ => false,
                                    },
                                _ => false,
                            },
                    },
                _ => false,
            },
        List.empty => false,
    }

// --- Phase 2 (dictionary-passing plan) tests ---

/// Fixture: `class BEq A { def beq : A -> A -> Bool }`.
#[partial]
def dummy_beq_class : Class :=
    let a_param := param_many (Identifier.id "A") (Term.sort (SortLevel.concrete 1)) in
    let beq_method := ClassDef.mk (Identifier.id "beq") Term.hole Option.none in
    Class.mk (Identifier.id "BEq") (List.cons a_param List.empty) List.empty
        (List.cons beq_method List.empty) Visibility.package_private Option.none List.empty

/// Fixture: `instance BEq Bool { def beq := <true_body> }`.
#[partial]
def dummy_beq_bool_instance : Instance :=
    let cls_name := NamePath.mk (List.cons (Identifier.id "BEq") List.empty) in
    let bool_arg := Term.var 0 (DebugName.named (Identifier.id "Bool")) in
    let beq_name := NamePath.mk (List.cons (Identifier.id "beq") List.empty) in
    let true_body := Term.var 0 (DebugName.named (Identifier.id "true")) in
    let beq_def := Def.mk beq_name Term.hole true_body List.empty List.empty Visibility.package_private List.empty in
    Instance.mk (Identifier.id "_") cls_name List.empty (List.cons bool_arg List.empty)
        Visibility.package_private List.empty (List.cons beq_def List.empty)

#[test]
def test_promote_instance_defs_mangled_method_name : Bool :=
    let decl_list := List.cons (Decl.class_d dummy_beq_class) (List.cons (Decl.instance_d dummy_beq_bool_instance) List.empty) in
    let promoted := promote_instance_defs decl_list in
    decl_list_has_def_named promoted "BEq_Bool_beq"

#[test]
def test_promote_instance_defs_dict_value_name : Bool :=
    let decl_list := List.cons (Decl.class_d dummy_beq_class) (List.cons (Decl.instance_d dummy_beq_bool_instance) List.empty) in
    let promoted := promote_instance_defs decl_list in
    decl_list_has_def_named promoted "__Dict_BEq_Bool"

#[test]
def test_promote_instance_defs_is_additive : Bool :=
    let decl_list := List.cons (Decl.class_d dummy_beq_class) (List.cons (Decl.instance_d dummy_beq_bool_instance) List.empty) in
    let promoted := promote_instance_defs decl_list in
    // The original instance_d decl stays in place -- promotion is
    // additive, not a rewrite.
    decl_list_has_instance_named promoted "BEq"

#[test]
def test_promote_instance_defs_missing_method_skips_instance : Bool :=
    // A class declaring TWO methods, an instance only implementing one
    // -- promote_instance's own Option.none path (build_dict_fields
    // finds a missing method) should skip this instance entirely
    // (neither its dict value nor its one real method gets promoted),
    // not half-emit a broken dictionary.
    let show_method := ClassDef.mk (Identifier.id "show") Term.hole Option.none in
    let extra_method := ClassDef.mk (Identifier.id "extra") Term.hole Option.none in
    let cls := Class.mk (Identifier.id "Show") List.empty List.empty
        (List.cons show_method (List.cons extra_method List.empty)) Visibility.package_private Option.none List.empty in
    let cls_name := NamePath.mk (List.cons (Identifier.id "Show") List.empty) in
    let show_name := NamePath.mk (List.cons (Identifier.id "show") List.empty) in
    let show_def := Def.mk show_name Term.hole (mk_i64_dummy 1) List.empty List.empty Visibility.package_private List.empty in
    let ins := Instance.mk (Identifier.id "_") cls_name List.empty List.empty
        Visibility.package_private List.empty (List.cons show_def List.empty) in
    let decl_list := List.cons (Decl.class_d cls) (List.cons (Decl.instance_d ins) List.empty) in
    let promoted := promote_instance_defs decl_list in
    not (decl_list_has_def_named promoted "Show_show") && not (decl_list_has_def_named promoted "__Dict_Show")

/// Fixture: `class Cmp A { def lt : A; def lte : A := A }` -- the default
/// body is just the class param, so the substitution is observable.
#[partial]
def dummy_cmp_class : Class :=
    let a_param := param_many (Identifier.id "A") (Term.sort (SortLevel.concrete 1)) in
    let a_ref := Term.var (0 - 1) (DebugName.named (Identifier.id "A")) in
    let lt_method := ClassDef.mk (Identifier.id "lt") a_ref Option.none in
    let lte_method := ClassDef.mk (Identifier.id "lte") a_ref (Option.some a_ref) in
    Class.mk (Identifier.id "Cmp") (List.cons a_param List.empty) List.empty
        (List.cons lt_method (List.cons lte_method List.empty)) Visibility.package_private Option.none List.empty

#[partial]
def dummy_cmp_bool_decls : List Decl :=
    let cls_name := NamePath.mk (List.cons (Identifier.id "Cmp") List.empty) in
    let bool_arg := Term.var (0 - 1) (DebugName.named (Identifier.id "Bool")) in
    let lt_name := NamePath.mk (List.cons (Identifier.id "lt") List.empty) in
    let lt_def := Def.mk lt_name Term.hole (mk_i64_dummy 1) List.empty List.empty Visibility.package_private List.empty in
    let ins := Instance.mk (Identifier.id "_") cls_name List.empty (List.cons bool_arg List.empty)
        Visibility.package_private List.empty (List.cons lt_def List.empty) in
    List.cons (Decl.class_d dummy_cmp_class) (List.cons (Decl.instance_d ins) List.empty)

#[test]
def test_promote_instance_defs_class_default_fills_omitted_method : Bool :=
    let promoted := promote_instance_defs dummy_cmp_bool_decls in
    decl_list_has_def_named promoted "Cmp_Bool_lt" &&
    decl_list_has_def_named promoted "Cmp_Bool_lte" &&
    decl_list_has_def_named promoted "__Dict_Cmp_Bool"

#[test]
def test_promote_instance_defs_class_default_substitutes_class_param : Bool :=
    let promoted := promote_instance_defs dummy_cmp_bool_decls in
    match decl_list_def_named promoted "Cmp_Bool_lte" {
        Option.none => false,
        Option.some d =>
            match d {
                Def.mk {typ := t, term := b, ..} =>
                    term_is_named_var t "Bool" && term_is_named_var b "Bool",
            },
    }

/// `class Swap A B { def pick : A := B }` instantiated at `Swap B A`: the
/// substitution must be simultaneous, or `A := B` is rewritten again by
/// `B := A`.
#[partial]
def swap_decls : List Decl :=
    let a_ref := Term.var (0 - 1) (DebugName.named (Identifier.id "A")) in
    let b_ref := Term.var (0 - 1) (DebugName.named (Identifier.id "B")) in
    let ty := Term.sort (SortLevel.concrete 1) in
    let pick := ClassDef.mk (Identifier.id "pick") a_ref (Option.some b_ref) in
    let cls := Class.mk (Identifier.id "Swap")
        (List.cons (param_many (Identifier.id "A") ty) (List.cons (param_many (Identifier.id "B") ty) List.empty))
        List.empty (List.cons pick List.empty) Visibility.package_private Option.none List.empty in
    let cls_name := NamePath.mk (List.cons (Identifier.id "Swap") List.empty) in
    let ins := Instance.mk (Identifier.id "_") cls_name List.empty
        (List.cons b_ref (List.cons a_ref List.empty))
        Visibility.package_private List.empty List.empty in
    List.cons (Decl.class_d cls) (List.cons (Decl.instance_d ins) List.empty)

#[test]
def test_promote_instance_defs_class_default_subst_is_simultaneous : Bool :=
    let promoted := promote_instance_defs swap_decls in
    match decl_list_def_named promoted "Swap_B_A_pick" {
        Option.none => false,
        Option.some d =>
            match d {
                Def.mk {typ := t, term := b, ..} =>
                    term_is_named_var t "B" && term_is_named_var b "A",
            },
    }

#[partial]
def term_is_named_var (t : Term) (name : String) : Bool :=
    match t {
        Term.var _ dbg =>
            match dbg {
                DebugName.named id => String.beq (show_identifier id) name,
                DebugName.unnamed => false,
            },
        _ => false,
    }

#[partial]
def decl_list_def_named (decl_list : List Decl) (name : String) : Option Def :=
    match decl_list {
        List.empty => Option.none,
        List.cons d rest =>
            match d {
                Decl.def_d def_ =>
                    match def_ {
                        Def.mk {name := n, ..} =>
                            if String.beq (show_name_path n) name
                            then Option.some def_
                            else decl_list_def_named rest name,
                    },
                _ => decl_list_def_named rest name,
            },
    }

#[partial]
def mk_i64_dummy (n : I64) : Term := Term.lit (Literal.num n NumSuffix.i64)

#[partial]
def decl_list_has_def_named (decl_list : List Decl) (name : String) : Bool :=
    match decl_list {
        List.empty => false,
        List.cons d rest =>
            match d {
                Decl.def_d def_ =>
                    match def_ {
                        Def.mk {name := dname, ..} =>
                            if String.beq (show_name_path dname) name
                            then true
                            else decl_list_has_def_named rest name,
                    },
                _ => decl_list_has_def_named rest name,
            },
    }

#[partial]
def decl_list_has_instance_named (decl_list : List Decl) (cls_str : String) : Bool :=
    match decl_list {
        List.empty => false,
        List.cons d rest =>
            match d {
                Decl.instance_d ins =>
                    match ins {
                        Instance.mk _ cls_name _ _ _ _ _ =>
                            if String.beq (show_name_path cls_name) cls_str
                            then true
                            else decl_list_has_instance_named rest cls_str,
                    },
                _ => decl_list_has_instance_named rest cls_str,
            },
    }

// --- Phase 3 (dictionary-passing plan) tests ---

/// `[Show A]` on a value-level def, with `Show` a dictionary class.
def phase3_show_constraint : TypeConstraint :=
    TypeConstraint.mk (NamePath.mk (List.cons (Identifier.id "Show") List.empty)) (List.cons (Identifier.id "A") List.empty)

def phase3_dict_classes : NameSet :=
    name_set_insert (Identifier.id "Show") name_set_empty

def phase3_string_typ : Term :=
    Term.pi binder_anon Term.hole (Term.var 0 (DebugName.named (Identifier.id "String")))

#[test]
def test_add_constraint_dict_params_adds_pi_and_lam : Bool :=
    // def show_twice [Show A] (x : A) : String := Show.show x
    let show_call := Term.app (Term.var 1 (DebugName.named (Identifier.id "Show.show"))) (Term.var 0 (DebugName.named (Identifier.id "x"))) in
    let orig_term := Term.lam (binder_named (Identifier.id "x")) Term.hole show_call in
    let d := Def.mk (NamePath.mk (List.cons (Identifier.id "show_twice") List.empty)) phase3_string_typ orig_term
        (List.cons phase3_show_constraint List.empty) List.empty Visibility.package_private List.empty in
    match add_constraint_dict_params phase3_dict_classes d {
        Def.mk {typ := new_typ, term := new_term, ..} =>
            match new_typ {
                Term.pi _ _ rest_typ => Similar.similar rest_typ phase3_string_typ,
                _ => false,
            } &&
            match new_term {
                Term.lam _ _ rest_term => Similar.similar rest_term orig_term,
                _ => false,
            },
    }

/// The parameter comes from the DECLARATION: a body that never names
/// `Show` still takes the dictionary (its arity must not depend on what
/// resolution later finds inside it).
#[test]
def test_add_constraint_dict_params_ignores_the_body : Bool :=
    let body := Term.lit (Literal.num 42 NumSuffix.i64) in
    let d := Def.mk (NamePath.mk [Identifier.id "unrelated"]) phase3_string_typ body
        (List.cons phase3_show_constraint List.empty) List.empty Visibility.package_private List.empty in
    match add_constraint_dict_params phase3_dict_classes d {
        Def.mk {typ := new_typ, ..} =>
            match new_typ {
                Term.pi _ _ rest_typ => Similar.similar rest_typ phase3_string_typ,
                _ => false,
            },
    }

/// A class with no dictionary (absent from the map: a method-less
/// marker class) adds nothing.
#[test]
def test_add_constraint_dict_params_skips_dictionaryless_class : Bool :=
    let body := Term.lit (Literal.num 42 NumSuffix.i64) in
    let d := Def.mk (NamePath.mk [Identifier.id "unrelated"]) phase3_string_typ body
        (List.cons phase3_show_constraint List.empty) List.empty Visibility.package_private List.empty in
    match add_constraint_dict_params name_set_empty d {
        Def.mk {typ := new_typ, ..} => Similar.similar new_typ phase3_string_typ,
    }

/// A def returning a type (`Lens [Functor F] ... : Type`) is expanded as
/// a type, never called, so it takes no dictionary.
#[test]
def test_add_constraint_dict_params_skips_type_level_def : Bool :=
    let typ := Term.pi binder_anon Term.hole (Term.sort (SortLevel.concrete 1)) in
    let body := Term.lam (binder_named (Identifier.id "x")) Term.hole (Term.var 0 (DebugName.named (Identifier.id "x"))) in
    let d := Def.mk (NamePath.mk [Identifier.id "Alias"]) typ body
        (List.cons phase3_show_constraint List.empty) List.empty Visibility.package_private List.empty in
    match add_constraint_dict_params phase3_dict_classes d {
        Def.mk {typ := new_typ, ..} => Similar.similar new_typ typ,
    }

// Regression test for `last_segment_of`'s dotted-single-segment gap: a
// def declared with an already-qualified own name (`def IO.println (...)`)
// parses to a ONE-element ModulePath whose sole Identifier's TEXT is
// "IO.println" (`def_to_decl`, lang/parser.mo), not two separate
// ModulePath segments -- `last_segment_of` must split on the trailing
// '.' inside that single segment too, or `lookup_def_type`'s carrier-
// inference caller silently fails to match a bare "println" query
// against it, exactly the bug that left do-notation's `Monad.bind`
// unresolved over a call to a native/qualified-name def like
// `IO.println` (undefined `@Monad_bind` at link time).
#[test]
def test_last_segment_splits_dotted_single_segment_name : Bool :=
    let mp := NamePath.mk (List.cons (Identifier.id "IO.println") List.empty) in
    Similar.similar (last_segment mp) (Identifier.id "println")

#[test]
def test_last_segment_leaves_undotted_single_segment_name_unchanged : Bool :=
    let mp := NamePath.mk (List.cons (Identifier.id "greet") List.empty) in
    Similar.similar (last_segment mp) (Identifier.id "greet")

#[test]
def test_lookup_def_type_finds_dotted_own_name_def_by_bare_query : Bool :=
    let println_typ := Term.pi binder_anon (Term.var 0 (DebugName.named (Identifier.id "String")))
        (Term.app (Term.var 0 (DebugName.named (Identifier.id "IO"))) (Term.var 0 (DebugName.named (Identifier.id "Unit")))) in
    let dname : NamePath := NamePath.mk (List.cons (Identifier.id "IO.println") List.empty) in
    let d : Def := {
        name := dname,
        typ := println_typ,
        term := Term.hole,
        constraints := List.empty,
        attrs := List.empty,
        vis := Visibility.pub_,
        params := List.empty,
    } in
    // Goes through `collect_def_types` rather than hand-building the
    // table: the bare-query answer depends on the builder registering
    // each def under its last segment as well as its full dotted name,
    // so testing the pair together is what actually covers the
    // behaviour this test is named for.
    // `List.empty` known-names: this fixture's `Term.var`s are de Bruijn
    // `0`, not the `sentinel` a free type variable carries, so `free_vars`
    // reports nothing to wrap and the registered type is the fixture's own.
    match lookup_def_type (collect_def_types List.empty (List.cons (Decl.def_d d) List.empty)) (Identifier.id "println") {
        Option.some _ => true,
        Option.none => false,
    }

// Regression test for `infer_carrier_type`'s `Literal.if_` gap: the
// self-hosted test driver's own synthesized summary line chains
// `+`/`HAdd.add` over TWO if-expression operands
// (`synth_sum_expr`, codegen/test_driver.mo:
// `(if test_one then 1 else 0) + (if test_two then 1 else 0)`) --
// `literal_carrier_type` only covers bare `num`/`str` literals, so
// this fell through to `None`, leaving `HAdd.add` unresolved and
// naively dot-to-underscore-renamed at codegen into an undefined
// `@HAdd_add` symbol (confirmed via direct repro, `monad test` on a
// file with 2+ `#[test]` defs).
#[test]
def test_infer_carrier_type_recurses_into_if_branches : Bool :=
    let if_term := Term.lit (Literal.if_ (Term.var 0 (DebugName.named (Identifier.id "cond")))
        (Term.lit (Literal.num 1 NumSuffix.i64)) (Term.lit (Literal.num 0 NumSuffix.i64))) in
    match infer_carrier_type List.empty List.empty str_map_empty List.empty if_term {
        Option.some _ => true,
        Option.none => false,
    }

#[test]
def test_infer_carrier_type_if_branch_none_falls_through_to_else : Bool :=
    // THEN branch is a bare bound var with no local type (uninformative);
    // carrier must still be found from the ELSE branch.
    let if_term := Term.lit (Literal.if_ (Term.var 0 (DebugName.named (Identifier.id "cond")))
        (Term.var 1 (DebugName.named (Identifier.id "uninformative"))) (Term.lit (Literal.str "x"))) in
    match infer_carrier_type List.empty List.empty str_map_empty List.empty if_term {
        Option.some _ => true,
        Option.none => false,
    }

// A universe placeholder is UNINFORMATIVE as a carrier. This is a
// regression pin with a measured history: W1.1's lowering flip made the
// parser emit `Term.sort (concrete 1)` where it had emitted
// `Term.type_ 1`, and because this function only recognised the old
// spelling, an un-annotated lambda parameter started reading as a REAL
// carrier. `lam_binder_type` then kept the placeholder instead of taking
// the callee's signature hint, so `fn x acc => x + acc` resolved `+`
// against the class's own parameter `A`, matched
// `instance [Add A] HAdd A A A` -- whose field is the mutually-recursive
// `instance [HAdd A A A] Add A` -- and the driver self-called until GC
// died (`driver exited -1` on both foldable files and
// `examples/iteration_advanced.mo`).
//
// This pin used to assert BOTH spellings as a pair, because the
// regression was precisely a test that covered one of them and not the
// other. There is one spelling now, so the pair has collapsed into the
// single assertion below. The history is kept because what has not
// changed is the reason a pin has to be here at all.
#[test]
def test_expected_carrier_of_rejects_a_sort : Bool :=
    match expected_carrier_of (Term.sort (SortLevel.concrete 1)) {
        Option.none => true,
        Option.some _ => false,
    }

// `placeholder_carrier` is the mirror of `expected_carrier_of` above, and
// this pin exists for the same reason: the ONLY way this one fell behind
// was a test that covered one spelling and not the other.
// `placeholder_carrier` gates two real dispatch decisions --
// `demote_uninformative_carriers` and `find_constraint_bound_carrier_
// any` -- so a spelling it does not recognise is a placeholder that
// outranks every real carrier behind it in a first-that-wins search. The
// pair has collapsed with the spelling, exactly as above.
#[test]
def test_placeholder_carrier_accepts_a_sort : Bool :=
    placeholder_carrier (Term.sort (SortLevel.concrete 1))
        && placeholder_carrier Term.hole

/// ...and still rejects a REAL carrier, so the arm above did not turn
/// the predicate into "everything is a placeholder".
#[test]
def test_placeholder_carrier_rejects_a_real_carrier : Bool :=
    Bool.not (placeholder_carrier (carrier_var "List"))

// `collect_forall_names` is the third site that opens a binder chain and
// has to tell a LEVEL binder from a type-variable binder. The names it
// returns are exactly what `bind_params_against_args` may bind against a
// call's arguments, and a level variable must never be in that set.

/// A type-variable binder IS collected. (Before R2 this was `wrap_forall`'s
/// sort-at-1 marker; the tag says the same thing now.)
#[test]
def test_collect_forall_names_keeps_a_term_binder : Bool :=
    let b : Binder := binder_binder (Identifier.id "A") in
    let t : Term := Term.pi b (Term.sort (SortLevel.concrete 1)) Term.hole in
    match collect_forall_names t {
        List.cons hd rest =>
            List.is_empty rest && Similar.similar hd (Identifier.id "A"),
        List.empty => false,
    }

/// A level binder is NOT.
#[test]
def test_collect_forall_names_skips_a_level_binder : Bool :=
    let b : Binder := binder_level (Identifier.id "u") in
    let t : Term := Term.pi b (Term.sort (SortLevel.concrete 0)) Term.hole in
    List.is_empty (collect_forall_names t)

/// The shape `elaborate_type` actually builds -- a level binder OUTSIDE
/// a term binder. The walk has to skip the outer one and keep going
/// rather than stop at it, which is what separates this from the two
/// single-binder pins above.
#[test]
def test_collect_forall_names_skips_a_level_binder_and_keeps_going : Bool :=
    let inner : Term := Term.pi (binder_binder (Identifier.id "A")) (Term.sort (SortLevel.concrete 1)) Term.hole in
    let t : Term := Term.pi (binder_level (Identifier.id "u")) (Term.sort (SortLevel.concrete 0)) inner in
    match collect_forall_names t {
        List.cons hd rest =>
            List.is_empty rest && Similar.similar hd (Identifier.id "A"),
        List.empty => false,
    }

#[test]
def test_bare_ctor_name_splits_dotted_and_double_colon : Bool :=
    Similar.similar (bare_ctor_name (Identifier.id "Option.some")) (Identifier.id "some")
    && Similar.similar (bare_ctor_name (Identifier.id "prelude::Option::some")) (Identifier.id "some")
    && Similar.similar (bare_ctor_name (Identifier.id "some")) (Identifier.id "some")

// Regression tests for the class-side hint channel's own variable set
// (`class_method_var_names` / `collect_recurring_domain_names`).
//
// `class Foldable (T : Type -> Type) { def foldl (f : B -> A -> B) (z :
// B) (t : T A) : B }` declares its accumulator type `B` as a BARE domain
// -- it is never an argument applied to a class parameter, so the walk
// that keyed on class parameters alone never put it in the wildcard set,
// and `sig_arg_bindings` (which binds only names it recognizes as
// variables) could not solve it from the call's own `0` argument. The
// lambda's accumulator binder then stayed the leaked signature variable
// `B`; carrier inference read `B` off it; `B` matched the prelude's
// wildcard-headed `instance [HAdd A A A] Add A`; and the emitted
// dictionary self-recursed (`HAdd_A_A_A_add (__Dict_Add_A ())`) until the
// driver died. Measured end to end: `init/src/foldable_tests.mo` and
// `init/src/foldable_tests_fold.mo` went from `driver exited -1` to
// 24/24, and the emitted call now carries `number::__Dict_Add_I64`.

/// A bare named type variable in a declared type -- see `foldl_hint_sig`.
def hint_var (s : String) : Term :=
    Term.var 0 (DebugName.named (Identifier.id s))

/// `Foldable.foldl`'s own class-side signature, written in the class
/// parameter `T` applied to the method's own variables: `(B -> A -> B) ->
/// B -> T A -> B`.
def foldl_hint_sig : Term :=
    Term.pi binder_anon (Term.pi binder_anon (hint_var "B") (Term.pi binder_anon (hint_var "A") (hint_var "B")))
        (Term.pi binder_anon (hint_var "B")
            (Term.pi binder_anon (Term.app (hint_var "T") (hint_var "A")) (hint_var "B")))

#[test]
def test_final_result_type_peels_the_pi_chain : Bool :=
    match final_result_type foldl_hint_sig {
        Term.var _ dbg => match dbg {
            DebugName.named id => Similar.similar id (Identifier.id "B"),
            DebugName.unnamed => false,
        },
        _ => false,
    }

#[test]
def test_collect_recurring_domain_names_finds_the_bare_accumulator : Bool :=
    id_member (Identifier.id "B") (collect_recurring_domain_names foldl_hint_sig)

#[test]
def test_collect_recurring_domain_names_skips_a_concrete_domain : Bool :=
    // `Path` stands alone as a domain but recurs nowhere else in the
    // signature -- it names a TYPE, not a parameter (`def parse (s :
    // Path) : A`), and binding it would rewrite the parameter's own
    // declared type from whatever a caller's argument happened to infer.
    let sig : Term := Term.pi binder_anon (hint_var "Path") (hint_var "A") in
    Bool.not (id_member (Identifier.id "Path") (collect_recurring_domain_names sig))

#[test]
def test_class_method_var_names_includes_bare_domains : Bool :=
    let params : List Param := List.cons (Param.mk (Identifier.id "T") Term.hole Multiplicity.many Option.none List.empty) List.empty in
    let no_constraints : List TypeConstraint := List.empty in
    let no_methods : List ClassDef := List.empty in
    let cls : Class := Class.mk (Identifier.id "Foldable") params no_constraints no_methods Visibility.package_private Option.none List.empty in
    let names : List Identifier := class_method_var_names cls foldl_hint_sig in
    // `T` from the class's own parameters, `A` from `T A`, `B` from the
    // bare accumulator domain.
    id_member (Identifier.id "T") names
    && id_member (Identifier.id "A") names
    && id_member (Identifier.id "B") names

// --- Qualified-name re-split (`split_qualified_identifier`) ---
//
// `lower_parse.mo` flattens a parsed `NameRef.nqn` to a `DebugName`
// string and every checker call site rebuilds it as a bare `nid`, so
// `resolve_name_in_scope`'s `nqn` arm was unreachable and every
// qualified reference reported `unknown variable`. These pin the
// recovery that makes that arm live.

#[test]
def test_split_qualified_simple : Bool :=
    match split_qualified_identifier (Identifier.id "std::process::process_id") {
        Option.some qn =>
            String.beq (show_module_path qn.qmod) "std.process"
                && String.beq (show_name_path qn.qname) "process_id",
        Option.none => false,
    }

/// The NAME half may itself be dotted (`IO.println` is how std declares
/// most of its defs), and it must survive intact -- splitting on the
/// last separator of ANY kind would cut it down to `println`.
#[test]
def test_split_qualified_keeps_dotted_name_half : Bool :=
    match split_qualified_identifier (Identifier.id "std::io::IO.println") {
        Option.some qn =>
            String.beq (show_module_path qn.qmod) "std.io"
                && String.beq (show_name_path qn.qname) "IO.println",
        Option.none => false,
    }

/// A bare name has no `::` and must not be mistaken for a qualified one.
#[test]
def test_split_qualified_bare_is_none : Bool :=
    match split_qualified_identifier (Identifier.id "process_id") {
        Option.some _ => false,
        Option.none => true,
    }

/// A compiler-MINTED name (`qualify.mo`'s `qualified_def_name_str`) has a
/// DOTTED module half, unlike a source spelling's `::`-joined one. Both
/// must recover the same `QualifiedName`, since after this branch the
/// parse lowering renders references in the minted convention too.
#[test]
def test_split_qualified_accepts_minted_dotted_module : Bool :=
    match split_qualified_identifier (Identifier.id "std.process::process_id") {
        Option.some qn =>
            String.beq (show_module_path qn.qmod) "std.process"
                && String.beq (show_name_path qn.qname) "process_id",
        Option.none => false,
    }

/// The lowering now renders references in the DEF-side convention, whose
/// module half is DOTTED (`std.process::process_id`). Splitting that half
/// on `::` yields one segment, but `show_module_path` re-joins segments
/// with `.`, so the rendered comparison in `find_def_by_module_and_name`
/// still matches -- this pins that equivalence rather than leaving it to
/// luck.
#[test]
def test_split_qualified_module_renders_back : Bool :=
    match split_qualified_identifier (Identifier.id "std.process::process_id") {
        Option.some qn => String.beq (show_module_path qn.qmod) "std.process",
        Option.none => false,
    }

/// End-to-end of the `nid` arm: a flattened qualified reference, in the
/// exact DEF-side spelling the parse lowering now emits, must resolve
/// through the re-split when the def's own registered name is bare.
#[test]
def test_nid_arm_resolves_flattened_qualified : Bool :=
    let mod_path : ModulePath := ModulePath.mk
        (List.cons (Identifier.id "std") (List.cons (Identifier.id "process") List.empty)) in
    let def_name : NamePath := NamePath.mk (List.cons (Identifier.id "process_id") List.empty) in
    let def_entry : ScopeDef := {
        name := def_name,
        module := mod_path,
        sig := Term.hole,
        body := Term.hole,
        vis := Visibility.package_private,
    } in
    let sd : ScopeData := scope_data_add_def scope_data_empty def_entry in
    let s : Scope := {
        module_id := ModulePath.mk (List.cons (Identifier.id "Main") List.empty),
        scope := sd,
        parent := Option.none,
        elaboration_pass := false,
    } in
    match resolve_name_in_scope (NameRef.nid (Identifier.id "std.process::process_id")) s {
        Result.ok _ => true,
        Result.err _ => false,
    }
