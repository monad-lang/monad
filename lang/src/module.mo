/// Module loading infrastructure for the self-hosted compiler.
/// Parses source text and builds scope data from declarations.

use std::io {}
use std::bench {Bench.now}
use std::process {exec_cmd, process_id}
use std::stream {StreamError, StreamError.is_not_found}
use lib::elaborate {free_vars, names_of_decls, names_of_checked_decls, elaborate_def}
use lang::types {
    AffineMode, Attribute, Binder, Class, ClassDef, class_index_of, DebugName, Decl, DeclGroup, Def, Identifier,
    TerminationMode,
    InductConstructor, Inductive, Infix, Instance, Literal, LocalScope, LocalVar, Location,
    MatchCase, ModulePath, Multiplicity, NamePath, NameRef, Param, Scope, ScopeData, ScopeInstance, SourceRange,
    SortLevel, Struct, StructField, Term, TypeConstraint, TypeError, UseFilter, UseItem,
    binder_anon, binder_is_explicit, binder_is_level, binder_name, concrete,
    id_eq, level_const, level_le,
    list_reverse, many, module_path_to_string_colon, package_private, priv_, sentinel,
    show_identifier, show_module_path, show_name_path, sort_level_of, term_peel, union_ids,
    name_map_merge, bare_name_map_merge, name_set_union,
    module_map_empty, module_map_insert, module_map_lookup, module_map_values,
    module_set_empty, module_set_insert, module_set_member,
    name_path_set_empty, name_path_set_insert, name_path_set_member,
    type_alias_map_merge,
    use_bare, use_glob, use_items, use_name, use_rename, use_sub, use_sub_rename,
    visibility_beq, ModuleMap, ModuleSet, NamePathSet, module_path_as_npath, name_path_similar,
}
use lib::typecheck::subst {term_subst}
use lib::name_text {unqualify_def_name}
use lib::cfg {CfgEnv, CfgEnv.empty, CfgEnv.for_mote}
use lib::parser {
    LocatedDecls, decls_parser, decls_parser_located, decls_parser_located_cfg,
    decls_parser_located_cfg_s, decls_parser_located_with_ranges,
    decls_parser_strict, decls_parser_strict_s,
}
use parsec::core {ParseError, ParseResult, parse_error_remaining, Text}
use parsec::input {Input}
use lib::parser::diagnostic {parse_error_location, render_parse_error}
use lang::mote {
    BinTarget, Mote.affine_mode_of_path, Mote.dir_above, Mote.discover, Mote.manifest_at,
    Mote.policy_of_path, Mote.termination_mode_of_path,
    Mote.manifest_of_attr, Mote.manifest_problem,
    Mote.mote_attr_unknown_keys, Mote.parse_manifest, Mote.toolchain_candidates,
    Mote.toolchain_missing_hint, Mote.toolchain_root, Mote.workspace_members, MoteManifest,
    MoteManifest.dep_errors_for, ScriptTarget, ScriptTarget.script_path,
}
use lib::pretty {show_term, show_decls}
// The parser now hands back `DeclS`; this is the embedding the load path
// applies once the per-file macro-expansion pass has run on it (S4).
use lib::surface {
    ClassS, DeclGroupS, DeclS, DefS, InductiveS, InductConstructorS, InstanceS,
    StructS, Surface, surface_decl_to_legacy, surface_decls_to_legacy,
}
use lib::typecheck::name_subst {close_named_vars}
use lib::typecheck::macro_apply {expand_decl_gen_call, expand_decl_gen_call_s}
use lib::typecheck::macro_expand {
    MetaIntrinsicCtx, expand_term_with_meta, surface_expand_term_with_meta, surface_free_var_name,
}
use lib::typecheck::macro_queue {
    DeclGenEntry, DeclGenEntryS, DeriveHandlerReg, TermMacroEntry, TermMacroEntryS,
    build_decl_gen_registry, build_decl_gen_registry_s, build_term_macro_registry,
    build_term_macro_registry_s, check_derive_targets_registered, check_derive_targets_registered_s,
    check_macro_declarations, check_macro_declarations_s, check_macro_uses, check_macro_uses_s,
    decls_have_live_term_call, decls_have_live_term_call_s, derive_bridge_decls,
    derive_bridge_decls_s, derive_handler_regs_of_decls, derive_handler_regs_of_decls_s,
    expand_decls_s, expand_decls_terms_res, expand_decls_terms_res_s,
    find_duplicate_derive_target, lookup_decl_gen, lookup_decl_gen_s, lookup_term_macro,
    lookup_term_macro_s,
} use lib::typecheck::meta_eval {meta_eval_invoke}
use lib::meta_env {
    decl_all_ref_names, decl_all_ref_names_s, decls_all_ref_names, decls_all_ref_names_s,
    meta_env_decls, meta_env_decls_s, surface_ref_names, term_ref_names,
}
use lib::typecheck::meta_reflect {
    build_type_info_value, collect_inductives, collect_inductives_s,
    find_inductive_by_bare_name, reify_decls_value_to_decls,
    reify_decls_value_to_decls_s, term_free_var_name,
}
// The post-check declaration family (S5): elaboration produces
// `Checked.Decl`, and the table is built from it. The legacy `Decl`
// consumers convert back through the inverse bridge until S5.6.
use lang::checked {
    Checked.Decl, Checked.Def, Checked.decls_of_decls, Checked.decls_to_decls,
    Checked.def_of_def, Checked.def_to_def,
}
// Deliberately does NOT import `list_append`: this module declares its
// own (see the comment above it), and AGENTS.md item 19 records that the
// two are not interchangeable -- scope's takes an explicit `{A : Type}`
// binder, and both sit on `merge_scope_data`'s measured hot path.
// Importing it here as well made which one won a coin flip.
use lib::scope {
    OpenAlias,
    add_constraint_dict_params_decl_groups, add_constraint_dict_params_decls,
    add_constraint_dict_params_decls_s,
    build_scope_from_decls, build_scope_from_decls_s, build_scope_from_groups,
    build_scope_from_groups_s, decl_groups_flatten, decl_groups_s_flatten,
    collect_def_names, collect_infixes, collect_open_aliases, constraint_vars,
    dict_param_name,
    filter_valid_open_aliases,
    modpath_eq,
    param_names, promote_instance_decl_groups, promote_instance_defs, promote_instance_defs_s,
    refine_scope_instances, refine_scope_instances_s,
    alias_map_empty, build_alias_map,
    add_constraint_dict_params_decl_groups_s, collect_infixes_s,
    promote_instance_decl_groups_s, resolve_infix_decls, resolve_infix_decls_s,
    collect_open_aliases_s, resolve_open_alias_decls, resolve_open_alias_decls_s,
    scope_data_add_def_sig, scope_data_empty, scope_data_find_def_sig,
    scope_find_class, scope_find_inductive, scope_push_local, scope_resolve_name,
}
use lib::termination {CheckTermination, check_termination_all, check_termination_all_mode}
use lib::typecheck::diagnostic {render_type_error, render_type_warning}
use lib::typecheck::instance_sig {instance_signature_errors, unannotated_methods}
use lib::typecheck::infer {
    body_type_error, empty_local_types, empty_locals, retag_leading_lam_domains,
    retag_nat_index_literals, type_check,
}
// `--affine` (Phase 5 of the enforcement plan): the M2 usage rule as
// real diagnostics. Built once per module by the affine walk below,
// exactly how `affine.mo`'s own doc on `check_def` prescribes.
use lib::typecheck::usage {shared_name_set, ctor_name_set}
use lib::typecheck::affine {check_def}
use lib::typecheck::type_kinds {TypeKinds, type_kinds}
// View/proof safety rules (`view-types` Phase 1). These are ERRORS in
// every mode -- `lang/mote.toml` is `warn`, and a safety rule a warn mote
// could downgrade is not a rule.
use lib::typecheck::view_rules {check_module_view_diags}
// Opaque native types: witness validation, unreferenceable constructors,
// no match on an opaque scrutinee, and natives may not return an empty
// type. Errors in every mode, like the view rules.
use lib::typecheck::opaque_rules {check_module_opaque_diags}
// The self-hosted twin of the Rust host's `use`-completeness gate
// (`check_use_completeness`, rust/core/src/term/module.rs): every name the
// main module reaches from another module must be named in its own
// `use` line. Enforced by `gate_use_completeness` below, at the same
// load-level chokepoint as its host-side twin.
use lib::use_completeness {use_completeness_errors}
// `--verbose` per-module/per-stage trace (see `std/src/log.mo`'s own header
// for why the helpers gate themselves and why `bench_step` below prints
// through `timing_line`).
use std::log {module_line, timing_line}
use std::list {List.any, List.contains_by, List.filter, List.filter_map, List.intercalate, Show}
use std::path {Path, join_path_segments, path_segments_go}
use std::show {Show}
// `ScopeData.def_refs` is a `std.map` `HashMap ModulePath ScopeDef` (see
// `lang/scope.mo`'s own `use std.map {}` doc comment for why the import
// is empty).
use std::map {HashMap, HashMap.merge_buckets, HashMap.to_list}
// `Runtime.c_path` is the last tier of `resolve_runtime_src` below -- the
// checkout-root-relative literal, kept in the mote that owns the C file
// rather than repeated here.
use runtime {Runtime.c_path}

open IO {file_exists, is_dir, list_dir, println}
open ParseResult {fail, success}

/// Module path for the prelude
pub def prelude_module_path : ModulePath := ModulePath.mk [Identifier.id "prelude"]

pub def init_module_path : ModulePath := ModulePath.mk [Identifier.id "init"]

pub def std_module_path : ModulePath := ModulePath.mk [Identifier.id "std"]

/// `std.test` -- the module path `test_elaborate_loaded_modules_...` below
/// resolves to a file rather than naming one.
def std_test_module_path : ModulePath := ModulePath.mk [Identifier.id "std", Identifier.id "test"]

/// Parse all declarations from source text.
///
/// Uses `decls_parser_located`, so every term carries its source position
/// as a `Term.ctx` wrapper -- on EVERY path, not just `compile --debug`.
///
/// This is the one production parse site (`load_module_decls`/
/// `parse_module` reach it, and through them `check`, `test`, `compile`
/// and `pretty`), so locating here is what gives the whole compiler a
/// single term shape. It used to use the plain `decls_parser`, and
/// `compile --debug` then RE-READ and RE-PARSED the entire dependency
/// graph through `with_located_decls` to add the wrappers afterwards.
/// Two consequences, both bad:
///   - two parses on the default path, one of them thrown away;
///   - and, worse, a tree shape that only `compile --debug` ever saw.
///     `Term.ctx` is supposed to be semantically transparent (see its own
///     doc comment, `lang/types.mo`), but the ~180 sites that match on
///     term SHAPE only actually stay transparent if something exercises
///     them. Nothing did: CI compiles with `--release`, and `check`/
///     `test` never built a wrapper at all. `infer_carrier_type`
///     (`lang/scope.mo`) had no `Term.ctx` arm, so under `--debug` every
///     `++` on a String failed to resolve its `Append` instance and
///     `monad compile cli/src/main.mo` -- the DEFAULT invocation -- died at
///     `no instance found for `Append.append``.
/// With one shape, the 1467-test corpus exercises wrapper transparency
/// continuously, and `--release`/`--debug` goes back to meaning what it
/// should: whether DWARF is EMITTED, not what the compiler decides.
///
/// Runs the result through `expand_decls` (macro expansion,
/// `lang.typecheck.macro_queue`) before returning — this is the real
/// pipeline's own LENIENT parse site (feeds `build_scope_from_decls`
/// via `load_module_decls`/`parse_module`),
/// one of the two sites the macro-expansion plan calls out by name;
/// its strict twin is `try_parse_decls_strict` below. `ParseResult`'s
/// own `remaining` is untouched -- only the parsed payload changes.
/// (`try_parse_decls_strict` is still on the PLAIN parser: it only feeds
/// rendered parse-error diagnostics on a cold path, so it has no reason
/// to build wrappers. Locating it would be harmless, not useful.)
pub def parse_all_decls (input : Text) : ParseResult Text (List Decl) :=
    parse_all_decls_cfg CfgEnv.empty input

/// `parse_all_decls` under a feature set (`lang/src/cfg.mo`): declarations
/// whose `#[cfg]` is false under `env` are dropped before expansion.
///
/// The surface twin: parse, then the per-file macro expansion, still on
/// `DeclS`. The loader stores this tree (S4), so the embed happens once, at
/// the end of elaboration.
pub def parse_all_decls_cfg_s (env : CfgEnv) (input : Text) : ParseResult Text (List DeclS) :=
    match decls_parser_located_cfg_s env input {
        ParseResult.success rem decl_list_s =>
            ParseResult.success rem (expand_decls_s decl_list_s),
        ParseResult.fail e => ParseResult.fail e,
    }

/// `parse_all_decls_cfg_s`, embedded. Everything downstream of the loader
/// still sees `List Decl`; callers on the load path use the `_s` entry so
/// the tree reaches `ModuleInfo` unembedded.
pub def parse_all_decls_cfg (env : CfgEnv) (input : Text) : ParseResult Text (List Decl) :=
    match parse_all_decls_cfg_s env input {
        ParseResult.success rem decl_list_s =>
            ParseResult.success rem (surface_decls_to_legacy decl_list_s),
        ParseResult.fail e => ParseResult.fail e,
    }

/// The `#[cfg]` feature set for `file_path`: its mote's manifest
/// `[features]` (`default` included) plus `MONAD_FEATURES`
/// (`mote/feature,...`). A file with no `#[cfg` skips the manifest walk.
/// Mirrors `filter_cfg_feature_decls` (`rust/core/src/term/module.rs`).
pub def cfg_env_for_file (file_path : String) (content : String) : IO CfgEnv :=
    // A cheap gate, not a parse: any spelling the grammar accepts
    // (`#[cfg`, `#[ cfg`, stacked attributes) contains "cfg", so a file
    // without one skips the manifest walk. A false positive only costs
    // the walk.
    if String.contains content "cfg"
    then cfg_env_discover file_path
    else IO.pure CfgEnv.empty

def cfg_env_discover (file_path : String) : IO CfgEnv := do {
    let manifest <- Mote.discover (base_dir_path (extract_directory file_path));
    let spec <- IO.get_env "MONAD_FEATURES";
    return (cfg_env_of_manifest manifest spec)
}

def cfg_env_of_manifest (manifest : Option MoteManifest) (spec : Option String) : CfgEnv :=
    match manifest {
        Option.some m => CfgEnv.for_mote m.name m.features spec,
        Option.none => CfgEnv.empty,
    }

/// Parse source text, returning the parsed declarations or none on parse error.
/// `try_parse_decls` from source TEXT -- the shape a caller holding a string
/// (the proofs corpus's fixtures) wants; the cursor variant is the
/// parser-facing one.
pub def try_parse_decls_str (src : String) : Option (List Decl) :=
    try_parse_decls (Text.of_string src)

pub def try_parse_decls (input : Text) : Option (List Decl) :=
    let result : ParseResult Text (List Decl) := parse_all_decls input in
    match result {
        ParseResult.success _ decl_list => Option.some decl_list,
        ParseResult.fail _ => Option.none,
    }

/// `try_parse_decls`'s surface twin: the parse and per-file expansion, kept
/// on `DeclS`.
pub def try_parse_decls_s (input : Text) : Option (List DeclS) :=
    let result : ParseResult Text (List DeclS) := parse_all_decls_cfg_s CfgEnv.empty input in
    match result {
        ParseResult.success _ decl_list => Option.some decl_list,
        ParseResult.fail _ => Option.none,
    }

pub def try_parse_decls_str_s (src : String) : Option (List DeclS) :=
    try_parse_decls_s (Text.of_string src)

/// (The `try_parse_decls_with_locs` twin this section used to hold --
/// pre-expansion `(Decl, Location)` pairs feeding the v1 per-def
/// location table -- is gone: since stage 6 a def's own location is the
/// `Term.ctx` wrapper on its body, which `try_parse_decls_located`
/// above already captures.)

/// A `try_parse_decls` twin built on `decls_parser_strict` instead of
/// the lenient `decls_parser` — where `try_parse_decls` silently returns
/// `Option.none` on ANY failure (indistinguishable from "the file is
/// just empty" and, thanks to `decls_parser`'s own leniency, in
/// practice almost never even reached — see `decls_parser_strict`'s doc
/// comment, lang/parser.mo), this surfaces a real, rendered,
/// Rust-diag.rs-style diagnostic on a genuine parse failure. `path` is
/// threaded through only for the `--> path:L:C` line — pass
/// `Option.none` if unknown.
/// The macro-expansion plan's own STRICT parse site — feeds the real
/// per-decl typecheck walk (`check_file`/`check_file_cached` via
/// `check_module_with_scope`), so `expand_decls` runs here too, same
/// as `parse_all_decls` above.
pub def try_parse_decls_strict (input : String) (path : Option String) : Result String (List Decl) :=
    match try_parse_decls_strict_diag (Text.of_string input) {
        Result.ok decl_list => Result.ok decl_list,
        Result.err e => Result.err (show_parse_error input path e),
    }

/// `try_parse_decls_strict` without the rendering: the same strict parse
/// and macro expansion, but the raw `ParseError` on failure. A caller that
/// must distinguish "the input ended mid-construct" from "the input is
/// wrong" needs the error's remaining text, which the printed diagnostic
/// no longer carries (the REPL's continuation signal; see
/// `parse_error_at_eof`).
pub def try_parse_decls_strict_diag (input : Text) : Result ParseError (List Decl) :=
    match try_parse_decls_strict_diag_s input {
        Result.ok decl_list_s => Result.ok (surface_decls_to_legacy decl_list_s),
        Result.err e => Result.err e,
    }

/// The surface twin of `try_parse_decls_strict_diag`: strict parse, then the
/// per-file expansion, no embed.
pub def try_parse_decls_strict_diag_s (input : Text) : Result ParseError (List DeclS) :=
    match decls_parser_strict_s input {
        ParseResult.success _ decl_list_s => Result.ok (expand_decls_s decl_list_s),
        ParseResult.fail e => Result.err e,
    }

/// `try_parse_decls_strict`'s surface twin: strict parse, per-file
/// expansion, and the rendered diagnostic on failure.
pub def try_parse_decls_strict_s (input : String) (path : Option String) : Result String (List DeclS) :=
    match try_parse_decls_strict_diag_s (Text.of_string input) {
        Result.ok decl_list => Result.ok decl_list,
        Result.err e => Result.err (show_parse_error input path e),
    }

/// Did this parse failure happen at the end of the input? The strict
/// parser reports the text it could not consume; only whitespace left
/// means the construct was cut off rather than malformed. A failure with
/// real text remaining (`1 +* 2`) is a genuine error, not a continuation.
pub def parse_error_at_eof (e : ParseError) : Bool :=
    String.is_empty (String.trim (Text.rest (parse_error_remaining e)))

/// Render a strict-parse failure the way `try_parse_decls_strict` does.
pub def show_parse_error (input : String) (path : Option String) (e : ParseError) : String :=
    render_parse_error input path e

// --- Declaration ranges (what navigation reads) ---
//
// An outline, a go-to-definition and a hover all need one thing `Decl`
// cannot give them: where in the file a declaration is. `Term.ctx`'s own
// doc comment (`lang/types.mo`) rejects a location FIELD, and `Attribute`'s
// says "Deliberately has no `source_location`" -- the corpus convention is
// wrap or side-table, never a field. The parser's `ParseDecl` does carry a
// span per declaration, so the side table is read out of the parse here, in
// terms a consumer outside `lang/parser*` can name.

/// One top-level declaration's extent, with enough identity to be useful
/// as an outline entry.
///
/// The range's own `path` is `Option.none`: the parser is handed text, not
/// a filename. A consumer that knows the file -- a language server has the
/// URI -- fills it in.
/// A declaration's kind for an outline. An enum, not a spelling: the
/// wire vocabulary lives in `decl_kind_text`, so a consumer that wants
/// the text renders it once instead of matching strings.
pub type DeclKind {
    dk_def,
    dk_type,
    dk_struct,
    dk_class,
    dk_instance,
    dk_infix,
    dk_use,
    dk_open,
    dk_defmacro,
    dk_macro,
    dk_mote,
}

/// The Rust reference's own kind vocabulary ("def", "type", "struct",
/// "class", "instance"), so the wire output reads like the tool being
/// replaced rather than like this compiler's internals.
pub def decl_kind_text (k : DeclKind) : String :=
    match k {
        dk_def => "def", dk_type => "type", dk_struct => "struct",
        dk_class => "class", dk_instance => "instance", dk_infix => "infix",
        dk_use => "use", dk_open => "open", dk_defmacro => "defmacro",
        dk_macro => "macro", dk_mote => "mote",
    }

pub struct DeclRange {
    name : NamePath,
    kind : DeclKind,
    range : SourceRange,
}

// Every field read below is routed through a one-line typed accessor rather
// than written inline. A `#[test]` def that touches two fields of different
// types is the recorded self-hosted codegen hazard -- the def picks up one
// FIELD's LLVM type as its own return type -- and `lang/src/tests/
// decl_range_tests.mo` reads exactly these. Same remedy the five LSP probes
// in `lang/src/tests/unify_tests.mo` use.

pub def decl_range_name (dr : DeclRange) : NamePath := dr.name

pub def decl_range_kind (dr : DeclRange) : DeclKind := dr.kind

pub def decl_range_span (dr : DeclRange) : SourceRange := dr.range

pub def located_decl_list (l : LocatedDecls) : List Decl := l.decl_list

pub def located_decl_spans (l : LocatedDecls) : List SourceRange := l.spans

// `Inductive`/`Struct`/`Class`/`Instance` have no name accessor of their
// own (`Def.name` is the only one, `lang/types.mo`), and `decl_name_and_kind`
// below needs four. Each is its own def for the reason just stated: one
// field read, one explicit return type, per def.

pub def inductive_decl_name (i : Inductive) : NamePath := i.name

pub def struct_decl_name (s : Struct) : Identifier := s.name

pub def class_decl_name (c : Class) : Identifier := c.name

def instance_decl_name (i : Instance) : Identifier := i.name

/// A declaration's display name and its kind, for an outline.
///
/// `Decl.to_name` cannot serve here: it answers "what does this DECLARE",
/// and returns the EMPTY name (`NamePath.mk []`) for every kind but `def_d`, by
/// design. An outline wants the opposite -- something printable for every
/// kind, even when that is only the module a `use` names.
///
/// The kind strings are the Rust reference's own vocabulary ("def",
/// "type", "struct", "class", "instance"), so the wire output reads like
/// the tool being replaced rather than like this compiler's internals.
/// `use`/`open`/`mote` have no declaration-level name in that sense and are
/// named after what they name; both macro spellings report "defmacro"
/// because they are one concept to a reader.
#[partial]
def decl_name_and_kind (d : Decl) : Pair NamePath DeclKind := match d {
    Decl.def_d df => Pair.pair (Def.name df) DeclKind.dk_def,
    Decl.inductive_d i => Pair.pair (inductive_decl_name i) DeclKind.dk_type,
    Decl.struct_d s => Pair.pair (NamePath.mk [struct_decl_name s]) DeclKind.dk_struct,
    Decl.class_d c => Pair.pair (NamePath.mk [class_decl_name c]) DeclKind.dk_class,
    Decl.instance_d i => Pair.pair (NamePath.mk [instance_decl_name i]) DeclKind.dk_instance,
    Decl.infix_d _op path _vis => Pair.pair path DeclKind.dk_infix,
    Decl.use_d path _filter _public => Pair.pair (module_path_as_npath path) DeclKind.dk_use,
    Decl.open_d path _filter => Pair.pair path DeclKind.dk_open,
    Decl.scoped_open_d path _filter _decl => Pair.pair path DeclKind.dk_open,
    Decl.def_macro_d df => Pair.pair (Def.name df) DeclKind.dk_defmacro,
    Decl.decl_gen_d name _params _decl_list _attrs => Pair.pair name DeclKind.dk_defmacro,
    Decl.macro_call_d name _args => Pair.pair (NamePath.mk [name]) DeclKind.dk_macro,
    Decl.mote_d _attr => Pair.pair (NamePath.mk List.empty) DeclKind.dk_mote,
}

/// Every top-level declaration in `src`, with its name, kind and range.
///
/// `List.empty` on a parse failure. A caller that wants the failure itself
/// -- `check_file_cached_from_source_ranged` does -- parses separately
/// rather than reading it out of an empty list, because a parse error is
/// not a declaration range and pretending otherwise would make "clean
/// file" and "unparseable file" the same answer.
///
/// PRE-EXPANSION, deliberately: this is what the user wrote, not what a
/// macro generated. `parse_all_decls` runs `expand_decls` after lowering
/// and this does not.
#[partial]
pub def decl_ranges_of_source (src : String) : List DeclRange :=
    match decls_parser_located_with_ranges (Text.of_string src) {
        ParseResult.success _rem located => decl_ranges_of_located located,
        ParseResult.fail _e => List.empty,
    }

#[partial]
def decl_ranges_of_located (located : LocatedDecls) : List DeclRange :=
    zip_decl_ranges (located_decl_list located) (located_decl_spans located) List.empty

/// Pair each declaration with its range, one for one.
///
/// A SHORT `spans` list stops the walk and returns what it has, rather than
/// running off the end or mis-pairing the tail: a declaration with no range
/// is a visible absence, while a declaration with the NEXT one's range is a
/// silently wrong answer. `lang/src/tests/decl_range_tests.mo` pins the
/// count equality that makes this branch unreachable.
#[partial]
def zip_decl_ranges (ds : List Decl) (spans : List SourceRange) (acc : List DeclRange) : List DeclRange :=
    match ds {
        List.empty => list_reverse acc,
        List.cons d rest => match spans {
            List.empty => list_reverse acc,
            List.cons s srest => zip_decl_ranges rest srest (List.cons (mk_decl_range d s) acc),
        },
    }

#[partial]
def mk_decl_range (d : Decl) (range : SourceRange) : DeclRange :=
    match decl_name_and_kind d {
        Pair.pair n k => DeclRange.mk n k range,
    }

// --- Module dependency loading ---

/// Extract use declarations from a list of declarations
pub def extract_use_decls (decl_list : List Decl) : List ModulePath :=
    extract_use_decls_go decl_list List.empty

#[partial]
def extract_use_decls_go (decl_list : List Decl) (acc : List ModulePath) : List ModulePath :=
    match decl_list {
        List.empty => acc,
        List.cons d rest =>
            match d {
                Decl.use_d path _ _ => extract_use_decls_go rest (List.cons path acc),
                _ => extract_use_decls_go rest acc
            }
    }

/// `extract_use_decls` over the surface tree: dependency discovery without
/// an embed.
pub def extract_use_decls_s (decl_list : List DeclS) : List ModulePath :=
    extract_use_decls_go_s decl_list List.empty

#[partial]
def extract_use_decls_go_s (decl_list : List DeclS) (acc : List ModulePath) : List ModulePath :=
    match decl_list {
        List.empty => acc,
        List.cons d rest =>
            match d {
                DeclS.use_ds path _ _ => extract_use_decls_go_s rest (List.cons path acc),
                _ => extract_use_decls_go_s rest acc
            }
    }

/// `extract_use_decls`'s filter-preserving sibling: the same walk, but it
/// keeps the `UseFilter` instead of discarding it (`Decl.use_d path _ _`).
///
/// The mote-dependency checks above only ever ask WHICH modules a file
/// imports, so dropping the filter there is right. The name-resolution
/// check below asks which NAMES it imports, and cannot see a brace entry
/// through that extractor at all -- this is why it exists rather than a
/// second projection of the same list.
#[partial]
def extract_use_filters (decl_list : List Decl) : List (Pair ModulePath UseFilter) :=
    extract_use_filters_go decl_list List.empty

#[partial]
def extract_use_filters_go (decl_list : List Decl) (acc : List (Pair ModulePath UseFilter)) : List (Pair ModulePath UseFilter) :=
    match decl_list {
        List.empty => acc,
        List.cons d rest =>
            match d {
                Decl.use_d path filter _ =>
                    extract_use_filters_go rest (List.cons (Pair.pair path filter) acc),
                _ => extract_use_filters_go rest acc
            }
    }

def extract_use_filters_s (decl_list : List DeclS) : List (Pair ModulePath UseFilter) :=
    extract_use_filters_go_s decl_list List.empty

#[partial]
def extract_use_filters_go_s (decl_list : List DeclS) (acc : List (Pair ModulePath UseFilter)) : List (Pair ModulePath UseFilter) :=
    match decl_list {
        List.empty => acc,
        List.cons d rest =>
            match d {
                DeclS.use_ds path filter _ =>
                    extract_use_filters_go_s rest (List.cons (Pair.pair path filter) acc),
                _ => extract_use_filters_go_s rest acc
            }
    }

/// The name a declaration binds, as SOURCE spells it, or `Option.none` for
/// a declaration that binds none.
///
/// Every kind is covered, not just `def`s, because a brace list routinely
/// names types and classes -- `use init::io {IO}`, `use std::show {Show}`,
/// `use http::types {Request}` -- and a def-only walk would report every
/// one of those as unresolvable. Constructors count too: they are ordinary
/// scope entries (`add_constructors_as_defs`, `lang/scope.mo`), so
/// `use mod {Nil}` really does bind.
///
/// The rendering is what the comparison is against, so a DOTTED def comes
/// back as its dotted spelling (`List.intercalate`). That is the whole
/// point: a brace item is compared against the declaration's own spelled
/// name, and `use_brace_item_name_dotted` (`lang/parser.mo`) now parses a
/// dotted item, so `use std::list {intercalate}` is rejected while
/// `use std::list {List.intercalate}` binds.
def decl_local_name (d : Decl) : Option String :=
    match d {
        Decl.def_d dd => match dd { Def.mk {name, ..} => Option.some (show_name_path name) },
        Decl.def_macro_d dd => match dd { Def.mk {name, ..} => Option.some (show_name_path name) },
        Decl.inductive_d ind => match ind {
            Inductive.mk name _ _ constructors _ _ =>
                Option.some (show_name_path name)
        },
        Decl.struct_d st => match st { Struct.mk nm _ _ _ => Option.some (show_identifier nm) },
        Decl.class_d cls => Option.some (show_identifier cls.name),
        Decl.instance_d ins => match ins { Instance.mk nm _ _ _ _ _ _ => Option.some (show_identifier nm) },
        Decl.decl_gen_d nm _ _ _ => Option.some (show_name_path nm),
        _ => Option.none
    }

def decl_local_name_s (d : DeclS) : Option String :=
    match d {
        DeclS.def_ds dd => match dd { DefS.mk { name := nm, .. } => Option.some (show_name_path nm) },
        DeclS.def_macro_ds dd =>
            match dd { DefS.mk { name := nm, .. } => Option.some (show_name_path nm) },
        DeclS.inductive_ds ind => match ind {
            InductiveS.mk { name := nm, .. } => Option.some (show_name_path nm)
        },
        DeclS.struct_ds st => match st { StructS.mk { name := nm, .. } => Option.some (show_identifier nm) },
        DeclS.class_ds cls => Option.some (show_identifier cls.name),
        DeclS.instance_ds ins =>
            match ins { InstanceS.mk { name := nm, .. } => Option.some (show_identifier nm) },
        DeclS.decl_gen_ds nm _ _ _ => Option.some (show_name_path nm),
        _ => Option.none
    }

/// Every name a module declares, including its inductives' constructors.
/// Order is declaration order, but nothing depends on it: the only
/// consumer is a membership test.
#[partial]
def declared_names_of (decl_list : List Decl) (acc : List String) : List String :=
    match decl_list {
        List.empty => acc,
        List.cons d rest =>
            declared_names_of rest (List.append acc (decl_carried_names d))
    }

#[partial]
def declared_names_of_s (decl_list : List DeclS) (acc : List String) : List String :=
    match decl_list {
        List.empty => acc,
        List.cons d rest =>
            declared_names_of_s rest (List.append acc (decl_carried_names_s d))
    }

/// The names a PUBLIC `use` re-exports with an explicit item. A brace item
/// is a name path matched against the declaration's own spelling, so a
/// re-exported `Html.to_string` (`pub use xml_html::html {Html.to_string}`)
/// is a name the re-exporting module "declares" for this check. Globs and
/// sub-lists are not enumerated here: the former needs the target module,
/// and the latter's names are declared by the sub-module itself.
#[terminating]
def use_item_declared_names (items : List UseItem) : List String :=
    match items {
        List.empty => List.empty,
        List.cons item rest =>
            match item {
                UseItem.use_name n => List.cons (show_identifier n) (use_item_declared_names rest),
                UseItem.use_rename n _alias =>
                    List.cons (show_identifier n) (use_item_declared_names rest),
                _ => use_item_declared_names rest,
            },
    }

def use_filter_declared_names (filter : UseFilter) : List String :=
    match filter {
        UseFilter.use_bare => List.empty,
        UseFilter.use_items items => use_item_declared_names items,
    }

/// `decl_local_name` plus the constructor names an `inductive_d` carries,
/// plus the names a `pub use` re-exports.
/// Split out so `declared_names_of` stays one flat walk over the decl list.
def decl_carried_names (d : Decl) : List String :=
    match d {
        Decl.use_d _path filter public =>
            if public then use_filter_declared_names filter else List.empty,
        _ => match decl_local_name d {
            Option.none => List.empty,
            Option.some nm =>
                match d {
                    Decl.inductive_d ind => match ind {
                        Inductive.mk _ _ _ constructors _ _ =>
                            List.cons nm (constructor_names nm constructors)
                    },
                    _ => List.cons nm List.empty
                }
        },
    }

/// `decl_carried_names` over the surface tree.
def decl_carried_names_s (d : DeclS) : List String :=
    match d {
        DeclS.use_ds _path filter public =>
            if public then use_filter_declared_names filter else List.empty,
        _ => match decl_local_name_s d {
            Option.none => List.empty,
            Option.some nm =>
                match d {
                    DeclS.inductive_ds ind => match ind {
                        InductiveS.mk { constructors, .. } =>
                            List.cons nm (constructor_names_s nm constructors)
                    },
                    _ => List.cons nm List.empty
                }
        },
    }

/// Constructor names, as DECLARED: BOTH the type-qualified spelling
/// (`List.cons`, the target) and the bare tail (`cons`, the legacy form
/// kept during the rollout window). A brace item is a name path matched
/// against the declaration's own spelling, so `use M {List.cons}` and
/// `use M {List}` (the dotted-prefix rule) select it, and `use M {cons}`
/// keeps working until a nightly carrying dotted support is published
/// (step 2 drops the bare entry).
///
/// This side's parser stores the constructor itself single-segment
/// (`NamePath.mk [name]`, `lang/parser.mo`) and `build_scope_inductive`
/// (`lang/scope.mo`) binds the bare name in the DECLARING module, which is
/// why `open T {cons}` and bare pattern/term references keep working. The
/// Rust host stores `inductive_name ++ ctor` (`term::induct_constructor`)
/// and its `declared_names_of` pushes the same two spellings -- the two
/// must agree, because CI checks the corpus with both compilers.
///
/// Only an ordinary `type` reaches this function: `decl_carried_names`
/// calls it for `Decl.inductive_d` alone, so a `struct`'s synthesized
/// `mk` is deliberately NOT a declared name here -- and the host's
/// `declared_names_of` restricts itself to `InductiveVariant::Generic` to
/// match.
#[partial]
def constructor_names (owner : String) (cns : List InductConstructor) : List String :=
    match cns {
        List.empty => List.empty,
        List.cons cn rest =>
            match cn {
                InductConstructor.mk nm _ _ =>
                    let bare : String := show_name_path nm in
                    List.cons
                        (String.concat owner (String.concat "." bare))
                        (List.cons bare (constructor_names owner rest))
            }
    }

#[partial]
def constructor_names_s (owner : String) (cns : List InductConstructorS) : List String :=
    match cns {
        List.empty => List.empty,
        List.cons cn rest =>
            match cn {
                InductConstructorS.mk { name := nm, .. } =>
                    let bare : String := show_name_path nm in
                    List.cons
                        (String.concat owner (String.concat "." bare))
                        (List.cons bare (constructor_names_s owner rest))
            }
    }

/// Convert an Identifier to a String
def identifier_to_string (id : Identifier) : String :=
    match id {
        Identifier.id s => s
    }

/// Convert a ModulePath to a file path string (without .mo extension)
#[terminating]
def module_path_to_file (mp : ModulePath) : String :=
    match mp {
        ModulePath.mk ids =>
            match ids {
                List.empty => "",
                List.cons hd rest =>
                    let hd_str : String := identifier_to_string hd in
                    let rest_str : String := module_path_to_file (ModulePath.mk rest) in
                    if String.beq rest_str ""
                    then hd_str
                    else String.concat (String.concat hd_str "/") rest_str
            }
    }

/// Convert a file path to a ModulePath
#[partial]
pub def file_path_to_module_path (path : String) : ModulePath :=
    let last_slash : I64 := string_find_last_slash path in
    let file_name : String :=
        if I64.lt 0 last_slash then
            String.slice path 0 (String.length path)
        else
            String.slice path (last_slash + 1) (String.length path) in
    let name_without_ext : String :=
        if String.ends_with file_name ".mo" then
            String.slice file_name 0 (String.length file_name - 3)
        else
            file_name in
    ModulePath.mk [Identifier.id name_without_ext]

/// Find the last index of the '/' character in a string, returning -1 if not found
def string_find_last_slash (s : String) : I64 :=
    string_find_last_slash_go s (String.length s)

/// '/' character as U8
def slash_byte : U8 := 47u8

#[terminating]
def string_find_last_slash_go (s : String) (idx : I64) : I64 :=
    if I64.lt 0 idx then
        match (String.get s (idx - 1) : Option U8) {
            Option.some byte_val =>
                // '/' is ASCII 47
                if U8.beq byte_val slash_byte then
                    idx - 1
                else
                    string_find_last_slash_go s (idx - 1),
            Option.none => -1
        }
    else
        -1

/// Extract the directory from a file path
/// e.g., "init/src/process.mo" -> "init/src"
///
/// Delegates to `std.path`'s `raw_parent_dir` rather than keeping its own
/// backwards scan: `llvm/src/link.mo` needs the same operation to create a
/// compile target's directory, and llvm cannot depend on lang.
pub def extract_directory (file_path : String) : String :=
    raw_parent_dir file_path

/// `extract_directory`'s `Path` twin: a typed path's directory as the
/// `String` the mote/TOML APIs still take.
pub def path_directory (p : Path) : String :=
    extract_directory (Path.to_string p)

/// A typed path's containing DIRECTORY as a `Path`. A path with no
/// directory component ("main.mo") lives in the current directory, which
/// this spells `.` -- the same spelling `Path.normalize` gives an empty
/// parent -- so a loader directory is a total `Path` and never the empty
/// sentinel `Path.of` refuses.
pub def directory_of_path (p : Path) : Path :=
    Path.directory p

/// A directory given as text (a CLI argument, an `extract_directory`
/// result) as a `Path`; empty means the current directory.
pub def base_dir_path (s : String) : Path :=
    Path.unsafe_dir s

#[partial]
def paths_of (ss : List String) : List Path :=
    match ss {
        List.empty => List.empty,
        List.cons s rest => List.cons (Path.unsafe s) (paths_of rest),
    }

def path_opt_of_string (o : Option String) : Option Path :=
    match o {
        Option.some s => Option.some (Path.unsafe s),
        Option.none => Option.none,
    }

/// Derive a module name from a file path — e.g. "examples/foo.mo" -> "foo".
/// Factored out of `load_file_modules` (below) so `check_file` can reuse
/// the exact same convention without a caller-supplied `mod_name`.
pub def module_name_from_path (file_path : String) : String :=
    let last_slash : I64 := string_find_last_slash file_path in
    let file_name_only : String :=
        if I64.lt last_slash 0 then
            file_path
        else
            String.slice file_path (last_slash + 1) (String.length file_path)
    in
    if String.ends_with file_name_only ".mo" then
        String.slice file_name_only 0 (String.length file_name_only - 3)
    else
        file_name_only

/// Collapse `.`/`..` segments and repeated separators: `a/../b` -> `b`,
/// `./x` -> `x`, `a//b` -> `a/b`. Pure string work with no filesystem
/// access, so it can never change WHICH file resolves -- only how the
/// winner is spelled.
///
/// It exists so that ONE FILE HAS ONE SPELLING, because a resolved path is
/// what `ModuleInfo.file_path` records and `qualify_modules`'s
/// `dedup_modules_by_file` (`codegen/qualify.mo`) collapses the same
/// file registered under two module paths BY COMPARING THAT STRING. From
/// inside a mote the join legitimately carries `..`, so one file reached by
/// two routes could be spelled `../init/src/number.mo` and
/// `<root>/init/src/number.mo`: two strings, no dedup, declarations owned by
/// two modules at once, and every reference to them reading as `declared in
/// number, init.number`. That flood is a qualify failure -- and from inside
/// `cli/` it did not terminate at all: measured, 177 s of 100% CPU with not
/// one syscall after the last resolution.
///
/// The bare-`number` route that made the two-routes case routine
/// (`init/src/lib.mo`'s old `pub use number {*}`, beside the `init::number`
/// a mote prefix reads off `mote_relative_file`) is gone: a `use` must now
/// name a mote or `lib`. The `..` case it exposed is inherent to
/// mote-relative resolution, so this function stays.
#[partial]
def normalize_path (p : String) : String :=
    Path.to_string (Path.normalize (Path.unsafe p))

/// Return the first path in `candidates` that exists on disk (checked in
/// order via `file_exists`), or `Option.none` if none do. Factored out of
/// `resolve_module_file` below, which used to check its 7 candidate paths
/// via a cascade of nested `if/else` `do` blocks, one level per candidate
/// -- functionally a linear "first match wins" scan the whole time, just
/// expressed as 7 levels of nesting instead of a flat walk over a list.
///
/// The winner comes back NORMALIZED, and this is the one place that
/// happens: every resolved path in the compiler comes from here, so doing
/// it at this choke point is what makes a file's spelling independent of
/// whichever candidate happened to find it. See `normalize_path`.
#[partial]
def first_existing (candidates : List Path) : IO (Option Path) := do {
    match candidates {
        List.empty => do { return Option.none },
        List.cons path rest => do {
            let exists : Bool <- file_exists path;
            if exists
            then do { return Option.some (Path.normalize path) }
            else first_existing rest
        }
    }
}

/// Read a module path as MOTE-relative SEGMENTS: the first segment names a
/// mote, whose sources live under its `src/`, and the rest is the module
/// path within it. `llvm.ir` -> `["llvm", "src", "ir.mo"]`; a lone `std` ->
/// that mote's library root, `["std", "src", "lib.mo"]`.
///
/// Segments rather than the joined string, because this reading has two
/// consumers with different roots to anchor it at: `mote_relative_file`
/// below (joined, at the working directory) and the installed-toolchain
/// tier (`Mote.toolchain_candidates`, joined at a toolchain root). One
/// reading, so the two cannot drift -- and the same reason the ambient
/// trio's `resolve_ambient_file` takes segments rather than a literal.
def mote_segments (mp : ModulePath) : List String :=
    match mp {
        ModulePath.mk ids =>
            match ids {
                List.empty => List.empty,
                List.cons hd rest =>
                    let mote : String := identifier_to_string hd in
                    match rest {
                        List.empty => [mote, "src", "lib.mo"],
                        List.cons _ _ =>
                            [mote, "src",
                                String.concat (module_path_to_file (ModulePath.mk rest)) ".mo"]
                    }
            }
    }

/// `mote_segments` joined with single `/`s -- `llvm/src/ir.mo`.
///
/// This is what makes `use llvm.ir` find the file at all now that every
/// mote keeps its modules under `src/` (`plans/packaging/package-system.md`
/// §5a) -- `module_path_to_file` joins segments literally and knows nothing
/// about motes. The mote NAMES are still a fixed list here; the manifest-driven
/// table (and the "not a declared dependency" error that comes with it) is §5c.
def mote_relative_file (mp : ModulePath) : String :=
    join_path_segments (mote_segments mp) ""

/// The ambient trio's (`prelude`/`init`/`std`) own resolution: its
/// CWD-relative candidate first, then the manifest, then an installed
/// toolchain root.
///
/// The fall-through is the whole point of the helper, and it is what makes
/// resolution key off the MOTES rather than the working directory. The
/// joined candidate is spelled relative to the checkout root, so it is only
/// the answer when the CWD *is* that root -- which is why `monad check
/// src/main.mo` from inside `cli/` used to report a wall of "unknown
/// variable '++'" rather than loading its own prelude: `first_existing`
/// missed, the trio returned `none`, and no manifest was ever consulted.
/// From the root nothing changes, because the first candidate always hits.
///
/// Takes SEGMENTS rather than the joined string, so that the CWD-relative
/// spelling and the toolchain-relative one are built from ONE list:
/// `["init", "src", "prelude.mo"]` reads as `init/src/prelude.mo` under the
/// working directory and as `<root>/init/src/prelude.mo` under an installed
/// toolchain. It is also where the `prelude` alias lives -- `prelude`
/// belongs to `init`, and no module path can say so.
#[partial]
def resolve_ambient_file (base_dir : Path) (mp : ModulePath) (segs : List String) : IO (Option Path) := do {
    let r <- first_existing [Path.unsafe (join_path_segments segs "")];
    match r {
        Option.some p => return (Option.some p),
        Option.none => do {
            let fallback <- resolve_installed_or_manifest base_dir mp segs;
            return (path_opt_of_string fallback)
        }
    }
}

/// The last two tiers of EVERY resolution, in this order: the importing
/// mote's own manifest, then an installed toolchain root.
///
/// The manifest is first because it is EXPLICIT -- the mote declared this
/// dependency and said where it lives -- while a toolchain root is a
/// convention about the machine. A `std` vendored next to an external mote
/// therefore wins over the one in `~/.monad`, which is what pinning a
/// dependency means.
///
/// This pair is the whole answer for a mote in its own repository, which
/// has no checkout to resolve `init`/`std` out of: the manifest covers it
/// when it declared `path` dependencies, the toolchain root covers it when
/// it declared none and a nightly is installed.
def resolve_installed_or_manifest (base_dir : Path) (mp : ModulePath) (segs : List String) : IO (Option String) := do {
    let via_manifest <- resolve_via_manifest base_dir mp;
    match via_manifest {
        Option.some p => return (Option.some p),
        Option.none => do {
            let root <- Mote.toolchain_root;
            toolchain_first_existing root segs
        }
    }
}

/// The installed-toolchain tier's own probe: `none` when this machine has
/// no toolchain root at all, else the first of the root's candidates for
/// `segs` that exists. Factored out so that "no root" is a miss rather than
/// a list of candidate paths built off a root that is not there.
def toolchain_first_existing (root : Option String) (segs : List String) : IO (Option String) := do {
    match root {
        Option.none => return Option.none,
        Option.some r => do {
            let found <- first_existing (paths_of (Mote.toolchain_candidates r segs));
            return (match found { Option.some p => Option.some (Path.to_string p), Option.none => Option.none })
        }
    }
}

/// Does this machine's toolchain root actually CARRY the ambient motes?
/// Probes `init/src/prelude.mo`, the one file every ambient resolution
/// needs and the same one `resolve_module_file` reads it from -- so this
/// answers the question resolution asks rather than an approximation of it.
///
/// The answer is what `Mote.toolchain_missing_hint` turns into a sentence,
/// and the distinction it draws is the useful one: a root that is THERE but
/// has no `init/src` (a `MONAD_ROOT` pointed at the wrong checkout, or at a
/// directory that is not one) needs different advice from a machine with no
/// root at all. `none` root is `false` here, since a root that does not
/// exist cannot carry anything.
def toolchain_has_ambient_sources (root : Option String) : IO Bool := do {
    let found <- toolchain_first_existing root ["init", "src", "prelude.mo"];
    match found {
        Option.some _ => return true,
        Option.none => return false
    }
}

/// The workspace ROOT above `dir`: the directory whose `mote.toml` carries
/// `[workspace] members`. `find_workspace_members` (`cli/src/main.mo`) is
/// the same walk, and it answers with that root's expanded MEMBERS; a caller
/// looking for a file that is not one of them (see `resolve_runtime_src`)
/// needs the root itself, which is the one thing the expansion throws away.
///
/// Lives here rather than beside `find_workspace_members` because
/// `resolve_runtime_src` is its only caller, and that has to sit at this
/// level: the codegen harnesses (`codegen/src/test/e2e_harness.mo`,
/// `compile_tests.mo`, `test_link_e2e.mo`) compile the C runtime through the
/// same resolver, and they are modules of THIS mote -- so the resolver
/// cannot live in `cli/`, which is above them.
///
/// A root of `.` means the working directory is the one -- the same case
/// `find_workspace_members ""` already handles, where the caller spells it
/// `""` and every path built from it stays CWD-relative.
#[partial]
def find_workspace_root (dir : Path) (depth : I64) : IO (Option Path) := do {
    if I64.lt depth 1 then do { return Option.none }
    else do {
        let here : List Path <- Mote.workspace_members dir;
        if Bool.not (List.is_empty here) then do { return (Option.some dir) }
        else match Mote.dir_above dir {
            Option.none => do { return Option.none },
            Option.some p => find_workspace_root p (depth - 1),
        }
    }
}

/// The first candidate that is present on disk, WITHOUT normalizing the
/// winner -- unlike `first_existing` above, and for the reason
/// `resolve_runtime_src`'s own doc comment gives: the winner may be a
/// walk-relative spelling whose `..` has to survive into the child process
/// that opens it.
#[partial]
def first_on_disk (candidates : List String) : IO (Option String) := do {
    match candidates {
        List.empty => return Option.none,
        List.cons path rest => do {
            let exists <- file_exists (Path.path path);
            if exists then return (Option.some path) else first_on_disk rest
        }
    }
}

/// The runtime C source, located from the first candidate that exists:
/// the target mote's own declared `[dependencies.runtime] path`, the
/// workspace root above the working directory, an installed toolchain
/// root, and finally `Runtime.c_path`.
///
/// The WORKSPACE tier outranks the installed toolchain, and the order
/// is the lesson that taught it: `~/.monad/active` names a NIGHTLY, and
/// a dev checkout testing natives its own `runtime.c` adds (the proc
/// family, 2026-10-14) silently linked the nightly's stale C and failed
/// at `undefined reference` -- the same staleness this repo's build
/// script's own input scan exists to stop. Reaching the workspace tier
/// at all means a workspace marker (`[workspace]` members) was found,
/// which only a checkout of this very toolchain has; an end user's
/// project has none, and keeps getting the installed runtime.
///
/// The first tier is ABSOLUTE by construction -- a manifest `path` may
/// be absolute -- and that matters because `clang`
/// resolves this argument against the COMPILER's own CWD. Only a relative
/// spelling is CWD-sensitive, so an absolute candidate sidesteps the
/// question the last two exist to answer. Those two stay relative: the
/// walk's answer is spelled from the working directory it walked from
/// (`../runtime/src/runtime.c` from inside `cli/`, where
/// `runtime/src/runtime.c` does not exist), and `Runtime.c_path` is the
/// checkout-root-relative literal, which is the right answer exactly when
/// the working directory IS that root.
///
/// The winner is deliberately NOT passed through `normalize_path`, even
/// though a walked spelling still carries its `..`: that spelling is valid
/// only relative to the CWD it was walked from, so collapsing it would name
/// a file that does not exist from inside `cli/`. `normalize_path` is safe
/// for module resolution because the resolved path is read in the same
/// process that resolved it; this one is handed to a CHILD process.
///
/// Falls back to `Runtime.c_path` when no candidate exists, rather than
/// reporting a miss here: the child is what knows how to say "no such file
/// or directory", and its message names the path it could not open.
///
/// `base_dir` is the directory of the file being compiled or tested, which
/// is what the manifest tier needs -- the mote whose `[dependencies.runtime]`
/// says where the C runtime lives. That is the tier an EXTERNAL mote relies
/// on (one in its own repository, with no checkout to walk up into), and it
/// is why this no longer takes the working directory as its only anchor.
///
/// `pub` because `cli` is a different mote from `lang` and its `compile`/`run`
/// paths are the callers: this moved here from `cli/src/main.mo` when the
/// codegen harnesses below needed the same resolver, and a def that crosses a
/// mote boundary has to say so.
pub def resolve_runtime_src (base_dir : String) : IO String := do {
    let manifest <- Mote.discover (base_dir_path base_dir);
    let declared := match manifest {
        Option.none => List.empty,
        Option.some m => match MoteManifest.dep_dir_of m "runtime" {
            Option.none => List.empty,
            Option.some dep_dir => List.map (fn (p : Path) => Path.to_string p) (runtime_c_in dep_dir)
        }
    };
    let ws <- find_workspace_root (Path.unsafe_dir "") 32;
    let walked := match ws {
        Option.none => List.empty,
        Option.some r => [Path.to_string (Path.child_under r "runtime/src/runtime.c")]
    };
    let root <- Mote.toolchain_root;
    let installed := match root {
        Option.none => List.empty,
        Option.some r => Mote.toolchain_candidates r ["runtime", "src", "runtime.c"]
    };
    let found <- first_on_disk (List.append declared (List.append walked installed));
    match found {
        Option.none => return Runtime.c_path,
        Option.some p => return p
    }
}

/// `<dep dir>/src/runtime.c` -- the one file a `[dependencies.runtime]`
/// `path` contributes. `Path.child_under` rather than `++`, so an absolute
/// `path` (which is what an external mote writes) stays absolute instead of
/// being appended to the mote's own directory as `./<abs>`, and a
/// working-directory root contributes no prefix.
def runtime_c_in (dep_dir : Path) : List Path :=
    [Path.child_under (Path.child_under dep_dir "src") "runtime.c"]

/// Resolve a module path to a file path, trying different directories
/// First tries relative to base_dir, then the mote layout, then falls back to
/// the stdlib/lang roots for bare (un-mote-qualified) names.
///
/// Every convention above is anchored at the WORKING DIRECTORY, so all of
/// them miss for a mote in its own repository. What answers there is the
/// cascade's last two tiers (`resolve_installed_or_manifest`): the mote's
/// own declared `path` dependencies, then an installed toolchain root --
/// which is what lets an external mote `use std::map` with no checkout
/// anywhere and nothing declared.
///
/// There is no `examples/` fallback: an example is a mote like any other
/// now (`#![mote { ... }]`), so nothing resolves it by directory name.
#[partial]
def resolve_module_file (base_dir : Path) (mp : ModulePath) : IO (Option Path) {
    let mp_str := module_path_to_file mp;
    let with_extension := String.concat mp_str ".mo";
    let prelude_segs := ["init", "src", "prelude.mo"];
    let relative_path := Path.join base_dir (Path.unsafe with_extension);
    let direct_path := Path.unsafe with_extension;
    let mote_path := Path.unsafe (mote_relative_file mp);
    let init_path := Path.unsafe (String.concat "init/src/" with_extension);
    let std_path := Path.unsafe (String.concat "std/src/" with_extension);
    let lang_path := Path.unsafe (String.concat "lang/src/" with_extension);

    if String.beq mp_str "prelude"
    then resolve_ambient_file base_dir mp prelude_segs
    // Bare `init`/`std` are ambient re-export hubs (`init/src/lib.mo`/
    // `std/src/lib.mo`) -- their own module NAME no longer matches their
    // FILE name (unlike every other bare top-level module), so they
    // need the same kind of explicit special case `prelude` already
    // has, ahead of the general search below. (`mote_relative_file` would
    // reach the same two files, but only because a one-segment path means
    // "that mote's lib root" -- spelling it out keeps the ambient trio
    // together and independent of that rule.)
    else if String.beq mp_str "init"
    then resolve_ambient_file base_dir mp ["init", "src", "lib.mo"]
    else if String.beq mp_str "std"
    then resolve_ambient_file base_dir mp ["std", "src", "lib.mo"]
    else do {
        // `examples/` used to be a candidate here (`examples/<stem>.mo`).
        // It is gone: every example now carries a `#![mote { ... }]`
        // annotation naming it and its `deps`, so examples are reached the
        // way motes are -- by their own path, or as a declared dependency --
        // rather than by a name-convention probe into their directory. The
        // probe served nothing once that landed: an example referring to a
        // SIBLING resolves through `relative_path` above, which is tried
        // first and always hit for a file in the same directory.
        let found <- first_existing [
            relative_path, direct_path, mote_path, init_path, std_path, lang_path,
        ];
        match found {
            Option.some p => return (Option.some p),
            // Still only when every convention missed: the `motes/*/src`
            // search path, then the manifest, then an installed toolchain
            // root.
            //
            // `mote_path` assumes a mote's directory is its name, sitting
            // at the working directory -- true for every mote in this
            // workspace, and false for one anywhere else (`motes/demo`
            // declaring `name = "demo"`, say). Discovering the importing
            // file's own mote costs a manifest read, so it happens here,
            // on the miss, and never on the path everything else takes.
            Option.none => do {
                let in_motes_cands <- motes_src_paths mp;
                // The scan above is the BARE-name convention: the stem is
                // probed under every `motes/*/src/`. A `use` can no longer
                // reach it -- the qualification rule rejects a one-segment
                // module path before resolution ever runs
                // (`check_use_spellings` below, the Rust host's
                // `validate_use_qualification`), so there is no spelling of
                // `use greet` left to find `motes/example/src/greet.mo`.
                // It stays because this cascade is shared: the dependency
                // walk and the prelude/toolchain probes call it too, and
                // dropping a tier would change how they resolve.
                // A QUALIFIED path (`use example::greet`) needs the other
                // half: the head names the mote, so the rest is read within
                // it. `mote_relative_file` is exactly that reading, and
                // prefixing it with `motes/` is the Rust host's own route to
                // the same file -- it pushes `cwd/motes` onto its search path
                // and then tries `to_mote_file_path` under each root
                // (`resolve_file_path`, rust/core/src/term.rs), giving
                // `motes/example/src/greet.mo`.
                //
                // Tried AFTER the scan, deliberately: for a one-segment path
                // this candidate reads as `<name>/src/lib.mo` (`motes/greet/
                // src/lib.mo`), a file that is never the answer, so letting it
                // go first would only add a failing stat to every bare-name
                // lookup.
                let in_motes_qualified := String.concat "motes/" (mote_relative_file mp);
                let in_motes <- first_existing (List.append (paths_of in_motes_cands) (List.cons (Path.unsafe in_motes_qualified) List.empty));
                match in_motes {
                    Option.some p => return (Option.some p),
                    Option.none => do {
                        let fallback <- resolve_installed_or_manifest base_dir mp (mote_segments mp);
                        return (path_opt_of_string fallback)
                    }
                }
            }
        }
    }
}

/// The `motes/<member>/src/<path>.mo` candidates for `mp`, in
/// `IO.list_dir`'s own sorted order.
///
/// Mirrors the Rust host's `build_default_search_paths` (`rust/core/src/lib.rs`),
/// which pushes `cwd/motes` AND every `cwd/motes/*/src` onto its search
/// path. Directory probing rather than manifest-driven member resolution,
/// deliberately: the Rust host probes directories, so parity means probing
/// them too.
///
/// This is the tier a one-segment `use greet` would have needed, and that
/// spelling is gone: a `use` must now name a mote or `lib`, so the fixture
/// in `examples/test_mote.mo` reads `use example::greet {greet}` and is
/// answered by the qualified candidate just above rather than here. The
/// scan is kept because the cascade is shared, not because a `use` can
/// reach it.
///
/// `List.empty` outside a checkout with a `motes/` directory -- which is
/// every deployment, so the walk costs one `is_dir` there.
#[partial]
def motes_src_paths (mp : ModulePath) : IO (List String) := do {
    let is_there <- IO.is_dir (Path.path "motes");
    if Bool.not is_there then do { return List.empty }
    else do {
        let entries <- IO.list_dir (Path.path "motes");
        motes_src_paths_go entries (module_path_to_file mp)
    }
}

#[partial]
def motes_src_paths_go (entries : List Path) (file_stem : String) : IO (List String) :=
    match entries {
        List.empty => do { return List.empty },
        List.cons entry rest => do {
            let tail <- motes_src_paths_go rest file_stem;
            let src := String.concat (Path.to_string entry) "/src";
            let is_there <- IO.is_dir (Path.path src);
            if Bool.not is_there
            then return tail
            else do {
                let candidate := String.concat src (String.concat "/" (String.concat file_stem ".mo"));
                let exists <- IO.file_exists (Path.path candidate);
                return (if exists then List.cons candidate tail else tail)
            }
        }
    }

/// Resolve `mp` against the importing file's OWN mote manifest: the first
/// segment names either the mote itself, or one of its DECLARED
/// dependencies, whose `[dependencies.<name>] path` says where that mote
/// lives.
///
/// The self case (`use demo.x` from inside mote `demo`) is also what a
/// `lib` alias becomes once rewritten, and `mote_path_within` answers it
/// exactly, off the mote's identity.
///
/// The dependency case is what package-system.md 5c calls the mote table,
/// and it is the half that makes resolution key off the MOTE ROOT rather
/// than the working directory: `../std` from inside `lang` is
/// `lang/../std/src/...` wherever the CWD is, whereas the name-convention
/// candidates in the cascade above (`std/src/list.mo`, `mote_relative_file`)
/// only hold when the CWD is the checkout root. Reached only on a cascade
/// MISS, so the manifest read costs nothing on the path everything takes.
#[partial]
def resolve_via_manifest (base_dir : Path) (mp : ModulePath) : IO (Option String) := do {
    let mote <- Mote.discover base_dir;
    match mote {
        Option.none => return Option.none,
        Option.some m => do {
            let cands <- manifest_candidates m mp;
            let found <- first_existing cands;
            return (match found { Option.some p => Option.some (Path.to_string p), Option.none => Option.none })
        }
    }
}

/// `mp`'s manifest-derived candidate files, self first: a mote may always
/// refer to itself, so when the first segment IS this mote's name that is
/// the answer, and the dependency list is tried only when it is not.
#[partial]
def manifest_candidates (m : MoteManifest) (mp : ModulePath) : IO (List Path) := do {
    let deps <- mote_dep_files m mp;
    match mote_path_within m mp {
        Option.none => return deps,
        Option.some c => return (List.cons c deps)
    }
}

/// The file a declared dependency's `mp` names -- `mote_path_within`'s
/// mirror for a DEPENDENCY, using the manifest's `path` rather than the
/// mote's name. `List.empty` when `mp`'s first segment is not a dependency
/// the manifest located (undeclared, or declared without a `path`), which
/// leaves the cascade's own answer to stand.
///
/// IO for one arm: a BARE dependency name is that dependency's library root,
/// and only the dependency's own manifest knows where it declared that.
#[partial]
def mote_dep_files (m : MoteManifest) (mp : ModulePath) : IO (List Path) := do {
    match mp {
        ModulePath.mk ids =>
            match ids {
                List.empty => return List.empty,
                List.cons hd rest =>
                    // `prelude` is the one module whose NAME is not its FILE
                    // name, and it belongs to `init` -- the same re-spelling
                    // `resolve_module_file`'s own `prelude` special case
                    // applies to the CWD-relative candidate. It is
                    // one-segment by construction, so it never reaches the
                    // `rest` cases below.
                    if String.beq (identifier_to_string hd) "prelude"
                    then return (mote_dep_file_of m "init" "prelude")
                    // A one-segment path means "that mote's own library
                    // root", the same rule `mote_path_within` applies.
                    else if List.is_empty rest
                    then do {
                        let xs <- mote_dep_lib_file_of m (identifier_to_string hd);
                        return xs
                    }
                    else return (mote_dep_file_of m (identifier_to_string hd)
                        (module_path_to_file (ModulePath.mk rest)))
            }
    }
}

/// The one candidate file a declared dependency `dep` contributes for a
/// module whose file stem is `stem`: `<dep dir>/src/<stem>.mo`.
///
/// `List.empty` when `dep` is undeclared or declared without a `path` --
/// resolution then has nothing better to try, and the cascade's own answer
/// stands.
def mote_dep_file_of (m : MoteManifest) (dep : String) (stem : String) : List Path :=
    match MoteManifest.dep_dir_of m dep {
        Option.none => List.empty,
        Option.some dep_dir =>
            List.cons (Path.child_under (Path.child_under dep_dir "src")
                (String.concat stem ".mo")) List.empty
    }

/// The one candidate a declared dependency's BARE name resolves to: that
/// dependency's own library root. `dep_man` is its manifest when the caller
/// found one at its directory (`Mote.manifest_at`); without one the
/// conventional `<dep dir>/src/lib.mo` stands -- which is what every
/// manifest in this tree restates, so the fallback is the usual answer and
/// not a legacy one.
///
/// Pure, so all three cases are testable without a filesystem; the IO half
/// that finds `dep_man` is `mote_dep_lib_file_of` below.
def mote_dep_lib_files (m : MoteManifest) (dep : String) (dep_man : Option MoteManifest) : List Path :=
    match MoteManifest.dep_dir_of m dep {
        Option.none => List.empty,
        Option.some dep_dir =>
            match dep_man {
                Option.some d => List.cons (mote_lib_file_of d) List.empty,
                Option.none => List.cons (Path.child_under (Path.child_under dep_dir "src") "lib.mo") List.empty
            }
    }

#[partial]
def mote_dep_lib_file_of (m : MoteManifest) (dep : String) : IO (List Path) := do {
    match MoteManifest.dep_dir_of m dep {
        Option.none => return List.empty,
        Option.some dep_dir => do {
            let dep_man <- Mote.manifest_at dep_dir;
            return (mote_dep_lib_files m dep dep_man)
        }
    }
}

/// A mote's own library root: its declared `[lib] path`, which
/// `Mote.lib_target_path` already spells as `<mote dir>/<declared or
/// src/lib.mo>`. The fallback covers a `MoteManifest` built without one.
def mote_lib_file_of (m : MoteManifest) : Path :=
    match m.lib_path {
        Option.some p => p,
        Option.none => Path.child_under (MoteManifest.src_root m) "lib.mo"
    }

/// `<mote>.a.b` -> `<mote dir>/src/a/b.mo`, and a bare `<mote>` -> the
/// mote's library root. `Option.none` when the path does not name this mote.
def mote_path_within (m : MoteManifest) (mp : ModulePath) : Option Path :=
    match mp {
        ModulePath.mk ids =>
            match ids {
                List.empty => Option.none,
                List.cons hd rest =>
                    if String.beq (identifier_to_string hd) m.name
                    then
                        match rest {
                            List.empty => Option.some (mote_lib_file_of m),
                            List.cons _ _ =>
                                Option.some (Path.child_under (MoteManifest.src_root m)
                                    (String.concat (module_path_to_file (ModulePath.mk rest)) ".mo"))
                        }
                    else Option.none
            }
    }

/// Load a module by its ModulePath, returning parsed declarations or none
/// base_dir is the directory to resolve relative imports from
///
/// Resolves ONCE and hands the resolved path to `load_module_decls_at`,
/// which does the reading. That split is the whole point: see that
/// function's own note for the `prelude`-inside-a-mote defect that
/// resolving twice caused.
#[partial]
def load_module_decls (base_dir : Path) (mp : ModulePath) : IO (Option (List DeclS)) {
    let resolved <- resolve_module_file base_dir mp;
    match resolved {
        Option.some file_path => load_module_decls_at file_path mp,
        Option.none => do { return Option.none }
    }
}

/// The parse-and-leniency-gate half of `load_module_decls_at`, split out
/// so the same gate runs over text that did NOT come from disk -- see
/// `load_module_with_info_from_source`, which supplies an editor buffer.
/// `mp` names the module in the truncation message and is read for
/// nothing else.
///
/// `decls_parser`/`parse_all_decls` are LENIENT by design (`decls_try`'s
/// own doc comment, `lang/parser.mo`): any real parse failure partway
/// through a file just stops there and reports SUCCESS with whatever was
/// accumulated so far, discarding everything from that point to EOF with
/// no diagnostic at all. This is the ONE real load path every dependency
/// (not just the target file) goes through, so it's exactly where that
/// leniency turns into silent, hard-to-find data loss -- confirmed live:
/// a `///` doc comment the self-hosted parser choked on partway through
/// `llvm/src/ir.mo` (91 real declarations) silently truncated it to
/// 11, and every name declared after that point (including `LLVMModule`/
/// `emit_module`) simply vanished from scope for every file that
/// depended on it, surfacing many calls later as a confusing "unknown
/// variable" far from the actual cause. Checking `String.is_empty rem`
/// here turns that into a loud, immediate, correctly-located error
/// instead -- `rem`, by `decls_skip`'s own construction, is already
/// docstring/whitespace-stripped by the time a real failure stops it, so
/// a genuinely fully-parsed file always leaves it empty; non-empty means
/// real, un-parsed source content remains.
#[partial]
def load_module_decls_of_text (file_path : Path) (mp : ModulePath) (content : String) : IO (Option (List DeclS)) := do {
    let env <- cfg_env_for_file (Path.to_string file_path) content;
    let result : ParseResult Text (List DeclS) := parse_all_decls_cfg_s env (Text.of_string content);
    match result {
        ParseResult.success rem decl_list =>
            if Input.at_end rem
            then do { return Option.some decl_list }
            else do {
                // Re-parse STRICTLY to recover a located diagnostic. The
                // lenient walk reports success with a non-empty remainder,
                // so without this the only message was prose plus a dump of
                // the remaining text (no file:line:col).
                let msg : String :=
                    match decls_parser_strict (Text.of_string content) {
                        ParseResult.fail e =>
                            render_parse_error content (Option.some (Path.to_string file_path)) e,
                        ParseResult.success _ _ =>
                            String.concat "parse error: "
                                (String.concat (module_path_to_string_colon mp)
                                    " did not fully parse (stopped before end of file)"),
                    };
                println msg;
                return Option.none
            },
        ParseResult.fail e => do {
            println (render_parse_error content (Option.some (Path.to_string file_path)) e);
            return Option.none
        }
    }
}

/// Read an ALREADY-RESOLVED module file from disk, then hand it to the
/// gate above. `Option.none` if there is no such file.
///
/// This is the half of module loading that touches the disk, and it is
/// PATH-driven on purpose: one resolution, one read. `load_module_with_info`
/// resolves a module, records the resolved path as `ModuleInfo.file_path`,
/// and used to hand the LOADER only that path's DIRECTORY -- so the module
/// was resolved a SECOND time, from the resolved file's own directory, and
/// the second answer is not always the first. Measured (strace): a
/// `prelude` from inside `cli/` resolved correctly to
/// `../init/src/prelude.mo` through `cli`'s manifest, and re-resolved from
/// `../init/src` to nothing at all, because by then the only candidates
/// left are `init`'s own manifest -- where `init` is not a dependency of
/// itself (`MoteManifest.dep_dir_of`'s self arm is what closes that, but
/// the second resolution should not exist in the first place). `prelude`
/// therefore never loaded inside a mote, and a check there reported its
/// names as `unknown variable` -- 23 of them for `cli/src/main.mo`, with
/// the module trace showing the identical 74 modules as a clean root run,
/// because the line is printed BEFORE the load that then failed. The same
/// shape could also silently load a DIFFERENT file than the one
/// `file_path` named.
#[partial]
def load_module_decls_at (file_path : Path) (mp : ModulePath) : IO (Option (List DeclS)) {
    let read : Result StreamError String <- IO.read_file file_path;
    load_module_decls_read file_path mp read
}

/// A missing file is `Option.none` quietly -- the caller reports an
/// unresolved module -- but any other read failure is printed first,
/// the same channel `load_module_decls_of_text` reports a parse failure
/// on, so it never passes for a module that is simply absent.
def load_module_decls_read (file_path : Path) (mp : ModulePath) (read : Result StreamError String) : IO (Option (List DeclS)) :=
    match read {
        Result.ok content => load_module_decls_of_text file_path mp content,
        Result.err e =>
            if StreamError.is_not_found e
            then IO.pure Option.none
            else do {
                println ("error: reading " ++ Path.to_string file_path ++ ": " ++ e.message);
                return Option.none
            }
    }

// --- No longer referenced: the ScopeData-per-module loading path ----
//
// `load_module_scope`/`load_module_scope_default`/`extract_all_
// dependencies_go` below have no callers left. They were the
// `ScopeData`-shaped dependency-loading path, reached only through
// `build_prelude_init_base` and the `ModuleScopeCache` chain, both
// removed once `check_file_cached` was shown never to read the
// `PreludeInitBase` it was handed. The live path is
// `collect_dep_module_infos` (below), which loads `ModuleInfo` (raw
// per-module decls) instead and memoizes through `ModuleInfoCache`.
//
// Kept rather than deleted because `extract_all_dependencies_go`
// carries a measured fix -- seeding its own `visiting` set rather than
// `visited`, AGENTS.md's performance item 9 Fix A, part of the
// 545s -> 97s result -- and deleting the code would delete the only
// place that fix is written down. See AGENTS.md item 19 for the
// standing rule about sweeps that destroy measured optimizations.

/// Build a Scope from a ModulePath by loading and parsing the file
/// base_dir is the directory to resolve relative imports from
#[partial]
def load_module_scope (base_dir : Path) (mp : ModulePath) : IO (Option ScopeData) {
    let opt_decls <- load_module_decls base_dir mp;
    match opt_decls {
        Option.some decl_list => do {
            let sd : ScopeData := build_scope_from_decls mp (surface_decls_to_legacy decl_list);
            return Option.some sd
        },
        Option.none => do {
            return Option.none
        }
    }
}

/// Build a Scope from a ModulePath with default base directory
#[partial]
def load_module_scope_default (mp : ModulePath) : IO (Option ScopeData) :=
    load_module_scope (Path.unsafe ".") mp

/// Extract all transitive dependencies with cycle detection
/// visiting: modules currently being visited (for cycle detection)
/// visited: modules already fully processed
#[partial]
def extract_all_dependencies_go
    (base_dir : Path)
    (to_visit : List ModulePath)
    (visiting : List ModulePath)
    (visited : List ModulePath) :
    IO (List ModulePath) :=
    match to_visit {
        List.empty => do {
            return visited
        },
        List.cons head tail =>
            if list_contains visiting head then
                // Circular dependency detected - skip to avoid infinite loop
                extract_all_dependencies_go base_dir tail visiting visited
            else if list_contains visited head then
                // Already processed, skip
                extract_all_dependencies_go base_dir tail visiting visited
            else do {
                // Process this module
                let new_visiting : List ModulePath := List.cons head visiting;
                let dep_decls_opt <- load_module_decls base_dir head;
                match dep_decls_opt {
                    Option.some dep_decls => do {
                        // First, find the actual file path for this module
                        let resolved_path_opt <- resolve_module_file base_dir head;
                        let new_base_dir : Path :=
                            match resolved_path_opt {
                                Option.some fp => directory_of_path fp,
                                Option.none => base_dir
                            };
                        let dep_deps : List ModulePath := extract_use_decls_s dep_decls;
                        let new_to_visit : List ModulePath := List.append dep_deps tail;
                        let new_visited : List ModulePath := List.cons head visited;
                        extract_all_dependencies_go new_base_dir new_to_visit new_visiting new_visited
                    },
                    Option.none =>
                        // Module not found, skip but continue with tail
                        extract_all_dependencies_go base_dir tail new_visiting visited
                }
            }
    }

/// Check if a list contains a specific ModulePath
#[partial]
def list_contains (xs : List ModulePath) (x : ModulePath) : Bool :=
    match xs {
        List.empty => false,
        List.cons hd rest =>
            if modpath_eq hd x then
                true
            else
                list_contains rest x
    }

/// `list_contains` for a `List ModuleInfo`, keying on each entry's own
/// `.path` -- used by `collect_dep_module_infos`'s dedup guard below.
#[partial]
def list_contains_module_info (xs : List ModuleInfo) (x : ModulePath) : Bool :=
    match xs {
        List.empty => false,
        List.cons mi rest =>
            match mi {
                ModuleInfo.mk p _fp _decls =>
                    if modpath_eq p x then true else list_contains_module_info rest x
            }
    }

/// Union `incoming` into `acc`, preserving `acc`'s order and appending
/// each not-yet-present module at the end. A grouped batch uses this to
/// fold the targets' per-file closures into the group's one module set.
#[partial]
def union_modules (incoming : List ModuleInfo) (acc : List ModuleInfo) : List ModuleInfo :=
    match incoming {
        List.empty => acc,
        List.cons m rest =>
            let acc2 : List ModuleInfo :=
                if list_contains_module_info acc m.path
                then acc
                else List.append acc [m] in
            union_modules rest acc2
    }

/// The `ModuleInfo` for `mp`, or `none` when this loaded set does not
/// contain it. The batch `check` uses this to pull each target's own
/// (post-expansion) decl list out of the one shared load.
#[partial]
def find_module_info (mods : List ModuleInfo) (mp : ModulePath) : Option ModuleInfo :=
    match mods {
        List.empty => Option.none,
        List.cons m rest =>
            if modpath_eq m.path mp
            then Option.some m
            else find_module_info rest mp
    }

/// Walk a module's transitive `use`-dependency closure AND load each
/// reached module with its OWN resolved directory as the base, returning
/// the loaded `ModuleInfo`s directly. This replaces the old two-step
/// `extract_all_dependencies_go` (which returns only `ModulePath`s) +
/// `load_dependency_entries (load_module_with_info main_base_dir)` pattern
/// in `load_file_modules`: that second step re-loaded every dependency
/// from the TARGET's own directory, so a dependency that shares a
/// single-segment name with a file in the target's directory got
/// mis-resolved. The real case: checking `lang/parser/combinators.mo`,
/// whose target dir `lang/parser/` contains a `string.mo` (the
/// self-hosted string-LITERAL parser), shadowed `init/string.mo` (the
/// `String.length`/`String.get`/... stdlib) when `init`'s `pub use string`
/// dep was re-resolved from `lang/parser/` -- so combinators saw the
/// parser's `string` module instead of the stdlib, and every
/// `String.length`/`String.get`/`String.drop` reference went
/// `unknown variable`. By loading each module exactly once during the
/// walk -- where `base_dir` is already the PARENT module's resolved
/// directory, not the target's -- `init/string.mo` is what gets loaded
/// for the `string` dep, matching the Rust reference's own per-module
/// resolution. Modules that fail to load are skipped (matching
/// `extract_all_dependencies_go`'s own existing lenient skip), not
/// fatal -- the canonical pipeline surfaces genuine "module not found"
/// failures via `elaborate_loaded_modules`'s own `Result` path.
/// The walk's result plus the (extended) cache it built along the way.
pub struct LoadedAndCache {
    loaded : Result String LoadedModules,
    cache : ModuleInfoCache,
}

pub struct InfosAndCache {
    infos : List ModuleInfo,
    cache : ModuleInfoCache,
}

/// One queued dependency, paired with the directory it must be resolved
/// FROM -- its importer's own directory.
///
/// The walk used to thread a single `base_dir` through a flat worklist and
/// replace it with each module's directory as it went, so a queued module
/// was resolved from wherever the PREVIOUSLY loaded module happened to
/// live. That is only ever right when the worklist is a straight chain.
/// It went unnoticed because every mote-qualified path in this workspace
/// resolves from the working directory regardless of `base_dir`; a mote
/// found through its own manifest (`motes/demo`) does not, and the
/// dependency silently failed to load -- surfacing much later as an
/// "unknown variable" in the importing file.
pub struct PendingModule {
    path : ModulePath,
    base_dir : Path,
}

/// Render a module cycle for the user: the `visiting` stack in discovery order
/// with the module that closed it repeated at the end.
///
/// `visiting` holds the chain innermost-first, so reversing it gives the order
/// the user wrote it in. `::`-joined, the spelling they typed; `Show
/// ModulePath` renders the dot-joined internal form.
def module_cycle_message (visiting : List ModulePath) (closing : ModulePath) : String :=
    let reversed : List ModulePath := List.reverse visiting in
    let chain : List String :=
        List.append (List.map module_path_to_string_colon reversed)
            [module_path_to_string_colon closing]
    in
    // No `error: ` prefix -- the diagnostic renderer adds one, and including
    // it here printed `error: error: module cycle: ...`.
    "module cycle: " ++ List.intercalate " -> " chain

/// Queue every one of `paths` against the same importer directory.
def pending_from (base_dir : Path) (paths : List ModulePath) : List PendingModule :=
    match paths {
        List.empty => List.empty,
        List.cons p rest =>
            let entry : PendingModule := { path := p, base_dir := base_dir } in
            List.cons entry (pending_from base_dir rest)
    }

/// The module CYCLE in `infos`, if any, as a rendered chain.
///
/// A PASS OF ITS OWN over the finished graph, not a check inside the walk. The
/// walk is a worklist and interleaves siblings, so one `visiting` list threaded
/// through it cannot express "this entry's ancestry" -- and that is the bug this
/// replaces: `shared` queues `copy` and `clone`, `copy` is popped (pushed on the
/// shared list, no deps of its own), and `clone` was then compared against a
/// list that still held `copy`, reporting `shared -> copy -> clone -> shared`
/// for the STOCK prelude. Per-entry ancestry is not expressible either:
/// `List ModulePath` is affine, so N siblings cannot each hold the importer's
/// chain.
///
/// A depth-first search has ancestry as a real parameter -- pushed on descent,
/// gone on return -- which is exactly the semantics wanted. It runs after the
/// walk, when every `ModuleInfo` is in `infos` with its own `use` list.
///
/// THE `done` MEMO IS WHAT MAKES THIS LINEAR, and it must be THREADED, not
/// passed. Each call returns the set it has finished with, and each caller
/// folds that into the set its next sibling starts from: "already fully
/// explored with no cycle below it". Without that the walk enumerates every
/// PATH through the import DAG instead of every MODULE, which on a real corpus
/// is exponential. A 60-module lattice of 10 layers x 6 takes 80s without the
/// memo and 32ms with it (measured 2026-12-09), so the guard below is real.
///
/// It is NOT, however, a measurable cost on this tree's own import graph: the
/// same file checked both ways (isolated cache, `motes/weaver/src/tui_app.mo`)
/// came out 88s fixed / 90s broken, because the real graph's modules rarely
/// have more than a few in-tree children and the prelude is a narrow chain. The
/// exponential is a property of the ALGORITHM, one `use` line away from being
/// paid for; it is not evidence that some measured CI slowdown came from here.
///
/// An earlier version declared `done` and never inserted into it, so the
/// memoised lookup below was dead code; the fold is the fix, and
/// `test_a_dense_lattice_is_not_a_cycle` is the guard against it returning.
///
/// `frame` stays the only thing that can REPORT a cycle: `done` never contains
/// a module that is still on the stack (it is inserted as the descent returns
/// past it), so the ancestry check above is unaffected.
#[partial]
def module_cycle_go (infos : List ModuleInfo) (frame : List ModulePath)
    (done : ModuleSet) (path : ModulePath)
    : Pair (Option String) ModuleSet :=
    if list_contains frame path then
        // `path` is on our own descent stack: a genuine cycle.
        Pair.pair (Option.some (module_cycle_message frame path)) done
    else if module_set_member path done then
        // Already fully explored with no cycle below it (or outside the
        // graph). Nothing to find twice.
        Pair.pair Option.none done
    else
        match find_module_info infos path {
            // Outside the graph (a stdlib module, or one the walk could not
            // resolve -- reported on its own elsewhere), or already fully
            // explored with no cycle below it.
            Option.none => Pair.pair Option.none (module_set_insert path done),
            Option.some info =>
                let deps : List ModulePath := module_decl_uses info.decl_list in
                let new_frame : List ModulePath := List.cons path frame in
                // Insert BEFORE descending, so a module reached twice at the
                // same depth is walked once.
                module_cycle_deps infos new_frame (module_set_insert path done) deps
        }

/// Try each dependency in turn, returning the first cycle found and the
/// memo extended by everything explored on the way.
#[partial]
def module_cycle_deps (infos : List ModuleInfo) (frame : List ModulePath)
    (done : ModuleSet) (deps : List ModulePath)
    : Pair (Option String) ModuleSet :=
    match deps {
        List.empty => Pair.pair Option.none done,
        List.cons d rest =>
            let step : Pair (Option String) ModuleSet := module_cycle_go infos frame done d in
            match step {
                Pair.pair found done2 =>
                    match found {
                        // A cycle ends the walk; the caller only renders it.
                        Option.some msg => Pair.pair (Option.some msg) done,
                        Option.none => module_cycle_deps infos frame done2 rest,
                    },
            }
    }

/// The first cycle reachable from `roots`, or none.
#[partial]
def module_cycle_from (infos : List ModuleInfo) (roots : List ModulePath) : Option String :=
    module_cycle_roots infos roots module_set_empty

#[partial]
def module_cycle_roots (infos : List ModuleInfo) (roots : List ModulePath)
    (done : ModuleSet) : Option String :=
    match roots {
        List.empty => Option.none,
        List.cons r rest =>
            let step : Pair (Option String) ModuleSet := module_cycle_go infos List.empty done r in
            match step {
                Pair.pair found done2 =>
                    match found {
                        Option.some msg => Option.some msg,
                        Option.none => module_cycle_roots infos rest done2,
                    },
            }
    }

#[partial]
def collect_dep_module_infos (to_visit : List PendingModule) (visiting : List ModulePath) (visited : List ModuleInfo) (cache : ModuleInfoCache) (verbose : Bool) : IO InfosAndCache :=
    match to_visit {
        List.empty => do {
            // Annotated local, never a bare literal in `return` position
            // -- see AGENTS.md's own "known pitfall" and
            // `validate_no_surface_forms`: a bare `return
            // { ... }` never reaches `type_check_struct_lit` with an
            // expected type, so it survives to codegen as a
            // `Literal.struct_lit` and compiles to a void placeholder.
            let out : InfosAndCache := { infos := visited, cache := cache };
            return out
        },
        List.cons pending tail =>
            let head : ModulePath := pending.path in
            if list_contains_module_info visited head then
                // Already loaded - skip
                collect_dep_module_infos tail visiting visited cache verbose
            else do {
                let new_visiting : List ModulePath := List.cons head visiting;
                // Printed BEFORE the load, not after: the read + parse is
                // the work being watched, and a hang inside a load leaves
                // this line as the last thing on screen -- which names
                // the culprit module. (`ModuleInfoCache` hits from a
                // later importing file re-print; acceptable -- verbose
                // output is already per-decl noisy in `check`, and it
                // gives per-file progress there.)
                // `::`-joined: this line is read by a person, and `::`
                // is how they wrote the module path. `Show ModulePath`
                // renders the dot-joined INTERNAL spelling.
                module_line verbose (module_path_to_string_colon head);
                // Cached: within one `check`/`compile` run the same
                // dependency is reached once per importing file, and
                // re-reading + re-parsing it each time is the dominant
                // cross-file cost (see `ModuleInfoCache`'s own note).
                let loaded <- load_module_with_info_cached pending.base_dir head cache;
                match loaded.info {
                    Option.some info => do {
                        // This module's OWN directory is what its own
                        // dependencies resolve from -- the shadowing fix
                        // (`lang/src/parser/string.mo` vs
                        // `init/src/string.mo`) lives here, now carried
                        // per queued entry instead of in one rolling
                        // variable.
                        let dep_base_dir : Path := directory_of_path info.file_path;
                        let dep_deps : List ModulePath := module_decl_uses info.decl_list;
                        let new_to_visit : List PendingModule :=
                            List.append (pending_from dep_base_dir dep_deps) tail;
                        collect_dep_module_infos new_to_visit new_visiting (List.cons info visited) loaded.cache verbose
                    },
                    Option.none => do {
                        // A dependency that does not resolve is not a
                        // warning: its declarations are now MISSING from
                        // the loaded set, so every name it defined
                        // resurfaces much later as an unrelated `unknown
                        // variable` in whatever file first used it. That
                        // is exactly how the second-resolution defect in
                        // `load_module_decls_at`'s own note hid for a
                        // whole session -- the module trace showed the
                        // same 74 modules as a clean run, because the
                        // line above prints BEFORE the load that then
                        // failed. Named here so the next one is one line
                        // instead of a bisection.
                        println (String.concat "unresolved module: " (String.concat (module_path_to_string_colon head) (String.concat " (from " (String.concat (Path.to_string pending.base_dir) ") -- its declarations are missing from this run"))));
                        collect_dep_module_infos tail new_visiting visited loaded.cache verbose
                    }
                }
            }
    }

// --- No longer referenced: the shared dependency-fold and the
//     ScopeData merge ------------------------------------------------
//
// Everything from here down to `list_append` has no callers left, for
// the same reason as the cluster above: their last live call sites were
// `build_prelude_init_base` and the `ModuleScopeCache` chain. Kept, not
// deleted, for the same reason -- `merge_scope_data` is the documented
// reference use of `HashMap.merge_buckets` (`std/map.mo`), AGENTS.md
// item 9 Fix B, and `merge_instances`'s `ys`-empty short-circuit is
// what `lang/scope.mo`'s own `list_append` comment points at to explain
// a live optimization there. `list_append`/`list_append_go` at the end
// of this run ARE still live and used throughout this file.

/// The one shared "already-deduplicated dependency list -> one thing per
/// entry" fold: call `loader` once per entry in an already-complete,
/// already-deduplicated transitive closure, cons the result onto `acc`,
/// continue -- no re-derivation, no per-node subtree re-walk.
/// Hard-fails (`Result.err`, via `not_found`) on the first entry `loader`
/// can't resolve at all -- matches `check`/`compile`'s own "a bad
/// dependency is a real error" behavior elsewhere.
#[partial]
def load_dependency_entries {A : Type} (loader : ModulePath -> IO (Option A)) (not_found : ModulePath -> String) (deps : List ModulePath) (acc : List A) : IO (Result String (List A)) :=
    match deps {
        List.empty => do {
            return (Result.ok acc)
        },
        List.cons head tail => do {
            let entry_opt <- loader head;
            match entry_opt {
                Option.some entry => do {
                    let new_acc : List A := List.cons entry acc;
                    load_dependency_entries loader not_found tail new_acc
                },
                Option.none => do {
                    return (Result.err (not_found head))
                }
            }
        }
    }

/// `load_dependency_entries`'s loader for the `Scope` path:
/// `load_module_scope`'s own two-tier resolution (try `base_dir`-relative
/// first, then fall back to an unrestricted global search), extracted so
/// it can be partially applied (`load_scope_entry base_dir`) into
/// `load_dependency_entries`'s `loader` parameter.
def load_scope_entry (base_dir : Path) (mp : ModulePath) : IO (Option ScopeData) := do {
    let sd_opt <- load_module_scope base_dir mp;
    match sd_opt {
        Option.some sd => do { return (Option.some sd) },
        Option.none => load_module_scope_default mp
    }
}

/// Shared "couldn't resolve this dependency at all" message for
/// `load_dependency_entries`'s `not_found` parameter.
def dependency_not_found_msg (mp : ModulePath) : String :=
    "Failed to load module: " ++ module_path_to_string_colon mp

/// Merge two ScopeData structures. `def_refs` merges via
/// `HashMap.merge_buckets` (`std/map.mo`) — a direct bucket-to-bucket
/// merge needing no `Hashable`/`BOrd` re-hashing at all, since both
/// sides already hashed their keys with the same function. This
/// replaced an earlier `HashMap.to_list dr1` + fold-via-`scope_data_
/// add_def` pattern (one `Map.insert`-equivalent call per entry,
/// rebuilding a bucket from scratch on every single insert) once
/// `--verbose` phase timing (`lang/module.mo`'s `check_file_cached`)
/// showed the SCOPE phase dominating per-file check time by ~90x over
/// the CHECK phase (e.g. `init/id.mo`: scope≈4.3s vs. check≈0.05s),
/// with `merge_scope_data` — called once per file via `build_scope_
/// with_deps_and_prelude_cached` (since removed), merging the full
/// shared prelude/init scope every time — as the prime suspect; the
/// `to_list`+refold pattern re-walks/reallocates the ENTIRE base map's
/// buckets on every file regardless of how small that file's own `use`
/// set is. See AGENTS.md's performance section for the measured
/// before/after.
///
/// No empty-`sd2` short-circuit needed (an earlier revision of this
/// function, built on the old `to_list`+refold algorithm, had one,
/// since that algorithm's cost scaled with `|dr1|` regardless):
/// `HashMap.merge_buckets` is a
/// fixed 16 bucket-pair appends either way, cheap enough that special-
/// casing emptiness wouldn't save anything measurable.
#[partial]
def merge_scope_data (sd1 : ScopeData) (sd2 : ScopeData) : ScopeData :=
    {
        def_refs := name_map_merge sd1.def_refs sd2.def_refs,
        class_defs := list_append sd1.class_defs sd2.class_defs,
        instances := merge_instances sd1.instances sd2.instances,
        inductives := name_map_merge sd1.inductives sd2.inductives,
        classes := list_append sd1.classes sd2.classes,
        class_index := class_index_of (list_append sd1.classes sd2.classes),
        infixes := list_append sd1.infixes sd2.infixes,
        conflicts := list_append sd1.conflicts sd2.conflicts,
        // Same bucket-to-bucket merge as `def_refs` just above -- see
        // this function's own doc comment for why `merge_buckets` (not
        // `to_list`+refold) is the right tool here.
        def_params := name_map_merge sd1.def_params sd2.def_params,
        def_return_types := name_map_merge sd1.def_return_types sd2.def_return_types,
        // Must be merged like every sibling side-table above: an
        // omitted field here silently takes `ScopeData`'s own DEFAULT
        // (an empty map) rather than keeping either input's entries, so
        // leaving it out drops every dependency module's signatures on
        // the floor at the first cross-module merge -- the whole
        // signature-driven application path (`try_type_check_def_call`,
        // lang/typecheck/infer.mo) then silently reverts to its
        // `Option.none` fallback for anything not declared in the file
        // being checked.
        def_sigs := name_map_merge sd1.def_sigs sd2.def_sigs,
        // Per-module `open` type aliases: union with `sd1` winning, like
        // every sibling table above. The maps are keyed by module, so the
        // two inputs normally touch disjoint keys.
        type_aliases := type_alias_map_merge sd1.type_aliases sd2.type_aliases,
        // A UNION of owner lists (`bare_name_map_merge`), not
        // `merge_buckets`: the values are lists, and a key noted by
        // both inputs would phantom-ambiguate the miss fallbacks that
        // read the map.
        bare_aliases := bare_name_map_merge sd1.bare_aliases sd2.bare_aliases,
        // A set union, same reason as `bare_aliases` just above: a class
        // name present in both inputs must stay present in the result.
        dict_classes := name_set_union sd1.dict_classes sd2.dict_classes,
    }

/// Merge lists of ScopeData
#[partial]
def merge_scope_data_list (sds : List ScopeData) : ScopeData :=
    let empty : ScopeData := scope_data_empty in
    merge_scope_data_list_go sds empty

#[partial]
def merge_scope_data_list_go (sds : List ScopeData) (acc : ScopeData) : ScopeData :=
    match sds {
        List.empty => acc,
        List.cons sd rest =>
            let merged : ScopeData := merge_scope_data acc sd in
            merge_scope_data_list_go rest merged
    }

/// Merge two lists of ScopeInstance. `ys`-empty short-circuit (checked
/// once, not per recursive step) -- `merge_scope_data`'s two real call
/// sites (in the since-removed `ModuleScopeCache` chain)
/// both passed the LARGE shared-base side as `ins1`/`xs` and the small/
/// often-empty side as `ins2`/`ys`, so without this every file checked
/// walked and reallocated the base's whole instance list cons-cell by
/// cons-cell for zero benefit. Same shape as item 9's `def_refs`
/// `HashMap.is_empty` fast path, just for the fields that fix didn't
/// reach (`def_refs` itself moved to `HashMap.merge_buckets` instead).
#[partial]
def merge_instances (ins1 : List ScopeInstance) (ins2 : List ScopeInstance) : List ScopeInstance :=
    match ins2 {
        List.empty => ins1,
        List.cons _ _ => merge_instances_go ins1 ins2
    }

#[partial]
def merge_instances_go (ins1 : List ScopeInstance) (ins2 : List ScopeInstance) : List ScopeInstance :=
    match ins1 {
        List.empty => ins2,
        List.cons si1 rest1 =>
            let merged_rest : List ScopeInstance := merge_instances_go rest1 ins2 in
            List.cons si1 merged_rest
    }

/// Helper: append two lists. See `merge_instances`'s own doc comment for
/// why the `ys`-empty short-circuit matters here specifically.
#[partial]
def list_append (xs : List A) (ys : List A) : List A :=
    match ys {
        List.empty => xs,
        List.cons _ _ => list_append_go xs ys
    }

#[partial]
def list_append_go (xs : List A) (ys : List A) : List A :=
    match xs {
        List.empty => ys,
        List.cons x rest => List.cons x (list_append_go rest ys)
    }

// --- Module resolution for type checking ---

/// Type check all declarations in a module with a given scope. A thin
/// `Bool`-returning wrapper over `check_module_with_scope` (the richer,
/// IO-returning, diagnostics-producing walk `check`/`elaborate_loaded_
/// modules` already use) rather than a second, independently-maintained
/// walk of the same logic -- the two used to be hand-copied and had
/// quietly drifted apart (this Bool-returning family never skolemized a
/// def's own implicit type params the way `check_def_with_scope` did,
/// among other gaps `check_module_with_scope`'s own richer walk already
/// covers: `struct_d`/`class_d`, `scoped_open_d` recursion, ...). Used by
/// `slow_tests/*.mo`'s own corpus-checking `#[test]`s.
#[partial]
pub def typecheck_module_with_scope (scope : Scope) (decl_list : List Decl) (locals : LocalScope) : IO Bool := do {
    let diags <- check_module_with_scope scope decl_list locals Option.none false;
    match diags {
        List.empty => do { return true },
        List.cons _ _ => do {
            println_all diags;
            return false
        },
    }
}

/// `println` one diagnostic per line -- so a `typecheck_module_with_scope`
/// (or any other caller collapsing a diagnostics list to a bare `Bool`)
/// failure is actually explained on stdout, not just reported as a silent
/// `FAIL` with no indication of which declaration failed or why.
#[partial]
def println_all (lines : List String) : IO Unit :=
    match lines {
        List.empty => return unit,
        List.cons l rest => do {
            println l;
            println_all rest
        },
    }

/// Check if a term is a hole. Bodyless defs with params still have their
/// `Term.hole` body wrapped in one lambda per param (`lam_params` in
/// lang/parser.mo always wraps, even around a hole) — unwrap those first,
/// or every such def looks like it has a real body and gets sent through
/// `type_check` needlessly (see the identical fix and its rationale in
/// slow_tests/typecheck_init_tests.mo's own `is_hole`).
#[partial]
def is_term_hole (t : Term) : Bool :=
    match t {
        Term.hole => true,
        Term.lam _dbg _typ body => is_term_hole body,
        // Look through: this decides whether a def is bodyless, and a
        // located hole is still a hole.
        Term.ctx _loc inner => is_term_hole inner,
        _ => false
    }

// --- Implicit type-parameter skolemization for `check` ---
//
// The self-hosted `check` pipeline never runs `lang.elaborate`'s
// `elaborate_decls` (nothing in `lang/module.mo` calls it — confirmed
// by grep), so a def's/struct's/class's own free type-parameter names
// (`A`/`K`/`V`-style, e.g. `init/id.mo`'s `def Id.run (a : Id A) : A`)
// never get `Forall`-wrapped, and even if they did, `check_def_with_
// scope`'s `type_check body Term.hole scope empty_local_types locals`
// call ignores the def's own `typ` field entirely (checks `body` in
// pure infer mode) — so there'd be nowhere for a `Forall` on `typ` to
// take effect anyway. Fully wiring elaboration through the whole
// module-loading pipeline (so every downstream consumer sees Forall-
// wrapped types) is real, separate design work; this instead solves
// the immediate, narrower problem directly at each `check_*_with_scope`
// call site: find the names that LOOK like implicit type parameters in
// a def's parameter annotations, and — only for the ones that don't
// already resolve as a real global name — bind them as ordinary locals
// before checking, exactly what a proper Forall-skolemization step
// would do.
//
// `collect_param_annotation_names` deliberately only walks the leading
// `Term.lam` chain `lam_params` (lang/parser.mo) desugars a param list
// into — i.e. each param's own type ANNOTATION — and stops at the
// first non-`Lam` node (the actual computational body). This is a
// deliberately narrow scope: it must NOT descend into the body's own
// value-level references, or a genuinely misspelled/unbound name used
// as a VALUE would get silently accepted as a bogus implicit local
// instead of correctly reporting `unknown_var` — the whole point is to
// only rescue names that only ever appear in TYPE position.
#[partial]
def collect_param_annotation_names (t : Term) : List Identifier :=
    match t {
        Term.lam _dbg typ_ body =>
            union_ids (free_vars typ_ List.empty) (collect_param_annotation_names body),
        _ => List.empty
    }

/// For each candidate name that does NOT already resolve as a real
/// global (`scope_resolve_name` fails), bind it as an ordinary local —
/// the skolemization step. Names that DO resolve globally (`String`,
/// `Id`, a same-module type, ...) are left alone; `type_check` will
/// resolve them the normal way.
#[partial]
def bind_unresolved_as_local_typevars (names : List Identifier) (scope : Scope) (locals : LocalScope) : LocalScope :=
    match names {
        List.empty => locals,
        List.cons n rest =>
            let nref : NameRef := NameRef.nid n in
            match scope_resolve_name nref scope locals {
                Result.ok _ => bind_unresolved_as_local_typevars rest scope locals,
                Result.err _ =>
                    let lv : LocalVar := { name := n, typ := Term.sort (SortLevel.concrete 0), multiplicity := Multiplicity.many } in
                    let extended : LocalScope := scope_push_local lv locals in
                    bind_unresolved_as_local_typevars rest scope extended
            }
    }

/// Walk a type's leading quantifier chain, collecting each binder's NAMED
/// debug-name identifier (unnamed binders are skipped).
/// This is how `locals_with_def_typevars` recovers the implicit type
/// parameters `elaborate.mo`'s `wrap_forall` introduced: a def like
/// `def Lens [Functor F] {F : Type -> Type} (...) : Type := ...` has its
/// `{F}` clause deliberately dropped by the parser
/// (`def_implicit_close`, lang/parser.mo) on the understanding that
/// `elaborate_def` re-introduces `F` as a leading quantifier binder
/// -- once that elaboration is wired into the pipeline, the binder name
/// only survives HERE (in `typ`'s quantifier chain), so this walk is what
/// skolemizes `F` into `locals` for the body check. Mirrors the Rust
/// reference's own quantifier-chain walk. Does NOT descend past the leading
/// quantifiers: nested inner ones (under an arrow) belong to a different
/// scope and are not this def's own implicit params.
#[partial]
def forall_chain_binder_names (typ : Term) : List Identifier :=
    match typ {
        // Three-way. An EXPLICIT binder is a real arrow and stops the
        // walk, which is what the old catch-all did -- descending past one
        // would pull type variables out of a function's domain, a scope
        // this def does not own.
        Term.pi b _dom body =>
            if binder_is_explicit b
            then List.empty
            else if binder_is_level b
            // A LEVEL binder's name is not a type variable: its only
            // consumer, `locals_with_def_typevars`, skolemizes these
            // names into `LocalScope` as TERM locals, and a level
            // variable must never land there (`scope_find_local` would
            // then find it, and `whnf_delta`'s local check would refuse
            // to unfold a same-named global). Levels live in the
            // signature as binders and are resolved by level
            // substitution, never by local lookup.
            then forall_chain_binder_names body
            else match binder_name b {
                DebugName.named id =>
                    let rest : List Identifier := forall_chain_binder_names body in
                    union_ids (List.cons id List.empty) rest,
                DebugName.unnamed => forall_chain_binder_names body,
            },
        _ => List.empty
    }

/// Skolemize `df`'s implicit type parameters into `locals`, ready for
/// `type_check`ing `df`'s body against. Three sources, unioned: the
/// Forall-chain binder names of the (elaborated) declared type
/// (`forall_chain_binder_names` -- the constraint-only vars
/// `elaborate_def`'s `wrap_forall` wraps but that never appear in the
/// type body, e.g. `F` in `[Functor F]`); the free vars of the declared
/// type (`free_vars`); and the def's own parameter annotations
/// (`collect_param_annotation_names`). `bind_unresolved_as_local_typevars`
/// then skolemizes only those candidates that don't already resolve as a
/// real global, so this is a strict superset of the pre-elaboration
/// behaviour -- nothing that checked before stops checking.
/// Bind a def's leading IMPLICIT binders with their DECLARED types, not the
/// `Sort 0` placeholder `bind_unresolved_as_local_typevars` uses for names
/// it cannot resolve.
///
/// The body has no lambdas for implicit parameters (they are not written
/// arguments), so their occurrences lower as FREE variables and are typed
/// from `locals` (`type_check_free_var`). The parser now gives each
/// `{a : A}` clause a `forall a : A` binder (see
/// `lang/parser.mo`'s `implicit_param_foralls`); without this walk, the
/// fallback still shadowed it with `Sort 0`, which is why `f a` in
/// `proofs/src/paths.mo` reported `expected A, found Prop` and
/// `B (p x)` was not a line into a sort.
///
/// The chain's domains are de Bruijn-indexed; `locals` entries are NAME
/// based. Each leading binder is therefore removed from the remaining type
/// with `term_subst` (which also closes the index gap) and replaced by a
/// free reference to its own name, so the next domain is already
/// name-based. Stops at the first EXPLICIT binder: deeper binders are not
/// this def's own implicit parameters.
#[terminating]
def bind_leading_implicit_binders (typ : Term) (locals : LocalScope) : LocalScope :=
    match term_peel typ {
        Term.pi b arg ret =>
            if binder_is_explicit b
            then locals
            else bind_leading_implicit_binders_step b arg ret locals,
        _ => locals,
    }

#[terminating]
def bind_leading_implicit_binders_step (b : Binder) (arg : Term) (ret : Term)
    (locals : LocalScope) : LocalScope :=
    let ret_named : Term :=
        term_subst 0 (Term.var sentinel (binder_name b)) ret in
    let locals_next : LocalScope := bind_implicit_binder_local b arg locals in
    bind_leading_implicit_binders ret_named locals_next

/// One leading implicit binder's local entry, pushed onto `locals`.
/// LEVEL binders bind a universe variable, not a term variable, so they
/// get no entry (their name is already carried by `SortLevel.var`).
def bind_implicit_binder_local (b : Binder) (arg : Term) (locals : LocalScope) : LocalScope :=
    match binder_name b {
        DebugName.named id =>
            if binder_is_level b
            then locals
            else
                let lv : LocalVar := {
                    name := id,
                    typ := arg,
                    multiplicity := Multiplicity.many,
                } in
                scope_push_local lv locals,
        DebugName.unnamed => locals,
    }

#[partial]
def locals_with_def_typevars (df_typ : Term) (body : Term) (scope : Scope) (locals : LocalScope) : LocalScope :=
    let named : LocalScope := bind_leading_implicit_binders df_typ locals in
    let fv := free_vars df_typ List.empty in
    let qv := forall_chain_binder_names df_typ in
    let pv := collect_param_annotation_names body in
    let candidates : List Identifier := union_ids (union_ids fv qv) pv in
    bind_unresolved_as_local_typevars candidates scope named

/// Skolemize `cls`'s own declared type parameters (`A` in `class
/// Semigroup A { def combine : A -> A -> A }`) plus any of its own
/// constraint vars, into `locals` -- mirrors `locals_with_def_typevars`'s
/// identical role for a def's own implicit type parameters. Without this,
/// `check_class_method_with_scope` type-checks each method's bare
/// `A -> A -> A`-shaped signature with `A` unbound, failing
/// `unknown variable 'A'` -- see `check_class_with_scope`'s own call site.
#[partial]
def locals_with_class_typevars ({ params, constraints, .. } : Class) (scope : Scope) (locals : LocalScope) : LocalScope :=
    let candidates : List Identifier := union_ids (param_names params) (constraint_vars constraints) in
    bind_unresolved_as_local_typevars candidates scope locals

/// Skolemize an inductive's own declared type parameters (`A` in
/// `type List A { empty, cons (a : A) (List A) : List A }`) into `locals`,
/// ready for `check_constructor_with_scope` to type-check each
/// constructor's signature against -- mirrors `locals_with_class_typevars`'s
/// identical role for a class's own params. Inductives carry no constraints
/// of their own (a `type` declaration has no `[Class V]` clause), so this
/// is just `param_names params`. Without this, `cons`'s `Pi (a : A) ->
/// Pi (List A) -> List A` checks with `A` unbound, failing
/// `unknown variable 'A' in cons` (and likewise `nil`).
#[partial]
def locals_with_inductive_params ({ params, .. } : Inductive) (scope : Scope) (locals : LocalScope) : LocalScope :=
    let candidates : List Identifier := param_names params in
    bind_unresolved_as_local_typevars candidates scope locals

// --- `check`: multi-error typecheck pass (cli/src/main.mo's `check` command) ---
//
// Same per-decl walk `typecheck_module_with_scope` above now itself
// wraps, but rendering and *accumulating* every failing declaration's
// `TypeError` (via
// `lang.typecheck.diagnostic`'s `render_type_error`) instead of
// short-circuiting on the first `false`. Safe to accumulate here —
// unlike a parse failure, each decl already type-checks independently
// in sequence, so one failing `def` doesn't affect whether the next
// one can still be checked.
//
// KNOWN GAP, PARTIALLY FIXED: any `def` with at least one parameter
// used to report a `TypeError.unknown_var` for its OWN parameter's
// type annotation whenever that annotation referenced an inductive or
// native type by name (`Color`-style user types AND `String`/`U8`-style
// native types alike, since `init/prelude.mo` declares native
// primitive types as ordinary zero-constructor `type X {}` inductives
// that go through the exact same registration path) — root cause was
// `lang/scope.mo`'s `build_scope_inductive` registering an inductive's
// CONSTRUCTORS into scope but never the type's own NAME, so
// `scope_resolve_name` (which only ever searches the def-lookup
// namespace, never the separate `.inductives` list) couldn't resolve a
// bare type name used as an ordinary term — e.g. a `def`'s parameter
// type annotation, checked via `type_check_lam`'s infer-mode branch in
// `lang.typecheck.infer`. Fixed there (mirroring `add_builtins`' own
// `add_builtin_type`, which already did this correctly for the one
// hardcoded `Type` pseudo-type) — confirmed via `examples/hello.mo`
// dropping its two `unknown variable 'String'` errors. `struct Foo {
// ... }` declarations had the identical gap (worse: `Decl.struct_d _ =>
// acc` added NOTHING to scope at all, not even constructors) — fixed
// the same way, `build_scope_struct` in `lang/scope.mo`, which also
// synthesizes a one-constructor `Inductive` for the struct's implicit
// `mk` so match-arm validation (`find_inductive_for_cases`/
// `validate_cases_against_inductive`) has something real to check
// against instead of silently skipping (see that function's own doc
// comment for why "skip" was never a hard error, hence this was a
// soundness gap rather than a blocker for already-passing files).
// `examples/structs.mo`/`optics.mo` still fail `check` today, but for
// an unrelated, more fundamental reason: the self-hosted PARSER doesn't
// accept struct-literal (`{ field := value, ... }`) syntax yet, so
// those two files never get past parsing to exercise this fix at all —
// confirmed via a scratch file matching a struct's `mk` pattern without
// any literal syntax, which resolves and checks cleanly now.
//
// FIXED (2026-08-25 review refresh, was "STILL OPEN" above): bare
// Forall-bound type-PARAMETER names (`A`/`B`/`C` — implicit/universal
// type variables, e.g. `init/id.mo`'s `def Id.run (a : Id A) : A :=
// ...`, which used to fail with `unknown variable 'A'`) are now
// resolved. `locals_with_def_typevars` (above, mirroring `locals_with_
// class_typevars`/`locals_with_inductive_params`'s identical role for
// class/inductive params) walks the def's own elaborated `typ`'s
// `Forall` chain via `forall_chain_binder_names` and pushes each bound
// name into `locals` as a skolem local before `body` is checked — wired
// into `check_def_with_scope`/`elaborate_def_with_scope` below. The
// literal `Id.run` example from this comment's own prior text now
// type-checks. `check`'s *parse* phase (strict, via `try_parse_decls_
// strict`) was and remains unaffected either way.

/// Wider coverage than `typecheck_decl_with_scope`'s `def_d`/
/// `inductive_d`-only: also checks `struct_d` (each field's type
/// annotation) and `class_d` (each method's signature type). `use_d`/
/// `open_d`/`scoped_open_d`/`infix_d` stay skipped — `use`/`open`
/// targets are already resolved (or rejected) upstream during
/// dependency/scope loading (`build_scope_with_deps_and_prelude`), so
/// there's nothing left for a per-decl pass to add; `infix_d` has no
/// body of its own to type-check. `instance_d`'s method bodies are
/// checked as the promoted defs; this pass checks each method's signature
/// against its class's, and an unannotated method's body against the
/// class's type (ISSUE-14, `typecheck/instance_sig.mo`).
///
/// Note: class method signatures routinely reference the class's own
/// implicit type parameter (e.g. `class Show A { def show (a : A) :
/// String }`'s `A`) — `check_class_with_scope` below skolemizes it via
/// `locals_with_class_typevars` (mirroring `check_def_with_scope`'s own
/// `locals_with_def_typevars` fix for the equivalent def-level gap, both
/// documented above), so this no longer reports `unknown_var 'A'`.
///
/// `verbose` threads a per-declaration progress trace (which def/type/
/// constructor is currently being checked) down through every level —
/// these all became `IO`-returning (were pure `Bool`/`List String`)
/// purely to allow that `println`; the accumulation logic itself is
/// unchanged.
/// `check_module_with_scope`'s own walk, under its own name: the pub
/// entry point below is this plus the termination check, so every existing
/// caller gets both without a second call site to keep in step.
#[partial]
def check_module_decls_with_scope (scope : Scope) (decl_list : List Decl) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match decl_list {
        List.empty => do { return List.empty },
        List.cons d rest => do {
            let here : List String <- check_decl_with_scope d scope locals path verbose;
            let there : List String <- check_module_decls_with_scope scope rest locals path verbose;
            return (list_append here there)
        }
    }

/// A module's type diagnostics, then its termination diagnostics --
/// `lang/src/termination.mo`'s port of the host's `check_termination_all`
/// (`rust/core/src/eval/termination.rs`), which the host likewise runs once per
/// module over that module's own declarations. Before this, both attributes
/// parsed and were ignored self-hosted, so a definition that loops forever
/// checked clean here while the host rejected it.
///
/// The termination pass is a decl-list walk, not a per-decl one, because it
/// needs the whole module to build its call graph; appending its result here
/// keeps the two gates in the one place the host has them.
///
/// SCOPE: ordinary typing + termination ONLY. The opaque/view safety rules
/// are added by `check_module_with_scope_classified` (and so by
/// `check_module_with_scope_path`, the compile/run/test/eval path; the LSP's
/// ranged path adds them too). This def is the ordinary half those call --
/// do NOT use it as a whole-module check on source that may carry
/// `#[opaque]`, `#[proof]` or a view annotation: it passes an empty or
/// multi-constructor opaque type clean. Its only direct callers are the
/// `Bool` wrapper above and this module's own tests.
pub def check_module_with_scope (scope : Scope) (decl_list : List Decl) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) := do {
    let diags <- check_module_decls_with_scope scope decl_list locals path verbose;
    return (list_append diags (check_termination_all decl_list))
}

/// Ordinary typing + termination, with NO usage or safety rules. This is the
/// half `check_module_with_scope_classified` used to take from
/// `check_module_with_scope`, split out so the classified path can classify the
/// termination diagnostics by their own mode instead of having them arrive
/// pre-merged into the error channel.
pub def check_module_with_scope_ordinary (scope : Scope) (decl_list : List Decl)
    (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) := do {
    check_module_decls_with_scope scope decl_list locals path verbose
}

// --- Ranged diagnostics (the language server's view) ---
//
// Everything above returns rendered strings -- what a terminal wants, and
// all a terminal can use. A language server cannot work that way: the
// editor needs a RANGE beside each message, and the range is discarded the
// moment a message is rendered. So this is a parallel surface, not a change
// to the one `check` runs.

/// One diagnostic, with the declaration it was reported against.
///
/// `range` is `Option` because not every diagnostic HAS a declaration: the
/// termination pass reports per module and a load failure reports per file.
/// `Option.none` is that case, stated rather than filled in with an
/// invented range.
///
/// NO SEVERITY FIELD, and the reason binds whoever adds one. The string
/// channel now carries severity -- `FileCheckResult.warnings` beside
/// `diagnostics`, counted separately by `run_check_loop` -- but this
/// struct is the RANGED walk's, and the ranged walk carries only what
/// `check_decl_with_scope` already returns, all errors. When a warning
/// must reach the editor, the field lands here together with the ranged
/// walk's own warning producer; adding it before that producer exists
/// would be an untestable channel.
///
/// `message` IS THE RENDERED MULTI-LINE STRING, not a one-line summary, and
/// that is a binding note on the wire layer rather than a defect. The ranged
/// walk tags what `check_decl_with_scope` already returns, and that is
/// `render_type_error`'s / `render_parse_error`'s output: a header line, a
/// `--> path:line:col` arrow, and three lines of source with a caret. Right
/// for `check`'s terminal, wrong for an editor, which wants the header line
/// alone in its popup. The reduction belongs where the wire diagnostic is
/// built (`motes/toolkit`'s diagnostic module), and the plain forms to
/// reduce TO already exist: `type_error_message` and `error_message`
/// (`lang/src/typecheck/diagnostic.mo:40`, `lang/src/parser/diagnostic.mo:23`).
/// Do not add a second message field here -- `check` reads this one.
pub struct Diagnostic {
    message : String,
    range : Option SourceRange,
}

pub def diagnostic_message (dg : Diagnostic) : String := dg.message

pub def diagnostic_range (dg : Diagnostic) : Option SourceRange := dg.range

#[partial]
def attach_range_go (r : Option SourceRange) (msgs : List String) (acc : List Diagnostic) : List Diagnostic :=
    match msgs {
        List.empty => acc,
        List.cons m rest => attach_range_go r rest (List.cons (Diagnostic.mk m r) acc),
    }

/// Tag every message one declaration produced with that declaration's range.
#[partial]
def attach_range (r : Option SourceRange) (msgs : List String) : List Diagnostic :=
    list_reverse (attach_range_go r msgs List.empty)

/// The range recorded for a declaration, matched by NAME.
///
/// NOT by position, and this is the part that looks like it should be a zip
/// and must not be. `ElaboratedModules.target_decls` -- the list the checker
/// actually walks -- is the EXPANDED declaration list: `parse_all_decls`
/// runs `expand_decls`, which turns one `macro_call_d` into many
/// declarations, and the elaborate pipeline's `promote_instance_defs` and
/// `resolve_infix_decls` add more again. This table is pre-expansion, by
/// design. So the two lists differ in LENGTH and in ORDER, and zipping them
/// would silently attach the wrong range to every declaration from the first
/// macro call onwards -- wrong in the way that still looks plausible.
///
/// A name that expanded away, or that elaboration minted, simply has no
/// range: `Option.none`, which every consumer already handles.
///
/// Names are not unique in the abstract -- nothing stops a file from
/// declaring `foo` twice under different kinds -- so this takes the FIRST
/// match in declaration order. Two same-named declarations in one file is
/// the only way to observe the difference, and it costs a line or two of
/// range error, never a wrong file.
#[partial]
def range_for_decl (decl_ranges : List DeclRange) (d : Decl) : Option SourceRange :=
    match decl_name_and_kind d {
        Pair.pair n _kind => find_decl_range decl_ranges n,
    }

#[partial]
def find_decl_range (decl_ranges : List DeclRange) (n : NamePath) : Option SourceRange :=
    match decl_ranges {
        List.empty => Option.none,
        List.cons dr rest =>
            if name_path_similar (decl_range_name dr) n then Option.some (decl_range_span dr)
            else find_decl_range rest n,
    }

/// `check_module_decls_with_scope`'s ranged sibling: the same per-decl walk,
/// the same `check_decl_with_scope` calls, each declaration's message list
/// tagged with that declaration's range.
///
/// A SIBLING rather than a rewrite, and the duplication is the point: the
/// string version stays byte-identical, and because the two walk
/// independently, neither `check`'s rendered output nor its cost can move.
/// Threading a range table through the string version would make every
/// `check` build and consult a table it never reads.
#[partial]
def check_module_decls_with_scope_ranged (scope : Scope) (decl_list : List Decl) (locals : LocalScope)
    (path : Option String) (decl_ranges : List DeclRange) (verbose : Bool) : IO (List Diagnostic) :=
    match decl_list {
        List.empty => do { return List.empty },
        List.cons d rest => do {
            let here : List String <- check_decl_with_scope d scope locals path verbose;
            let there <- check_module_decls_with_scope_ranged scope rest locals path decl_ranges verbose;
            return (list_append (attach_range (range_for_decl decl_ranges d) here) there)
        }
    }

/// `check_module_with_scope`'s ranged sibling: the same two gates in the
/// same order, the per-declaration walk and then the module-level
/// termination pass.
///
/// `check_termination_all` reports on the module as a whole -- it is a
/// decl-list walk building a call graph, not a per-decl check -- so its
/// messages carry `Option.none` rather than a range borrowed from whichever
/// declaration happens to sit nearby.
pub def check_module_with_scope_ranged (scope : Scope) (decl_list : List Decl) (locals : LocalScope)
    (path : Option String) (decl_ranges : List DeclRange) (verbose : Bool) : IO (List Diagnostic) := do {
    let diags <- check_module_decls_with_scope_ranged scope decl_list locals path decl_ranges verbose;
    let no_range : Option SourceRange := Option.none;
    return (list_append diags (attach_range no_range (check_termination_all decl_list)))
}
// --- Affine checking: the always-on usage rule ----------------------
//
// `affine.mo`'s `check_def` has existed since M2. This is the wiring
// that makes it part of every check: the ordinary diagnostics and the
// rule's are computed once, and the mote's `[affine] mode` decides
// whether the rule's land in the error channel or the warning channel.
//
// The rule is ALWAYS computed -- there is deliberately no `off`.
// `warn` is a migration exception a mote carries in its own manifest
// and deletes when its count reaches zero
// (`lang/src/mote.mo`'s `Mote.affine_mode_of_path`), not a caller-side
// flag. See `plans/type-system/quantitative-types.md`'s
// *Decision (2026-10-22)*.

/// A module's diagnostics, already classified by the mote's policy.
/// `errors` fail the build; `warnings` are printed and counted.
pub struct CheckDiagnostics {
    errors : List String,
    warnings : List String,
}

pub def CheckDiagnostics.errors (d : CheckDiagnostics) : List String := d.errors

pub def CheckDiagnostics.warnings (d : CheckDiagnostics) : List String := d.warnings

/// `check_module_with_scope_classified` for a caller that already has the
/// file's policy pair (`Mote.policy_of_path`). Exists so a check site names the
/// walk once instead of destructuring a `Pair` inside a `do` block, where a
/// nested `match` arm is a fragile shape.
pub def check_module_with_scope_policies (policies : Pair AffineMode TerminationMode) (scope : Scope)
    (decl_list : List Decl) (locals : LocalScope) (path : Option String) (verbose : Bool)
    : IO CheckDiagnostics :=
    match policies {
        Pair.pair affine termination =>
            check_module_with_scope_classified affine termination scope decl_list locals path verbose,
    }

/// The default path: the same ordinary diagnostics as
/// `check_module_with_scope`, plus the affine rule's, classified by
/// `mode`. `ctors`/`borrows` are built ONCE per module rather than per
/// def (`affine.mo`'s own doc on `check_def`; per-node lookup would be a
/// full scope scan at every application).
pub def check_module_with_scope_classified (affine : AffineMode) (termination : TerminationMode)
    (scope : Scope) (decl_list : List Decl) (locals : LocalScope) (path : Option String)
    (verbose : Bool) : IO CheckDiagnostics := do {
    let ordinary <- check_module_with_scope_ordinary scope decl_list locals path verbose;
    let ctors : HashMap String Bool := ctor_name_set scope;
    let borrows : HashMap String Bool := shared_name_set scope;
    // Safety rules are errors in BOTH modes.
    let view_diags : List String := check_module_view_diags path scope decl_list;
    let opaque_diags : List String := check_module_opaque_diags path scope decl_list;
    // The termination rule, classified by its OWN mode: a `warn` mote's
    // unverified assertions are warnings, its false measures are still errors.
    let term := check_termination_all_mode termination decl_list;
    match affine {
        AffineMode.affine_error => do {
            let affine_diags : List String := check_module_decls_affine_only false ctors borrows scope decl_list path;
            let errors := list_append (list_append (list_append (list_append ordinary affine_diags)
                view_diags) opaque_diags) term.errors;
            let d : CheckDiagnostics := { errors := errors, warnings := term.warnings };
            return d
        },
        AffineMode.affine_warn => do {
            let affine_diags : List String := check_module_decls_affine_only true ctors borrows scope decl_list path;
            let errors := list_append (list_append (list_append ordinary view_diags) opaque_diags) term.errors;
            let d : CheckDiagnostics := { errors := errors, warnings := list_append affine_diags term.warnings };
            return d
        },
    }
}

/// The classified check with the policy resolved from the file's own
/// `mote.toml`. This is what `compile`/`run`/`test`/`eval` call: they
/// already hold a path and must not thread a policy through every
/// intermediate signature.
pub def check_module_with_scope_path (scope : Scope) (decl_list : List Decl) (locals : LocalScope) (file_path : String) (verbose : Bool) : IO CheckDiagnostics := do {
    let policies <- Mote.policy_of_path (Path.unsafe file_path);
    check_module_with_scope_policies policies scope decl_list locals (Option.some file_path) verbose
}

/// Strict counterpart kept for tools and tests that want the rule's
/// diagnostics in one list regardless of any manifest:
/// `bench/src/affine_probe.mo` and this module's own end-to-end tests.
pub def check_module_with_scope_affine (scope : Scope) (decl_list : List Decl)
    (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) := do {
    let strict : Pair AffineMode TerminationMode :=
        Pair.pair AffineMode.affine_error TerminationMode.termination_error;
    let d <- check_module_with_scope_policies strict scope decl_list locals path verbose;
    return (list_append (CheckDiagnostics.errors d) (CheckDiagnostics.warnings d))
}

/// The affine rule's diagnostics alone. Pure: the scope is read, never
/// extended. The ordinary walk is NOT repeated here -- `classified`
/// calls `check_module_with_scope` once.
#[partial]
def check_module_decls_affine_only (warning : Bool) (ctors : HashMap String Bool) (borrows : HashMap String Bool) (scope : Scope) (decl_list : List Decl) (path : Option String) : List String :=
    // Built once, exactly like `ctors`/`borrows`: `#[linear]`/`#[proof]`
    // classification is a scope scan, not a per-binder lookup.
    let kinds := type_kinds scope in
    check_module_decls_affine_go warning kinds ctors borrows scope decl_list path

#[partial]
def check_module_decls_affine_go (warning : Bool) (kinds : TypeKinds) (ctors : HashMap String Bool) (borrows : HashMap String Bool) (scope : Scope) (decl_list : List Decl) (path : Option String) : List String :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            list_append (check_decl_affine_only warning kinds d ctors borrows scope path)
                (check_module_decls_affine_go warning kinds ctors borrows scope rest path),
    }

/// `check_def` for a def; empty for every other decl. A dict value def
/// is skipped for the same reason the ordinary walk skips it: its body
/// is a codegen artifact (`is_dict_value_def`), not source.
#[partial]
def check_decl_affine_only (warning : Bool) (kinds : TypeKinds) (d : Decl) (ctors : HashMap String Bool) (borrows : HashMap String Bool) (scope : Scope) (path : Option String) : List String :=
    match d {
        Decl.def_d df =>
            if is_dict_value_def df then List.empty
            else render_affine_diags warning (check_def kinds scope ctors borrows df) (show_name_path df.name) path,
        Decl.scoped_open_d _ _ inner =>
            check_decl_affine_only warning kinds inner ctors borrows scope path,
        _ => List.empty,
    }

/// `affine.mo`'s `List TypeError` rendered through the same diagnostic
/// body every other diagnostic here uses, with the def's own name as
/// the context. `warning` is the mote's severity: a `warn` mote's
/// diagnostics must read `warning:`, never `error:` -- `render_type_warning`
/// is the demoted sibling that exists for exactly this.
#[partial]
def render_affine_diags (warning : Bool) (errs : List TypeError) (context_name : String) (path : Option String) : List String :=
    match errs {
        List.empty => List.empty,
        List.cons e rest =>
            List.cons (if warning
                then render_type_warning context_name path e
                else render_type_error context_name path e)
                (render_affine_diags warning rest context_name path),
    }

/// `promote_instance_defs`'s own `__Dict_ClassName_Args` value def
/// (`lang/scope.mo`'s `promote_instance`, e.g. `__Dict_Speak_Dog`) is a
/// pure codegen artifact -- its `.typ` is a bare sort but its
/// `.term` is a `Term.con` record of the instance's own method
/// references, a shape ordinary `type_check` was never meant to validate
/// (it isn't real source, no user ever writes it) and can't: its field
/// terms are built assuming codegen's own de-Bruijn-free-standing
/// `Term.var 0` convention, not a real local binder, so checking it here
/// surfaces a bogus `unknown variable 'bound_var'` diagnostic. Now that
/// `check`/`elaborate_loaded_modules` run promotion BEFORE type-checking
/// (previously only codegen did), `check_decl_with_scope` needs to
/// recognize and skip these the same deliberate way it already skips
/// `instance_d` bodies (`module.mo`'s own documented gap, just below).
#[partial]
def is_dict_value_def (df : Def) : Bool :=
    // On the name AFTER its module qualifier: a dictionary minted by
    // `promote_instance_defs` is now `lang.types::__Dict_Similar_Identifier`,
    // which does not START with `__Dict_`. Missing that would put dict
    // values back through the type checker, and they carry a deliberate
    // `Term.var 0` sentinel convention that does not survive it.
    String.starts_with "__Dict_" (unqualify_def_name (show_name_path df.name))

/// `use_d`/`open_d`/`infix_d` genuinely have nothing to type-check (no
/// term/type of their own) — the `_ => List.empty` catch-all is correct
/// for those.
def check_decl_with_scope (d : Decl) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match d {
        Decl.def_d df =>
            if is_dict_value_def df then do { return List.empty } else check_def_with_scope df scope locals path verbose,
        Decl.inductive_d ind => check_inductive_with_scope ind scope locals path verbose,
        Decl.struct_d s => check_struct_with_scope s scope locals path verbose,
        Decl.class_d cls => check_class_with_scope cls scope locals path verbose,
        // `build_scope_one_decl` (lang/scope.mo) recurses into a
        // `scoped_open_d`'s own inner decl the same way -- this used to
        // NOT, silently skipping type-checking the inner decl entirely
        // (`open X {...} in def f := ...` would register `f` in scope
        // via scope-building but never actually check `f`'s own body).
        Decl.scoped_open_d _ _ inner => check_decl_with_scope inner scope locals path verbose,
        // Annotated method bodies are checked as the promoted defs; here,
        // each signature against the class, and an unannotated body against
        // the class's type (ISSUE-14).
        Decl.instance_d ins => do { return (instance_signature_diagnostics ins scope locals path) },
        _ => do { return List.empty }
    }

/// The diagnostics for `ins`'s methods that disagree with their class,
/// each named `<Class>.<method>`. A class that does not resolve reports
/// nothing here, as `promote_instance_defs` does.
def instance_signature_diagnostics (ins : Instance) (scope : Scope) (locals : LocalScope)
    (path : Option String) : List String :=
    match scope_find_class ins.cls scope {
        Option.none => List.empty,
        Option.some cls =>
            list_append
                (render_instance_errors (show_name_path ins.cls) path
                    (instance_signature_errors cls ins scope locals))
                (unannotated_body_diagnostics (show_name_path ins.cls) (unannotated_methods cls ins scope locals)
                    scope locals path),
    }

/// An unannotated method's body, checked as a def whose declared type is
/// the class's (`instance_sig.unannotated_methods`), named `<Class>.<method>`.
#[partial]
def unannotated_body_diagnostics (cls_name : String) (methods : List (Pair Def Term)) (scope : Scope)
    (locals : LocalScope) (path : Option String) : List String :=
    match methods {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Pair.pair d expected =>
                    let qualified : NamePath :=
                        NamePath.mk [Identifier.id (cls_name ++ "." ++ show_name_path d.name)] in
                    let as_def : Def := { d with name := qualified, typ := expected } in
                    list_append (def_body_diagnostics as_def scope locals path)
                        (unannotated_body_diagnostics cls_name rest scope locals path),
            },
    }

#[partial]
def render_instance_errors (cls_name : String) (path : Option String)
    (errs : List (Pair Identifier TypeError)) : List String :=
    match errs {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Pair.pair m e =>
                    List.cons (render_type_error (cls_name ++ "." ++ identifier_to_string m) path e)
                        (render_instance_errors cls_name path rest),
            },
    }

#[partial]
def check_struct_with_scope (s : Struct) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match s {
        Struct.mk name fields _attrs _vis => do {
            if verbose then println ("  checking struct " ++ identifier_to_string name) else do { return unit };
            check_struct_fields_with_scope fields scope locals path verbose
        }
    }

#[partial]
def check_struct_fields_with_scope (fields : List StructField) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match fields {
        List.empty => do { return List.empty },
        List.cons f rest => do {
            let here : List String <- check_struct_field_with_scope f scope locals path verbose;
            let there : List String <- check_struct_fields_with_scope rest scope locals path verbose;
            return (list_append here there)
        }
    }

#[partial]
def check_struct_field_with_scope (f : StructField) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match f {
        StructField.mk name typ _default _mult => do {
            if verbose then println ("    checking field " ++ identifier_to_string name) else do { return unit };
            return (match type_check typ Term.hole scope empty_local_types locals {
                Result.ok _ => List.empty,
                Result.err e => [render_type_error (identifier_to_string name) path e]
            })
        }
    }

#[partial]
def check_class_with_scope (cls : Class) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match cls {
        Class.mk name _params constraints methods _vis sort _ => do {
            if verbose then println ("  checking class " ++ identifier_to_string name) else do { return unit };
            let locals_ : LocalScope := locals_with_class_typevars cls scope locals;
            let sort_diags : List String := class_sort_diagnostics name sort path;
            let method_diags : List String <- check_class_methods_with_scope methods constraints scope locals_ path verbose;
            return (list_append sort_diags method_diags)
        }
    }

/// The class head's declared result sort (`: Sort (max 1 u)`, `: Prop`), when
/// written, must be a SORT. `sort_level_of` peels `Term.ctx` and matches the
/// `Term.sort` node; a class head naming an ordinary type (`: I64`) has no
/// level and is rejected. `Option.none` (the common no-clause case) defaults
/// to `Sort 1` and needs no check.
#[partial]
def class_sort_diagnostics (name : Identifier) (sort : Option Term) (path : Option String) : List String :=
    match sort {
        Option.none => List.empty,
        Option.some s =>
            match sort_level_of s {
                Option.some _ => List.empty,
                Option.none =>
                    [render_type_error (identifier_to_string name) path
                        (TypeError.custom "class kind must be a sort")],
            },
    }

#[partial]
def check_class_methods_with_scope (methods : List ClassDef) (constraints : List TypeConstraint) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match methods {
        List.empty => do { return List.empty },
        List.cons m rest => do {
            let here : List String <- check_class_method_with_scope m constraints scope locals path verbose;
            let there : List String <- check_class_methods_with_scope rest constraints scope locals path verbose;
            return (list_append here there)
        }
    }

/// One `__dict_<Cls>` local per constraint, same binding NAME
/// `prepend_dict_lams`/`dict_param_name` (`lang/scope.mo`) use for an
/// ordinary constrained def's own leading dict parameters -- so a
/// default method's body resolving e.g. `Functor.map` finds the exact
/// same `local_dict_for_class` binding `resolve_class_method`'s D5
/// forwarding arm already knows how to read (`lang/typecheck/infer.mo`).
/// The bound TYPE is `Term.hole`, mirroring `dict_param_type_placeholder`:
/// nothing here ever type-checks the dict VALUE, only resolves calls
/// through its presence.
#[partial]
def locals_with_class_constraint_dicts (constraints : List TypeConstraint) (locals : LocalScope) : LocalScope :=
    match constraints {
        List.empty => locals,
        List.cons c rest =>
            match c {
                TypeConstraint.mk cls _vars =>
                    let lv : LocalVar := { name := Identifier.id (dict_param_name cls), typ := Term.hole, multiplicity := Multiplicity.many } in
                    locals_with_class_constraint_dicts rest (scope_push_local lv locals),
            },
    }

#[partial]
def check_class_method_with_scope (m : ClassDef) (constraints : List TypeConstraint) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match m {
        ClassDef.mk name typ default => do {
            if verbose then println ("    checking method " ++ identifier_to_string name) else do { return unit };
            // Beyond the class's own params (already skolemized into
            // `locals` by `check_class_with_scope`'s caller), a method's
            // own signature commonly introduces FURTHER implicit type
            // vars that only ever appear there -- e.g. `Foldable`'s own
            // `foldr (f : A -> B -> B) (z : B) (t : T A) : B`: `T` is the
            // class's own param, but `A`/`B` are method-local. Mirrors
            // `locals_with_def_typevars`'s identical treatment of an
            // ordinary def's own implicit type params.
            let locals_ : LocalScope := bind_unresolved_as_local_typevars (free_vars typ List.empty) scope locals;
            let sig_diags : List String :=
                match type_check typ Term.hole scope empty_local_types locals_ {
                    Result.ok _ => List.empty,
                    Result.err e => [render_type_error (identifier_to_string name) path e]
                };
            // The class's own `[Functor M]`-style constraints need a bound
            // `__dict_<Cls>` local for the default body's `Functor.map` calls.
            let dict_locals : LocalScope := locals_with_class_constraint_dicts constraints locals_;
            let default_diags : List String :=
                match default {
                    Option.none => List.empty,
                    Option.some body => check_default_method_body body typ scope dict_locals name path,
                };
            return (list_append sig_diags default_diags)
        }
    }

#[partial]
def check_default_method_body (body : Term) (typ : Term) (scope : Scope) (dict_locals : LocalScope) (name : Identifier) (path : Option String) : List String :=
    body_signature_diagnostics (identifier_to_string name) typ body scope dict_locals path

/// `scope` for an ELABORATION body. Elaboration's caller is best-effort
/// (`elaborate_module_decls_reporting` keeps a failed decl unchanged), so
/// the report-only argument checks are off here (`Scope.elaboration_pass`).
/// Match coverage is not: an incomplete match fails elaboration, and the
/// codegen gate names the def that did not elaborate.
def scope_for_elab_body (scope : Scope) : Scope :=
    { scope with elaboration_pass := true }

/// Check the declared type itself, not only the body against it. Before
/// this, `def bad : Vec (-1) I64 := Vec.nil` checked cleanly: the body check
/// used the annotation as an expected type and no entry point ever asked
/// whether the annotation was a well-formed TYPE. A declared type must infer
/// a sort; the inductive-application rule then checks the indices inside it.
pub def declared_type_diagnostics (name_str : String) (typ : Term) (scope : Scope)
    (locals : LocalScope) (path : Option String) : List String :=
    if is_term_hole typ then List.empty
    else match type_check typ Term.hole scope empty_local_types locals {
        Result.err e => [render_type_error name_str path e],
        Result.ok tt =>
            match sort_level_of (term_peel tt.typ) {
                Option.some _ => List.empty,
                Option.none =>
                    [render_type_error name_str path
                        (TypeError.custom "a def's declared type must be a sort")],
            },
    }

#[partial]
def check_def_with_scope (df : Def) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match df {
        Def.mk {name, ..} => do {
            if verbose then println ("  checking def " ++ show_name_path name) else do { return unit };
            return (def_body_diagnostics df scope locals path)
        }
    }

/// The PURE half of `check_def_with_scope`: the diagnostics for one def's
/// body, with no printing and no IO. Split out so a pin can drive the real
/// rule (`lang/src/tests/module_tests.mo`) instead of only the helper it
/// calls -- the wiring is exactly what regressed silently before.
pub def def_body_diagnostics (df : Def) (scope : Scope) (locals : LocalScope) (path : Option String) : List String :=
    match df {
        Def.mk {name, typ, term := body, constraints := _constraints, vis := _vis, ..} =>
            // A literal index written in a SIGNATURE is an `I64` literal, not
            // the `Nat.of_i64` the retag emits for term positions, and
            // `whnf` is type-blind -- so retag the declared type before it is
            // used as the body's expectation (`def f (s : Slice 3 I64)`).
            let checked_typ : Term := retag_nat_index_literals typ in
            let checked_body : Term := retag_leading_lam_domains body in
            let locals_ : LocalScope := locals_with_def_typevars checked_typ body scope locals in
            list_append
                (declared_type_diagnostics (show_name_path name) checked_typ scope locals_ path)
                (body_signature_diagnostics (show_name_path name) checked_typ checked_body
                    scope locals_ path)
    }

/// The pure signature check shared by both def-body entry points: check
/// `body` against the def's own declared `typ`, and REPORT a mismatch.
///
/// `typ`, not `Term.hole`: a def's declared `typ` is ALREADY the full
/// Pi-chain matching its body's `Term.lam` chain (`lang/parser.mo`'s
/// `build_param_pi_chain`), so checking the body against it lets
/// expected-type information flow into the body -- e.g. into a match arm
/// whose result is an unannotated struct literal, which otherwise can't
/// infer its own struct type. This is what the `expected_type` threading
/// through match-arm checking was added for.
///
/// The `body_type_error` call at the end is the part that was missing:
/// `type_check` THREADED the declared type and then both entry points
/// threw the checked result away, which made the threading vacuous for
/// every arm that returns its own type without comparing. That comparison
/// and its guards live in `lang/typecheck/infer.mo`, because the lambda
/// rule needs exactly the same ones for the parameterised half.
///
/// `type_check`'s own error is reported UNCONDITIONALLY: `body_type_error`
/// gates only the signature COMPARISON. Gating the error too was tried and
/// broke `test_class_default_body_is_checked` and three class-method
/// pins -- a generic class default body is exactly what the typevar guard
/// skips, and its unbound-name error must still surface.
pub def body_signature_diagnostics (name_str : String) (typ : Term) (body : Term)
    (scope : Scope) (locals : LocalScope) (path : Option String) : List String :=
    if is_term_hole body then List.empty
    else match type_check body typ scope empty_local_types locals {
        Result.err e => [render_type_error name_str path e],
        Result.ok tt =>
            let inferred : Term := tt.typ in
            match body_type_error body inferred typ scope locals {
                Option.none => List.empty,
                Option.some e => [render_type_error name_str path e],
            },
    }

// --- Elaboration: codegen consumes the checker's own resolved terms ---
//
// `check_def_with_scope` above discards the successfully-checked
// `TypedTerm` (`Result.ok _ => List.empty`) -- it only ever needed to
// know PASS/FAIL for `check`'s own diagnostics. Codegen needs the actual
// resolved term: `type_check`'s class-method resolution
// (`lang.typecheck.infer`'s `resolve_class_method`) rewrites a call like
// `Append.append x y` into a concrete, already-dictionary-dispatched
// reference the OLD syntactic `resolve_class_calls_decls` pass
// (`lang.scope`) sometimes can't (that gap is the `Append_append`
// self-compile bug this whole plan exists to fix) -- so Stage 3 makes
// `compile`/`test` consume THIS elaborated decl list instead of handing
// codegen the original, unresolved one.

/// Same skolemization/hole-skipping as `check_def_with_scope`, but
/// returns the REBUILT `Def` (with its elaborated `.term`) on success
/// instead of an empty diagnostics list.
///
/// Checks `body` against `typ` (the def's own DECLARED signature) --
/// NOT `Term.hole` (this function's own previous behavior, and the bug
/// this comment now documents). `check_def_with_scope` just above
/// already gets this right (`type_check body typ scope ...`); this
/// sibling didn't, and pure-infer-mode (`Term.hole`) type-checking a
/// bare struct literal with no `: StructName` self-annotation has no
/// way to learn its own type at all (`type_check_struct_lit`'s own
/// error: "cannot infer struct type for struct literal (no expected
/// type from context)") -- confirmed via a minimal repro (`def make_a
/// (x : I64) : PairA := { a1 := x, a2 := x }`, no match/let involved at
/// all): `check` (which uses `check_def_with_scope`) passes it cleanly,
/// but codegen's `elaborate_module_decls_best_effort` (which calls THIS
/// function) silently failed to elaborate it, leaving the struct
/// literal un-desugared for `compile_lit_ir`'s own `Literal.struct_lit`
/// stub (assumes elaboration ALWAYS desugars to a real `Term.con` --
/// see its own doc comment) to silently compile as `void_val`. This is
/// very likely the REAL root cause behind the `build_get_env_instrs`
/// ("constructor not found in inductive") failure this whole session's
/// `find_inductive_for_cases` work was chasing too -- that def's own
/// body is a `match` whose branches return struct literals checked
/// against `build_get_env_instrs`'s own declared return type, exactly
/// the same "body needs `typ`, not `Term.hole`" shape.
def elaborate_def_with_scope ({ name, typ, term := body, constraints, attrs, vis, params } : Def) (scope : Scope) (locals : LocalScope) : Result String Def :=
    if is_term_hole body then
        Result.ok (Def.mk name typ body constraints attrs vis params)
    else
        // The signature's literal indices are retagged for the BODY check
        // only; the stored `typ` stays as written so codegen's copy of it is
        // unchanged (see `def_body_diagnostics`).
        let checked_typ : Term := retag_nat_index_literals typ in
        let locals_ : LocalScope := locals_with_def_typevars checked_typ body scope locals in
        let body_scope : Scope := scope_for_elab_body scope in
        // Plain `type_check` here, NOT `body_signature_diagnostics`: this is
        // the COMPILE path, where a rejection is swallowed by
        // `elaborate_module_decls_reporting` and leaves the decl
        // un-elaborated for codegen (the `SIGSEGV with no diagnostic`
        // shape `scope_for_elab_body`'s comment documents), and where a
        // generic def's body routinely infers an INSTANTIATED type
        // (`expected ((HashMap String) V), found ((HashMap K) V)`)
        // rather than the declared one. The
        // signature check belongs on `check`'s path, which reports it;
        // every def that reaches here has already been through
        // `check_def_with_scope`.
        let checked_body : Term := retag_leading_lam_domains body in
        match type_check checked_body checked_typ body_scope empty_local_types locals_ {
            Result.ok tt => Result.ok (Def.mk name typ (close_named_vars List.empty tt.term) constraints attrs vis params),
            Result.err e => Result.err (render_type_error (show_name_path name) Option.none e),
        }

/// Elaborates every decl in `decl_list`, threading errors. Non-`def_d`
/// decls (inductive/struct/class/instance/...) pass through unchanged --
/// only a def's own BODY can contain a class-method call to resolve.
/// `__Dict_*` value defs (`is_dict_value_def`) are left completely
/// unelaborated too -- they're pure codegen artifacts `type_check` was
/// never meant to touch (see `is_dict_value_def`'s own doc comment).
#[partial]
def elaborate_decl_with_scope (d : Decl) (scope : Scope) (locals : LocalScope) : Result String Decl :=
    match d {
        Decl.def_d df =>
            if is_dict_value_def df then Result.ok d
            else
                match elaborate_def_with_scope df scope locals {
                    Result.ok df_ => Result.ok (Decl.def_d df_),
                    Result.err e => Result.err e,
                },
        Decl.scoped_open_d p f inner =>
            match elaborate_decl_with_scope inner scope locals {
                Result.ok inner_ => Result.ok (Decl.scoped_open_d p f inner_),
                Result.err e => Result.err e,
            },
        _ => Result.ok d,
    }

/// Elaborates a whole decl list -- `Result.ok` with every def's own
/// class-method calls resolved to concrete/dict-projected terms on full
/// success, or `Result.err` with every failing decl's own rendered
/// diagnostic (same accumulate-don't-short-circuit behavior
/// `check_module_with_scope` already has) otherwise.
def elaborate_module_decls (scope : Scope) (decl_list : List Decl) (locals : LocalScope) : Result (List String) (List Decl) :=
    elaborate_module_decls_go scope decl_list locals List.empty List.empty

/// Best-effort sibling for codegen's own WHOLE-GRAPH use (`codegen.
/// emit`/`codegen.test_driver`) rather than `check`'s own gate
/// (which wants `elaborate_module_decls`'s all-or-nothing, real-
/// diagnostics behavior above): a def that fails to elaborate is left
/// COMPLETELY UNCHANGED rather than aborting the whole pass. This
/// matters because the loaded graph for even a trivial program includes
/// the whole prelude/init closure, and a single unrelated, pre-existing
/// gap ANYWHERE in it (a class method`s own higher-kinded implicit param
/// this pass doesn't skolemize, a constrained-instance method whose own
/// dict-forwarding doesn't yet re-typecheck cleanly -- both real,
/// already-known, separately-tracked gaps, not something codegen should
/// have to wait on) must never block the whole graph's worth of
/// elaboration -- `resolve_class_calls_decls` (the old syntactic pass)
/// still gets a chance at whatever this couldn't resolve, afterward,
/// same as always. Never fails; always returns as much elaborated as
/// possible.
#[partial]
pub def elaborate_module_decls_best_effort (scope : Scope) (decl_list : List Decl) (locals : LocalScope) : List Decl :=
    best_effort_decls (elaborate_module_decls_reporting scope decl_list locals)

/// A decl's own name, for the `--verbose` report below. Only `Decl.def_d`
/// carries a body that can fail to elaborate in a way worth naming; every
/// other shape reports its kind, which is enough to say "not a def".
#[partial]
pub def decl_display_name (d : Decl) : String :=
    match d {
        Decl.def_d def_ => match def_ { Def.mk {name, ..} => show_name_path name },
        Decl.inductive_d i => match i { Inductive.mk name _ _ _ _ _ => show_name_path name },
        _ => "<non-def decl>",
    }

/// What `elaborate_module_decls_best_effort` produced, plus the names of the
/// decls it silently left unchanged.
///
/// The `failed` half exists because swallowing those errors is what made a
/// whole class of bug invisible. A def that fails to elaborate keeps its
/// un-elaborated body, and codegen's syntactic fallbacks then have to cover
/// for it -- when one of THOSE has a gap too, the symptom surfaces stages
/// later as `no instance found for `Append.append`` in a def whose real
/// problem was that it never elaborated. Nothing printed anything in
/// between. Now `--verbose` says how many decls this pass gave up on, and
/// names the first few, so the next one starts with a location instead of a
/// bisect.
pub struct BestEffortElab {
    decls : List Decl,
    failed : List String,
    errors : List String,
}

#[partial]
pub def best_effort_decls (r : BestEffortElab) : List Decl := r.decls

#[partial]
pub def best_effort_failed (r : BestEffortElab) : List String := r.failed

/// One `name: message` line per failed decl, parallel to `best_effort_failed`.
#[partial]
pub def best_effort_errors (r : BestEffortElab) : List String := r.errors

/// Declared return type, not a bare literal at the use site -- the
/// self-hosted checker cannot infer a struct literal's type in `return`/
/// argument position and the self-hosted backend miscompiles one there.
#[partial]
def mk_best_effort_elab (decls : List Decl) (failed : List String) (errors : List String) : BestEffortElab :=
    { decls := decls, failed := failed, errors := errors }

#[partial]
pub def elaborate_module_decls_reporting (scope : Scope) (decl_list : List Decl) (locals : LocalScope) : BestEffortElab :=
    match decl_list {
        List.empty => mk_best_effort_elab List.empty List.empty List.empty,
        List.cons d rest =>
            let tail : BestEffortElab := elaborate_module_decls_reporting scope rest locals in
            match elaborate_decl_with_scope d scope locals {
                Result.ok d2 => mk_best_effort_elab (List.cons d2 tail.decls) tail.failed tail.errors,
                Result.err e =>
                    mk_best_effort_elab (List.cons d tail.decls)
                        (List.cons (decl_display_name d) tail.failed)
                        (List.cons (String.concat (decl_display_name d) (String.concat ": " e)) tail.errors),
            },
    }

#[partial]
def elaborate_module_decls_go (scope : Scope) (decl_list : List Decl) (locals : LocalScope) (errs_acc : List String) (decls_acc : List Decl) : Result (List String) (List Decl) :=
    match decl_list {
        List.empty =>
            match errs_acc {
                List.empty => Result.ok (list_reverse decls_acc),
                List.cons _ _ => Result.err (list_reverse errs_acc),
            },
        List.cons d rest =>
            match elaborate_decl_with_scope d scope locals {
                Result.ok d_ => elaborate_module_decls_go scope rest locals errs_acc (List.cons d_ decls_acc),
                Result.err e => elaborate_module_decls_go scope rest locals (List.cons e errs_acc) decls_acc,
            },
    }

// --- The post-check elaboration family (S5.5) --------------------------
//
// The pipeline's own elaboration boundary: a `DeclS` or a `Checked.Decl`
// goes in, a `Checked.Decl` comes out. A body's elaborated form is a core
// `Term`, so there is no `Term -> Surface` inverse and the surface tree
// cannot carry it; the post-check family is where an elaborated body
// lives. The legacy `Decl` twins above stay as the type checker's own
// working shape (the checker itself is unchanged) and disappear in S5.8.

pub struct CheckedElab {
    decls : List Checked.Decl,
    failed : List String,
    errors : List String,
}

pub def checked_elab_decls (r : CheckedElab) : List Checked.Decl := r.decls

pub def checked_elab_failed (r : CheckedElab) : List String := r.failed

pub def checked_elab_errors (r : CheckedElab) : List String := r.errors

def mk_checked_elab (decls : List Checked.Decl) (failed : List String) (errors : List String)
    : CheckedElab :=
    { decls := decls, failed := failed, errors := errors }

/// One `Checked.Decl`'s body, elaborated. Only a def carries one; every
/// other checked form passes through unchanged, and a `__Dict_*` value
/// def is left alone (`is_dict_value_def`), exactly like the legacy twin.
pub def elaborate_decl_with_scope_checked (d : Checked.Decl) (scope : Scope) (locals : LocalScope)
    : Result String Checked.Decl :=
    match d {
        Checked.Decl.def_cd df =>
            if is_dict_value_def (Checked.def_to_def df) then Result.ok d
            else
                match elaborate_def_with_scope (Checked.def_to_def df) scope locals {
                    Result.ok df_ => Result.ok (Checked.Decl.def_cd (Checked.def_of_def df_)),
                    Result.err e => Result.err e,
                },
        _ => Result.ok d,
    }

/// A checked decl's own name, for the `--verbose` report. Mirrors
/// `decl_display_name` exactly: only a def and an inductive are named.
pub def checked_decl_display_name (d : Checked.Decl) : String :=
    match d {
        Checked.Decl.def_cd df => show_name_path df.name,
        Checked.Decl.inductive_cd i => show_name_path i.name,
        _ => "<non-def decl>",
    }

#[partial]
pub def elaborate_module_decls_reporting_checked
    (scope : Scope) (decl_list : List Checked.Decl) (locals : LocalScope) : CheckedElab :=
    match decl_list {
        List.empty => mk_checked_elab List.empty List.empty List.empty,
        List.cons d rest =>
            let tail : CheckedElab := elaborate_module_decls_reporting_checked scope rest locals in
            match elaborate_decl_with_scope_checked d scope locals {
                Result.ok d2 => mk_checked_elab (List.cons d2 tail.decls) tail.failed tail.errors,
                Result.err e =>
                    mk_checked_elab (List.cons d tail.decls)
                        (List.cons (checked_decl_display_name d) tail.failed)
                        (List.cons (String.concat (checked_decl_display_name d) (String.concat ": " e))
                            tail.errors),
            },
    }

// --- Strict positivity (the `check` pass) ---
//
// An inductive's constructors may mention the inductive itself, but only in
// a strictly positive position: a self-occurrence to the LEFT of an arrow
// -- a field whose type is a function *from* the type being declared -- is
// a type that can be built without ever being smaller, which is the same
// circularity the termination check exists to keep out of the logic. The
// Rust reference runs this as `check_strict_positivity`
// (`rust/core/src/eval/type.rs`), once per `Decl::Type` on its live path
// (`core_check_module.rs`); the self-hosted checker did not, so
// `type Bad { mkBad (f : Bad -> I64) }` was rejected by the host and
// accepted here. Measured 2026-09-23 before the port: the host rejects it,
// and the same file checks clean self-hosted.
//
// Polarity starts `true` at each constructor parameter and flips on every
// arrow's DOMAIN -- `Term.pi`'s `arg`, which is also where a former
// `forall`'s `kind` now sits -- staying put
// across the codomain. So `Bad -> I64` is negative and rejected, while
// `I64 -> Bad` and `(Bad -> I64) -> I64` -- two flips -- are accepted. Both
// of those were measured against the host rather than reasoned about.
//
// Self-reference is matched on the SPELLING the elaborator left in the
// term, exactly as the reference matches it, and for a qualified occurrence
// the module half is compared too. That half is not decoration: the same
// source checked twice by `rust/target/release/monad-rs` gets different verdicts
// depending on the module the file is checked AS -- `check probe_qual.mo`
// (module `probe_qual`) rejects `type Q { mkQ (f : probe_qual::Q -> I64) }`
// while the identical file named by absolute path (module
// `home.anderscs.src.monad-bootstrap.probe_qual`) accepts it. Comparing the
// name half alone would flag the second invocation too, and would likewise
// flag another module's same-named type; `check_strict_pos`'s own doc
// comment names that as the reason the module is compared.
//
// The message is the reference's `TypeError::Generic` text verbatim, and it
// is rendered through `render_type_error` like every other per-declaration
// diagnostic here. The reference renders it through its `Diagnostic` and so
// prints a context header and a `1:1` span; this compiler's AST carries no
// span to print, which is the pre-existing difference in how the two frame
// an error (see `lang/typecheck/diagnostic.mo`'s own header), not a
// difference in the message.
//
// Deliberately inductive-only: the reference calls this for `Decl::Type`
// and not for `Decl::Struct`, and `check_decl_with_scope` routes a struct to
// `check_struct_with_scope`, so hooking this at `check_inductive_with_scope`
// keeps that boundary without a second guard.

/// Index of the last `::` in `s` (scanning up to `n`), or `found` --
/// started at -1 -- when there is none. A left-to-right scan that remembers
/// its last hit, which is what `strip_module_qualifier`
/// (`lang/src/termination.mo`) does for the same reason: the name half of a
/// qualified reference may itself be dotted (`std::io::IO.println`), so the
/// split has to be at the LAST separator and not the first.
#[partial]
def strict_pos_last_sep (s : String) (i : I64) (n : I64) (found : I64) : I64 :=
    if I64.gt (I64.add i 2) n then found
    else if String.beq (String.slice s i 2) "::" then strict_pos_last_sep s (I64.add i 1) n i
    else strict_pos_last_sep s (I64.add i 1) n found

/// The polarity of the other side of an arrow. A local helper rather than
/// the ambient `not`: this module has never used that name, and it resolves
/// through the same always-on table as everything else -- one line here
/// costs less than a name-resolution question at three call sites.
def strict_pos_flip (b : Bool) : Bool :=
    if b then false else true

/// Is `spelling` an occurrence of the type called `type_str` that THIS
/// module -- `module_str` -- declares?
///
/// A qualified spelling (`mod::Name`) is that type only when both halves
/// agree; a bare one when the whole spelling equals the name, mirroring
/// `check_strict_pos`'s `to_qualified()` split. `type_str` is the type's
/// dotted `show_name_path` spelling, which is also what the elaborator
/// stores for a bare reference (`lower_name_global`,
/// `lang/parser/lower_parse.mo`), and a qualified one is stored as
/// `show_module_path qmod` ++ `"::"` ++ that same spelling
/// (`qualified_ref_symbol`) -- so both sides of each comparison are
/// compared in one convention.
#[partial]
def strict_pos_is_self (module_str : String) (type_str : String) (spelling : String) : Bool :=
    let n : I64 := String.length spelling in
    let idx : I64 := strict_pos_last_sep spelling 0 n (0 - 1) in
    if I64.lt idx 0
    then String.beq spelling type_str
    else String.beq (String.slice spelling (I64.add idx 2) (I64.sub n (I64.add idx 2))) type_str
        && String.beq (String.slice spelling 0 idx) module_str

/// Does `t` contain a non-strictly-positive occurrence of the type called
/// `type_str`? `polarity` is this position's own sign, `true` for a
/// positive one; a self-occurrence under `false` is the error, and that is
/// the only thing this returns `true` for.
///
/// `term_peel` at entry, not a `Term.ctx` arm: the parser stores every term
/// with its source position as a transparent wrapper
/// (`decls_parser_located`), so a located `Term.pi` would match none of the
/// arms below and the walk would silently stop descending -- the failure
/// mode `term_peel`'s own doc comment warns about.
#[partial]
def strict_pos_bad (module_str : String) (type_str : String) (t : Term) (polarity : Bool) : Bool :=
    match term_peel t {
        Term.var _ dbg =>
            if polarity
            then false
            else match dbg {
                DebugName.named id => strict_pos_is_self module_str type_str (show_identifier id),
                DebugName.unnamed => false,
            },
        Term.app fun arg =>
            strict_pos_bad module_str type_str fun polarity || strict_pos_bad module_str type_str arg polarity,
        // Merged; inert on the folded flavour -- a quantifier's domain is a
        // sort, and `strict_pos_bad` answers `false` for one, so the old arm's
        // "flip over the kind, then walk the body" is what this does.
        Term.pi _b arg ret =>
            strict_pos_bad module_str type_str arg (strict_pos_flip polarity) || strict_pos_bad module_str type_str ret polarity,
        // Every other shape is opaque to the rule, matching the reference's
        // `_ => Ok(())` -- in particular `Term.lam`, whose body the
        // reference does not descend into either.
        _ => false,
    }

#[partial]
def strict_pos_params_bad (module_str : String) (type_str : String) (ps : List Param) : Bool :=
    match ps {
        List.empty => false,
        List.cons p rest =>
            match p {
                Param.mk _name typ _mult _default _attrs =>
                    strict_pos_bad module_str type_str typ true || strict_pos_params_bad module_str type_str rest,
            },
    }

#[partial]
def strict_pos_ctors_bad (module_str : String) (type_str : String) (cs : List InductConstructor) : Bool :=
    match cs {
        List.empty => false,
        List.cons c rest =>
            strict_pos_ctor_bad module_str type_str c || strict_pos_ctors_bad module_str type_str rest,
    }

#[partial]
def strict_pos_ctor_bad (module_str : String) (type_str : String) (c : InductConstructor) : Bool :=
    match c {
        InductConstructor.mk _name params _typ => strict_pos_params_bad module_str type_str params,
    }

/// An inductive's strict-positivity diagnostic, or `List.empty` when it has
/// none -- the shape `check_inductive_with_scope` below appends into.
///
/// Runs over the constructors' declared PARAMETERS, not over the
/// constructors' own `typ`: that is where the reference reads them
/// (`cons.params()`), and measured here it is also the only place they are
/// -- an elaborated `InductConstructor`'s `typ` is a hole for the field-free
/// shapes and the params carry every real type.
#[partial]
def check_strict_positivity_with_scope (scope : Scope) (ind : Inductive) (path : Option String) : List String :=
    match scope {
        Scope.mk module_id _sd _parent _ok =>
            match ind {
                Inductive.mk name _params _typ constructors _attrs _vis =>
                    let type_str : String := show_name_path name in
                    if strict_pos_ctors_bad (show_module_path module_id) type_str constructors
                    then [render_type_error type_str path (TypeError.custom ("non-strictly positive occurrence of " ++ type_str))]
                    else List.empty,
            },
    }

/// Bind an inductive's parameters with their DECLARED types, not as
/// hole-typed skolems. `locals_with_inductive_params` deliberately binds the
/// names as type variables for constructor checking; the field-sort rule
/// needs the real type to ask `A : Sort 2`'s own sort.
#[partial]
def bind_param_types_go (params : List Param) (locals : LocalScope) : LocalScope :=
    match params {
        List.empty => locals,
        List.cons p rest =>
            match p {
                Param.mk pname ptype _pmult _pdefault _pattrs =>
                    let lv : LocalVar := { name := pname, typ := ptype, multiplicity := Multiplicity.many } in
                    bind_param_types_go rest (scope_push_local lv locals),
            },
    }

def locals_with_inductive_param_types (ind : Inductive) (locals : LocalScope) : LocalScope :=
    match ind {
        Inductive.mk _ params _ _ _ _ => bind_param_types_go params locals,
    }

/// The declared kind must be a sort. `Sigma`'s `Sort w` is one; `: I64` is
/// not. This is the check `check_inductive_with_scope` used to skip by
/// binding `_typ`.
def inductive_kind_diagnostics (name : NamePath) (typ : Term) (path : Option String) : List String :=
    match sort_level_of typ {
        Option.some _ => List.empty,
        Option.none =>
            [render_type_error (show_name_path name) path
                (TypeError.custom "inductive kind must be a sort")],
    }

#[partial]
def ctor_field_sort_diags_go (cname : NamePath) (kind : SortLevel)
    (params : List Param) (scope : Scope) (locals : LocalScope)
    (path : Option String) : List String :=
    match params {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Param.mk _pname ptype _pmult _pdefault _pattrs =>
                    let here : List String :=
                        match type_check ptype Term.hole scope empty_local_types locals {
                            Result.err _ => List.empty,
                            Result.ok tt =>
                                match sort_level_of (term_peel tt.typ) {
                                    Option.none => List.empty,
                                    Option.some field_level =>
                                        if level_le field_level kind then List.empty
                                        else [render_type_error (show_name_path cname) path
                                            (TypeError.custom "constructor field sort exceeds the inductive's declared kind")],
                                },
                        } in
                    list_append here
                        (ctor_field_sort_diags_go cname kind rest scope locals path),
            },
    }

/// A constructor's declared `typ` is often `Term.hole` for the ordinary
/// (non-GADT) syntax; the real telescope is its `params`. Each field type is
/// checked in the inductive's own parameter scope, so `TooBig (A : Sort 2) :
/// Sort 1 { mk (x : A) }` is rejected on `x : A`.
#[partial]
def inductive_ctor_sort_diags_go (kind : SortLevel) (ctors : List InductConstructor)
    (scope : Scope) (locals : LocalScope) (path : Option String) : List String :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                InductConstructor.mk cname cparams _ctyp =>
                    list_append
                        (ctor_field_sort_diags_go cname kind cparams scope locals path)
                        (inductive_ctor_sort_diags_go kind rest scope locals path),
            },
    }

/// The field-sort companion to the kind check. A constructor's type is a Pi
/// telescope; its own sort is the max of its field sorts and the return sort,
/// so `constructor_sort <= declared_kind` is exactly "every field fits the
/// kind". `Prop` is skipped deliberately: `Exists` is `Sigma` at `Sort 0`
/// with a Type-level first component (the prelude documents the impredicative
/// choice), and this checker does not implement the large-elimination
/// restriction that makes it sound; that limitation is recorded in
/// `type-universes.md`. A symbolic kind (`Sigma`'s `Sort w`) is checked at the
/// USE site instead (`try_type_check_inductive_call`), where `w` can be
/// instantiated and the parameter levels compared.
def inductive_ctor_sort_diags (kind : SortLevel) (ctors : List InductConstructor)
    (scope : Scope) (locals : LocalScope) (path : Option String) : List String :=
    match kind {
        SortLevel.var _ => List.empty,
        SortLevel.concrete n => if I64.beq n 0 then List.empty
            else inductive_ctor_sort_diags_go kind ctors scope locals path,
        _ => inductive_ctor_sort_diags_go kind ctors scope locals path,
    }

#[partial]
def check_inductive_with_scope (ind : Inductive) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match ind {
        Inductive.mk name _params typ constructors _attrs _vis => do {
            if verbose then println ("  checking type " ++ show_name_path name) else do { return unit };
            let locals_ : LocalScope := locals_with_inductive_params ind scope locals;
            let kind_diags : List String := inductive_kind_diagnostics name typ path;
            let sort_locals : LocalScope := locals_with_inductive_param_types ind locals;
            let sort_diags : List String :=
                match sort_level_of typ {
                    Option.some kind =>
                        inductive_ctor_sort_diags kind constructors scope sort_locals path,
                    Option.none => List.empty,
                };
            let cons_diags : List String <- check_constructors_with_scope constructors scope locals_ path verbose;
            return (list_append kind_diags
                (list_append sort_diags
                    (list_append (check_strict_positivity_with_scope scope ind path) cons_diags)))
        }
    }

#[partial]
def check_constructors_with_scope (cons : List InductConstructor) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match cons {
        List.empty => do { return List.empty },
        List.cons c rest => do {
            let here : List String <- check_constructor_with_scope c scope locals path verbose;
            let there : List String <- check_constructors_with_scope rest scope locals path verbose;
            return (list_append here there)
        }
    }

#[partial]
def check_constructor_with_scope (c : InductConstructor) (scope : Scope) (locals : LocalScope) (path : Option String) (verbose : Bool) : IO (List String) :=
    match c {
        InductConstructor.mk name _params typ => do {
            if verbose then println ("    checking constructor " ++ show_name_path name) else do { return unit };
            return (match type_check typ Term.hole scope empty_local_types locals {
                Result.ok _ => List.empty,
                Result.err e => [render_type_error (show_name_path name) path e]
            })
        }
    }

/// One file's check outcome, severity-split. `diagnostics` are ERRORS --
/// a non-empty list fails the file and the run -- while `warnings` ride
/// alongside without counting toward that verdict. Match coverage used to
/// be this channel's first producer; `strict-exhaustiveness.md` Phase 4
/// flipped that rule to an error (`validate_match_coverage`,
/// lang/typecheck/infer.mo), so it now reports through `diagnostics`
/// instead, and the warning-side collector that used to mirror it here was
/// deleted rather than left to double-report. `warnings` today carries only
/// the affine rule's own diagnostics under `[affine] mode := "warn"`.
/// Rendered warnings still appear in the block `Build.check_block` prints
/// and stores, so a cache HIT replays them verbatim; only the error count
/// decides the exit code.
pub struct FileCheckResult {
    path : Path,
    diagnostics : List String,
    warnings : List String,
}

/// `check_file_cached`'s own result bundled with the (possibly updated)
/// `ModuleInfoCache`, so `run_check_loop` can thread it forward to the
/// next file in the same run.
pub struct FileCheckAndCache {
    result : FileCheckResult,
    cache : ModuleInfoCache,
}

/// The file checker — now routes through `elaborate_loaded_modules`
/// (the ONE canonical front-end pipeline also used by `compile`/`test`/
/// `slow_tests`, see that function's own doc comment) instead of its own
/// hand-rolled scope-acquisition. This is where `check` used to diverge
/// from `compile`/`test`: it never ran `resolve_infix_decls`/
/// `promote_instance_defs`/`add_constraint_dict_params_decls`, so a
/// class-method call's own dictionary dispatch was never actually
/// exercised by `check` the way it now is.
///
/// `cache` (`ModuleInfoCache`) IS threaded now, through
/// `elaborate_loaded_modules_cached`: a dependency already loaded by an
/// earlier file in the same run is served from it instead of being
/// re-read and re-parsed, which is the O(N·D) -> O(N+D) corpus-run
/// behavior. Measured on a 5-file `check` over `lang/`: 69 of 92
/// dependency loads served from cache (75%).
///
/// Passes `check_deps=false` to `elaborate_loaded_modules` — see that
/// function's own doc comment for the two-mode rationale. `check_deps=true`
/// (checking the whole dependency closure a file pulls in, not just its
/// own top-level decls) is NOT yet safe to default to here: turning it on
/// for `cli/src/main.mo` (whose closure reaches ≈2200 decls, including this
/// self-hosted compiler's own richly-recursive AST types) caused unbounded
/// memory growth (28GB+ RSS and still climbing after ~9 minutes, had to be
/// killed) — root cause under investigation, see
/// `bootstrapping/check-deps-memory-blowup.md`.
#[partial]
def check_file_cached_mode (mode : AffineMode) (cache : ModuleInfoCache) (file_path : String)
    (verbose : Bool) : IO FileCheckAndCache :=
    check_file_cached_policies (Pair.pair mode TerminationMode.termination_error) cache file_path verbose

#[partial]
def check_file_cached_policies (policies : Pair AffineMode TerminationMode) (cache : ModuleInfoCache)
    (file_path : String) (verbose : Bool) : IO FileCheckAndCache {
    let exists : Bool <- file_exists (Path.path file_path);
    if exists then do {
        if verbose then println ("checking " ++ file_path) else do { return unit };
        let ec <- elaborate_loaded_modules_cached file_path false cache verbose;
        let out_cache : ModuleInfoCache := ec.cache;
        match ec.elaborated {
            Result.ok em => do {
                let empty_locs : LocalScope := { vars := List.empty, parent := Option.none };
                // Ordinary diagnostics plus the affine rule's, already
                // classified by the mote's `[affine] mode` (see
                // `check_module_with_scope_classified`'s own doc). The
                // checker still reads the legacy family; the elaboration
                // now produces `Checked.Decl`, so one conversion sits here
                // until S5.8a moves the checker.
                let target : List Decl := Checked.decls_to_decls em.target_decls;
                let checked <- check_module_with_scope_policies policies em.scope target
                    empty_locs (Option.some file_path) verbose;
                // Each level bound with an explicit annotation rather
                // than nested inline -- see `load_module_with_info`'s
                // own note. `out_cache`, not `cache`: the walk extended
                // it, and the caller needs the extended one.
                let ok_result : FileCheckResult :=
                    { path := Path.unsafe file_path,
                        diagnostics := CheckDiagnostics.errors checked,
                        warnings := CheckDiagnostics.warnings checked };
                let ok_bundle : FileCheckAndCache := { result := ok_result, cache := out_cache };
                return ok_bundle
            },
            Result.err e => do {
                let err_result : FileCheckResult := { path := Path.unsafe file_path, diagnostics := [e], warnings := List.empty };
                let err_bundle : FileCheckAndCache := { result := err_result, cache := out_cache };
                return err_bundle
            },
        }
    } else do {
        let missing_result : FileCheckResult := { path := Path.unsafe file_path, diagnostics := ["error: file not found: " ++ file_path], warnings := List.empty };
        let missing_bundle : FileCheckAndCache := { result := missing_result, cache := cache };
        return missing_bundle
    }
}

/// `check_file_cached` for text that is not (yet) on disk -- the language
/// server's entry point. The same body minus the `file_exists` gate: a
/// buffer is checked from what the editor holds, so whether a file of
/// that name exists is no longer the question.
///
/// The checking is `check_module_with_scope_classified`, byte-identical to
/// the disk path's, so a buffer and the file it stands for report the same
/// diagnostics once saved. The policy comes from the buffer's own
/// `mote.toml`.
///
/// `verbose` must be false on any path whose stdout is a protocol stream.
#[partial]
pub def check_file_cached_from_source (cache : ModuleInfoCache) (file_path : String) (source : String) (verbose : Bool) : IO FileCheckAndCache := do {
    let ec <- elaborate_loaded_modules_cached_go file_path false (Option.some source) cache verbose;
    let out_cache : ModuleInfoCache := ec.cache;
    match ec.elaborated {
        Result.ok em => do {
            let empty_locs : LocalScope := { vars := List.empty, parent := Option.none };
            let policies <- Mote.policy_of_path (Path.unsafe file_path);
            let target : List Decl := Checked.decls_to_decls em.target_decls;
            let checked <- check_module_with_scope_policies policies em.scope target
                empty_locs (Option.some file_path) verbose;
            let ok_result : FileCheckResult :=
                { path := Path.unsafe file_path,
                    diagnostics := CheckDiagnostics.errors checked,
                    warnings := CheckDiagnostics.warnings checked };
            let ok_bundle : FileCheckAndCache := { result := ok_result, cache := out_cache };
            return ok_bundle
        },
        Result.err e => do {
            let err_result : FileCheckResult := { path := Path.unsafe file_path, diagnostics := [e], warnings := List.empty };
            let err_bundle : FileCheckAndCache := { result := err_result, cache := out_cache };
            return err_bundle
        },
    }
}

// --- The ranged file check (what `monad lsp` calls) ---

/// `FileCheckAndCache` for the ranged path: the same three pieces, with
/// `Diagnostic` in place of the rendered string -- plus the two things
/// navigation needs and nothing else in the compiler produces.
///
/// WHY THE SCOPE IS HERE. A language server answers hover and
/// go-to-definition by resolving an identifier against the scope of the
/// file it was typed in, and that scope exists for exactly as long as the
/// check that built it: `check_buffer_ranged` has it in `em.scope` and used
/// to drop it on the floor, so the only way for a server to resolve two
/// identifiers in the same file would have been to re-elaborate the whole
/// closure per keystroke. Carrying it out of the check is what makes a
/// warm recheck worth having -- and it is the reason this struct grew
/// rather than navigation growing its own entry point. `Option.none` on
/// every path that did not elaborate: a file that did not parse has no
/// scope, and neither has one whose elaboration failed.
///
/// WHY THE RANGES ARE HERE. `decl_ranges_of_located` was already computed
/// on the elaborated path (the ranged diagnostics key on it), and on the
/// two failure paths the located parse is in the caller's hand, so the
/// outline costs nothing extra -- and it is most wanted exactly when the
/// file does not compile. `List.empty` only when there was no located
/// parse at all.
///
/// WHY THE LOCATED PARSE IS HERE. `located` is the buffer's own lowered,
/// position-carrying declarations -- what tooling (`toolkit::navigation`)
/// walks to find the binder a local under the cursor names. The buffer is in no module
/// cache, so this is the only place they survive the check. Empty exactly
/// when `ranges` is.
pub struct RangedFileCheck {
    path : Path,
    diagnostics : List Diagnostic,
    cache : ModuleInfoCache,
    ranges : List DeclRange,
    scope : Option Scope,
    located : LocatedDecls,
}

pub def ranged_file_path (f : RangedFileCheck) : String := Path.to_string f.path

pub def ranged_file_diagnostics (f : RangedFileCheck) : List Diagnostic := f.diagnostics

pub def ranged_file_cache (f : RangedFileCheck) : ModuleInfoCache := f.cache

pub def ranged_file_ranges (f : RangedFileCheck) : List DeclRange := f.ranges

pub def ranged_file_scope (f : RangedFileCheck) : Option Scope := f.scope

pub def ranged_file_located (f : RangedFileCheck) : LocatedDecls := f.located

/// The one-diagnostic result for a buffer that did not parse, at the
/// position the parse gave up.
///
/// A `Location` is a point, so the range's two ends are the same value:
/// a zero-width range marks the spot rather than inventing an extent the
/// parser never measured.
///
/// `ranges` is whatever the caller's own parse produced, and is
/// `no_decl_ranges` from the strict-`fail` arm, which never got as far as a
/// declaration list. The truncation path below passes what the lenient walk
/// did manage to read, so the outline survives a syntax error -- which is
/// when a user most wants it.
#[partial]
def ranged_parse_failure (cache : ModuleInfoCache) (file_path : String) (source : String)
    (ranges : List DeclRange) (located : LocatedDecls) (e : ParseError) : RangedFileCheck :=
    let msg : String := render_parse_error source (Option.some file_path) e in
    let loc : Location := parse_error_location source e in
    let span : SourceRange := SourceRange.mk loc loc (Option.some (Path.unsafe file_path)) in
    let one_diag : Diagnostic := Diagnostic.mk msg (Option.some span) in
    let no_scope : Option Scope := Option.none in
    let one : RangedFileCheck := {
        path := Path.unsafe file_path,
        diagnostics := [one_diag],
        cache := cache,
        ranges := ranges,
        scope := no_scope,
        located := located,
    } in
    one

/// No located declarations: the strict-`fail` arm's, alongside
/// `no_decl_ranges`.
def no_located_decls : LocatedDecls := LocatedDecls.mk List.empty List.empty

/// No declaration ranges: a buffer the strict parse rejected outright, and
/// the empty accumulator of a range walk. Named rather than written
/// `List.empty` at each use, per this file's own convention -- an
/// unannotated empty list in argument position is the shape that resolved
/// to the wrong instance in the `Map.empty` bug.
def no_decl_ranges : List DeclRange := List.empty

/// A buffer the lenient top-level walk truncated.
///
/// THIS is the real parse-failure path, not the `fail` arm above, and
/// finding that out is most of why this function exists. `decls_try`
/// reports `success` on a malformed declaration -- it keeps everything it
/// accumulated and stops, discarding the rest of the file with no
/// diagnostic (its own comment records the reasoning and the reverted
/// resync attempt). So `decls_parser_located` almost never answers `fail`,
/// and the only signal that a file did not parse is a NON-EMPTY
/// remainder -- the very gate `load_module_decls_of_text` applies before it
/// will accept a module at all.
///
/// Running the strict twin here turns that signal back into a real
/// `ParseError`, so the message and the position come from
/// `render_parse_error`, the same renderer the rest of the tree uses,
/// instead of a second and worse spelling of the same fact.
///
/// `located` is the caller's lenient parse, and its ranges are carried
/// through to the result: the declarations the walk DID read are real
/// declarations at real positions, and dropping them here would make the
/// outline empty in precisely the file that needs one.
#[partial]
def ranged_truncation (cache : ModuleInfoCache) (file_path : String) (source : String)
    (located : LocatedDecls) : RangedFileCheck :=
    let ranges : List DeclRange := decl_ranges_of_located located in
    match decls_parser_strict (Text.of_string source) {
        ParseResult.fail e => ranged_parse_failure cache file_path source ranges located e,
        // Unreachable in practice: `decls_skip_strict` consumes the whole
        // input or fails, so a lenient truncation implies a strict failure.
        // Kept as a stated `Option.none` rather than an invented position,
        // because a wrong range is worse than an absent one. The message
        // mirrors `load_module_decls_of_text`'s own truncation wording.
        ParseResult.success _ _ =>
            let msg : String := "error: " ++ file_path ++ " did not fully parse (stopped before end of file)" in
            let none_range : Option SourceRange := Option.none in
            let no_scope : Option Scope := Option.none in
            let one : RangedFileCheck := {
                path := Path.unsafe file_path,
                diagnostics := [Diagnostic.mk msg none_range],
                cache := cache,
                ranges := ranges,
                scope := no_scope,
                located := located,
            } in
            one,
    }

/// The buffer parsed, so elaborate it and check it -- the ordinary path.
///
/// This is the ONE place a `Scope` for a buffer exists, so it is the one
/// place a language server's hover and go-to-definition can get one from;
/// both arms below therefore carry it out in the result rather than
/// letting it die with the local (see `RangedFileCheck`'s own doc).
#[partial]
def check_buffer_ranged (cache : ModuleInfoCache) (file_path : String) (source : String)
    (located : LocatedDecls) (verbose : Bool) : IO RangedFileCheck := do {
    let decl_ranges : List DeclRange := decl_ranges_of_located located;
    let ec <- elaborate_loaded_modules_cached_go file_path false (Option.some source) cache verbose;
    let out_cache : ModuleInfoCache := ec.cache;
    match ec.elaborated {
        Result.ok em => do {
            let empty_locs : LocalScope := { vars := List.empty, parent := Option.none };
            // The checker and the ranged/affine/view/opaque passes still
            // read the legacy family; one conversion here until S5.8a.
            let target : List Decl := Checked.decls_to_decls em.target_decls;
            let diags <- check_module_with_scope_ranged em.scope target empty_locs (Option.some file_path) decl_ranges verbose;
            // The affine rule reaches the editor too, but only for a mote
            // that ENFORCES it. `RangedFileCheck` has no warning channel
            // yet (see its own doc), so a `warn` mote would turn every
            // migration advisory into an editor error; leaving those out
            // keeps the server honest until the channel exists.
            let mode <- Mote.affine_mode_of_path (Path.unsafe file_path);
            let no_range : Option SourceRange := Option.none;
            let affine : List Diagnostic := match mode {
                AffineMode.affine_error =>
                    attach_range no_range
                        (check_module_decls_affine_only false (ctor_name_set em.scope)
                            (shared_name_set em.scope) em.scope target (Option.some file_path)),
                AffineMode.affine_warn => List.empty,
            };
            // View/proof safety rules are errors in EVERY mode, so they
            // reach the editor regardless of the mote's affine policy.
            let view : List Diagnostic :=
                attach_range no_range
                    (check_module_view_diags (Option.some file_path) em.scope target);
            let opaque : List Diagnostic :=
                attach_range no_range
                    (check_module_opaque_diags (Option.some file_path) em.scope target);
            let all_diags : List Diagnostic :=
                list_append diags (list_append affine (list_append view opaque));
            let warm : Option Scope := Option.some em.scope;
            let ok : RangedFileCheck := {
                path := Path.unsafe file_path,
                diagnostics := all_diags,
                cache := out_cache,
                ranges := decl_ranges,
                scope := warm,
                located := located,
            };
            return ok
        },
        Result.err e => do {
            // An elaborate-path failure is a rendered `String` by then --
            // the `Location` was discarded on the way down -- so this one
            // genuinely has no range to report. It has no scope either:
            // elaboration is what builds one, and it did not finish.
            let none_range : Option SourceRange := Option.none;
            let err_diag : Diagnostic := Diagnostic.mk e none_range;
            let no_scope : Option Scope := Option.none;
            let err : RangedFileCheck := {
                path := Path.unsafe file_path,
                diagnostics := [err_diag],
                cache := out_cache,
                ranges := decl_ranges,
                scope := no_scope,
                located := located,
            };
            return err
        },
    }
}

/// `check_file_cached_from_source`'s ranged sibling: the language server's
/// entry point, and the whole reason the in-memory load path exists.
///
/// The buffer is parsed ONCE up front, for two reasons. The ranges have to
/// come from the text the editor is showing, which is the buffer and not
/// the file on disk. And a buffer that does not parse has to be reportable
/// WITH a range, which the elaborate path cannot do -- it reports load
/// failures as a rendered `String`, `load_module_decls_of_text` included.
///
/// When the parse does not complete, this returns that one diagnostic and
/// does NOT call elaborate. Both paths run the same grammar over the same
/// text and the same remainder gate, so continuing would report one problem
/// twice.
///
/// `verbose` must be false on any path whose stdout is a protocol stream.
/// Note the one hazard this does not remove: `load_module_decls_of_text`
/// prints its truncation message with an UNCONDITIONAL `println` (stdout,
/// not gated on `verbose`), so a DEPENDENCY that fails to parse -- a real
/// file on disk, reached by the walk -- still writes to stdout. That is
/// fine for `check` and must be dealt with before a server relies on it;
/// see the language-server plan's stdout rule.
#[partial]
pub def check_file_cached_from_source_ranged (cache : ModuleInfoCache) (file_path : String)
    (source : String) (verbose : Bool) : IO RangedFileCheck :=
    match decls_parser_located_with_ranges (Text.of_string source) {
        ParseResult.fail e =>
            do { return (ranged_parse_failure cache file_path source no_decl_ranges no_located_decls e) },
        ParseResult.success rem located =>
            if Input.at_end rem
            then check_buffer_ranged cache file_path source located verbose
            else do { return (ranged_truncation cache file_path source located) },
    }
/// The file checker every caller uses. It resolves the mote's
/// `[affine] mode` once, so the affine rule rides every ordinary check
/// path exactly the way the termination pass does -- there is no flag
/// and no opt-in.
pub def check_file_cached (cache : ModuleInfoCache) (file_path : String) (verbose : Bool) : IO FileCheckAndCache := do {
    let policies <- Mote.policy_of_path (Path.unsafe file_path);
    check_file_cached_policies policies cache file_path verbose
}

// --- Directory-recursive corpus collection (self-hosted `find *.mo`) ---
//
// `IO.list_dir`/`IO.is_dir` list one directory level, sorted, each
// entry joined onto the directory. Everything below builds a recursive walk on
// top of them, giving `check` (via `expand_check_paths`) parity with the
// Rust reference's `check --workspace`/directory-argument support
// without shelling out to `find`.

/// Recursively collect every `*.mo` file under `dir`.
#[partial]
def collect_mo_files (dir : String) : IO (List String) := do {
    let entries <- list_dir (Path.path dir);
    collect_mo_files_entries entries
}

/// Walk a directory's own entries (as `IO.list_dir` joins them, with one
/// separator however the command-line `dir` ended -- `monad test lang/`
/// reports `lang/src/...`, not `lang//src//...`), recursing into
/// subdirectories and keeping `.mo`-suffixed files.
#[partial]
def collect_mo_files_entries (entries : List Path) : IO (List String) :=
    match entries {
        List.empty => do { return List.empty },
        List.cons entry rest => do {
            let path : String := Path.to_string entry;
            let is_directory : Bool <- is_dir entry;
            // Skip HIDDEN directories (`.devenv`, `.git`, ...): an explicit
            // `monad check .` used to walk `.devenv`'s gettext `.mo`
            // catalogs, which share the extension and produced hundreds of
            // parse errors. An explicitly named hidden path is still walked
            // by `collect_mo_files` itself, which only filters ENTRIES.
            let hidden : Bool := String.starts_with "." (Path.file_name entry);
            let here : List String <-
                if Bool.not is_directory
                then if String.ends_with path ".mo" then do { return [path] } else do { return List.empty }
                else if hidden
                then do { return List.empty }
                else collect_mo_files path;
            let there : List String <- collect_mo_files_entries rest;
            return (list_append here there)
        }
    }

/// Expand a list of CLI path arguments into a flat file list — any
/// entry that's a directory is recursively walked for `.mo` files via
/// `collect_mo_files`; a plain file argument is kept as-is (even if it
/// doesn't end in `.mo`, matching `check`'s existing behavior of
/// trusting an explicit file argument literally).
#[partial]
pub def expand_check_paths (paths : List String) : IO (List String) :=
    match paths {
        List.empty => do { return List.empty },
        List.cons p rest => do {
            let is_directory : Bool <- is_dir (Path.path p);
            let here : List String <- if is_directory then collect_mo_files p else do { return [p] };
            let there : List String <- expand_check_paths rest;
            return (list_append here there)
        }
    }

#[test]
def test_parse_all_decls_empty : Bool :=
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string "") in
    match result {
        ParseResult.success _ _ => true,
        ParseResult.fail _ => false
    }

/// Regression test for `merge_scope_data` silently DROPPING a side
/// table it forgets to list.
///
/// The literal there names every field explicitly, and an omitted field
/// does not keep either input's value -- it takes `ScopeData`'s own
/// declared DEFAULT (an empty map). So forgetting one entry means every
/// cross-module merge throws that table away wholesale. `def_sigs` was
/// added without a line here, which dropped every dependency module's
/// signatures at the first merge and silently reverted the
/// signature-driven application path (`try_type_check_def_call`,
/// lang/typecheck/infer.mo) to its `Option.none` fallback for anything
/// not declared in the file being checked.
///
/// Checking round-trip through a merge (rather than eyeballing the
/// literal) is what makes this catch the NEXT forgotten field too.
#[test]
def test_merge_scope_data_preserves_def_sigs : Bool :=
    let name_a : NamePath := NamePath.mk [Identifier.id "a_def"] in
    let name_b : NamePath := NamePath.mk [Identifier.id "b_def"] in
    let sig_a : Term := Term.pi binder_anon Term.hole (Term.sort (SortLevel.concrete 1)) in
    let sig_b : Term := Term.sort (SortLevel.concrete 1) in
    let sd_a : ScopeData := scope_data_add_def_sig scope_data_empty name_a sig_a in
    let sd_b : ScopeData := scope_data_add_def_sig scope_data_empty name_b sig_b in
    let merged : ScopeData := merge_scope_data sd_a sd_b in
    // BOTH inputs' entries must survive the merge.
    match scope_data_find_def_sig merged name_a {
        Option.none => false,
        Option.some _ =>
            match scope_data_find_def_sig merged name_b {
                Option.none => false,
                Option.some _ => true,
            },
    }

// --- Integration: parse source text, build scope, resolve names ---

#[test]
def test_parse_def_resolve : Bool :=
    let path : ModulePath := ModulePath.mk List.empty in
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string "def foo : Bool := true") in
    match result {
        ParseResult.success _ decl_list =>
            let sd : ScopeData := build_scope_from_decls path decl_list in
            let no_parent : Option Scope := Option.none in
            let scope : Scope := {
                module_id := path,
                scope := sd,
                parent := no_parent,
                elaboration_pass := false,
            } in
            let foo_ref : NameRef := NameRef.nid (Identifier.id "foo") in
            let no_vars : List LocalVar := List.empty in
            let no_loc_parent : Option LocalScope := Option.none in
            let empty_locals : LocalScope := {
                vars := no_vars,
                parent := no_loc_parent,
            } in
            match scope_resolve_name foo_ref scope empty_locals {
                Result.ok _ => true,
                Result.err _ => false
            },
        ParseResult.fail _ => false
    }

#[test]
def test_parse_type_resolve_inductive : Bool :=
    let path : ModulePath := ModulePath.mk List.empty in
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string "type Color { red, green }") in
    match result {
        ParseResult.success _ decl_list =>
            let sd : ScopeData := build_scope_from_decls path decl_list in
            let no_parent : Option Scope := Option.none in
            let scope : Scope := {
                module_id := path,
                scope := sd,
                parent := no_parent,
                elaboration_pass := false,
            } in
            let color_path : NamePath := NamePath.mk [Identifier.id "Color"] in
            match scope_find_inductive color_path scope {
                Result.ok _ => true,
                Result.err _ => false
            },
        ParseResult.fail _ => false
    }

#[test]
def test_parse_type_constructor_resolves : Bool :=
    let path : ModulePath := ModulePath.mk List.empty in
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string "type Color { red, green }") in
    match result {
        ParseResult.success _ decl_list =>
            let sd : ScopeData := build_scope_from_decls path decl_list in
            let no_parent : Option Scope := Option.none in
            let scope : Scope := {
                module_id := path,
                scope := sd,
                parent := no_parent,
                elaboration_pass := false,
            } in
            let red_ref : NameRef := NameRef.nid (Identifier.id "red") in
            let no_vars : List LocalVar := List.empty in
            let no_loc_parent : Option LocalScope := Option.none in
            let empty_locals : LocalScope := {
                vars := no_vars,
                parent := no_loc_parent,
            } in
            match scope_resolve_name red_ref scope empty_locals {
                Result.ok _ => true,
                Result.err _ => false
            },
        ParseResult.fail _ => false
    }

#[test]
def test_parse_if_body_def_resolves : Bool :=
    let path : ModulePath := ModulePath.mk List.empty in
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string "def test_bool_true : Bool := if true then true else false") in
    match result {
        ParseResult.success _ decl_list =>
            let sd : ScopeData := build_scope_from_decls path decl_list in
            let no_parent : Option Scope := Option.none in
            let scope : Scope := {
                module_id := path,
                scope := sd,
                parent := no_parent,
                elaboration_pass := false,
            } in
            let name_ref : NameRef := NameRef.nid (Identifier.id "test_bool_true") in
            let no_vars : List LocalVar := List.empty in
            let no_loc_parent : Option LocalScope := Option.none in
            let empty_locals : LocalScope := {
                vars := no_vars,
                parent := no_loc_parent,
            } in
            match scope_resolve_name name_ref scope empty_locals {
                Result.ok _ => true,
                Result.err _ => false
            },
        ParseResult.fail _ => false
    }

#[test]
def test_parse_multiple_decls_resolve : Bool :=
    let path : ModulePath := ModulePath.mk List.empty in
    let result : ParseResult Text (List Decl) :=
        parse_all_decls (Text.of_string "def a : Bool := true type T { mk }") in
    match result {
        ParseResult.success _ decl_list =>
            let sd : ScopeData := build_scope_from_decls path decl_list in
            let no_parent : Option Scope := Option.none in
            let scope : Scope := {
                module_id := path,
                scope := sd,
                parent := no_parent,
                elaboration_pass := false,
            } in
            let a_ref : NameRef := NameRef.nid (Identifier.id "a") in
            let no_vars : List LocalVar := List.empty in
            let no_loc_parent : Option LocalScope := Option.none in
            let empty_locals : LocalScope := {
                vars := no_vars,
                parent := no_loc_parent,
            } in
            match scope_resolve_name a_ref scope empty_locals {
                Result.ok _ => true,
                Result.err _ => false
            },
        ParseResult.fail _ => false
    }

#[test]
def test_parse_module_builds_scope : Bool :=
    let path : ModulePath := ModulePath.mk List.empty in
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string "def hello : Bool := true") in
    match result {
        ParseResult.success _ decl_list =>
            let sd : ScopeData := build_scope_from_decls path decl_list in
            let no_parent : Option Scope := Option.none in
            let scope : Scope := {
                module_id := path,
                scope := sd,
                parent := no_parent,
                elaboration_pass := false,
            } in
            let hello_ref : NameRef := NameRef.nid (Identifier.id "hello") in
            let no_vars : List LocalVar := List.empty in
            let no_loc_parent : Option LocalScope := Option.none in
            let empty_locals : LocalScope := {
                vars := no_vars,
                parent := no_loc_parent,
            } in
            match scope_resolve_name hello_ref scope empty_locals {
                Result.ok _ => true,
                Result.err _ => false
            },
        ParseResult.fail _ => false
    }

#[test]
def test_parse_use_decl_ignored_in_scope : Bool :=
    let path : ModulePath := ModulePath.mk List.empty in
    let result : ParseResult Text (List Decl) :=
        parse_all_decls (Text.of_string "use prelude def bar : Bool := true") in
    match result {
        ParseResult.success _ decl_list =>
            let sd : ScopeData := build_scope_from_decls path decl_list in
            let no_parent : Option Scope := Option.none in
            let scope : Scope := {
                module_id := path,
                scope := sd,
                parent := no_parent,
                elaboration_pass := false,
            } in
            let bar_ref : NameRef := NameRef.nid (Identifier.id "bar") in
            let no_vars : List LocalVar := List.empty in
            let no_loc_parent : Option LocalScope := Option.none in
            let empty_locals : LocalScope := {
                vars := no_vars,
                parent := no_loc_parent,
            } in
            match scope_resolve_name bar_ref scope empty_locals {
                Result.ok _ => true,
                Result.err _ => false
            },
        ParseResult.fail _ => false
    }

// --- try_parse_decls_strict: real diagnostics on genuine parse failure ---

#[test]
def test_try_parse_decls_strict_ok_on_clean_input : Bool :=
    match try_parse_decls_strict "use prelude open IO" Option.none {
        Result.ok decl_list => I64.gt (List.length decl_list) 0,
        Result.err _ => false
    }

/// Where `try_parse_decls` silently swallows this exact failure into
/// `Option.none` with zero diagnostic content, the strict twin reports
/// a real, rendered message with position.
#[test]
def test_try_parse_decls_strict_err_has_rendered_diagnostic : Bool :=
    match try_parse_decls_strict "use prelude\n\ngarbage here" Option.none {
        Result.ok _ => false,
        Result.err msg => String.contains msg "at 3:1"
    }

#[test]
def test_try_parse_decls_strict_err_includes_path : Bool :=
    match try_parse_decls_strict "garbage" (Option.some "examples/broken.mo") {
        Result.ok _ => false,
        Result.err msg => String.contains msg "--> examples/broken.mo:1:1"
    }

// === Multi-module loading with boundary preservation ===

/// A module's own declarations are the surface tree the parser produced.
/// The load path keeps them on `Surface`/`DeclS` until elaboration, which
/// embeds each declaration once at its own boundary. There is no
/// `Term -> Surface` inverse, so an elaborated module can never come back
/// to this representation.
///
/// The accessors below read the tree directly rather than embedding, so a
/// load-time gate (`use` extraction, the mote attribute, declared names)
/// costs no conversion.
///
/// `module_decls_of` is the one named legacy boundary left: a consumer
/// whose pass has not moved to `DeclS` yet embeds here.
pub struct ModuleInfo {
    path : ModulePath,
    file_path : Path,
    decl_list : List DeclS,
}

/// A module's own declarations as core decls -- the escape hatch for a
/// legacy consumer. A hot path should call a `_s` twin of its pass instead.
pub def module_decls_of (m : ModuleInfo) : List Decl := surface_decls_to_legacy m.decl_list

/// The `use` module paths a module's declarations name.
pub def module_decl_uses (d : List DeclS) : List ModulePath := extract_use_decls_s d

/// The `(path, filter)` pairs of a module's `use` lines.
pub def module_decl_use_filters (d : List DeclS) : List (Pair ModulePath UseFilter) :=
    extract_use_filters_s d

/// Every name a module declares -- constructors and `pub use` re-exports
/// included: the index `use M {name}` resolves against.
pub def module_decl_names (d : List DeclS) : List String := declared_names_of_s d List.empty

/// The inline `#![mote { ... }]` a module declares, if its FIRST declaration
/// is one, read without embedding the tree.
pub def module_inline_mote (dir : Path) (d : List DeclS) : Option MoteManifest :=
    inline_mote_of_decls_s dir d

/// The raw attribute of that first declaration, for the position and key
/// validations (which must see a MALFORMED attribute too, unlike
/// `module_inline_mote`).
pub def module_decl_first_mote_attr (d : List DeclS) : Option Attribute :=
    match d {
        List.empty => Option.none,
        List.cons first _rest => match first {
            DeclS.mote_ds attr => Option.some attr,
            _ => Option.none
        }
    }

/// Does the module carry an `#![mote { ... }]` attribute ANYWHERE? Used to
/// report a misplaced one without embedding the tree.
pub def module_decl_has_mote_attr (d : List DeclS) : Bool := has_mote_attr_s d

// --- Whole-run ModuleInfo cache -------------------------------------
//
// `load_module_with_info` is a pure function of `(base_dir, mp)`: it
// resolves the module's file, reads it, and parses it. Within one
// `check`/`compile` invocation the SAME dependency is loaded again for
// every file that imports it -- and a `lang/`-corpus file's closure is
// dominated by a handful of large shared modules (`lang/types.mo` alone
// is imported by ~47 files).
//
// Measured before adding this (wall time, `check`, minus a ~19.8s
// interpreter-startup floor): `lang/elaborate.mo` alone ~10.2s of real
// work, `lang/core_ir.mo` alone ~9.0s -- but checking BOTH together
// ~26.1s, i.e. WORSE than the 19.2s sum, because each re-parses the
// shared closure from scratch.
//
// Keyed on `ModulePath`, which is safe for the current corpus (one
// module per path, no per-file variation in what a path resolves to).
// This caches `ModuleInfo` -- the raw per-module decls -- because that
// is what `elaborate_loaded_modules` needs: its infix/promotion/dict-
// param/expansion passes all run over decls, not over a prebuilt
// `ScopeData`. An earlier `ModuleScopeCache` cached `ScopeData` instead
// and has been removed.
pub struct ModuleInfoCache {
    entries : ModuleMap ModuleInfo,
    hits : I64,
    misses : I64,
}

/// `entries` goes through a MONOMORPHIC empty: `module_map_empty` is generic,
/// and a struct literal's field is now checked by unifying the field's
/// inferred type against its declared one, so a fresh metavariable from the
/// polymorphic empty is not solved by the rigid `ModuleInfo` the field wants.
pub def module_map_empty_for_module_info : ModuleMap ModuleInfo := module_map_empty

pub def module_info_cache_empty : ModuleInfoCache := {
    entries := module_map_empty_for_module_info,
    hits := 0,
    misses := 0,
}

pub def module_info_cache_lookup (key : ModulePath) (cache : ModuleInfoCache) : Option ModuleInfo :=
    module_map_lookup key cache.entries

/// Every cached module, in no particular order.
pub def module_info_cache_entries (cache : ModuleInfoCache) : List ModuleInfo :=
    module_map_values cache.entries

def module_info_cache_hit (cache : ModuleInfoCache) : ModuleInfoCache :=
    { cache with hits := cache.hits + 1 }

pub def module_info_cache_insert (key : ModulePath) (info : ModuleInfo) (cache : ModuleInfoCache) : ModuleInfoCache :=
    { cache with entries := module_map_insert key info cache.entries, misses := cache.misses + 1 }

/// A `load_module_with_info` that consults (and extends) the cache.
pub struct InfoAndCache {
    info : Option ModuleInfo,
    cache : ModuleInfoCache,
}

#[partial]
def load_module_with_info_cached (base_dir : Path) (mp : ModulePath) (cache : ModuleInfoCache) : IO InfoAndCache := do {
    match module_info_cache_lookup mp cache {
        Option.some hit => do {
            let out : InfoAndCache := { info := Option.some hit, cache := module_info_cache_hit cache };
            return out
        },
        Option.none => do {
            let loaded <- load_module_with_info_at base_dir mp;
            match loaded {
                Option.some info => do {
                    let out : InfoAndCache := { info := Option.some info, cache := module_info_cache_insert mp info cache };
                    return out
                },
                Option.none => do {
                    let out : InfoAndCache := { info := Option.none, cache := cache };
                    return out
                },
            }
        },
    }
}

def show_module_info (m : ModuleInfo) : String :=
    match m {
        mk path file decl_list =>
            "module: " ++ Show.show path ++
            "\n\tpath: " ++ Path.to_string file ++
            "\n\tdecls: " ++ Show.show (declared_names_of_s decl_list List.empty)
    }

pub instance Show ModuleInfo {
    def show (m : ModuleInfo) : String := show_module_info m
}

// The module set a single `load_file_modules` call produced: the target
// file's own module plus its whole transitive dependency closure.
//
// This is THE `LoadedModules` -- `lang/types.mo`'s former same-named
// struct was renamed to `ModuleRegistry` (2026-09-01) to resolve the
// name collision the two used to have; see that type's own comment.
pub struct LoadedModules {
    main_module : ModuleInfo,
    all_modules : List ModuleInfo,
}

/// Build a `ModuleInfo` from already-parsed declarations. The in-memory
/// caller (the browser REPL's engine) parses its own sources and hands the
/// result to `elaborate_loaded_modules_pure`; this keeps the constructor
/// spelling in one place and makes the loader's field order explicit.
pub def make_module_info (path : ModulePath) (file_path : Path) (decls : List DeclS) : ModuleInfo :=
    ModuleInfo.mk path file_path decls

/// The `LoadedModules` loader would have produced, from a main module and
/// its already-resolved dependency list (the main module is included in
/// `all` too, matching `load_file_modules_cached_go`).
pub def make_loaded_modules (main : ModuleInfo) (all : List ModuleInfo) : LoadedModules :=
    { main_module := main, all_modules := all }

def show_loaded_modules (m : LoadedModules) : String :=
    match m {
        mk main all => "main: " ++ Show.show main ++ "\nall: " ++ Show.show all
    }

pub instance Show LoadedModules {
    def show (m : LoadedModules) : String := show_loaded_modules m
}

#[partial]
pub def get_loaded_main (loaded : LoadedModules) : ModuleInfo :=
    match loaded {
        LoadedModules.mk main_module all_modules => main_module
    }

#[partial]
pub def get_loaded_all (loaded : LoadedModules) : List ModuleInfo :=
    match loaded {
        LoadedModules.mk main_module all_modules => all_modules
    }

// --- The source-list loader (an in-memory module set) -------------------
//
// The filesystem loader above resolves each module through the on-disk
// cascade. A caller that already HOLDS the module texts -- the browser
// REPL's served prelude, and any other embedded module set -- needs the
// same walk over that set instead: same strict parser, same `lib`
// rewrite, same dependency extraction, only the lookup differs. Keeping
// it here, beside the disk loader, is what lets those callers stop
// re-implementing the walk.

/// One module's source text with the identity the loader assigns it:
/// `path` is the module path a `use` names, `file_path` is the label
/// diagnostics use, and `mote` is the owning mote the `use lib::` rewrite
/// needs.
pub struct ModuleSource {
    path : ModulePath,
    mote : String,
    file_path : Path,
    source : String,
}

pub def make_module_source (path : ModulePath) (mote : String)
    (file_path : Path) (source : String) : ModuleSource :=
    { path := path, mote := mote, file_path := file_path, source := source }

/// Parse one supplied module exactly as the disk loader parses a file:
/// the strict parser, then the `lib` rewrite for the module's own mote.
pub def module_info_of_source (ms : ModuleSource) : Result String ModuleInfo :=
    match ms {
        { path, mote, file_path, source } =>
            match try_parse_decls_strict_diag_s (Text.of_string source) {
                Result.err e =>
                    Result.err (String.concat (Path.to_string file_path)
                        (String.concat ": "
                            (show_parse_error source (Option.some (Path.to_string file_path)) e))),
                Result.ok decls_s =>
                    Result.ok (ModuleInfo.mk path file_path (rewrite_lib_uses_s mote decls_s)),
            },
    }

def source_list_contains (mp : ModulePath) (seen : List ModulePath) : Bool :=
    match seen {
        List.empty => false,
        List.cons hd rest => if modpath_eq hd mp then true else source_list_contains mp rest,
    }

def lookup_module_source (mp : ModulePath) (sources : List ModuleSource) : Option ModuleSource :=
    match sources {
        List.empty => Option.none,
        List.cons ms rest =>
            if modpath_eq ms.path mp
            then Option.some ms
            else lookup_module_source mp rest,
    }

/// The walk: `pending` modules to resolve, `seen` those already queued,
/// `visited` the resolved ones (in discovery order). `reject` is the
/// caller's policy hook; it runs before the lookup, which is how a caller
/// keeps its own message for a module it does not serve (`std` in the
/// browser REPL, `lib` without a mote). Matches the filesystem walker's
/// order and error vocabulary.
///
/// NO CYCLE CHECK HERE. This is a worklist, so it interleaves siblings: a
/// module's dependencies are APPENDED behind whatever is already waiting, and
/// one `stack` threaded through that queue is nobody's ancestry in particular.
/// An earlier version did exactly that and reported a cycle on the STOCK
/// PRELUDE -- `shared -> copy -> shared`, where `copy` has no `use` line at
/// all -- because `copy` was reached as a cousin while `shared` was still on
/// the shared stack. Cycles are judged on the FINISHED graph by
/// `module_cycle_from`, a real depth-first search, which therefore has
/// ancestry as a genuine recursion parameter. Termination is still guaranteed
/// without the check: `seen` refuses to re-queue a module, so a cycle simply
/// stops growing the worklist.
#[terminating]
def load_sources_go (pending : List PendingModule)
    (seen : List ModulePath)
    (visited : List ModuleInfo) (sources : List ModuleSource)
    (reject : ModulePath -> Option String) : Result String (List ModuleInfo) :=
    match pending {
        List.empty => Result.ok visited,
        List.cons entry rest =>
            let mp : ModulePath := entry.path in
            match reject mp {
                Option.some message => Result.err message,
                Option.none =>
                    if source_list_contains mp seen
                    then load_sources_go rest seen visited sources reject
                    else match lookup_module_source mp sources {
                        Option.none =>
                            Result.err (String.concat "unresolved module: " (show_module_path mp)),
                        Option.some ms =>
                            match module_info_of_source ms {
                                Result.err e => Result.err e,
                                Result.ok info =>
                                    let deps : List ModulePath := module_decl_uses info.decl_list in
                                    load_sources_go (List.append (pending_from entry.base_dir deps) rest)
                                        (List.cons mp seen) (List.cons info visited)
                                        sources reject,
                            },
                    },
            },
    }

/// The dependency closure of `main` over supplied sources: `seeds` plus
/// `main`'s own `use` lines, then each reached module's own `use` lines,
/// deduplicated by module path. Pure -- parsing and rewriting only -- so
/// it is usable on the wasm target.
#[terminating]
pub def load_modules_from_sources (main : ModuleInfo) (seeds : List ModulePath)
    (sources : List ModuleSource) (reject : ModulePath -> Option String)
    : Result String LoadedModules :=
    match main {
        ModuleInfo.mk mp_path file_path decl_list =>
            let pending : List PendingModule :=
                pending_from (directory_of_path file_path)
                    (List.append seeds (module_decl_uses decl_list))
            in
            match load_sources_go pending List.empty List.empty sources reject {
                Result.err e => Result.err e,
                // Cycles are judged on the FINISHED graph (see
                // `load_sources_go`). The walk above stops growing in their
                // presence; this is what turns that into the error both
                // compilers must report.
                Result.ok infos =>
                    match module_cycle_from infos (module_decl_uses decl_list) {
                        Option.some message => Result.err message,
                        Option.none =>
                            let main_info : ModuleInfo := ModuleInfo.mk mp_path file_path decl_list in
                            let main_again : ModuleInfo := ModuleInfo.mk mp_path file_path decl_list in
                            Result.ok (make_loaded_modules main_info (List.cons main_again infos)),
                    },
            },
    }

/// Resolves every bare `open`/`use`-imported name inside ONE module's
/// own `decl_list` to its real, fully qualified target -- see
/// `lang.scope`'s own `OpenAlias`/`collect_open_aliases`/`resolve_open_
/// alias_decls` doc comment. Must run PER-MODULE, before `codegen.
/// emit`'s `collect_all_decls_from_modules` flattens every loaded
/// module's own decls into one global list -- collecting and applying
/// the alias table AFTER flattening (an earlier version of this fix)
/// let one module's own `use X {name}` alias shadow an unrelated LOCAL
/// variable of the same bare name in a completely different module,
/// since `resolve_open_alias_term` (like the pre-existing `resolve_
/// infix_term` it mirrors) does a blind, name-only rewrite with no
/// per-module or local-binder-shadowing awareness at all. Confirmed as
/// a real regression via the full `cli/src/main.mo` self-compile: `Reach
/// able decl_list` collapsed from 1925 to 181 the moment the (then-
/// global) pass landed, starving `resolve_class_calls_decls` of
/// instances that used to be reachable.
/// `root_aliases` -- see `resolve_open_aliases_in_modules`'s own doc
/// comment for what these are and why every module needs them merged
/// in, not just its own explicit `open`/`use` declarations. Put first
/// so a module's OWN alias (rare, but possible) shadows an ambient
/// root one of the same bare name, matching ordinary shadowing.
def resolve_open_aliases_in_module_info (known_names : List String) (root_aliases : List OpenAlias) (mi : ModuleInfo) : ModuleInfo :=
    let candidates := collect_open_aliases_s mi.decl_list in
    let own_aliases := filter_valid_open_aliases known_names candidates in
    let aliases := list_append own_aliases root_aliases in
    // Own aliases FIRST: `build_alias_map` keeps the first entry for a
    // bare name, so a module's own `use`/`open` shadows the ambient
    // prelude/init/std ones.
    let alias_names := build_alias_map aliases alias_map_empty in
    ModuleInfo.mk mi.path mi.file_path (resolve_open_alias_decls_s alias_names mi.decl_list)

#[partial]
def all_module_decl_names (modules : List ModuleInfo) : List String :=
    match modules {
        List.empty => List.empty,
        List.cons m rest =>
            list_append (List.filter_map def_name_from_decl_s m.decl_list)
                (all_module_decl_names rest),
    }

#[partial]
def find_module_by_path (modules : List ModuleInfo) (target : ModulePath) : Option ModuleInfo :=
    match modules {
        List.empty => Option.none,
        List.cons m rest =>
            match m {
                ModuleInfo.mk path _fp _decls =>
                    if modpath_eq path target then Option.some m else find_module_by_path rest target,
            },
    }

/// `prelude`/`init`/`std` are ambiently available to EVERY loaded
/// module (`direct_deps_with_prelude`, above) -- a bare name any of
/// them brings into scope via their OWN `open`/`use` (e.g. `init/
/// prelude.mo`'s `open Bool {and, false, not, or, true}`) is callable
/// bare from ANY file, without that file writing its own `open`/`use`
/// for it, exactly the way the type checker's own shared `ScopeData`
/// already treats it. `resolve_open_aliases_in_module_info`'s per-
/// module scoping is otherwise correct (and necessary -- see its own
/// history) for an ORDINARY file's `use X {name}`, but was too narrow
/// for these three: confirmed live as the `llc` frontier immediately
/// following the previous commit's parser-truncation fix -- `undefined
/// value '@not'` (`Bool.not`, `init/prelude.mo`), called bare
/// throughout the corpus by files with no `open`/`use` of their own
/// naming it, exactly like the `println`/`file_exists`-style natives
/// were for `IO`.
#[partial]
def collect_root_aliases (modules : List ModuleInfo) (known_names : List String) : List OpenAlias :=
    collect_root_aliases_go modules [prelude_module_path, init_module_path, std_module_path] known_names

#[partial]
def collect_root_aliases_go (modules : List ModuleInfo) (roots : List ModulePath) (known_names : List String) : List OpenAlias :=
    match roots {
        List.empty => List.empty,
        List.cons r rest =>
            let this_root_aliases :=
                match find_module_by_path modules r {
                    Option.some mi =>
                        filter_valid_open_aliases known_names (collect_open_aliases_s mi.decl_list),
                    Option.none => List.empty,
                } in
            list_append this_root_aliases (collect_root_aliases_go modules rest known_names),
    }

/// `resolve_open_aliases_in_module_info` applied to every loaded
/// module -- the actual entry point `codegen.emit`/`codegen.
/// test_driver` call, on `get_loaded_all`'s own `List ModuleInfo`,
/// BEFORE `collect_all_decls_from_modules` flattens it. `known_names`
/// (every real def name across the WHOLE loaded program) is computed
/// once here and threaded to every module's own alias validation --
/// see `filter_valid_open_aliases`'s own doc comment for why this
/// validation step is required at all. `root_aliases` (see its own doc
/// comment) is ALSO computed once and merged into every module's own
/// alias list, not just prelude/init/std's own.
pub def resolve_open_aliases_in_modules (modules : List ModuleInfo) : List ModuleInfo :=
    let known_names := all_module_decl_names modules in
    let root_aliases := collect_root_aliases modules known_names in
    resolve_open_aliases_in_modules_go known_names root_aliases modules

#[partial]
def resolve_open_aliases_in_modules_go (known_names : List String)
    (root_aliases : List OpenAlias) (modules : List ModuleInfo) : List ModuleInfo :=
    match modules {
        List.empty => List.empty,
        List.cons m rest =>
            List.cons (resolve_open_aliases_in_module_info known_names root_aliases m)
                (resolve_open_aliases_in_modules_go known_names root_aliases rest),
    }

/// `def_name_from_decl`'s surface twin: the module's own top-level def
/// names, which is what `filter_valid_open_aliases` validates against.
def def_name_from_decl_s (d : DeclS) : Option String :=
    match d {
        DeclS.def_ds dd => Option.some (show_name_path dd.name),
        _ => Option.none,
    }

/// `lib` names the mote a file belongs to, the way Rust's `crate::` names
/// its crate: inside `codegen`, `use lib.emit` IS `codegen.emit`.
///
/// Rewritten to the canonical mote-qualified path here, at load time, and
/// not resolved as a file path directly -- because a module path is also a
/// module's IDENTITY. Left as `lib.emit` it would be a second module
/// distinct from the same file loaded under its real name, scope would hold
/// both, and the backend would emit `lib.emit::f` symbols.
///
/// Reads no manifest unless a `lib` use is actually present, so files
/// without one cost nothing.
#[partial]
def resolve_lib_alias_decls (base_dir : Path) (decls : List Decl) : IO (List Decl) := do {
    if has_lib_use decls
    then do {
        // The inline `#![mote { ... }]` first, exactly as `mote_of_module`
        // orders it: a file that declares its own mote IS a mote, and `lib`
        // must name it the same way it names one shipping a `mote.toml`.
        // (`mote_attr_position` has not been validated yet at this point in
        // the load, so a MISPLACED annotation is read here too -- it is
        // then reported by `validate_mote_attr` on the same load, which is
        // why reading it early cannot hide the error.)
        match inline_mote_of_decls base_dir decls {
            Option.some m => return (rewrite_lib_uses m.name decls),
            Option.none => do {
                let mote <- Mote.discover base_dir;
                match mote {
                    Option.some m => return (rewrite_lib_uses m.name decls),
                    // Outside any mote (script mode): `lib` names nothing,
                    // and the use is left alone to fail as an ordinary
                    // missing module.
                    Option.none => return decls
                }
            }
        }
    }
    else return decls
}

/// `resolve_lib_alias_decls` for a main module named by `file_path`: the
/// loading directory is derived here. The disk loader runs the rewrite
/// internally for its target module; a caller whose main module never
/// touches the disk loader (the REPL's session) needs it directly.
pub def rewrite_lib_aliases_of (file_path : String) (decls : List Decl) : IO (List Decl) :=
    resolve_lib_alias_decls (directory_of_path (Path.unsafe file_path)) decls

/// `rewrite_lib_aliases_of`'s surface twin (the REPL session's path, which
/// parses its own buffer and never embeds).
pub def rewrite_lib_aliases_of_s (file_path : String) (decls : List DeclS) : IO (List DeclS) :=
    resolve_lib_alias_decls_s (directory_of_path (Path.unsafe file_path)) decls

def has_lib_use (decls : List Decl) : Bool :=
    match decls {
        List.empty => false,
        List.cons d rest =>
            match d {
                Decl.use_d path _ _ =>
                    if is_lib_alias path then true else has_lib_use rest,
                _ => has_lib_use rest
            }
    }

def has_lib_use_s (decls : List DeclS) : Bool :=
    match decls {
        List.empty => false,
        List.cons d rest =>
            match d {
                DeclS.use_ds path _ _ =>
                    if is_lib_alias path then true else has_lib_use_s rest,
                _ => has_lib_use_s rest
            }
    }

def is_lib_alias (mp : ModulePath) : Bool :=
    match mp {
        ModulePath.mk ids =>
            match ids {
                List.empty => false,
                List.cons hd _ => String.beq (identifier_to_string hd) "lib"
            }
    }

pub def rewrite_lib_uses (mote : String) (decls : List Decl) : List Decl :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            List.cons (rewrite_lib_use_decl mote d) (rewrite_lib_uses mote rest)
    }

def rewrite_lib_use_decl (mote : String) (d : Decl) : Decl :=
    match d {
        Decl.use_d path filter public =>
            Decl.use_d (lib_alias_path mote path) filter public,
        _ => d
    }

pub def rewrite_lib_uses_s (mote : String) (decls : List DeclS) : List DeclS :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            List.cons (rewrite_lib_use_decl_s mote d) (rewrite_lib_uses_s mote rest)
    }

def rewrite_lib_use_decl_s (mote : String) (d : DeclS) : DeclS :=
    match d {
        DeclS.use_ds path filter public =>
            DeclS.use_ds (lib_alias_path mote path) filter public,
        _ => d
    }

/// `lib.a.b` -> `<mote>.a.b`; a bare `lib` -> `<mote>`, which resolves to
/// that mote's `src/lib.mo` like any other one-segment mote reference.
def lib_alias_path (mote : String) (mp : ModulePath) : ModulePath :=
    match mp {
        ModulePath.mk ids =>
            match ids {
                List.empty => mp,
                List.cons hd rest =>
                    if String.beq (identifier_to_string hd) "lib"
                    then ModulePath.mk (List.cons (Identifier.id mote) rest)
                    else mp
            }
    }

/// `resolve_lib_alias_decls` over the surface tree: the load path's own
/// rewrite, before the embed.
def resolve_lib_alias_decls_s (base_dir : Path) (decls : List DeclS) : IO (List DeclS) := do {
    if has_lib_use_s decls
    then do {
        match inline_mote_of_decls_s base_dir decls {
            Option.some m => return (rewrite_lib_uses_s m.name decls),
            Option.none => do {
                let mote <- Mote.discover base_dir;
                match mote {
                    Option.some m => return (rewrite_lib_uses_s m.name decls),
                    Option.none => return decls
                }
            }
        }
    }
    else return decls
}

def resolve_lib_alias_decls_opt_s (base_dir : Path) (decls : Option (List DeclS)) : IO (Option (List DeclS)) := do {
    match decls {
        Option.none => return Option.none,
        Option.some dl => do {
            let rewritten : List DeclS <- resolve_lib_alias_decls_s base_dir dl;
            return (Option.some rewritten)
        }
    }
}

/// The String-shaped public entry: a CLI/LSP caller names a directory as
/// text; the loader below threads it as a `Path`.
#[partial]
pub def load_module_with_info (base_dir : String) (mp : ModulePath) : IO (Option ModuleInfo) :=
    load_module_with_info_at (base_dir_path base_dir) mp

#[partial]
def load_module_with_info_at (base_dir : Path) (mp : ModulePath) : IO (Option ModuleInfo) {
    let resolved_path_opt <- resolve_module_file base_dir mp;
    match resolved_path_opt {
        Option.none => do { return Option.none },
        Option.some file_path => do {
            // The resolved path is what gets READ and what gets recorded --
            // `load_module_decls_at`, not `load_module_decls`, the latter
            // resolving a second time from this file's own directory and
            // free to disagree with the first answer. See that function's
            // own note for the `prelude`-inside-a-mote defect this caused.
            let actual_base_dir : Path := directory_of_path file_path;
            let raw_decls : Option (List DeclS) <- load_module_decls_at file_path mp;
            let decl_list <- resolve_lib_alias_decls_opt_s actual_base_dir raw_decls;
            match decl_list {
                Option.some decl_list => do {
                    // Bound with an explicit annotation rather than written
                    // inline as `Option.some { path := ..., ... }`: a bare
                    // struct literal passed straight as a constructor ARGUMENT
                    // has no concrete expected type at that point, and the
                    // checker does not reliably desugar it to a real
                    // constructor there (AGENTS.md's "known pitfall when
                    // applying rule 1"). Under the REFERENCE interpreter the
                    // inline form happens to work; through the SELF-HOSTED
                    // codegen it silently compiled to a value whose fields were
                    // read at the wrong offsets, so `file_path` came back as a
                    // small integer that `String.length` then dereferenced as a
                    // `char*` -- a SIGSEGV in `__strlen_avx2` on the very first
                    // module load, which is every `check`/`compile` this
                    // compiler runs on itself.
                    let info : ModuleInfo := ModuleInfo.mk mp file_path decl_list;
                    return (Option.some info)
                },
                Option.none => do { return Option.none }
            }
        }
    }
}

/// `load_module_with_info`, but the target module's DECLS come from
/// `source` rather than from disk -- the language server's path, so an
/// editor buffer is checked without being written out first.
///
/// The path is still resolved from `base_dir`/`mp`, so the returned
/// `ModuleInfo.file_path` is the real file, and a URI naming no workspace
/// module still fails here. Deliberate: it keeps the dependency WALK
/// (`collect_dep_module_infos`) reading real files, so only the single
/// module under the cursor comes from memory.
///
/// Both of `load_module_with_info`'s traps are preserved, and they are
/// load-bearing: `load_module_decls_of_text` carries the truncation gate,
/// and `resolve_lib_alias_decls_opt` is what makes a `use lib::x` inside
/// the buffer resolve. Dropping either surfaces much later as a wall of
/// `unknown variable`, never as the real cause.
#[partial]
def load_module_with_info_from_source (base_dir : Path) (mp : ModulePath) (source : String) : IO (Option ModuleInfo) {
    let resolved_path_opt <- resolve_module_file base_dir mp;
    match resolved_path_opt {
        Option.none => do { return Option.none },
        Option.some file_path => do {
            let actual_base_dir : Path := directory_of_path file_path;
            let raw_decls : Option (List DeclS) <- load_module_decls_of_text file_path mp source;
            let decl_list <- resolve_lib_alias_decls_opt_s actual_base_dir raw_decls;
            match decl_list {
                Option.some decl_list => do {
                    let info : ModuleInfo := ModuleInfo.mk mp file_path decl_list;
                    return (Option.some info)
                },
                Option.none => do { return Option.none }
            }
        }
    }
}

/// Pick the target module's loader: the disk one normally, the buffer one
/// when the caller supplied source. The branch lives here, in one place,
/// so the dependency walk and both `_go` bodies below stay untouched.
#[partial]
def load_target_module (base_dir : Path) (mp : ModulePath) (source : Option String) : IO (Option ModuleInfo) :=
    match source {
        Option.none => load_module_with_info_at base_dir mp,
        Option.some src => load_module_with_info_from_source base_dir mp src,
    }

// --- Declared-dependency enforcement (package-system.md 5d) ---------
//
// A mote may only use motes it declared. Checked as ONE pass over the
// already-loaded set rather than inside `resolve_module_file`, for two
// reasons: a manifest is then read once per MODULE instead of once per
// `use` line, and a pass returns real errors where the resolver can only
// return `Option.none` and let the failure resurface later as an unknown
// variable.
//
// Scope of the check: a `use` whose first segment names a mote sitting at
// the working directory -- which is every mote in this workspace. A mote
// found some other way (`motes/demo`, reached through its own manifest)
// is not flagged; enforcing those needs the full mote table with each
// dependency's declared PATH, not just its name.

/// The ambient trio, which every file may use without declaring anything:
/// `prelude` is the language's own, and `init`/`std` are re-export hubs
/// seeded into every file's closure by the loader itself.
def is_ambient_mote (name : String) : Bool :=
    if String.beq name "prelude" then true
    else if String.beq name "init" then true
    else String.beq name "std"

/// The directory a mote called `name` was FOUND in, working-directory-
/// relative, or `none` when no mote goes by that name. All three places one
/// can live are probed, because all three are real layouts a manifest can
/// point at:
///
///   * beside the working directory under its own name
///     (`mote_relative_file`'s convention, which is how every top-level mote
///     here resolves) -> `foo`;
///   * one level down under `motes/` (`motes_src_paths`' convention, which
///     is how `use example::greet` reaches `motes/example/src/greet.mo`)
///     -> `motes/foo`;
///   * one level UP, the sibling convention this repo's own manifests use
///     (`std/mote.toml`'s `path = "../init"`) -> `../foo`. Probed last
///     because it is the only one of the three whose answer is not already
///     under the working directory.
///
/// Each of the three exists because a layout exists that needs it, and the
/// third was found the way the first two were: by running `monad check` in a
/// nested mote at `nest/greet` whose dependency sits at `nest/foo` and
/// watching the hint not fire at all -- the message fell back to the
/// unnamed `unresolved module` and said nothing about a missing declaration.
/// `scripts/check-external-mote.sh`'s configuration 6 is that layout, kept.
///
/// Missing the `motes/` probe is not cosmetic either: it is exactly the case
/// where a `use` on a `motes/*` mote would go UNREPORTED when its
/// `deps := [...]` entry is deleted, because the head would look like a
/// plain module name.
///
/// Answers with the DIRECTORY rather than a `Bool`, and the caller is why:
/// the undeclared-dependency hint has to name a path the user can paste
/// into their manifest, and the only path that is certainly right is one
/// derived from where the mote actually is. A `Bool` here is what made that
/// hint hardcode `../<name>`, which is right for the sibling layout and
/// wrong for the flat one (where the manifest value is `foo`) -- both cases
/// are asserted end to end in that same configuration, and both are rows
/// over `undeclared_mote_error` below.
#[partial]
def mote_named_at (name : String) : IO (Option String) := do {
    let direct <- file_exists (Path.path (String.concat name "/mote.toml"));
    if direct then return (Option.some name)
    else do {
        let nested : String := String.concat "motes/" name;
        let nested_exists <- file_exists (Path.path (String.concat nested "/mote.toml"));
        if nested_exists then return (Option.some nested)
        else do {
            let sibling : String := String.concat "../" name;
            let sibling_exists <- file_exists (Path.path (String.concat sibling "/mote.toml"));
            if sibling_exists then return (Option.some sibling) else return Option.none
        }
    }
}

/// Does this machine's toolchain root PROVIDE a mote called `name`?
///
/// A fourth category beside the ambient trio, the declared dependencies and
/// the motes visible from the working directory -- and the one that matters
/// for a mote in its own repository, which has no checkout and may declare
/// nothing. Resolution does not need a declaration for these (the toolchain
/// tier of `resolve_installed_or_manifest` answers by NAME, which is what
/// `use std::map` in an external repo relies on), so the declared-dependency
/// gate must not demand one either: its hint says `path = "../<name>"`,
/// and a path pointing INTO the toolchain is precisely the dependency this
/// whole route exists to remove.
///
/// Not folded into `is_ambient_mote`: that predicate is about the
/// LANGUAGE's own trio, which is fixed and name-matched. This one is about
/// one machine's install and is answered by the filesystem.
///
/// Split as a pure decision over the root, then the env read, for the same
/// reason `Mote.toolchain_candidates` is: there is no `set_env` native, so
/// only the half that does not read the environment can be rowed in-process.
def installed_mote_at (root : Option String) (name : String) : IO Bool := do {
    let found <- toolchain_first_existing root [name, "mote.toml"];
    match found {
        Option.some _ => return true,
        Option.none => return false
    }
}

def is_installed_mote (name : String) : IO Bool := do {
    let root <- Mote.toolchain_root;
    installed_mote_at root name
}

#[partial]
def validate_declared_deps (infos : List ModuleInfo) : IO (List String) :=
    match infos {
        List.empty => do { return List.empty },
        List.cons info rest => do {
            let here : List String <- validate_module_deps info;
            // Names before the mote half's own reports, for the same reason
            // `validate_module_deps` puts spellings before declaredness: a
            // brace entry that cannot bind is the more fundamental fix, and
            // `gate_declared_deps` reports only the first error it is handed.
            let names : List String := validate_use_names infos info;
            let later : List String <- validate_declared_deps rest;
            return (List.append names (List.append here later))
        }
    }

// ─── The inline `#![mote { ... }]` annotation ────────────────────────
//
// A file outside any mote can declare its own inline instead of shipping a
// `mote.toml`: `#![mote { name := "structs", deps := [init, std] }]`. That
// is what takes `examples/` out of script mode -- before it, `Mote.discover`
// returned `none` for a directory with no `mote.toml`, so an example file
// validated nothing at all.

/// Does this declaration carry the file-level mote attribute?
def is_mote_attr_decl (d : Decl) : Bool :=
    match d { Decl.mote_d _ => true, _ => false }

def is_mote_attr_decl_s (d : DeclS) : Bool :=
    match d { DeclS.mote_ds _ => true, _ => false }

#[partial]
def has_mote_attr (decl_list : List Decl) : Bool :=
    match decl_list {
        List.empty => false,
        List.cons d rest =>
            if is_mote_attr_decl d then true else has_mote_attr rest
    }

#[partial]
def has_mote_attr_s (decl_list : List DeclS) : Bool :=
    match decl_list {
        List.empty => false,
        List.cons d rest =>
            if is_mote_attr_decl_s d then true else has_mote_attr_s rest
    }

/// The inline mote a module declares, if its FIRST declaration is a
/// `#![mote { ... }]`. `none` otherwise -- including when the attribute is
/// present but misplaced, which `validate_mote_attr_position` reports
/// separately rather than letting a misplaced attribute half-work (deps
/// enforced, position not).
def inline_mote_of_decls (dir : Path) (decl_list : List Decl) : Option MoteManifest :=
    match decl_list {
        List.empty => Option.none,
        List.cons first _rest =>
            match first {
                Decl.mote_d attr => Mote.manifest_of_attr dir attr,
                _ => Option.none
            }
    }

def inline_mote_of_decls_s (dir : Path) (decl_list : List DeclS) : Option MoteManifest :=
    match decl_list {
        List.empty => Option.none,
        List.cons first _rest =>
            match first {
                DeclS.mote_ds attr => Mote.manifest_of_attr dir attr,
                _ => Option.none
            }
    }

/// The mote a module belongs to: an inline `#![mote { ... }]` attribute
/// wins when present, otherwise the enclosing `mote.toml`.
def mote_of_module (info : ModuleInfo) : IO (Option MoteManifest) := do {
    match module_inline_mote (Path.directory info.file_path) info.decl_list {
        Option.some m => return (Option.some m),
        Option.none => Mote.discover (Path.directory info.file_path)
    }
}

/// Refuse ownership mode for a loaded closure that still contains an
/// `[affine] mode = "warn"` mote.
///
/// Ownership drop glue is only sound on code the CHECKER accepts under the
/// error-mode rule (`plans/bootstrapping/ownership-regions-memory.md` O0):
/// a warn-mode mote has known affine violations the ownership analysis
/// would have to guess about. The check lives here, beside the module set,
/// because the CLI and the codegen test driver both have a `LoadedModules`
/// in hand and reading manifests is IO. `MONAD_OWNERSHIP` unset, empty or
/// `"0"` is off; any other value is on.
pub def ownership_refusal_of_loaded (loaded : LoadedModules) : IO (Option String) := do {
    let env <- IO.get_env "MONAD_OWNERSHIP";
    let on : Bool := match env {
        Option.none => false,
        Option.some raw =>
            let t : String := String.trim raw in
            Bool.not (String.is_empty t) && Bool.not (String.beq t "0"),
    };
    if on then do {
        let r <- ownership_refusal_go (get_loaded_all loaded) List.empty;
        return r
    } else do {
        return Option.none
    }
}

#[partial]
def ownership_refusal_go (mods : List ModuleInfo) (seen : List String) : IO (Option String) := do {
    match mods {
        List.empty => return Option.none,
        List.cons info rest => do {
            let dir : String := path_directory info.file_path;
            if List.contains_by (fn a b => String.beq a b) dir seen then do {
                let r <- ownership_refusal_go rest seen;
                return r
            } else do {
                let mode <- Mote.affine_mode_of_path info.file_path;
                match mode {
                    AffineMode.affine_warn =>
                        return (Option.some (String.concat "error: " (String.concat dir " is [affine] mode = \"warn\"; an ownership build requires error mode"))),
                    AffineMode.affine_error => do {
                        let r <- ownership_refusal_go rest (List.cons dir seen);
                        return r
                    },
                }
            }
        },
    }
}

/// The file-level `#![mote { ... }]` is valid ONLY as the first declaration
/// of a file.
///
/// The PARSER deliberately accepts it anywhere (`lang/src/parser.mo`'s
/// `mote_attr_parser`): `decls_try` silently truncates on a parse failure --
/// every declaration from the failure to EOF is discarded with no diagnostic
/// at all (`decls_try`'s own KNOWN GAP comment) -- so rejecting a misplaced
/// attribute there would report far less than it broke. The diagnostic
/// therefore belongs here, on the lowered decl list, where every surrounding
/// declaration is still present.
///
/// At most one error, matching `gate_declared_deps`'s one-message
/// convention: the first misplaced attribute is the one to fix.
def validate_mote_attr_position (info : ModuleInfo) : List String :=
    match module_decl_first_mote_attr info.decl_list {
        Option.some _ => List.empty,
        Option.none =>
            if module_decl_has_mote_attr info.decl_list
            then [misplaced_mote_attr_error (Path.to_string info.file_path)]
            else List.empty
    }

def misplaced_mote_attr_error (file : String) : String :=
    String.concat "error: `#![mote { ... }]` must be the first declaration in " (String.concat file
        (String.concat "\n  it is a FILE-level annotation, so any declaration above it puts it in the wrong place"
            "\n  hint: move it to the very top of the file, above every declaration"))

/// Keys of an `#![mote { ... }]` that no reader consumes. Only the FIRST
/// declaration is inspected, matching `validate_mote_attr_position`: a
/// misplaced attribute gets the position error, not a pile of key errors
/// about an annotation that does not work at all.
def validate_mote_attr_keys (info : ModuleInfo) : List String :=
    match module_decl_first_mote_attr info.decl_list {
        Option.some attr => Mote.mote_attr_unknown_keys attr,
        Option.none => List.empty
    }

/// Both halves of the inline attribute's own validation, empty when the file
/// has no inline attribute.
def validate_mote_attr (info : ModuleInfo) : List String :=
    List.append (validate_mote_attr_position info) (validate_mote_attr_keys info)

#[partial]
def validate_module_deps (info : ModuleInfo) : IO (List String) := do {
    match validate_mote_attr info {
        List.cons e _ => return [e],
        List.empty => do {
            let uses : List ModulePath := module_decl_uses info.decl_list;
            let mote <- mote_of_module info;
            // Checked for EVERY file, script mode included: a one-off has no
            // manifest to declare a mote in, so a bare `use io` is both most
            // likely there and least visible. `gate_declared_deps` reports
            // only the first error, and a re-spelled `use` is the more
            // fundamental fix, so the spellings come first.
            let spellings <- check_use_spellings mote info uses;
            match mote {
                // Script mode -- a file outside any mote and with no inline
                // annotation (a one-off). Nothing declared anything, so
                // nothing is undeclared.
                Option.none => return spellings,
                Option.some m => do {
                    let declared <- check_uses_declared m info uses;
                    return (List.append spellings declared)
                }
            }
        }
    }
}

#[partial]
def check_uses_declared (m : MoteManifest) (info : ModuleInfo) (uses : List ModulePath) : IO (List String) :=
    match uses {
        List.empty => do { return List.empty },
        List.cons u rest => do {
            let here : List String <- check_one_use_declared m info u;
            let later : List String <- check_uses_declared m info rest;
            return (List.append here later)
        }
    }

#[partial]
def check_one_use_declared (m : MoteManifest) (info : ModuleInfo) (u : ModulePath) : IO (List String) := do {
    match use_head_mote u {
        // A one-segment path is a module name, not a mote reference.
        Option.none => return List.empty,
        Option.some head =>
            if is_ambient_mote head then return List.empty
            // Declared -- but an entry the manifest could not read as a
            // source (`path` and `git` together, two pins, ...) is reported
            // HERE, where a `use` first depends on it, rather than resolving
            // against whatever half of the entry happened to win.
            else if MoteManifest.declares m head then return (MoteManifest.dep_errors_for m head)
            else do {
                // ...nor about a mote the toolchain provides: the install
                // pins it, resolution finds it by name, and the hint below
                // would ask for a `path` into the install.
                let installed <- is_installed_mote head;
                if installed then return List.empty
                else do {
                    // Only complain about names that really are motes -- a
                    // head segment naming nothing is an ordinary
                    // module-not-found, reported where it happens. The
                    // WHERE is carried into the message: it is the one
                    // thing that turns the hint's path into the right
                    // path (see `dep_path_hint`).
                    let found <- mote_named_at head;
                    match found {
                        Option.none => return List.empty,
                        Option.some found_dir => return [undeclared_mote_error m info u head found_dir]
                    }
                }
            }
    }
}

/// The first segment of a multi-segment use path -- the only position a
/// mote name can occupy.
def use_head_mote (u : ModulePath) : Option String :=
    match u {
        ModulePath.mk ids =>
            match ids {
                List.empty => Option.none,
                List.cons hd rest =>
                    match rest {
                        List.empty => Option.none,
                        List.cons _ _ => Option.some (identifier_to_string hd)
                    }
            }
    }

// ─── A `use` brace list must name declarations that exist ────────────
//
// `use M {n}` binds `n` only when `M` declares a top-level name that IS
// `n`, matched against the declaration's own SPELLED name. A dotted def is
// declared as one identifier holding a dot (`pub def List.length`), so the
// brace item names the same spelling (`{List.length}`, via
// `use_brace_item_name_dotted`, `lang/parser.mo`) and the bare tail
// `{length}` names nothing. Nothing used to say so: the entry was a silent
// no-op whose failure surfaced later as `unknown variable` at the CALL
// site, if at all.
//
// Checked at load, where the whole `List ModuleInfo` is already in hand:
// the target module is parsed, so this needs no extra I/O and no second
// parse. `{*}` and `{}` are deliberately unchanged -- this is a
// resolution rule, not import-list minimalism.

#[partial]
def validate_use_names (infos : List ModuleInfo) (info : ModuleInfo) : List String :=
    check_use_filters infos info (module_decl_use_filters info.decl_list)

#[partial]
def check_use_filters (infos : List ModuleInfo) (info : ModuleInfo) (uses : List (Pair ModulePath UseFilter)) : List String :=
    match uses {
        List.empty => List.empty,
        List.cons u rest =>
            match u {
                Pair.pair path filter =>
                    list_append (check_one_use_filter infos info path filter) (check_use_filters infos info rest)
            }
    }

def check_one_use_filter (infos : List ModuleInfo) (info : ModuleInfo) (path : ModulePath) (filter : UseFilter) : List String :=
    match filter {
        // Bare `use M` (deprecated, and never named anything) and an
        // explicit empty list both import no names.
        UseFilter.use_bare => List.empty,
        UseFilter.use_items items =>
            match find_module_by_path infos path {
                // A path that resolves to no LOADED module is an ordinary
                // module-not-found (or a `lib::`-aliased path, which the
                // alias pass rewrites later); the loader reports that, and
                // guessing here would report it twice.
                Option.none => List.empty,
                Option.some target =>
                    check_use_items infos info path (module_decl_names target.decl_list) items
            }
    }

#[partial]
def check_use_items (infos : List ModuleInfo) (info : ModuleInfo) (path : ModulePath) (names : List String) (items : List UseItem) : List String :=
    match items {
        List.empty => List.empty,
        List.cons item rest =>
            list_append (check_one_use_item infos info path names item) (check_use_items infos info path names rest)
    }

#[partial]
def check_one_use_item (infos : List ModuleInfo) (info : ModuleInfo) (path : ModulePath) (names : List String) (item : UseItem) : List String :=
    match item {
        UseItem.use_name n => check_one_use_name info path names n,
        // The name half is what has to exist; the alias is the caller's
        // own choice of spelling and is never checked against `M`.
        UseItem.use_rename n _alias => check_one_use_name info path names n,
        UseItem.use_glob => List.empty,
        UseItem.use_sub n sub => check_use_sub infos info path n sub,
        UseItem.use_sub_rename n _alias sub => check_use_sub infos info path n sub
    }

/// `use foo { bar { baz } }`: the sub-list is checked against the module
/// at the EXTENDED path, not against `foo`.
#[partial]
def check_use_sub (infos : List ModuleInfo) (info : ModuleInfo) (path : ModulePath) (n : Identifier) (items : List UseItem) : List String :=
    let sub_path : ModulePath := use_sub_path path n in
    match find_module_by_path infos sub_path {
        Option.none => List.empty,
        Option.some target =>
            check_use_items infos info sub_path (module_decl_names target.decl_list) items
    }

/// `lang/scope.mo`'s `path_extend`, which is not exported -- a
/// `ModulePath` plus one segment, the path a `use_sub` item addresses.
def use_sub_path (path : ModulePath) (n : Identifier) : ModulePath :=
    match path {
        ModulePath.mk ids => ModulePath.mk (list_append ids (List.cons n List.empty))
    }

def check_one_use_name (info : ModuleInfo) (path : ModulePath) (names : List String) (n : Identifier) : List String :=
    let name : String := identifier_to_string n in
    if List.contains_by String.beq name names
    then List.empty
    else List.cons (unknown_use_name_error info path name (dotted_spelling_of names name)) List.empty

/// The declared name `n` is the TAIL of, if the module declares one --
/// `length` is the tail of `List.length`. This is what turns the error
/// every dotted import produces into one that names the spelling the user
/// actually wanted, rather than only saying that what they wrote is wrong.
#[partial]
def dotted_spelling_of (names : List String) (n : String) : Option String :=
    match names {
        List.empty => Option.none,
        List.cons x rest =>
            if String.beq (tail_after_last_dot x) n then Option.some x else dotted_spelling_of rest n
    }

/// Everything after the LAST `.`, or `""` when there is none.
/// `String.find_last` reports a BYTE index (the unit `String.drop` wants);
/// identifiers and def names are short, and this only runs on the error
/// path, so no separate character index is needed.
def tail_after_last_dot (s : String) : String :=
    let last : I64 := String.find_last s "." in
    if I64.lt last 0 then "" else String.drop (I64.add last 1) s

def unknown_use_name_error (info : ModuleInfo) (path : ModulePath) (n : String) (dotted : Option String) : String :=
    let p : String := module_path_to_string_colon path in
    String.concat_all [
        "error: `", p, "` declares no `", n, "`\n",
        "  `use ", p, " {", n, "}` in ", Path.to_string info.file_path, "\n",
        use_name_hint p n dotted
    ]

/// The advice half of the message above. A brace item is matched against a
/// declaration's full spelled name, so the fix for a bare tail is to write
/// the dotted spelling (`List.length`), and the fix for a name the module
/// declares nowhere is to keep the module loaded with `{}` and reach the
/// name qualified. `use_name_hint`'s Rust twin in
/// `rust/core/src/term/module.rs` says the same thing in the same words -- CI
/// runs both over the corpus.
def use_name_hint (p : String) (n : String) (dotted : Option String) : String :=
    match dotted {
        Option.some d => String.concat_all [
            "  hint: `", d, "` is declared there — a brace item is matched against a declaration's full spelled name, not its last segment\n",
            "  hint: write `use ", p, " {", d, "}`\n"
        ],
        Option.none => String.concat_all [
            "  hint: a brace item names a top-level declaration exactly; nothing in `", p, "` is declared as `", n, "`\n",
            "  hint: if the module is needed only for its qualified names, write `use ", p, " {}`\n"
        ]
    }

// ─── A `use` must name a mote, or `lib` ──────────────────────────────
//
// A `use` path's first segment names a MOTE -- `init`, `std`, `runtime`,
// any `motes/*` -- or the reserved alias `lib`, which is the importing
// mote's own. Nothing else. A bare `use io` is a path relative to the
// importing FILE, so which module it names depends on where that file
// sits: `init/src/io.mo` and `std/src/io.mo` are spelled the same bare
// way, and a file in `std/src/` resolves the second while the Rust host
// resolves the first. Outside this checkout the bare form resolves
// nothing at all, every candidate tier being a working-directory literal.

/// The segments of a `use` path, as plain strings.
def use_segment_names (u : ModulePath) : List String :=
    match u { ModulePath.mk ids => List.map identifier_to_string ids }

/// Whether a `use` path names the ambient prelude -- bare `prelude`, or
/// `init::prelude`, its one other spelling.
///
/// The prelude is seeded into EVERY file's closure by the loader, so an
/// import of it is redundant by construction. It is also the one module
/// whose NAME is not its FILE name, so an explicit path to it is a second
/// way to name `init/src/prelude.mo`.
def use_names_ambient_prelude (u : ModulePath) : Bool :=
    match use_segment_names u {
        List.empty => false,
        List.cons hd rest =>
            match rest {
                List.empty => String.beq hd "prelude",
                List.cons hd2 rest2 =>
                    match rest2 {
                        List.empty => String.beq hd "init" && String.beq hd2 "prelude",
                        List.cons _ _ => false
                    }
            }
    }

/// Whether a bare name is a MOTE -- the only thing a one-segment `use` may
/// name, besides `lib`.
///
/// Probed, not looked up: no side keeps a registry of mote names, and
/// neither needs one. `MoteManifest.declares` answers for the file's own
/// mote and its declared dependencies; `mote_named_at` and
/// `is_installed_mote` ask the filesystem the way resolution itself does.
/// The Rust host asks the manifest half of the same question
/// (`validate_use_qualification`, rust/core/src/term/module.rs) so the two
/// compilers cannot drift on what a source means.
#[partial]
def head_names_mote (m : Option MoteManifest) (head : String) : IO Bool := do {
    if head_names_mote_declared m head then return true
    else do {
        let installed <- is_installed_mote head;
        if installed then return true
        else do {
            let found <- mote_named_at head;
            match found { Option.none => return false, Option.some _ => return true }
        }
    }
}

/// The manifest half of `head_names_mote`, split out because `#[test]` defs
/// are pure and cannot touch the filesystem -- the same split, for the same
/// reason, as `installed_mote_at` / `is_installed_mote`.
def head_names_mote_declared (m : Option MoteManifest) (head : String) : Bool :=
    if is_ambient_mote head then true
    else match m {
        Option.none => false,
        Option.some man => MoteManifest.declares man head
    }

#[partial]
def check_use_spellings (m : Option MoteManifest) (info : ModuleInfo) (uses : List ModulePath) : IO (List String) :=
    match uses {
        List.empty => do { return List.empty },
        List.cons u rest => do {
            let here <- check_one_use_spelling m info u;
            let later <- check_use_spellings m info rest;
            return (List.append here later)
        }
    }

#[partial]
def check_one_use_spelling (m : Option MoteManifest) (info : ModuleInfo) (u : ModulePath) : IO (List String) := do {
    if use_names_ambient_prelude u then return [prelude_import_error info u]
    else match use_segment_names u {
        List.empty => return List.empty,
        List.cons head rest =>
            match rest {
                // More than one segment: the head is a mote reference, which
                // `check_one_use_declared` already validates.
                List.cons _ _ => return List.empty,
                List.empty => do {
                    if String.beq head "lib" then return List.empty
                    else do {
                        let known <- head_names_mote m head;
                        if known then return List.empty
                        else do {
                            let owner <- bare_use_owner (Path.to_string info.file_path) head;
                            return [bare_use_error info u owner]
                        }
                    }
                }
            }
    }
}

/// The mote that owns the module a bare name resolves to, so the hint can
/// name the line to write rather than describe the rule.
///
/// Probed with resolution's own precedence: the importing file's directory
/// first (`resolve_module_file`'s `relative_path` tier), then the working
/// directory's `init`/`std`/`lang`. `none` when no candidate exists at all
/// -- the bare name resolves nowhere, and a generic hint is better than an
/// invented owner.
#[partial]
def bare_use_owner (importer : String) (head : String) : IO (Option String) := do {
    let beside : String := raw_path_join (extract_directory importer) (String.concat head ".mo");
    let here <- IO.file_exists (Path.path beside);
    if here then owning_mote_name beside
    else bare_use_owner_cwd head
}

#[partial]
def bare_use_owner_cwd (head : String) : IO (Option String) := do {
    let f : String := String.concat head ".mo";
    let i <- IO.file_exists (Path.path (raw_path_join "init/src" f));
    if i then return (Option.some "init")
    else do {
        let s <- IO.file_exists (Path.path (raw_path_join "std/src" f));
        if s then return (Option.some "std")
        else do {
            let l <- IO.file_exists (Path.path (raw_path_join "lang/src" f));
            if l then return (Option.some "lang")
            else return Option.none
        }
    }
}

#[partial]
def owning_mote_name (file : String) : IO (Option String) := do {
    let m <- Mote.discover (base_dir_path (extract_directory file));
    match m {
        Option.none => return Option.none,
        Option.some man => return (Option.some man.name)
    }
}

/// The message for a one-segment `use` that names a module rather than a
/// mote.
def bare_use_error (info : ModuleInfo) (u : ModulePath) (owner : Option String) : String :=
    String.concat_all [
        "error: `use ", module_path_to_string_colon u, "` does not name a mote\n",
        "  `use ", module_path_to_string_colon u, "` in ", Path.to_string info.file_path,
        " is a module path relative to the importing file, so which module it names depends on where that file sits\n",
        "  hint: ", bare_use_hint (module_path_to_string_colon u) owner,
    ]

def bare_use_hint (head : String) (owner : Option String) : String :=
    match owner {
        Option.some o =>
            String.concat_all [
                "write `use ", o, "::", head, "` for that module, or `use lib::", head,
                "` for this mote's own"
            ],
        Option.none =>
            String.concat_all [
                "name the mote that owns it (`use <mote>::", head,
                "`), or write `use lib::", head, "` for this mote's own"
            ]
    }

// ─── The rule's own tests ───────────────────────────────────────────
//
// The Rust host carries the same six cases (rust/core/src/term/module/test.rs).
// Both runtimes enforce the rule, so a divergence here would mean a source
// means one thing under `cargo run` and another under the compiler this
// project ships. The legal half matters as much as the illegal one: a rule
// that rejected everything would pass a rejection test.

/// A `ModuleInfo` for a source string, in script mode -- no file is read
/// and no mote is discovered, so `validate_module_deps` reports the `use`
/// spellings and nothing else.
def probe_module_info (source : String) : ModuleInfo :=
    let decls_s : List DeclS :=
        match parse_all_decls_cfg_s CfgEnv.empty (Text.of_string source) {
            ParseResult.success _ ds => ds,
            ParseResult.fail _ => List.empty,
        } in
    ModuleInfo.mk (ModulePath.mk [Identifier.id "probe"]) (Path.unsafe "probe.mo") decls_s

#[test]
def test_use_head_mote_of_a_qualified_path_is_the_mote : Bool :=
    match use_head_mote (ModulePath.mk [Identifier.id "init", Identifier.id "io"]) {
        Option.some h => String.beq h "init",
        Option.none => false
    }

#[test]
def test_use_head_mote_of_a_bare_name_is_none : Bool :=
    match use_head_mote (ModulePath.mk [Identifier.id "io"]) {
        Option.none => true,
        Option.some _ => false
    }

#[test]
def test_use_names_the_ambient_prelude_in_both_spellings : Bool :=
    use_names_ambient_prelude (ModulePath.mk [Identifier.id "prelude"]) &&
    use_names_ambient_prelude (ModulePath.mk [Identifier.id "init", Identifier.id "prelude"]) &&
    Bool.not (use_names_ambient_prelude (ModulePath.mk [Identifier.id "init", Identifier.id "io"]))

#[test]
def test_bare_use_hint_names_the_owning_mote : Bool :=
    String.beq (bare_use_hint "io" (Option.some "init"))
        "write `use init::io` for that module, or `use lib::io` for this mote's own"

#[test]
def test_bare_use_of_a_module_is_rejected : IO Bool := do {
    let errs <- validate_module_deps (probe_module_info "use io {IO}");
    return (Bool.not (List.is_empty errs))
}

#[test]
def test_use_of_the_prelude_is_rejected_in_both_spellings : IO Bool := do {
    let bare <- validate_module_deps (probe_module_info "use prelude");
    let qualified <- validate_module_deps (probe_module_info "use init::prelude");
    return (Bool.not (List.is_empty bare) && Bool.not (List.is_empty qualified))
}

#[test]
def test_use_of_a_mote_and_lib_is_accepted : IO Bool := do {
    let cross <- validate_module_deps (probe_module_info "use init::io {IO}");
    let sibling <- validate_module_deps (probe_module_info "use std::io {IO}");
    let own <- validate_module_deps (probe_module_info "use lib {List}");
    return (List.is_empty cross && List.is_empty sibling && List.is_empty own)
}

// ─── The `use` brace-name check (validate_use_names) ─────────────────
//
// `use M {n}` binds `n` only when `M` declares a top-level name that IS
// `n`, checked on the DECLARATION. These drive `validate_use_names`
// through a two-module world parsed from text, which is what the loader
// hands it: `validate_declared_deps` gives it every loaded module and the
// one being validated.

/// Every declaration kind a brace list can name, at `probe::list`, plus
/// the pair that keeps the comparison honest: a bare `length` sits
/// ALONGSIDE the dotted `List.length`, so a check that compared tails
/// instead of full names would accept both.
def use_names_target : String := String.concat_all [
    "def List.length : I64 := 1\n",
    "def length : I64 := 2\n",
    "def f : I64 := 3\n",
    "type T {\n  mk (u : Unit)\n}\n",
    "struct S { x : I64 }\n",
    "class C A { def c (a : A) : A }\n",
    "instance MyInst : C String {\n  def c (a : String) : String := a\n}\n",
    "defmacro dm T := decls { }\n"
]

/// Parse each `(path, source)` target into a `ModuleInfo`, or `none` if
/// any of them fails -- so a typo in a probe's own source is reported by
/// the helper rather than silently contributing no names (which would let
/// every rejection test below pass on a parse failure instead of on the
/// rule).
#[partial]
def probe_targets (targets : List (Pair ModulePath String)) (acc : List ModuleInfo) : Option (List ModuleInfo) :=
    match targets {
        List.empty => Option.some acc,
        List.cons t rest =>
            match t {
                Pair.pair path src =>
                    match parse_all_decls_cfg_s CfgEnv.empty (Text.of_string src) {
                        ParseResult.success _ decls =>
                            let info : ModuleInfo :=
                                ModuleInfo.mk path (Path.unsafe "target.mo") decls in
                            probe_targets rest (List.cons info acc),
                        ParseResult.fail _ => Option.none
                    }
            }
    }

/// The error messages `validate_use_names` produces for a world holding
/// `targets` plus `importing_src` as the file that imports one of them.
/// Empty means the check passed.
def probe_use_names (targets : List (Pair ModulePath String)) (importing_src : String) : List String :=
    match probe_targets targets List.empty {
        Option.none => ["the probe target did not parse"],
        Option.some targets =>
            let importing : ModuleInfo := probe_module_info importing_src in
            validate_use_names (List.cons importing targets) importing
    }

/// The one-target shorthands. Spelled with `Pair.pair`/`List.cons` rather
/// than `[(p, s)]`: a literal in argument position is exactly the shape
/// AGENTS.md's bare-struct-literal trap covers, and there is nothing to
/// gain here by testing it.
def probe_list_names (target_src : String) (importing_src : String) : List String :=
    let path : ModulePath := ModulePath.mk [Identifier.id "probe", Identifier.id "list"] in
    let target : Pair ModulePath String := Pair.pair path target_src in
    probe_use_names (List.cons target List.empty) importing_src

/// The headline case, and the one the corpus was full of. `length` is not
/// a declaration of `probe::list` -- `List.length` is -- so the entry
/// binds nothing, and is now an error at the `use` line instead of a
/// silent no-op whose failure surfaced later as `unknown variable` at the
/// call site.
#[test]
def test_a_dotted_def_cannot_be_imported_by_name : Bool :=
    match probe_list_names "def List.length : I64 := 1" "use probe::list {length}" {
        List.cons msg rest =>
            Bool.and (List.is_empty rest)
                (String.starts_with "error: `probe::list` declares no `length`" msg),
        List.empty => false
    }

/// A typo has no dotted sibling to point at, so the hint has to fall back
/// to the module-load spelling rather than claim a dotted name exists.
#[test]
def test_a_use_name_declared_nowhere_is_rejected : Bool :=
    match probe_list_names "def length : I64 := 1" "use probe::list {lenght}" {
        List.cons msg rest =>
            Bool.and (List.is_empty rest)
                (String.starts_with "error: `probe::list` declares no `lenght`" msg),
        List.empty => false
    }

/// The half a rule that rejected everything would pass without: every
/// declaration kind a brace list names -- def, type, a constructor,
/// struct, class, instance, defmacro -- plus the bare `length` that sits
/// next to `List.length` and would be accepted by a tail comparison.
#[test]
def test_every_declaration_kind_can_be_imported_by_its_own_name : Bool :=
    List.is_empty (probe_list_names use_names_target "use probe::list {f, T, T.mk, S, C, MyInst, dm, length}")

/// ...and its mirror, which is the subtle half: `mk` here comes from a
/// `STRUCT`, whose synthesized constructor is not a declared name on
/// either compiler (`struct` is its own decl kind, and only a `type`
/// names constructors). A rule that walked every inductive's constructors
/// would accept this.
#[test]
def test_a_structs_synthesized_constructor_is_not_importable : Bool :=
    Bool.not (List.is_empty (probe_list_names "struct S { x : I64 }" "use probe::list {mk}"))

/// `{*}` and `{}` are deliberately unchanged: this is a resolution rule,
/// not import-list minimalism. A bare `use` names nothing either.
#[test]
def test_a_glob_an_empty_list_and_a_bare_use_are_accepted : Bool :=
    List.is_empty (probe_list_names use_names_target "use probe::list {*}") &&
    List.is_empty (probe_list_names use_names_target "use probe::list {}") &&
    List.is_empty (probe_list_names use_names_target "use probe::list")

/// A rename is checked against the name it renames FROM. The alias is the
/// importer's own choice of spelling and is never looked up in the target.
#[test]
def test_a_rename_checks_the_name_not_the_alias : Bool :=
    List.is_empty (probe_list_names use_names_target "use probe::list {f as g}") &&
    Bool.not (List.is_empty (probe_list_names use_names_target "use probe::list {g as f}"))

/// A sub-list is checked against the module at the EXTENDED path, not the
/// module that holds it. The two modules carry DIFFERENT names (`g` on
/// `probe::outer`, `f` on `probe::outer::inner`) so a check that used the
/// outer path would accept `inner {g}` and fail here.
#[test]
def test_a_sub_list_is_checked_against_the_extended_path : Bool :=
    let outer_path : ModulePath := ModulePath.mk [Identifier.id "probe", Identifier.id "outer"] in
    let inner_path : ModulePath := ModulePath.mk [Identifier.id "probe", Identifier.id "outer", Identifier.id "inner"] in
    let outer : Pair ModulePath String := Pair.pair outer_path "def g : I64 := 1" in
    let inner : Pair ModulePath String := Pair.pair inner_path "def f : I64 := 1" in
    let world : List (Pair ModulePath String) := [outer, inner] in
    List.is_empty (probe_use_names world "use probe::outer {inner {f}}") &&
    Bool.not (List.is_empty (probe_use_names world "use probe::outer {inner {g}}"))

/// A path that resolves to no LOADED module is left alone: that is an
/// ordinary module-not-found (or a `lib::`-aliased path, rewritten
/// later), which the loader reports where it happens. Reporting it here
/// would say it twice, and with the wrong reason.
#[test]
def test_a_use_of_an_unloaded_module_is_left_alone : Bool :=
    List.is_empty (probe_list_names use_names_target "use probe::absent {whatever}")

/// The message for an explicit import of the prelude, which is ambient.
///
/// The check sits on the DECLARATION and never on resolution: the loader
/// seeds `prelude` into every file's closure, and that alias is
/// load-bearing -- `MoteManifest.dep_dir_of`'s self arm (lang/src/mote.mo)
/// is what makes the prelude of the mote `init` reachable from inside
/// `init/` at all.
def prelude_import_error (info : ModuleInfo) (u : ModulePath) : String :=
    String.concat_all [
        "error: `use ", module_path_to_string_colon u, "` names the prelude, which is ambient\n",
        "  every file already sees `prelude` -- the loader seeds it into each module's closure, ", Path.to_string info.file_path, " included\n",
        "  hint: delete the `use ", module_path_to_string_colon u, "` line",
    ]

/// The `[dependencies.<head>] path` value to suggest, written relative to
/// the directory the MANIFEST lives in (`mote_dir`) -- which is what a
/// manifest's paths are relative to, and the only reason this is a
/// computation rather than the literal it used to be.
///
/// `mote_dir` is the manifest's directory as `Mote.discover` spells it
/// (working-directory-relative), and `found_dir` is where `mote_named_at`
/// found the mote -- so the answer is the mote's own spelling with one
/// `../` per real segment of `mote_dir` in front of it:
///
///   * `("", "foo")` -> `foo` -- the mote beside the working directory,
///     which is where the bare-and-flat layout puts it;
///   * `("greet", "foo")` -> `../foo` -- the sibling convention this repo
///     itself uses (`std/mote.toml`'s `path = "../init"`), and the one the
///     hardcoded answer happened to be right for;
///   * `("greet/src", "motes/foo")` -> `../../motes/foo`;
///   * `(".", "foo")` -> `foo` -- a `.` names no level, so it contributes no
///     `../` (a bare `monad check` reaches the manifest as `.` in some
///     paths, `""` in others).
///
/// `none` for the two shapes the two strings cannot be related across:
/// a `..` segment in `mote_dir`, and an absolute `mote_dir` (which is
/// reachable -- `monad check /abs/src/lib.mo` discovers an absolute manifest
/// while the mote probe beside it is working-directory-relative). Both are
/// a formality rather than a live path: `Mote.discover` walks UP from the
/// file's own directory by stripping components, so its answer is a chain
/// of real directory names, `""` or a `.` -- never `..`. The caller says
/// where the mote is in that case instead of inventing a path, because a
/// wrong `path` value is worse than none: it sends the user somewhere that
/// looks plausible and opens nothing.
def dep_path_hint (mote_dir : String) (found_dir : String) : Option String :=
    if String.starts_with "/" mote_dir then Option.none
    else dep_path_hint_go (path_segments_go mote_dir 0 0 List.empty) found_dir

def dep_path_hint_go (segs : List String) (found_dir : String) : Option String :=
    match segs {
        List.empty => Option.some found_dir,
        List.cons s rest =>
            if String.beq s "." then dep_path_hint_go rest found_dir
            else if String.beq s ".." then Option.none
            else match dep_path_hint_go rest found_dir {
                Option.none => Option.none,
                Option.some inner => Option.some (raw_path_join ".." inner)
            }
    }

/// The hint's `path` clause, with the no-path form spelled out as a
/// placeholder rather than dropped: a hint that stops after
/// `[dependencies.foo]` reads as if the entry needed no path at all.
def undeclared_mote_path_clause (mote_dir : String) (found_dir : String) : String :=
    match dep_path_hint mote_dir found_dir {
        Option.some p => String.concat "path = \"" (String.concat p "\""),
        Option.none => String.concat "path = \"<path to " (String.concat found_dir ">\"")
    }

/// The undeclared-dependency message, with BOTH paths computed from where
/// things actually are.
///
/// What it said before: a hardcoded `path = "../<head>"`, and the manifest
/// as `m.dir ++ "/mote.toml"`. The second is broken outright when the
/// manifest is the working directory's own (`m.dir` is `""`, so it rendered
/// `/mote.toml`); the first is broken whenever the mote is beside the
/// working directory rather than beside the manifest, which is the flat
/// layout `mote_named_at`'s own probe finds -- there the value a manifest
/// needs is `foo`, and `../foo` resolves one directory too high. The flat
/// layout and the sibling one are both driven end to end by
/// `scripts/check-external-mote.sh`'s configuration 6, and both are rows
/// over this def (`test_undeclared_mote_error_names_working_directory_paths`,
/// `..._names_a_nested_manifest`).
///
/// `found_dir` doubles as the second line's evidence -- "which is at `foo`"
/// is what tells a reader which of the two `foo` directories the path is
/// supposed to point at. It is spelled with its delimiters on BOTH sides
/// because the missing one is exactly how this line first shipped: a
/// backtick opened around the mote name in the first clause and never
/// closed, so the line read "which is there at foo" followed by a stray
/// backtick.
def undeclared_mote_error (m : MoteManifest) (info : ModuleInfo) (u : ModulePath)
    (head : String) (found_dir : String) : String :=
    String.concat_all [
        "error: mote `", head, "` is not a declared dependency of `", m.name, "`\n",
        "  `use ", module_path_to_string_colon u, "` in ", Path.to_string info.file_path,
        " requires mote `", head, "`, which is at `", found_dir, "`\n",
        "  hint: add [dependencies.", head, "] ", undeclared_mote_path_clause (Path.to_string m.dir) found_dir,
        " to ", Path.to_string (Path.child_under m.dir "mote.toml"),
    ]

/// Turn the first undeclared-mote error -- or invalid-dependency error, for
/// a declared mote whose manifest entry names no readable source -- into
/// the load's own failure. One error, not all of them: the loader's `Result` carries a
/// single message, and the first one names a real manifest fix.
#[partial]
def gate_declared_deps (r : Result String LoadedModules) : IO (Result String LoadedModules) := do {
    match r {
        Result.err e => return (Result.err e),
        Result.ok loaded => do {
            let errs <- validate_declared_deps (get_loaded_all loaded);
            match errs {
                List.empty => return (Result.ok loaded),
                List.cons e _ => return (Result.err e)
            }
        }
    }
}

// ─── Mote targets (package-system.md 2a, `[lib]`/`[[bin]]`) ──────────
//
// Every mote must have at least one target that is actually there. The model
// in `lang/mote.mo` records where a target WOULD be -- `lib_path` is
// `src/lib.mo` when the manifest declares no `[lib] path`, and a manifest
// with no bin table still gets one `src/main.mo` target -- because
// `Mote.manifest_of_table` is pure and cannot probe the filesystem. This is
// the half that probes, so a mote whose library root was never written is
// reported as the missing file it is rather than as whatever name happens to
// go missing during elaboration.

/// Does at least one of this mote's targets exist on disk?
#[partial]
def mote_has_a_target (m : MoteManifest) : IO Bool := do {
    let lib_ok <- match m.lib_path {
        Option.none => IO.pure false,
        Option.some p => file_exists p,
    };
    if lib_ok
    then IO.pure true
    else do {
        let bin_ok <- first_bin_on_disk m.bins;
        if bin_ok then IO.pure true else first_script_on_disk m.scripts
    }
}

/// The first of `bs` whose `path` is a file; `false` when there is none.
#[partial]
def first_bin_on_disk (bs : List BinTarget) : IO Bool := do {
    match bs {
        List.empty => return false,
        List.cons b rest => do {
            let there <- file_exists (BinTarget.target_path b);
            if there then return true else first_bin_on_disk rest
        }
    }
}

/// A manifest whose only runnable entry points are `[[script]]`s is a real
/// target shape (a "virtual" mote: no `src/lib.mo`, no `[[bin]]`).
#[partial]
def first_script_on_disk (ss : List ScriptTarget) : IO Bool := do {
    match ss {
        List.empty => return false,
        List.cons s rest => do {
            let there <- file_exists (ScriptTarget.script_path s);
            if there then return true else first_script_on_disk rest
        }
    }
}

def option_target_paths (p : Option Path) : List Path :=
    match p { Option.none => List.empty, Option.some s => List.cons s List.empty }

def bin_target_paths (bs : List BinTarget) : List Path :=
    match bs {
        List.empty => List.empty,
        List.cons b rest => List.cons (BinTarget.target_path b) (bin_target_paths rest)
    }

def script_target_paths (ss : List ScriptTarget) : List Path :=
    match ss {
        List.empty => List.empty,
        List.cons s rest => List.cons (ScriptTarget.script_path s) (script_target_paths rest)
    }

/// Every path the gate tried for this mote, in the order it tried them.
def mote_target_paths (m : MoteManifest) : List Path :=
    List.append (option_target_paths m.lib_path)
        (List.append (bin_target_paths m.bins) (script_target_paths m.scripts))

/// The target-less message. Which paths were tried depends on the manifest,
/// so they are NAMED: "none of these is a file" is only actionable if the
/// reader can see which files were tried.
def targetless_mote_error (m : MoteManifest) : String :=
    let named : String :=
        List.intercalate " and "
            (List.map (fn (p : Path) => String.concat "`" (String.concat (Path.to_string p) "`"))
                (mote_target_paths m)) in
    String.concat_all [
        "error: mote `", m.name, "` has no target that exists\n",
        "  ", Path.to_string (Path.child_under m.dir "mote.toml"), " names ", named,
        " as its targets, and none of those is a file\n",
        "  hint: create `", Path.to_string (mote_lib_file_of m),
        "` for a library mote, add a [[bin]] table naming a file a binary mote builds, ",
        "or add a [[script]] naming an existing file",
    ]

/// `acc` with `m` added, unless a mote rooted at the same directory is
/// already there. Directory rather than name: `dir` is what every target path
/// is spelled from, and two spellings of one directory (`""` and `"."`) name
/// the same tree.
def push_mote (m : MoteManifest) (acc : List MoteManifest) : List MoteManifest :=
    if List.any (fn (x : MoteManifest) => Path.beq x.dir m.dir) acc
    then acc
    else List.cons m acc

def push_maybe (found : Option MoteManifest) (acc : List MoteManifest) : List MoteManifest :=
    match found { Option.none => acc, Option.some m => push_mote m acc }

/// Every mote named by `dirs`, consed onto `acc`.
#[partial]
def motes_of_dirs (dirs : List Path) (acc : List MoteManifest) : IO (List MoteManifest) := do {
    match dirs {
        List.empty => return acc,
        List.cons d rest => do {
            let found <- Mote.discover d;
            let next : List MoteManifest := push_maybe found acc;
            motes_of_dirs rest next
        }
    }
}

/// Every mote owning one of the loaded modules, consed onto `acc`.
#[partial]
def motes_of_infos (infos : List ModuleInfo) (acc : List MoteManifest) : IO (List MoteManifest) := do {
    match infos {
        List.empty => return acc,
        List.cons info rest => do {
            let found <- Mote.discover (Path.directory info.file_path);
            let next : List MoteManifest := push_maybe found acc;
            motes_of_infos rest next
        }
    }
}

/// The motes `gate_mote_targets` checks: the workspace's declared members,
/// then the motes owning this load's modules.
///
/// BOTH halves are load-bearing, and each covers the other's hole. Members
/// alone miss a standalone mote: `Mote.workspace_members` answers
/// `List.empty` for a manifest with no `[workspace] members` -- a workspace
/// of one, which is exactly the external fixture
/// `scripts/check-external-mote.sh` builds -- so the gate would be silently
/// absent there. Loaded modules alone miss the motes the compiler never
/// imports: this closure reaches twelve of the twenty-one members -- `init`,
/// `std`, `lang`, `cli`, `llvm`, `runtime`, `build`, `lsp`, `toolkit`, `json`,
/// `parsec` and `toml` (`json` by way of `cli` -> `lsp::server` ->
/// `toolkit::jsonrpc`) -- and reaches neither `slow_tests`, `bench`, `proofs`,
/// `motes/demo`, `motes/example`, `motes/ffi_example`, `motes/http`,
/// `motes/moon` nor `motes/moose`. Nothing in the tree writes `use
/// slow_tests` at all.
///
/// Members come first and in manifest order, so the first error names the
/// first offender a reader would find in the root `mote.toml`. Both walks
/// cons, so the union is reversed once at the end.
///
/// Inline `#![mote { ... }]` motes are exempt by construction rather than by
/// an exemption list: an inline file's nearest `mote.toml` is the virtual
/// workspace root above it, which has no `[mote]`, so `Mote.discover` answers
/// `none` for its directory.
#[partial]
def mote_target_candidates (infos : List ModuleInfo) : IO (List MoteManifest) := do {
    let root <- find_workspace_root (Path.unsafe_dir "") 32;
    let member_dirs : List Path <- match root {
        Option.none => return List.empty,
        Option.some d => Mote.workspace_members d
    };
    let members <- motes_of_dirs member_dirs List.empty;
    let all <- motes_of_infos infos members;
    return (List.reverse all)
}

/// The first of `motes` that has no target on disk, if any.
#[partial]
def first_targetless_mote (motes : List MoteManifest) : IO (Option MoteManifest) := do {
    match motes {
        List.empty => return Option.none,
        List.cons m rest => do {
            let ok <- mote_has_a_target m;
            if ok then first_targetless_mote rest else return (Option.some m)
        }
    }
}

/// The first unresolved `workspace = true` (a missing root, a non-member
/// manifest, a missing or chained root entry) among the loaded motes. A
/// sibling of `first_targetless_mote`: one finished diagnostic, not a list.
#[partial]
def first_manifest_problem (motes : List MoteManifest) : IO (Option String) :=
    match motes {
        List.empty => return Option.none,
        List.cons m rest => do {
            let problem <- Mote.manifest_problem m.dir;
            match problem {
                Option.some msg => return (Option.some msg),
                Option.none => first_manifest_problem rest,
            }
        }
    }

/// Turn the first target-less mote, if any, into the load's own failure. One
/// error, not all of them, matching `gate_declared_deps`.
#[partial]
def gate_mote_targets (r : Result String LoadedModules) : IO (Result String LoadedModules) := do {
    match r {
        Result.err e => return (Result.err e),
        Result.ok loaded => do {
            let motes <- mote_target_candidates (get_loaded_all loaded);
            let problem <- first_manifest_problem motes;
            match problem {
                Option.some msg => return (Result.err msg),
                Option.none => do {
                    let bad <- first_targetless_mote motes;
                    match bad {
                        Option.none => return (Result.ok loaded),
                        Option.some m => return (Result.err (targetless_mote_error m))
                    }
                }
            }
        }
    }
}

// ─── `use` completeness (the host gate's self-hosted twin) ───────────
//
// Every name the MAIN module reaches from another loaded module must be
// named in its own `use` line -- unless the owner is ambient (prelude/
// init/std closure), the consumer itself, an `open`ed namespace, or the
// selection a `use M {names}` line spells out. This is the same rule
// rust/core/src/term/module.rs's `check_use_completeness` enforces on every
// load; the walk itself lives in `lang/use_completeness.mo` (why it is
// a separate module rather than a `lib::module` import: this file is
// the one importing it, so the reverse edge would be a cycle).

/// Parse source text WITHOUT the load's macro expansion: the exact
/// parse `parse_all_decls` runs, minus `expand_decls`. The completeness
/// walk must see only what THIS file writes -- expansion inlines a
/// decl-gen template's body into the consumer's own decl list, and
/// walking those inlined names would report reaches no `use` line could
/// ever sensibly name. `Option.none` on parse failure: a file that does
/// not parse fails below with a real diagnostic; the gate has nothing
/// to add there.
def pre_expansion_parse (env : CfgEnv) (src : String) : Option (List DeclS) :=
    match decls_parser_located_cfg_s env (Text.of_string src) {
        ParseResult.success _ decls => Option.some decls,
        ParseResult.fail _ => Option.none,
    }

/// `pre_expansion_parse` under the same feature set the load used, so the
/// completeness walk sees exactly the `use` lines the load kept.
def pre_expansion_parse_at (file_path : String) (src : String) : IO (Option (List DeclS)) := do {
    let env <- cfg_env_for_file file_path src;
    return (pre_expansion_parse env src)
}

/// The pre-expansion decls of the main module: the buffer a language
/// server handed down when there is one, the file on disk otherwise.
#[partial]
def pre_expansion_decls (source : Option String) (file_path : String) : IO (Option (List DeclS)) := do {
    match source {
        Option.some src => pre_expansion_parse_at file_path src,
        Option.none => do {
            let read : Result StreamError String <- IO.read_file (Path.path file_path);
            match read {
                Result.err _ => return Option.none,
                Result.ok src => pre_expansion_parse_at file_path src,
            }
        },
    }
}

/// The loaded world as the completeness walk wants it: every loaded
/// module's path paired with its own stored (already load-expanded)
/// decl list. The main module's stored list is what folds the load-time
/// expansion's DECLARED names into the consumer's own-name set; the
/// dependency lists build the declaration index and the ambient closure.
#[partial]
def world_of_loaded_go (mods : List ModuleInfo) (acc : List (Pair ModulePath (List DeclS)))
    : List (Pair ModulePath (List DeclS)) :=
    match mods {
        List.empty => acc,
        List.cons m rest =>
            world_of_loaded_go rest
                (List.cons (Pair.pair m.path m.decl_list) acc),
    }

#[partial]
def world_of_loaded (loaded : LoadedModules) : List (Pair ModulePath (List DeclS)) :=
    world_of_loaded_go (get_loaded_all loaded) List.empty

/// The pure half of the gate: the walk's findings turned into the
/// load's own result, first-error-wins.
///
/// The input and the world are the surface tree the loader stores, so the
/// gate embeds nothing.
def apply_completeness_errors (loaded : LoadedModules) (main : ModuleInfo) (here : Option String) (pre : List DeclS) : Result String LoadedModules :=
    match use_completeness_errors (Path.to_string main.file_path) main.path here pre
        main.decl_list (world_of_loaded loaded) {
        List.empty => Result.ok loaded,
        List.cons e _ => Result.err e,
    }

/// Turn the first `use`-incompleteness finding, if any, into the load's
/// own failure. One error, not all of them, matching `gate_declared_deps`
/// and `gate_mote_targets`: the loader's `Result` carries a single
/// message, and the first finding names a real missing `use` entry.
///
/// Only the MAIN module is judged, exactly like the host gate -- a
/// dependency's own `use` lines are checked when IT is the target of a
/// load. The main module's own stored decl list is passed as the
/// expanded decls so the walk folds every declared name the load-time
/// expansion produced into the consumer's own-name set.
#[partial]
def gate_use_completeness (source : Option String) (r : Result String LoadedModules) : IO (Result String LoadedModules) := do {
    match r {
        Result.err e => return (Result.err e),
        Result.ok loaded => do {
            let main : ModuleInfo := get_loaded_main loaded;
            let pre_opt : Option (List DeclS) <- pre_expansion_decls source (Path.to_string main.file_path);
            match pre_opt {
                Option.none => return (Result.ok loaded),
                Option.some pre => do {
                    // The same `lib`-alias rewrite the load itself ran
                    // (`load_module_with_info`): a `use lib::x` in the
                    // consumer must key the selection map by the RESOLVED
                    // mote path (`<mote>::x`), which is what the world's
                    // owner paths are keyed by.
                    let rewritten : List DeclS <-
                        resolve_lib_alias_decls_s (directory_of_path main.file_path) pre;
                    // The consumer's mote, from its manifest: the entry
                    // module is named by its file stem (`copy_tests`), not
                    // mote-qualified, so it cannot be read off `main.path`.
                    let here <- owning_mote_name (Path.to_string main.file_path);
                    return (apply_completeness_errors loaded main here rewritten)
                },
            }
        }
    }
}

// --- Native link libraries (package-system.md 2a, `[link] libs`) -----

/// The C libraries a whole program links against: the union of every
/// loaded module's mote's `[link] libs`, deduplicated, first-declared
/// order preserved.
///
/// Collected over the DEPENDENCY CLOSURE, not just the root mote: if a
/// mote you depend on calls into libm, your binary needs `-lm`, and you
/// should not have to restate that mote's build details in your own
/// manifest. The loaded set already IS the closure, so walking it is all
/// that is needed.
///
/// This is why `#[extern "c"]` carries no `lib := "..."`. Which C symbol
/// a def binds to is a property of the declaration (`link_name`); what
/// the linker is handed is a property of the package, and belongs in the
/// manifest the same way Cargo keeps `-l` flags out of `extern "C"`.
#[partial]
pub def collect_link_libs (infos : List ModuleInfo) : IO (List String) := do {
    let all : List String <- link_field_of_modules manifest_link_libs infos;
    return (dedup_link_libs all List.empty)
}

/// The pkg-config packages a whole program's link resolves its library
/// search paths from: the union of every loaded module's mote's
/// `[link] pkg-config`, over the same closure and with the same dedup as
/// `collect_link_libs` -- a program depending on `motes/tls` needs
/// openssl's `-L` for the same reason it needs its `-lssl`.
#[partial]
pub def collect_link_pkgs (infos : List ModuleInfo) : IO (List String) := do {
    let all : List String <- link_field_of_modules manifest_link_pkgs infos;
    return (dedup_link_libs all List.empty)
}

def manifest_link_libs (m : MoteManifest) : List String := m.link_libs

def manifest_link_pkgs (m : MoteManifest) : List String := m.link_pkgs

#[partial]
def link_field_of_modules (field : MoteManifest -> List String) (infos : List ModuleInfo) : IO (List String) :=
    match infos {
        List.empty => do { return List.empty },
        List.cons info rest => do {
            let here : List String <- link_field_of_module field info;
            let later : List String <- link_field_of_modules field rest;
            return (List.append here later)
        }
    }

#[partial]
def link_field_of_module (field : MoteManifest -> List String) (info : ModuleInfo) : IO (List String) := do {
    // `mote_of_module`, not `Mote.discover`: an inline `#![mote { libs :=
    // [...] }]` declares the same `[link]` keys a manifest does, so a file
    // with no `mote.toml` must still reach the linker's flags through it.
    let mote <- mote_of_module info;
    match mote {
        Option.none => return List.empty,
        Option.some m => return (field m)
    }
}

/// Order-preserving dedup. `seen` accumulates in reverse, but membership
/// is all it is used for, so the order that matters -- the output's -- is
/// the order of first declaration.
#[partial]
def dedup_link_libs (xs : List String) (seen : List String) : List String :=
    match xs {
        List.empty => List.empty,
        List.cons hd tl =>
            if link_lib_seen hd seen
            then dedup_link_libs tl seen
            else List.cons hd (dedup_link_libs tl (List.cons hd seen))
    }

#[partial]
def link_lib_seen (needle : String) (xs : List String) : Bool :=
    match xs {
        List.empty => false,
        List.cons hd tl => if String.beq hd needle then true else link_lib_seen needle tl
    }

/// ONE line saying why, printed BEFORE the walk that says what.
///
/// The failure this exists for is the out-of-the-box one: an external mote
/// with no installed toolchain. `prelude` is seeded into every file's
/// closure, so if it does not resolve from the target file's own directory,
/// nothing that file `use`s will resolve either -- and the run that follows
/// opens with one `unresolved module:` line per module and then a wall of
/// `unknown variable` for the names those modules would have supplied. Both
/// name the SYMPTOM and neither names `monadup`, which is the thing the user
/// has to type. This line goes first so it is the one that gets read.
///
/// Fired on the RESOLUTION of `prelude` rather than on any missing module,
/// which is what makes it once per run instead of once per ambient miss
/// (the trio all miss together, four lines in the ordinary case) -- and it
/// is the same resolution `resolve_module_file` then performs for the walk,
/// not a second opinion about it.
///
/// Silent when `prelude` resolves. A run where prelude is found and some
/// other module is not has a named culprit already (`unresolved module:
/// <that one>`, plus whatever the manifest gate says about it), and is not
/// the case this is for.
def report_missing_toolchain (base_dir : Path) : IO Unit := do {
    let found <- resolve_module_file base_dir prelude_module_path;
    match found {
        Option.some _ => return unit,
        Option.none => do {
            let root <- Mote.toolchain_root;
            let has_sources <- toolchain_has_ambient_sources root;
            match Mote.toolchain_missing_hint root has_sources {
                Option.none => return unit,
                Option.some line => println line
            }
        }
    }
}

/// `cache` carries `ModuleInfo`s already loaded earlier in this same
/// run; the returned `LoadedAndCache` hands back the extended one so a
/// multi-file caller (`run_check_loop`) can reuse it for the next file.
/// Pass `module_info_cache_empty` for a standalone load.
///
/// `verbose` gates the per-module trace (`std/src/log.mo`): the target
/// module line here, and every dependency's line down in
/// `collect_dep_module_infos`. This used to print the target
/// unconditionally and nothing else -- the whole "only the main module
/// is printed" problem the trace exists to fix.
///
/// `source` is the in-memory variant: `Option.some` takes the target
/// module's text from the caller instead of from disk, which is what a
/// language server needs for an editor buffer. Only the TARGET module is
/// affected -- the dependency walk below still reads real files. Every
/// non-server caller goes through the `Option.none` wrapper under this
/// one.
#[partial]
def load_file_modules_cached_go (file_path : String) (source : Option String) (cache : ModuleInfoCache) (verbose : Bool) : IO LoadedAndCache {
    let base_dir : Path := directory_of_path (Path.unsafe file_path);
    let module_name : String := module_name_from_path file_path;
    let mp : ModulePath := ModulePath.mk [Identifier.id module_name];
    module_line verbose module_name;
    let module <- load_target_module base_dir mp source;
    match module {
        Option.some main_module => load_modules_from_main main_module cache verbose,
        Option.none => do {
            let out : LoadedAndCache := { loaded := Result.err ("Failed to load" ++ Show.show mp), cache := cache };
            return out
        }
    }
}

/// The dependency half of the filesystem loader: `main` is already parsed
/// and resolved (from disk, or from the caller's text), and this seeds
/// prelude/init/std into the walk and loads `main`'s transitive `use`
/// closure from disk. Extracted from `load_file_modules_cached_go` so a
/// caller whose main module never comes from a file -- the REPL's session
/// -- uses the same standard loader instead of re-walking the closure.
///
/// The seed goes into the WALK rather than being prepended to the walk's
/// already-deduplicated result: prepending after the fact can reintroduce
/// a duplicate (prelude/init reached again via an explicit `use`). Each
/// dependency is resolved from its OWN importer's directory
/// (`collect_dep_module_infos`'s own doc explains the shadowing bug that
/// fixes).
///
/// A supplied main cannot fail to load, so `loaded` is always `Result.ok`.
#[partial]
pub def load_modules_from_main (main : ModuleInfo) (cache : ModuleInfoCache) (verbose : Bool) : IO LoadedAndCache :=
    match main {
        ModuleInfo.mk mp_path file_path decl_list => do {
            let main_base_dir : Path := directory_of_path file_path;
            let direct_deps : List ModulePath := module_decl_uses decl_list;
            // `List.append`, not `++`: `Append.append` needs an
            // `Append (List A)` instance that is absent from some
            // closures (see the note this comment replaced in
            // `load_file_modules_cached_go`).
            let direct_deps_with_prelude : List ModulePath := List.append [prelude_module_path, init_module_path, std_module_path] direct_deps;
            // Said HERE, before the walk, and only when the ambient tier
            // is unresolvable -- see `report_missing_toolchain`'s own note
            // on why the one line that names `monadup` goes above the wall.
            report_missing_toolchain main_base_dir;
            let no_visited : List ModuleInfo := List.empty;
            let no_visiting : List ModulePath := List.empty;
            let walked <- collect_dep_module_infos (pending_from main_base_dir direct_deps_with_prelude) no_visiting no_visited cache verbose;
            // Cycles are judged on the FINISHED graph, by a depth-first pass
            // (`module_cycle_from`) -- not inside the walk, whose worklist
            // interleaves siblings and cannot carry per-entry ancestry. The
            // walk itself still skips a module already in `visited`, which is
            // how it terminates in the presence of a cycle; this is what
            // turns that into the ERROR the compilers must report.
            //
            // `LoadedAndCache.loaded` is already
            // `Result String LoadedModules` and every CLI call site already
            // renders the `err` arm, so reporting needs no signature change.
            match module_cycle_from walked.infos direct_deps_with_prelude {
                Option.some msg => do {
                    let failed : LoadedAndCache := {
                        loaded := Result.err msg,
                        cache := walked.cache,
                    };
                    return failed
                },
                Option.none => do {
                    // Annotated locals, never inlined `Result.ok { ... }` --
                    // same constructor-argument struct-literal pitfall
                    // documented at `load_module_with_info`'s own
                    // `Option.some info`.
                    let main_info : ModuleInfo := ModuleInfo.mk mp_path file_path decl_list;
                    let main_again : ModuleInfo := ModuleInfo.mk mp_path file_path decl_list;
                    let all_modules : List ModuleInfo := List.cons main_again walked.infos;
                    let loaded : LoadedModules := {
                        main_module := main_info,
                        all_modules := all_modules,
                    };
                    let result : LoadedAndCache := {
                        loaded := Result.ok loaded,
                        cache := walked.cache,
                    };
                    return result
                },
            }
        }
    }

/// Read the target module from disk. The shape every non-server caller
/// wants; see `load_file_modules_cached_go` for the in-memory variant.
#[partial]
def load_file_modules_cached (file_path : String) (cache : ModuleInfoCache) (verbose : Bool) : IO LoadedAndCache :=
    load_file_modules_cached_go file_path Option.none cache verbose

/// Backwards-compatible wrapper: a standalone load with a fresh cache.
/// Every caller that isn't threading a whole-run cache uses this.
/// `verbose` forwards to the per-module trace (`std/src/log.mo`).
#[partial]
pub def load_file_modules (file_path : String) (verbose : Bool) : IO (Result String LoadedModules) := do {
    let r <- load_file_modules_cached file_path module_info_cache_empty verbose;
    return r.loaded
}

/// Report one elaboration sub-step's elapsed time and hand back a fresh
/// timestamp for the next one, so a chain of `let`s can be timed by
/// threading the return value through it. Silent (and still returns a
/// timestamp) when `verbose` is false.
///
/// `forced` is not read: it exists so the caller can pass something that
/// consumes the step's own result (a `List.length`, a count), which
/// guarantees the work happens INSIDE the span rather than at some later
/// use. The evaluator is strict call-by-value -- `rust/core/src/core_eval.rs`'s
/// `App` arm reduces both sides before applying, and `let x := v in b`
/// desugars to `App(Lam b, v)` -- so a `let`-bound step is already forced
/// where it is bound and `forced` is belt-and-braces. AGENTS.md item 25
/// claims the opposite ("the language is lazy", so a `Bench.report`
/// around a `let` measures nothing); whatever caused that measurement to
/// print nothing, laziness is not it. The check that matters either way
/// is arithmetic: these sub-times must add up to the enclosing
/// `elaborate_loaded_modules` total that `cli/src/main.mo` already prints.
/// If they do not, the spans are wrong -- do not reason about which.
#[partial]
pub def bench_step (verbose : Bool) (label : String) (t0 : I64) (forced : I64) : IO I64 :=
    if verbose then do {
        // `timing_line` (std/src/log.mo): the same "<label> <ms>ms" content
        // `Bench.report_since` printed, dim-colored so the sub-times
        // group visually under their `stage` line.
        timing_line label t0;
        Bench.now
    } else Bench.now

// --- elaborate_loaded_modules: THE unified check/compile/test front end ---
//
// `check` (via `check_file_cached`), `compile`/`test` (via `cli/src/main.mo`'s
// `compile_file`/test-loop, `codegen/emit.mo`/`test_driver.mo`), and
// `slow_tests` used to each hand-roll their own version of this pipeline,
// independently, and had quietly drifted apart -- `check` seeded prelude/
// init and resolved infixes, `slow_tests`' own `load_module_with_dependencies`
// didn't; `compile`/`test` ran `promote_instance_defs`/
// `add_constraint_dict_params_decls` (dictionary-passing setup) but never
// type-checked anything; `check`/`slow_tests` type-checked but never ran
// dictionary-passing setup at all. `elaborate_loaded_modules` is the one
// canonical version, used identically by all of them from here on.
pub struct ElaboratedModules {
    scope : Scope,
    /// The target module's declarations, elaborated to `Checked.Decl` (S5.7).
    /// The checker still works on the legacy family until S5.8a, so each
    /// checker entry converts once at its own boundary.
    target_decls : List Checked.Decl,
    /// The fully prepared whole-graph list, likewise checked.
    elaborated_decls : List Checked.Decl,
    /// The `load_file_modules` result this elaboration was built from.
    ///
    /// Carried on the result so a caller that needs the raw module set
    /// too -- `compile`/`test`, which hand it to codegen -- can reuse
    /// THIS load instead of calling `load_file_modules` a second time.
    /// Before this field existed, one `monad compile` read and parsed
    /// the target's entire transitive closure (prelude and init
    /// included) twice: once here for the typecheck gate, once again in
    /// `compile_file_codegen`.
    loaded : LoadedModules,
}

pub struct ElaboratedAndCache {
    elaborated : Result String ElaboratedModules,
    cache : ModuleInfoCache,
}

// --- Elaboration's entry: one embed per module, and the visible groups ---
//
// `ModuleInfo` holds the surface tree the parser produced, so elaboration has
// to embed each module once before the legacy island and codegen can read it.
// It also has to hand the pre-check passes one `DeclGroup` per module, with
// `priv` declarations dropped from every module that is not a target.
//
// Both views are built in ONE walk (`embed_modules_and_groups`): each module
// is embedded once, and its group IS that same list whenever nothing had to
// be dropped -- the common case. The filter runs on the surface tree, so a
// dropped declaration is never embedded at all.
//
// `priv` is enforced HERE for a real `check`/`compile`. The scope builder has
// its own filter (`scope_def_visible_to`, lang/src/scope.mo) but only on the
// `build_scope_from_modules` path, which the pipeline does not take. Moving
// the filter there would change the `check_deps` case, where one shared scope
// deliberately shows a dependency its own internals, so it stays here.
//
// Two consequences worth knowing before changing this:
//
//   - It is skipped when `check_deps` is on (see the call site). One
//     shared scope cannot hide a module's internals from others AND show
//     them to itself, and checking a dependency's bodies needs the latter.
//   - CODEGEN does not go through it: `compile_loaded_modules_to_ir_with_debug`
//     re-flattens from `loaded`. That is deliberate -- `priv` is a scoping
//     rule, not a linking one, so a `pub` def calling its own `priv` helper
//     must still compile. Do not "fix" codegen to match.

/// One module's two elaborator views: the module itself (still on the
/// surface tree, which is all the load path ever stores) and the group the
/// pre-check passes consume.
pub struct ModuleAndGroup {
    info : ModuleInfo,
    group : DeclGroupS,
}

/// One module's views. The group is `priv` filtered unless `keep_all` is set
/// or the module is a target. Both views stay on the surface tree; the one
/// embed happens per declaration, at elaboration's own boundary.
pub def module_and_group
    (keep_all : Bool) (targets : List ModulePath) (m : ModuleInfo) : ModuleAndGroup :=
    let keep : Bool := keep_all || list_contains targets m.path in
    let visible : List DeclS := if keep then m.decl_list else drop_priv_decls_s m.decl_list in
    let out : ModuleAndGroup := { info := m, group := DeclGroupS.mk m.path visible } in
    out

/// Every module and its decl group, in one walk.
///
/// `mods` comes back in load order (the main module included, matching the
/// loader); the groups come back in the pipeline's order -- modules in
/// REVERSE load order, each module's own decls in order, exactly what
/// `flatten_module_decl_groups` used to produce and what `decl_groups_flatten`
/// turns into the pass input.
#[partial]
pub def embed_modules_and_groups (keep_all : Bool) (targets : List ModulePath)
    (mods : List ModuleInfo) (mods_acc : List ModuleInfo) (groups_acc : List DeclGroupS)
    : Pair (List ModuleInfo) (List DeclGroupS) :=
    match mods {
        List.empty => Pair.pair (reverse_module_infos mods_acc List.empty) groups_acc,
        List.cons m rest =>
            let built : ModuleAndGroup := module_and_group keep_all targets m in
            embed_modules_and_groups keep_all targets rest
                (List.cons built.info mods_acc) (List.cons built.group groups_acc),
    }

#[partial]
def reverse_module_infos (mods : List ModuleInfo) (acc : List ModuleInfo) : List ModuleInfo :=
    match mods {
        List.empty => acc,
        List.cons m rest => reverse_module_infos rest (List.cons m acc),
    }

/// `drop_priv_decls` on the surface tree: the filter the entry applies before
/// anything is embedded. Pinned against the legacy twin over every `DeclS`.
#[partial]
pub def drop_priv_decls_s (decls : List DeclS) : List DeclS :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            if decl_is_priv_s d
            then drop_priv_decls_s rest
            else List.cons d (drop_priv_decls_s rest)
    }

#[partial]
pub def drop_priv_decls (decls : List Decl) : List Decl :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            if decl_is_priv d
            then drop_priv_decls rest
            else List.cons d (drop_priv_decls rest)
    }

/// Visibility lives on the declaration itself for defs, types, structs,
/// classes and instances; constructors and methods inherit the visibility
/// of the block that declares them, so dropping the block drops them too.
/// Every other declaration has no visibility the flatten filters on (an
/// `infix`'s own `vis` is ignored here, by both twins).
pub def decl_is_priv (d : Decl) : Bool :=
    match d {
        Decl.def_d df => visibility_beq df.vis Visibility.priv_,
        Decl.inductive_d ind => visibility_beq ind.vis Visibility.priv_,
        Decl.struct_d s => visibility_beq s.vis Visibility.priv_,
        Decl.class_d c => visibility_beq c.vis Visibility.priv_,
        Decl.instance_d i => visibility_beq i.vis Visibility.priv_,
        _ => false
    }

pub def decl_is_priv_s (d : DeclS) : Bool :=
    match d {
        DeclS.def_ds df => visibility_beq df.vis Visibility.priv_,
        DeclS.inductive_ds ind => visibility_beq ind.vis Visibility.priv_,
        DeclS.struct_ds s => visibility_beq s.vis Visibility.priv_,
        DeclS.class_ds c => visibility_beq c.vis Visibility.priv_,
        DeclS.instance_ds i => visibility_beq i.vis Visibility.priv_,
        _ => false
    }

// --- Tests: priv filtering at the entry ---

def priv_module_info : ModuleInfo :=
    let owner : ModulePath := ModulePath.mk [Identifier.id "Owner"] in
    let hidden : DefS := DefS.mk (NamePath.mk [Identifier.id "hidden"]) Surface.hole Surface.hole
        ([] : List TypeConstraint) ([] : List Attribute) Visibility.priv_ List.empty in
    let shown : DefS := DefS.mk (NamePath.mk [Identifier.id "shown"]) Surface.hole Surface.hole
        ([] : List TypeConstraint) ([] : List Attribute) Visibility.package_private List.empty in
    { path := owner,
        file_path := Path.unsafe "Owner.mo",
        decl_list := [DeclS.def_ds hidden, DeclS.def_ds shown] }

def priv_group_names (target : ModulePath) : List String :=
    let groups : List DeclGroupS :=
        match embed_modules_and_groups false [target] [priv_module_info] List.empty List.empty {
            Pair.pair _mods gs => gs,
        } in
    let flat : List DeclS := decl_groups_s_flatten groups in
    List.map (fn (d : Decl) => show_name_path (Decl.to_name d)) (surface_decls_to_legacy flat)

#[test]
def test_flatten_drops_priv_from_other_modules : Bool :=
    let names : List String := priv_group_names (ModulePath.mk [Identifier.id "Other"]) in
    if List.any (fn (n : String) => String.beq n "shown") names
    then not (List.any (fn (n : String) => String.beq n "hidden") names)
    else false

#[test]
def test_flatten_keeps_priv_in_its_own_module : Bool :=
    let names : List String := priv_group_names (ModulePath.mk [Identifier.id "Owner"]) in
    List.any (fn (n : String) => String.beq n "hidden") names

#[test]
def test_entry_keeps_a_priv_decl_in_the_modules_own_list : Bool :=
    match embed_modules_and_groups false [ModulePath.mk [Identifier.id "Other"]]
        [priv_module_info] List.empty List.empty {
        Pair.pair mods groups =>
            let kept : List String :=
                List.map (fn (d : Decl) => show_name_path (Decl.to_name d))
                    (decl_groups_flatten (List.map (fn (g : DeclGroupS) => DeclGroup.mk g.path (surface_decls_to_legacy g.decls)) groups)) in
            let own : List String :=
                match mods {
                    List.cons m _rest =>
                        List.map (fn (d : Decl) => show_name_path (Decl.to_name d))
                            (module_decls_of m),
                    List.empty => List.empty,
                } in
            I64.beq (List.length own) 2
                && not (List.any (fn (n : String) => String.beq n "hidden") kept),
    }

#[test]
def test_entry_group_order_is_reverse_load_order : Bool :=
    // `priv_module_info`'s `Path` is reused rather than built: `Path` is Copy,
    // and a new `Path.unsafe` here would raise the style ratchet's
    // `path_ctor_outside_std` (this test never reads the path).
    let owner : ModuleInfo := priv_module_info in
    let fp : Path := owner.file_path in
    let a : ModuleInfo :=
        ModuleInfo.mk (ModulePath.mk [Identifier.id "A"]) fp List.empty in
    let b : ModuleInfo :=
        ModuleInfo.mk (ModulePath.mk [Identifier.id "B"]) fp List.empty in
    match embed_modules_and_groups false List.empty [a, b] List.empty List.empty {
        Pair.pair mods groups =>
            let mod_first : String :=
                match mods {
                    List.cons m _rest => show_module_path m.path,
                    List.empty => "",
                } in
            let group_first : String :=
                match groups {
                    List.cons g _rest => show_module_path g.path,
                    List.empty => "",
                } in
            String.beq mod_first "A" && String.beq group_first "B",
    }

/// Forall-wrap each `def_d`'s declared type via `elaborate_def`
/// (`lang.elaborate`), using the WHOLE-GRAPH name set as `known_names` so
/// genuine globals (`String`, `I64`, `List`, ...) are filtered out and
/// NOT Forall-wrapped, while a def's own free/constraint-only type vars
/// (e.g. `F` in `def Lens [Functor F] {F : Type -> Type} ...`, whose
/// `{F}` clause the parser deliberately drops -- see `def_implicit_close`,
/// lang/parser.mo) get re-introduced as leading `Forall F. ...` binders.
/// Only `def_d` is touched here -- inductive/class/struct elaboration is
/// tracked separately (inductive-constructor and class-method param
/// skolemization). Non-`def_d` decls pass through unchanged. This is the
/// "wire `elaborate.mo` in" half of the constraint-vars-as-implicit fix;
/// `locals_with_def_typevars`'s `forall_chain_binder_names` walk is the
/// consume-the-Forall-chain half that actually skolemizes those binders.
#[partial]
pub def elaborate_def_typs (decls : List Decl) (known_names : List Identifier) : List Decl :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            let d_ : Decl := match d {
                Decl.def_d df => Decl.def_d (elaborate_def df known_names),
                _ => d
            } in
            List.cons d_ (elaborate_def_typs rest known_names)
    }

/// The post-check twin (S5.5): a `Checked.Decl`'s def type IS a `Term`, so
/// the elaborated signature is written straight into it. Same `elaborate_def`
/// and same `known_names`, so the result is byte-identical to the legacy
/// `elaborate_def_typs` over the embedded list.
#[partial]
pub def elaborate_def_typs_checked (decls : List Checked.Decl) (known_names : List Identifier)
    : List Checked.Decl :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            let d_ : Checked.Decl := match d {
                Checked.Decl.def_cd df =>
                    Checked.Decl.def_cd
                        (Checked.def_of_def (elaborate_def (Checked.def_to_def df) known_names)),
                _ => d,
            } in
            List.cons d_ (elaborate_def_typs_checked rest known_names)
    }

/// A surface program's post-check view: each declaration is embedded on
/// its own (`surface_decl_to_legacy`), and a form with no post-check
/// existence is dropped there. Per-declaration embedding, so a form the
/// table drops never pays for a term embed it would have thrown away.
#[terminating]
pub def surface_decls_to_checked (ds : List DeclS) : List Checked.Decl :=
    match ds {
        List.empty => List.empty,
        List.cons d rest =>
            List.append (Checked.decls_of_decls (surface_decl_to_legacy d))
                (surface_decls_to_checked rest),
    }

// --- Whole-graph macro/intrinsic expansion (`reflect_type_info!`) -----
//
// `lang/typecheck/macro_queue.mo`'s own per-file `expand_decls` (run at
// parse time, `parse_all_decls`/`try_parse_decls_strict` below) has two
// deliberate scope-narrowings that only a WHOLE-GRAPH pass can close:
// a decl-gen template (`defmacro derive_lens T := decls {
// reflect_type_info! T derive_lens_meta }`) invoked from a DIFFERENT,
// later-loaded file (the norm for every real `std/derive.mo` derive)
// has no registry entry in that OTHER file's own single-file pass; and
// `reflect_type_info!` itself -- a genuine compiler INTRINSIC, not a
// template substitution -- needs to actually EVALUATE the named
// meta-`def` (`lang/typecheck/meta_eval.mo`), not just splice text.
//
// Two-step, both against a registry built from the WHOLE loaded graph:
//   1. Cheap structural decl-gen substitution (`derive_lens! Point` ->
//      `reflect_type_info! Point derive_lens_meta`) -- same
//      `expand_decl_gen_call` template-substitution `expand_decls_go`
//      itself already uses, just against a bigger registry.
//   2. Only if step 1 leaves at least one `reflect_type_info!` call
//      anywhere: build a "ready for real execution" decl list once
//      (`elaborate_module_decls_best_effort` + `resolve_class_calls_decls`
//      -- the SAME two-pass "resolve every class-method call to a
//      concrete, directly-callable function" preparation
//      `codegen/test_driver.mo` already runs before compiling a
//      test driver, needed here because `lang/lower_core_ir.mo`'s
//      free-variable resolution has no concept of typeclass
//      dictionaries) and actually evaluate + reify each call.
// A no-op for the overwhelming majority of files (nothing to
// substitute, no `reflect_type_info!` present) -- safe to run
// unconditionally; the expensive step-2 preparation is skipped
// entirely unless step 1 actually surfaces a `reflect_type_info!` call.
//
// Returns `Result.err` only for a genuine `reflect_type_info!` failure
// (unknown `T`, a meta-def that itself errors, a `d_error` result) --
// an unresolved/unknown macro name still passes through unchanged, the
// same "not an error" rule `expand_decls_go` itself already follows.
/// The single reflection intrinsic, under either accepted spelling.
/// `meta` is the name `init/format.mo` uses; `reflect_type_info` stays an
/// ALIAS for one nightly rollout window (the last published nightly
/// resolves only this hardcoded spelling, so `std/derive.mo`'s templates
/// must not switch yet — AGENTS.md's two-step rollout).
def is_meta_intrinsic_call (d : Decl) : Bool :=
    match d {
        Decl.macro_call_d name _ =>
            id_eq name (Identifier.id "reflect_type_info") || id_eq name (Identifier.id "meta"),
        _ => false,
    }

#[partial]
def has_meta_intrinsic_call (decls : List Decl) : Bool :=
    match decls {
        List.empty => false,
        List.cons d rest => if is_meta_intrinsic_call d then true else has_meta_intrinsic_call rest,
    }

def decl_gen_subst_one (registry : List DeclGenEntry) (d : Decl) : List Decl :=
    match d {
        Decl.macro_call_d name args =>
            match lookup_decl_gen registry name {
                Option.some entry =>
                    match entry {
                        DeclGenEntry.dg_entry _ params gen_decls _ =>
                            match expand_decl_gen_call params gen_decls args {
                                Option.some expanded => expanded,
                                Option.none => List.cons d List.empty,
                            },
                    },
                Option.none => List.cons d List.empty,
            },
        _ => List.cons d List.empty,
    }

/// One decl -> the decl plus everything it generates: `decl_gen_subst_one`
/// (the decl itself, or a written macro call's own expansion), then
/// `derive_bridge_decls` (`#[derive ...]` on a type
/// declaration, expanded into the `derive_*! <T>` call the user could
/// have written — see `macro_queue.mo`'s own section note for the whole
/// mechanism). Order is the reference's own: the type declaration first,
/// its generated instances/lenses after it.
///
/// The bridge belongs HERE and not in `macro_queue.mo`'s per-file
/// `expand_decls`, which `parse_all_decls` runs at parse time: this
/// function is the whole-graph pass, run once per elaboration, and the
/// bridge is deliberately not idempotent (a type keeps its attributes —
/// see the reference's own reason for never re-queueing the type). A
/// second pass would generate every instance twice.
#[partial]
def decl_gen_subst_decls (registry : List DeclGenEntry) (decls : List Decl) : List Decl :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            list_append (decl_gen_subst_one registry d)
                (list_append (derive_bridge_decls registry d) (decl_gen_subst_decls registry rest)),
    }

/// One decl-position `meta! T meta_def` (or `reflect_type_info! ...`) call
/// -> the meta-def's own reified output decls, via
/// `lang.typecheck.meta_reflect`/`lang.typecheck.meta_eval`. The
/// diagnostic names the spelling the author actually wrote.
def resolve_one_reflect_call (inds : List Inductive) (dispatched : List Decl) (d : Decl) : Result String (List Decl) :=
    match d {
        Decl.macro_call_d name args =>
            let label : String := String.concat (show_identifier name) "!: " in
            match args {
                List.cons t_arg rest1 =>
                    match rest1 {
                        List.cons meta_ref _ =>
                            match term_free_var_name t_arg {
                                Option.none => Result.err (String.concat label "T argument must be a plain type name"),
                                Option.some t_name =>
                                    match find_inductive_by_bare_name inds t_name {
                                        Option.none => Result.err (String.concat label (String.concat "unknown type " t_name)),
                                        Option.some ind =>
                                            match term_free_var_name meta_ref {
                                                Option.none => Result.err (String.concat label "meta-def argument must be a plain name"),
                                                Option.some meta_name =>
                                                    match build_type_info_value ind {
                                                        Result.err e => Result.err e,
                                                        Result.ok type_info_v =>
                                                            let meta_np : NamePath :=
                                                                NamePath.mk
                                                                    (List.cons (Identifier.id meta_name) List.empty) in
                                                            match meta_eval_invoke dispatched meta_np type_info_v {
                                                                Result.err e => Result.err e,
                                                                Result.ok result_v => reify_decls_value_to_decls result_v,
                                                            },
                                                    },
                                            },
                                    },
                            },
                        List.empty => Result.err (String.concat label "expected 2 arguments (T, meta_def)"),
                    },
                List.empty => Result.err (String.concat label "expected 2 arguments (T, meta_def)"),
            },
        _ => Result.err "resolve_one_reflect_call: expected a meta! macro_call_d",
    }

#[partial]
def resolve_reflect_calls (inds : List Inductive) (dispatched : List Decl) (decls : List Decl) : Result String (List Decl) :=
    match decls {
        List.empty => Result.ok List.empty,
        List.cons d rest =>
            if is_meta_intrinsic_call d then
                match resolve_one_reflect_call inds dispatched d {
                    Result.err e => Result.err e,
                    Result.ok new_decls =>
                        match resolve_reflect_calls inds dispatched rest {
                            Result.err e => Result.err e,
                            Result.ok rest_decls => Result.ok (list_append new_decls rest_decls),
                        },
                }
            else
                match resolve_reflect_calls inds dispatched rest {
                    Result.err e => Result.err e,
                    Result.ok rest_decls => Result.ok (List.cons d rest_decls),
                },
    }

/// Whether one decl is a decl-gen macro call the registry can actually
/// expand -- a `macro_call_d` whose name IS registered. A `macro_call_d`
/// with no registry entry passes through unchanged (the same "an
/// unresolved macro name is not an error" rule `decl_gen_subst_one`
/// itself follows), so it does NOT count as an expansion.
def decl_gen_call_expands (registry : List DeclGenEntry) (d : Decl) : Bool :=
    match d {
        Decl.macro_call_d name _ =>
            match lookup_decl_gen registry name {
                Option.some _ => true,
                Option.none => false,
            },
        _ => false,
    }

#[partial]
def has_decl_gen_expansion (registry : List DeclGenEntry) (decls : List Decl) : Bool :=
    match decls {
        List.empty => false,
        List.cons d rest =>
            if decl_gen_call_expands registry d then true else has_decl_gen_expansion registry rest,
    }

/// `expand_decls_graph`'s result, plus whether it actually CHANGED
/// anything. The caller rebuilds its `Scope` from the expanded decls,
/// which is one full `build_scope_from_decls` over the whole dependency
/// graph -- measured at 1523ms of `elaborate_loaded_modules`' 5255ms on
/// `examples/hello.mo`. For the overwhelming majority of files nothing
/// expands (only `std/derive.mo` genuinely invokes `reflect_type_info!`
/// in this corpus), so `changed = false` lets the caller keep the scope
/// it already built instead of rebuilding an identical one.
///
/// Three decl lists, because there are three consumers and they need the
/// expansion in two DIFFERENT shapes.
///
/// `graph` (whole dependency graph) and `target` (the target's own
/// decls) are the PREPARED lists -- the same infix/promote/dict-param
/// form `dict_paramed` is in -- so the caller can rebuild its `Scope`
/// from them and type-check against it. `raw_target` is the same
/// expansion applied to the target's own RAW decl list (the
/// `main_module.decl_list` the parser produced), and it exists because
/// the CODEGEN paths do not consume a prepared list at all: both
/// `codegen.emit`'s `compile_loaded_modules_to_ir` and
/// `codegen.test_driver`'s `compile_loaded_modules_to_test_ir` take
/// `LoadedModules` and run the elaboration passes THEMSELVES, over each
/// module's own raw `decl_list` (`qualify_modules` first, so a generated
/// decl's bare names -- `String.concat`, `Lens`, the `Point.x` lens's
/// own `lens` -- get the same module qualification every parsed decl
/// gets). Handing them an already-prepared list is NOT an option:
/// `promote_instance_defs` APPENDS the promoted defs to the list it is
/// given, so running the passes over their own output duplicates every
/// instance method and dictionary value. A generated decl is not a
/// prepared decl, so it has to enter the pipeline at the same place a
/// parsed one does -- which is what `raw_target` is for.
///
/// `raw_target` covers the MAIN module only. A derive in a DEPENDENCY
/// module reaches `graph`/`target` (and so the checker) the same way, but
/// codegen reads each module's own `decl_list` directly -- `raw_all`
/// (below) is the fourth list that covers that case: the same expansion,
/// applied to each DEPENDENCY module's own raw `decl_list` in turn.
pub struct GraphExpansion {
    graph : List Decl,
    target : List Decl,
    /// The SAME expansion as `target`, applied to the target's own RAW
    /// (pre-elaboration) decl list instead of its prepared one -- see
    /// `expand_decls_graph`'s own doc comment for why the codegen
    /// pipeline needs this third form.
    raw_target : List Decl,
    changed : Bool,
    /// Whether `raw_target` actually differs from the raw list handed in.
    /// The caller patches the MAIN module's own `decl_list` only when it
    /// does, so a file that expands nothing keeps the exact list it
    /// loaded (and `loaded` is a pure value the caller may keep sharing).
    raw_changed : Bool,
    /// One entry per DEPENDENCY module whose own raw `decl_list` gained
    /// decl-gen/`reflect_type_info!` output -- a derive written in a
    /// dependency mote (not the file being compiled) otherwise never
    /// reaches codegen, which reads each module's own `decl_list`
    /// verbatim (`collect_all_decls_from_modules`, `codegen.decls`).
    /// Always empty when `changed` is false, by the same monotonicity
    /// `raw_changed` relies on: a decl-gen call that doesn't survive
    /// substitution over the WHOLE graph cannot survive over any one
    /// module's own subset of it either.
    raw_all : List (Pair ModulePath (List Decl)),
}

/// Same `decl_gen_subst_decls` -> `resolve_reflect_calls` pipeline
/// `expand_decls_graph` runs for `target`/`raw_target`, run once per
/// DEPENDENCY module over that module's own raw `decl_list` -- see
/// `GraphExpansion.raw_all`'s own doc comment for why this exists.
/// `mods` must already exclude the target module (the caller's
/// `raw_target` covers that one).
#[partial]
def expand_dep_modules_raw (registry : List DeclGenEntry) (inds : List Inductive) (dispatched : List Decl) (term_lookup : Identifier -> Option Term) (meta_ctx : MetaIntrinsicCtx) (mods : List ModuleInfo) : Result String (List (Pair ModulePath (List Decl))) :=
    match mods {
        List.empty => Result.ok List.empty,
        List.cons m rest =>
            match expand_dep_modules_raw registry inds dispatched term_lookup meta_ctx rest {
                Result.err e => Result.err e,
                Result.ok tail =>
                    let subst : List Decl := decl_gen_subst_decls registry (module_decls_of m) in
                    // A dependency's own TERM macro calls (including a
                    // call to a macro another dependency declares) are
                    // expanded here too, for the same reason the decl-gen
                    // half is: codegen reads each module's raw decl_list
                    // verbatim.
                    let term_changed : Bool := decls_have_live_term_call term_lookup subst in
                    let changed : Bool :=
                        has_decl_gen_expansion registry (module_decls_of m)
                            || has_meta_intrinsic_call subst || term_changed in
                    if changed then
                        match expand_decls_terms_res (fn t => expand_term_with_meta term_lookup meta_ctx t) subst {
                            Result.err e => Result.err e,
                            Result.ok term_final =>
                                match resolve_reflect_calls inds dispatched term_final {
                                    Result.err e => Result.err e,
                                    Result.ok final => Result.ok (List.cons (Pair.pair m.path final) tail),
                                },
                        }
                    else Result.ok tail,
            },
    }

/// `replace_module_decls`, applied once per `(ModulePath, List Decl)`
/// Every dependency module's `#[derive_handler ...]` registrations, each
/// attributed to its own module -- the dep half of the duplicate
/// validation in `expand_decls_graph` below (`raw_target` supplies the
/// target module's own, attributed to `scope.module_id`).
#[partial]
def dep_module_derive_handler_regs (mods : List ModuleInfo) : List DeriveHandlerReg :=
    match mods {
        List.empty => List.empty,
        List.cons m rest =>
            list_append (derive_handler_regs_of_decls m.path (module_decls_of m))
                (dep_module_derive_handler_regs rest),
    }

/// Duplicate `#[derive_handler ...]` target registration is a hard
/// error: two sites claiming the same `#[derive ...]` target would
/// otherwise resolve last-wins, silently wrong across module load
/// order (mirrors the Rust host's `derive_handler_registry`). This is
/// the one pass that sees every module's registrations WITH
/// attribution -- `dep_modules` already excludes the target module
/// (its own come from `raw_target`), so each registration site is
/// counted exactly once. The message matches the Rust host's
/// `register_derive_handler` spelling.
def expand_decls_graph (scope : Scope) (whole_graph_decls : List Decl) (target : List Decl) (raw_target : List Decl) (dep_modules : List ModuleInfo) : Result String GraphExpansion :=
    // Definition-site `#[at]`/`#[returns]` check, in the file that wrote
    // the macro (a dependency is checked as its own target by the corpus
    // sweep, so its declaration is diagnosed there -- never at a caller).
    match check_macro_declarations raw_target {
        Option.some e => Result.err e,
        Option.none =>
            match check_macro_uses raw_target {
                Option.some e => Result.err e,
                Option.none => expand_decls_graph_checked scope whole_graph_decls target raw_target dep_modules,
            },
    }

def expand_decls_graph_checked (scope : Scope) (whole_graph_decls : List Decl) (target : List Decl) (raw_target : List Decl) (dep_modules : List ModuleInfo) : Result String GraphExpansion :=
    let regs : List DeriveHandlerReg :=
        list_append (derive_handler_regs_of_decls scope.module_id raw_target)
            (dep_module_derive_handler_regs dep_modules) in
    // The decl-gen registry expansion actually dispatches through -- the same
    // one `derive_macro_names_of_targets` resolves against. §4.3's check keys
    // on THIS, not on `regs`: a target can be registered graph-wide while its
    // macro is unreachable from this file, which is the missing-import case.
    let gen_registry : List DeclGenEntry :=
        build_decl_gen_registry whole_graph_decls in
    match find_duplicate_derive_target regs {
        Option.some dup =>
            match dup {
                Pair.pair first second =>
                    Result.err
                        ("duplicate derive target `" ++ show_identifier first.dr_target
                            ++ "`: registered by macro `" ++ show_identifier first.dr_macro
                            ++ "` in module `" ++ show_module_path first.dr_module
                            ++ "` and macro `" ++ show_identifier second.dr_macro
                            ++ "` in module `" ++ show_module_path second.dr_module ++ "`"),
            },
        // §4.3: a `#[derive X]` that resolves to no macro is reported rather
        // than silently generating nothing. This runs AFTER the duplicate
        // check so a genuine registration conflict is still reported as one.
        Option.none =>
            match check_derive_targets_registered gen_registry raw_target {
                Option.some e => Result.err e,
                Option.none => expand_decls_graph_go scope whole_graph_decls target raw_target dep_modules,
            },
    }

/// The term pass, the reflect pass and the dependency pass of a graph
/// expansion, with `dispatched` as the meta-def evaluation environment.
def expand_with_env
    (registry : List DeclGenEntry) (inds : List Inductive) (dispatched : List Decl)
    (term_lookup : Identifier -> Option Term) (graph_subst : List Decl) (target_subst : List Decl)
    (raw_subst : List Decl) (dep_modules : List ModuleInfo) (raw_changed : Bool)
    : Result String GraphExpansion :=
    let meta_ctx : MetaIntrinsicCtx := {
        mic_dispatched := dispatched,
        mic_inductives := inds,
    } in
    let expand_terms : Term -> Result String Term :=
        fn t => expand_term_with_meta term_lookup meta_ctx t in
    // The TERM pass runs first: a term macro may expand into the
    // decl-position `reflect_type_info!` call the next match resolves
    // (and, for `fmt!`, into a term-position `meta!` this same walk
    // evaluates).
    match expand_decls_terms_res expand_terms graph_subst {
        Result.err e => Result.err e,
        Result.ok graph_term =>
            match expand_decls_terms_res expand_terms target_subst {
                Result.err e => Result.err e,
                Result.ok target_term =>
                    match expand_decls_terms_res expand_terms raw_subst {
                        Result.err e => Result.err e,
                        Result.ok raw_term =>
                            match resolve_reflect_calls inds dispatched graph_term {
                                Result.err e => Result.err e,
                                Result.ok graph_final =>
                                    match resolve_reflect_calls inds dispatched target_term {
                                        Result.err e => Result.err e,
                                        // This branch always rewrites at
                                        // least the `reflect_type_info!`
                                        // call it just resolved.
                                        Result.ok target_final =>
                                            match resolve_reflect_calls inds dispatched raw_term {
                                                Result.err e => Result.err e,
                                                Result.ok raw_final =>
                                                    match expand_dep_modules_raw registry inds dispatched term_lookup meta_ctx dep_modules {
                                                        Result.err e => Result.err e,
                                                        Result.ok raw_all_final =>
                                                            let expanded : GraphExpansion :=
                                                                { graph := graph_final, target := target_final, raw_target := raw_final, changed := true, raw_changed := raw_changed, raw_all := raw_all_final } in
                                                            Result.ok expanded,
                                                    },
                                            },
                                    },
                            },
                    },
            },
    }

/// The names a graph expansion's meta-defs can be spelled with: the bodies
/// of term macros and decl-gens, and every declaration that still holds a
/// meta intrinsic or a live macro call.
def meta_env_roots
    (registry : List DeclGenEntry) (term_registry : List TermMacroEntry)
    (term_lookup : Identifier -> Option Term) (graph_subst : List Decl) (target_subst : List Decl)
    (raw_subst : List Decl) : List String :=
    let acc0 : List String := decl_gen_roots registry (term_macro_roots term_registry List.empty) in
    let acc1 : List String := call_site_roots term_lookup graph_subst acc0 in
    call_site_roots term_lookup raw_subst (call_site_roots term_lookup target_subst acc1)

#[partial]
def term_macro_roots (entries : List TermMacroEntry) (acc : List String) : List String :=
    match entries {
        List.empty => acc,
        List.cons e rest => match e {
            TermMacroEntry.tm_entry _name body => term_macro_roots rest (term_ref_names body acc),
        },
    }

#[partial]
def decl_gen_roots (entries : List DeclGenEntry) (acc : List String) : List String :=
    match entries {
        List.empty => acc,
        List.cons e rest => match e {
            DeclGenEntry.dg_entry _name _params gen_decls _targets =>
                decl_gen_roots rest (decls_all_ref_names gen_decls acc),
        },
    }

#[partial]
def call_site_roots (term_lookup : Identifier -> Option Term) (decls : List Decl) (acc : List String) : List String :=
    match decls {
        List.empty => acc,
        List.cons d rest =>
            if is_meta_intrinsic_call d || decls_have_live_term_call term_lookup [d]
            then call_site_roots term_lookup rest (decl_all_ref_names d acc)
            else call_site_roots term_lookup rest acc,
    }

def expand_decls_graph_go (scope : Scope) (whole_graph_decls : List Decl) (target : List Decl) (raw_target : List Decl) (dep_modules : List ModuleInfo) : Result String GraphExpansion :=
    let registry : List DeclGenEntry := build_decl_gen_registry whole_graph_decls in
    let graph_subst : List Decl := decl_gen_subst_decls registry whole_graph_decls in
    let target_subst : List Decl := decl_gen_subst_decls registry target in
    let raw_subst : List Decl := decl_gen_subst_decls registry raw_target in
    let substituted : Bool :=
        has_decl_gen_expansion registry whole_graph_decls || has_decl_gen_expansion registry target in
    // The TERM-macro registry the whole-graph pass resolves against: the
    // target's own definitions shadow dependencies', matching the
    // reference's "current module's macros take priority". Without this,
    // a `use init::format {fmt}` call site has no registry entry at all
    // (the per-file pass sees only its own file's `defmacro`s).
    let term_registry : List TermMacroEntry :=
        list_append (build_term_macro_registry raw_target) (build_term_macro_registry whole_graph_decls) in
    let term_lookup : Identifier -> Option Term := fn id => lookup_term_macro term_registry id in
    // `raw_changed`: a registered decl-gen call anywhere in the RAW target
    // (its body may or may not contain a `reflect_type_info!`), a
    // `reflect_type_info!` call left in the substituted raw target, or a
    // term-position call the term pass will expand. All mean the raw list
    // changes, so the main module's own `decl_list` must be replaced with
    // `raw_target`.
    let raw_changed : Bool :=
        has_decl_gen_expansion registry raw_target
            || has_meta_intrinsic_call raw_subst
            || decls_have_live_term_call term_lookup raw_subst in
    let reflect_needed : Bool :=
        has_meta_intrinsic_call graph_subst
            || has_meta_intrinsic_call target_subst
            || has_meta_intrinsic_call raw_subst in
    // The expensive preparation below (elaborating the whole graph for
    // real execution) is paid only when there is something to expand.
    let term_needed : Bool :=
        decls_have_live_term_call term_lookup graph_subst
            || decls_have_live_term_call term_lookup target_subst
            || decls_have_live_term_call term_lookup raw_subst in
    if Bool.or reflect_needed term_needed then
        let inds : List Inductive := collect_inductives whole_graph_decls in
        let empty_locs : LocalScope := { vars := List.empty, parent := Option.none } in
        // `dispatched` is the expansion ENVIRONMENT, not the graph that
        // gets checked or compiled: it is what `resolve_one_reflect_call`
        // evaluates the named meta-def against (`meta_eval_invoke`), so it
        // has to be resolvable for real execution.
        //
        // A whole-graph `validate_no_unresolved_class_calls` used to run
        // here, on this same list, as a fail-fast. It cannot survive
        // derives: a file that derives (`p1 == p2` over a `#[derive BEq]`
        // type) legitimately has an unresolvable `BEq.beq` call in it at
        // this point -- the instance the derive is about to generate does
        // not exist yet, and once it does it is a RAW decl awaiting the
        // codegen pipeline's own promotion pass, so no resolution of a
        // prepared list can see it either. The check now lives where the
        // resolution actually happens, over the decls the run will really
        // use: `codegen.emit`'s and `codegen.test_driver`'s own
        // `validate_no_unresolved_class_calls` on the reachable closure of
        // the fully-prepared graph. Nothing narrows for a non-derive file:
        // this validation only ever ran when a `reflect_type_info!` call
        // was present in the graph, and the downstream gate runs the same
        // check unconditionally.
        // Only what a meta-def can reach is elaborated. A def that fails to
        // elaborate, or one the closure misses, fails the meta-def that
        // lowers it, and that error fails the build.
        let elab_one : Decl -> Result String Decl := fn d => elaborate_decl_with_scope d scope empty_locs in
        let roots : List String :=
            meta_env_roots registry term_registry term_lookup graph_subst target_subst raw_subst in
        let narrow : List Decl := meta_env_decls elab_one whole_graph_decls roots in
        expand_with_env registry inds narrow term_lookup graph_subst target_subst raw_subst dep_modules raw_changed
    else
        let unexpanded : GraphExpansion :=
            { graph := graph_subst, target := target_subst, raw_target := raw_subst, changed := substituted, raw_changed := raw_changed, raw_all := List.empty } in
        Result.ok unexpanded

// ─── The same graph pass over `DeclS` (S5.4) ─────────────────────────
//
// The pass itself is the legacy one's twin, declaration shape for
// declaration shape. The one thing that stays legacy is the meta-def
// EVALUATION environment: `meta_env_decls_s` embeds a reachable def and
// elaborates it to a `Decl` exactly once (the evaluator is `Term`-shaped),
// and every other declaration is embedded verbatim. Everything the pass
// reads or produces for the program itself -- the decl-gen substitution,
// the derive bridge, the reflect calls, the raw lists -- is `DeclS`, so a
// generated declaration enters the pipeline where a parsed one does.

pub struct GraphExpansionS {
    graph : List DeclS,
    target : List DeclS,
    /// The same expansion applied to the target's own RAW decl list -- the
    /// `DeclS` twin of `GraphExpansion.raw_target`.
    raw_target : List DeclS,
    changed : Bool,
    raw_changed : Bool,
    /// One entry per DEPENDENCY module whose own raw surface decl list
    /// gained output, as `(path, decls)`.
    raw_all : List (Pair ModulePath (List DeclS)),
}

def is_meta_intrinsic_call_s (d : DeclS) : Bool :=
    match d {
        DeclS.macro_call_ds name _ =>
            id_eq name (Identifier.id "reflect_type_info") || id_eq name (Identifier.id "meta"),
        _ => false,
    }

#[partial]
def has_meta_intrinsic_call_s (decls : List DeclS) : Bool :=
    match decls {
        List.empty => false,
        List.cons d rest => if is_meta_intrinsic_call_s d then true else has_meta_intrinsic_call_s rest,
    }

def decl_gen_subst_one_s (registry : List DeclGenEntryS) (d : DeclS) : List DeclS :=
    match d {
        DeclS.macro_call_ds name args =>
            match lookup_decl_gen_s registry name {
                Option.some entry =>
                    match entry {
                        DeclGenEntryS.dg_entry_s { params, decl_list, .. } =>
                            match expand_decl_gen_call_s params decl_list args {
                                Option.some expanded => expanded,
                                Option.none => List.cons d List.empty,
                            },
                    },
                Option.none => List.cons d List.empty,
            },
        _ => List.cons d List.empty,
    }

#[partial]
def decl_gen_subst_decls_s (registry : List DeclGenEntryS) (decls : List DeclS) : List DeclS :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            List.append (decl_gen_subst_one_s registry d)
                (List.append (derive_bridge_decls_s registry d) (decl_gen_subst_decls_s registry rest)),
    }

def resolve_one_reflect_call_s
    (inds : List Inductive) (dispatched : List Decl) (d : DeclS)
    : Result String (List DeclS) :=
    match d {
        DeclS.macro_call_ds name args =>
            let label : String := String.concat (show_identifier name) "!: " in
            match args {
                List.cons t_arg rest1 =>
                    match rest1 {
                        List.cons meta_ref _ =>
                            match surface_free_var_name t_arg {
                                Option.none =>
                                    Result.err (String.concat label "T argument must be a plain type name"),
                                Option.some t_name =>
                                    match find_inductive_by_bare_name inds t_name {
                                        Option.none =>
                                            Result.err (String.concat label (String.concat "unknown type " t_name)),
                                        Option.some ind =>
                                            match surface_free_var_name meta_ref {
                                                Option.none =>
                                                    Result.err (String.concat label
                                                        "meta-def argument must be a plain name"),
                                                Option.some meta_name =>
                                                    match build_type_info_value ind {
                                                        Result.err e => Result.err e,
                                                        Result.ok type_info_v =>
                                                            match meta_eval_invoke dispatched
                                                                (NamePath.mk (List.cons (Identifier.id meta_name) List.empty))
                                                                type_info_v {
                                                                Result.err e => Result.err e,
                                                                Result.ok result_v =>
                                                                    reify_decls_value_to_decls_s result_v,
                                                            },
                                                    },
                                            },
                                    },
                            },
                        List.empty => Result.err (String.concat label "expected 2 arguments (T, meta_def)"),
                    },
                List.empty => Result.err (String.concat label "expected 2 arguments (T, meta_def)"),
            },
        _ => Result.err "resolve_one_reflect_call_s: expected a meta! surface macro call",
    }

#[partial]
def resolve_reflect_calls_s (inds : List Inductive) (dispatched : List Decl) (decls : List DeclS)
    : Result String (List DeclS) :=
    match decls {
        List.empty => Result.ok List.empty,
        List.cons d rest =>
            if is_meta_intrinsic_call_s d then
                match resolve_one_reflect_call_s inds dispatched d {
                    Result.err e => Result.err e,
                    Result.ok new_decls =>
                        match resolve_reflect_calls_s inds dispatched rest {
                            Result.err e => Result.err e,
                            Result.ok rest_decls => Result.ok (List.append new_decls rest_decls),
                        },
                }
            else
                match resolve_reflect_calls_s inds dispatched rest {
                    Result.err e => Result.err e,
                    Result.ok rest_decls => Result.ok (List.cons d rest_decls),
                },
    }

def decl_gen_call_expands_s (registry : List DeclGenEntryS) (d : DeclS) : Bool :=
    match d {
        DeclS.macro_call_ds name _ =>
            match lookup_decl_gen_s registry name {
                Option.some _ => true,
                Option.none => false,
            },
        _ => false,
    }

#[partial]
def has_decl_gen_expansion_s (registry : List DeclGenEntryS) (decls : List DeclS) : Bool :=
    match decls {
        List.empty => false,
        List.cons d rest =>
            if decl_gen_call_expands_s registry d then true else has_decl_gen_expansion_s registry rest,
    }

/// The dependency-module pass over `(path, surface decls)` pairs.
#[partial]
def expand_dep_modules_raw_s
    (registry : List DeclGenEntryS) (inds : List Inductive) (dispatched : List Decl)
    (term_lookup : Identifier -> Option Surface) (meta_ctx : MetaIntrinsicCtx)
    (mods : List (Pair ModulePath (List DeclS)))
    : Result String (List (Pair ModulePath (List DeclS))) :=
    match mods {
        List.empty => Result.ok List.empty,
        List.cons m rest =>
            match m {
                Pair.pair mp decls =>
                    match expand_dep_modules_raw_s registry inds dispatched term_lookup meta_ctx rest {
                        Result.err e => Result.err e,
                        Result.ok tail =>
                            let subst : List DeclS := decl_gen_subst_decls_s registry decls in
                            let term_changed : Bool := decls_have_live_term_call_s term_lookup subst in
                            let changed : Bool :=
                                has_decl_gen_expansion_s registry decls
                                    || has_meta_intrinsic_call_s subst || term_changed in
                            if changed then
                                match expand_decls_terms_res_s
                                    (fn t => surface_expand_term_with_meta term_lookup meta_ctx t) subst {
                                    Result.err e => Result.err e,
                                    Result.ok term_final =>
                                        match resolve_reflect_calls_s inds dispatched term_final {
                                            Result.err e => Result.err e,
                                            Result.ok final => Result.ok (List.cons (Pair.pair mp final) tail),
                                        },
                                }
                            else Result.ok tail,
                    },
            },
    }

/// `replace_module_decls`, applied once per `(ModulePath, List DeclS)`
/// entry -- each call only ever touches the ONE module its own path
/// names, so folding this over `raw_all` patches every dependency module
/// that gained decl-gen output without disturbing any other.
#[partial]
def replace_many_module_decls (entries : List (Pair ModulePath (List DeclS))) (mods : List ModuleInfo)
    : List ModuleInfo :=
    match entries {
        List.empty => mods,
        List.cons e rest =>
            match e { Pair.pair mp decls => replace_many_module_decls rest (replace_module_decls mp decls mods) },
    }

/// `loaded` with every DEPENDENCY module named in `entries` patched the
/// same way `replace_main_decls` patches the target -- see
/// `GraphExpansion.raw_all`'s own doc comment. `entries` never names the
/// main module (`expand_dep_modules_raw`'s caller excludes it), so only
/// `all_modules` needs the walk; `main_module` is untouched.
def replace_dep_module_decls (loaded : LoadedModules) (entries : List (Pair ModulePath (List DeclS)))
    : LoadedModules :=
    match loaded {
        LoadedModules.mk main all => LoadedModules.mk main (replace_many_module_decls entries all)
    }

#[partial]
def dep_module_derive_handler_regs_s (mods : List (Pair ModulePath (List DeclS))) : List DeriveHandlerReg :=
    match mods {
        List.empty => List.empty,
        List.cons m rest =>
            match m {
                Pair.pair mp decls =>
                    list_append (derive_handler_regs_of_decls_s mp decls)
                        (dep_module_derive_handler_regs_s rest),
            },
    }

/// `expand_decls_graph`'s surface twin: the definition-site checks first,
/// then the duplicate derive-target validation.
def expand_decls_graph_s
    (scope : Scope) (whole_graph_decls : List DeclS) (target : List DeclS)
    (raw_target : List DeclS) (dep_modules : List (Pair ModulePath (List DeclS)))
    : Result String GraphExpansionS :=
    match check_macro_declarations_s raw_target {
        Option.some e => Result.err e,
        Option.none =>
            match check_macro_uses_s raw_target {
                Option.some e => Result.err e,
                Option.none => expand_decls_graph_checked_s scope whole_graph_decls target raw_target dep_modules,
            },
    }

def expand_decls_graph_checked_s
    (scope : Scope) (whole_graph_decls : List DeclS) (target : List DeclS)
    (raw_target : List DeclS) (dep_modules : List (Pair ModulePath (List DeclS)))
    : Result String GraphExpansionS :=
    let regs : List DeriveHandlerReg :=
        list_append (derive_handler_regs_of_decls_s scope.module_id raw_target)
            (dep_module_derive_handler_regs_s dep_modules) in
    match find_duplicate_derive_target regs {
        Option.some dup =>
            match dup {
                Pair.pair first second =>
                    Result.err
                        ("duplicate derive target `" ++ show_identifier first.dr_target
                            ++ "`: registered by macro `" ++ show_identifier first.dr_macro
                            ++ "` in module `" ++ show_module_path first.dr_module
                            ++ "` and macro `" ++ show_identifier second.dr_macro
                            ++ "` in module `" ++ show_module_path second.dr_module ++ "`"),
            },
        Option.none =>
            // §4.3, surface twin: a `#[derive X]` that resolves to no macro
            // is reported rather than silently generating nothing.
            match check_derive_targets_registered_s (build_decl_gen_registry_s whole_graph_decls) raw_target {
                Option.some e => Result.err e,
                Option.none => expand_decls_graph_go_s scope whole_graph_decls target raw_target dep_modules,
            },
    }

/// The term, reflect and dependency passes over `DeclS`, with the same
/// `dispatched` (elaborated meta-def) environment as the legacy pass.
def expand_with_env_s
    (registry : List DeclGenEntryS) (inds : List Inductive) (dispatched : List Decl)
    (term_lookup : Identifier -> Option Surface) (graph_subst : List DeclS)
    (target_subst : List DeclS) (raw_subst : List DeclS)
    (dep_modules : List (Pair ModulePath (List DeclS))) (raw_changed : Bool)
    : Result String GraphExpansionS :=
    let meta_ctx : MetaIntrinsicCtx := {
        mic_dispatched := dispatched,
        mic_inductives := inds,
    } in
    let expand_terms : Surface -> Result String Surface :=
        fn t => surface_expand_term_with_meta term_lookup meta_ctx t in
    match expand_decls_terms_res_s expand_terms graph_subst {
        Result.err e => Result.err e,
        Result.ok graph_term =>
            match expand_decls_terms_res_s expand_terms target_subst {
                Result.err e => Result.err e,
                Result.ok target_term =>
                    match expand_decls_terms_res_s expand_terms raw_subst {
                        Result.err e => Result.err e,
                        Result.ok raw_term =>
                            match resolve_reflect_calls_s inds dispatched graph_term {
                                Result.err e => Result.err e,
                                Result.ok graph_final =>
                                    match resolve_reflect_calls_s inds dispatched target_term {
                                        Result.err e => Result.err e,
                                        Result.ok target_final =>
                                            match resolve_reflect_calls_s inds dispatched raw_term {
                                                Result.err e => Result.err e,
                                                Result.ok raw_final =>
                                                    match expand_dep_modules_raw_s registry inds dispatched
                                                        term_lookup meta_ctx dep_modules {
                                                        Result.err e => Result.err e,
                                                        Result.ok raw_all_final =>
                                                            let expanded : GraphExpansionS := {
                                                                graph := graph_final,
                                                                target := target_final,
                                                                raw_target := raw_final,
                                                                changed := true,
                                                                raw_changed := raw_changed,
                                                                raw_all := raw_all_final,
                                                            } in
                                                            Result.ok expanded,
                                                    },
                                            },
                                    },
                            },
                    },
            },
    }

def meta_env_roots_s
    (registry : List DeclGenEntryS) (term_registry : List TermMacroEntryS)
    (term_lookup : Identifier -> Option Surface) (graph_subst : List DeclS)
    (target_subst : List DeclS) (raw_subst : List DeclS) : List String :=
    let acc0 : List String := decl_gen_roots_s registry (term_macro_roots_s term_registry List.empty) in
    let acc1 : List String := call_site_roots_s term_lookup graph_subst acc0 in
    call_site_roots_s term_lookup raw_subst (call_site_roots_s term_lookup target_subst acc1)

#[partial]
def term_macro_roots_s (entries : List TermMacroEntryS) (acc : List String) : List String :=
    match entries {
        List.empty => acc,
        List.cons e rest => match e {
            TermMacroEntryS.tm_entry_s _name body => term_macro_roots_s rest (surface_ref_names body acc),
        },
    }

#[partial]
def decl_gen_roots_s (entries : List DeclGenEntryS) (acc : List String) : List String :=
    match entries {
        List.empty => acc,
        List.cons e rest => match e {
            DeclGenEntryS.dg_entry_s { decl_list, .. } =>
                decl_gen_roots_s rest (decls_all_ref_names_s decl_list acc),
        },
    }

#[partial]
def call_site_roots_s (term_lookup : Identifier -> Option Surface) (decls : List DeclS)
    (acc : List String) : List String :=
    match decls {
        List.empty => acc,
        List.cons d rest =>
            if is_meta_intrinsic_call_s d || decls_have_live_term_call_s term_lookup [d]
            then call_site_roots_s term_lookup rest (decl_all_ref_names_s d acc)
            else call_site_roots_s term_lookup rest acc,
    }

def expand_decls_graph_go_s
    (scope : Scope) (whole_graph_decls : List DeclS) (target : List DeclS)
    (raw_target : List DeclS) (dep_modules : List (Pair ModulePath (List DeclS)))
    : Result String GraphExpansionS :=
    let registry : List DeclGenEntryS := build_decl_gen_registry_s whole_graph_decls in
    let graph_subst : List DeclS := decl_gen_subst_decls_s registry whole_graph_decls in
    let target_subst : List DeclS := decl_gen_subst_decls_s registry target in
    let raw_subst : List DeclS := decl_gen_subst_decls_s registry raw_target in
    let substituted : Bool :=
        has_decl_gen_expansion_s registry whole_graph_decls || has_decl_gen_expansion_s registry target in
    let term_registry : List TermMacroEntryS :=
        list_append (build_term_macro_registry_s raw_target) (build_term_macro_registry_s whole_graph_decls) in
    let term_lookup : Identifier -> Option Surface := fn id => lookup_term_macro_s term_registry id in
    let raw_changed : Bool :=
        has_decl_gen_expansion_s registry raw_target
            || has_meta_intrinsic_call_s raw_subst
            || decls_have_live_term_call_s term_lookup raw_subst in
    let reflect_needed : Bool :=
        has_meta_intrinsic_call_s graph_subst
            || has_meta_intrinsic_call_s target_subst
            || has_meta_intrinsic_call_s raw_subst in
    let term_needed : Bool :=
        decls_have_live_term_call_s term_lookup graph_subst
            || decls_have_live_term_call_s term_lookup target_subst
            || decls_have_live_term_call_s term_lookup raw_subst in
    if Bool.or reflect_needed term_needed then
        let inds : List Inductive := collect_inductives_s whole_graph_decls in
        let empty_locs : LocalScope := { vars := List.empty, parent := Option.none } in
        // Meta defs are evaluated as `Term`: embed the reachable surface
        // defs (one decl each) and elaborate those; nothing else is paid.
        let elab_one : DeclS -> Result String Decl := fn d =>
            match surface_decl_to_legacy d {
                List.cons only _ => elaborate_decl_with_scope only scope empty_locs,
                List.empty => Result.err "empty surface declaration",
            } in
        let roots : List String :=
            meta_env_roots_s registry term_registry term_lookup graph_subst target_subst raw_subst in
        let narrow : List Decl := meta_env_decls_s elab_one whole_graph_decls roots in
        expand_with_env_s registry inds narrow term_lookup graph_subst target_subst raw_subst dep_modules raw_changed
    else
        let unexpanded : GraphExpansionS := {
            graph := graph_subst,
            target := target_subst,
            raw_target := raw_subst,
            changed := substituted,
            raw_changed := raw_changed,
            raw_all := List.empty,
        } in
        Result.ok unexpanded

/// `replace_module_decls` patches a module's own SURFACE decl list (the raw
/// form the pre-check chain consumes).
#[partial]
def replace_module_decls (target_mp : ModulePath) (decls : List DeclS) (mods : List ModuleInfo)
    : List ModuleInfo :=
    match mods {
        List.empty => List.empty,
        List.cons m rest =>
            let chosen : List DeclS :=
                if modpath_eq m.path target_mp then decls else m.decl_list in
            let m2 : ModuleInfo := ModuleInfo.mk m.path m.file_path chosen in
            List.cons m2 (replace_module_decls target_mp decls rest)
    }

/// `loaded` with the MAIN module's own `decl_list` replaced by `decls` --
/// in both the `main_module` field and the matching entry of
/// `all_modules`. The two are separate lists and both have to agree:
/// test discovery and the `main`-rename step read `get_loaded_main`,
/// while everything that compiles reads `get_loaded_all`.
///
/// This is how decl-gen macro output (`#[derive ...]`'s generated
/// instances and lenses, `derive_beq! Point`'s) reaches the codegen
/// pipeline -- spliced into the module that wrote the macro call, in the
/// RAW form that pipeline expects. See `GraphExpansion`'s own doc
/// comment for why the prepared form is not an alternative.
def replace_main_decls (loaded : LoadedModules) (target_mp : ModulePath) (decls : List DeclS)
    : LoadedModules :=
    match loaded {
        LoadedModules.mk main all =>
            let new_main : ModuleInfo := ModuleInfo.mk main.path main.file_path decls in
            let new_all : List ModuleInfo := replace_module_decls target_mp decls all in
            LoadedModules.mk new_main new_all
    }

/// THE canonical front-end pipeline: parse -> load the full transitive
/// dependency graph (prelude/init always seeded, via `load_file_modules`)
/// -> flatten -> resolve infixes -> promote instance methods to concrete
/// defs -> thread constraint dict params -> build ONE Scope from the
/// result. `elaborated_decls` is the fully-prepared whole-graph list
/// codegen will eventually consume directly (Stage 3).
///
/// `check_deps` controls what `target_decls` (what actually gets body-
/// type-checked, via `check_module_with_scope`) is built from:
///   - `false`: only the requested file's OWN decls (pre-elaboration on
///     this specific field doesn't matter -- `target_decls` is only ever
///     fed into `check_module_with_scope`, which type-checks each `Def`'s
///     own `.term` against `scope`, and `scope` itself already reflects
///     every elaboration pass below) -- dependencies contribute only
///     signatures to `scope`, their own bodies are never verified. Fast,
///     and what to use for isolating "did THIS file break".
///   - `true`: the fully-prepared WHOLE-GRAPH decl list (`dict_paramed_flat`,
///     already computed below for `scope`/`elaborated_decls` -- reused
///     directly here, no second pass needed) -- every dependency's own
///     declarations get body-checked too, not just scoped. Slower
///     (checks everything reachable, once per call), but the check
///     actually named "check"/"compile"/"test" should mean: verifying a
///     file also verifies what it depends on.
///
/// **`true` is not usable, and the reason is not cost.** Measured
/// 2026-09-23: it hands `check_module_with_scope` a multi-module decl
/// list, and that function also runs `check_termination_all` over
/// whatever it is given -- a pass whose own doc comment
/// (`lang/src/termination.mo`) states its precondition, one module's own
/// declarations before qualification, which is what makes its name-half
/// comparison sound. On a closure it reports 188 spurious
/// `No recursive parameters found for '__Dict_...'` diagnostics across 7
/// of 18 `slow_tests/typecheck_init_tests.mo` tests, and its
/// cubic-in-|defs| cost does not finish on this compiler's own ~2200-decl
/// closure. Making it usable means running the termination half once per
/// OWNING module rather than over the flat list -- the grouping exists
/// upstream as `embed_modules_and_groups`' `List DeclGroup` and is
/// flattened away before the checker sees it. Nothing needs it today:
/// the sweep's check phase body-checks every `.mo` file in the corpus as
/// its own target, so every dependency is covered without this flag.
/// Full measurements and the code shape:
/// `plans/bootstrapping/check-deps-memory-blowup.md`.
/// The post-expansion scope, as its own def so the struct literal has a
/// declared return type to desugar against -- see the call site for why
/// neither an inline literal nor an annotated `let` inside the branch
/// works there.
#[partial]
def rebuild_target_scope (target_mp : ModulePath) (decls : List DeclS) : Scope :=
    let sd : ScopeData :=
        refine_scope_instances_s decls (build_scope_from_decls_s target_mp decls) in
    { module_id := target_mp, scope := sd, parent := Option.none, elaboration_pass := false }

/// Read the target module from disk and elaborate it. The shape every
/// non-server caller wants; `check_file_cached` and `elaborate_loaded_
/// modules` both land here.
#[partial]
pub def elaborate_loaded_modules_cached (file_path : String) (check_deps : Bool) (cache : ModuleInfoCache) (verbose : Bool) : IO ElaboratedAndCache :=
    elaborate_loaded_modules_cached_go file_path check_deps Option.none cache verbose

/// The real body; `source` is threaded down to the target module's load,
/// so a language server can elaborate a buffer. `Option.none` is every
/// existing caller -- see the wrapper above.
/// The post-load half of `elaborate_loaded_modules_cached_go`, split out so
/// an in-memory caller (the browser REPL's engine) can run the exact same
/// preparation the CLI runs, without a filesystem. Pure: no reads, no
/// manifest/use-completeness gates, and no `bench_step` -- those timing
/// spans inside this half collapse to the caller's one aggregate line,
/// which is the deliberate cost of sharing one implementation.
///
/// Everything below is the original body's shape unchanged: one scope for
/// the whole visible graph, the same infix/promotion/dict-param passes, and
/// the same guarded post-expansion scope rebuild.
pub def elaborate_loaded_modules_pure
    (loaded : LoadedModules) (check_deps : Bool) : Result String ElaboratedModules :=
    let target_module : ModuleInfo := get_loaded_main loaded in
    let target_path : ModulePath := target_module.path in
    elaborate_loaded_modules_pure_for_targets loaded [target_path] check_deps

/// `elaborate_loaded_modules_pure` with every TARGET of a batch named.
///
/// The only difference from the single-target half is the visible
/// flatten: every named target keeps its own `priv` decls, every other
/// module's are dropped. Everything else -- the infix/promotion/dict-param
/// passes, the one scope, the whole-graph expansion, `known_names` -- is
/// built once over the union, which is what lets a multi-file `check`
/// stop re-elaborating the closure per file. The expansion's own
/// "target" is still the first loaded module (`get_loaded_main`); a batch
/// caller checks the other targets against the resulting shared scope.
///
/// `embed_modules_and_groups` is the entry: it builds the `priv`-filtered
/// groups in one walk (see its own note). Every module stays on the surface
/// tree, so the main module is simply one of them.
pub def elaborate_loaded_modules_pure_for_targets
    (loaded : LoadedModules) (targets : List ModulePath) (check_deps : Bool)
    : Result String ElaboratedModules :=
    let main : ModuleInfo := get_loaded_main loaded in
    match embed_modules_and_groups check_deps targets (get_loaded_all loaded) List.empty List.empty {
        Pair.pair all_visible decl_groups =>
            elaborate_loaded_modules_groups
                (make_loaded_modules main all_visible) decl_groups check_deps,
    }

/// The infix table, in the order `decl_groups_flatten` gave it: group order
/// preserved, each group's own decls in order.
#[partial]
def collect_infixes_groups (groups : List DeclGroupS) : List Infix :=
    match groups {
        List.empty => List.empty,
        List.cons g rest => list_append (collect_infixes_s g.decls) (collect_infixes_groups rest),
    }

/// Resolve one group's infix uses and KEEP the surface tree: C7/C8 chain
/// after this, so the single embed happens at elaboration's boundary.
def group_resolve_infix (infixes : List Infix) (g : DeclGroupS) : DeclGroupS :=
    DeclGroupS.mk g.path (resolve_infix_decls_s infixes g.decls)

#[partial]
def groups_resolve_infix (infixes : List Infix) (groups : List DeclGroupS) : List DeclGroupS :=
    match groups {
        List.empty => List.empty,
        List.cons g rest =>
            List.cons (group_resolve_infix infixes g) (groups_resolve_infix infixes rest),
    }

/// S5.2: the pre-check chain (infix -> promotion -> dictionary
/// parameters) over the surface tree. This is the shared entry both the
/// checker path and `compile_input_of_modules` use, so the build path runs
/// the same passes over the same qualified tree.
pub def precheck_decl_groups (groups : List DeclGroupS) : List DeclGroupS :=
    let infixes : List Infix := collect_infixes_groups groups in
    let resolved : List DeclGroupS := groups_resolve_infix infixes groups in
    let promoted : List DeclGroupS := promote_instance_decl_groups_s resolved in
    add_constraint_dict_params_decl_groups_s promoted

/// The build front end's first half (S5.6): the post-pre-check scope and
/// the embedded declaration list. The pre-check chain and the scope build
/// both run on `DeclS`, and the list is embedded ONCE -- per declaration, at
/// this boundary -- for the desugaring/elaboration that follows.
pub struct PreparedDecls {
    scope : Scope,
    decls : List Decl,
}

pub def prepare_decl_groups (target_mp : ModulePath) (groups : List DeclGroupS) : PreparedDecls :=
    let prepared : List DeclGroupS := precheck_decl_groups groups in
    let flat : List DeclS := decl_groups_s_flatten prepared in
    // ONE owner -- the target's -- exactly as the pre-S5.7 build did
    // (`build_scope_from_decls target_mp flat`). The checker's elaborated
    // scope stamps each group's own path (`build_scope_from_groups_s`); the
    // BUILD's elaboration resolves class-method dictionary calls against
    // the target-stamped shape, and switching it to per-group owners
    // changed the answer: acorn's `Copy` defaults stopped resolving
    // (`no instance of Copy for (Pair ...)`). Keep parity with the proven
    // build path here; moving it is S5.8's job, with the checker.
    let scope_data : ScopeData :=
        refine_scope_instances_s flat (build_scope_from_decls_s target_mp flat) in
    let scope : Scope :=
        { module_id := target_mp, scope := scope_data, parent := Option.none, elaboration_pass := false } in
    { scope := scope, decls := surface_decls_to_legacy flat }

/// Every module as an UNFILTERED group, in the pipeline's order (REVERSE
/// load order, each module's decls in order -- exactly what
/// `collect_all_decls_from_modules` produced and what
/// `embed_modules_and_groups` builds). The build path compiles every
/// module's declarations, so no `priv` filter applies here -- unlike
/// `embed_modules_and_groups`, which is the checker's `priv`-scoped view.
pub def module_decl_groups_unfiltered (mods : List ModuleInfo) : List DeclGroupS :=
    List.reverse (List.map (fn (m : ModuleInfo) => DeclGroupS.mk m.path m.decl_list) mods)

/// THE elaboration pipeline (S5.4): the pre-check chain, the scope build and
/// the graph pass all run on the surface tree, and the ONE embed happens
/// after the graph pass -- only for the two lists `ElaboratedModules` (and
/// therefore the checker and codegen) consume.
def elaborate_loaded_modules_groups
    (loaded : LoadedModules) (decl_groups : List DeclGroupS) (check_deps : Bool)
    : Result String ElaboratedModules :=
    let target_module : ModuleInfo := get_loaded_main loaded in
    let target_mp : ModulePath := target_module.path in
    let infixes : List Infix := collect_infixes_groups decl_groups in
    let dict_paramed : List DeclGroupS := precheck_decl_groups decl_groups in
    let dict_paramed_flat : List DeclS := decl_groups_s_flatten dict_paramed in
    let scope_data : ScopeData :=
        refine_scope_instances_s dict_paramed_flat (build_scope_from_groups_s dict_paramed) in
    let scope : Scope :=
        { module_id := target_mp, scope := scope_data, parent := Option.none, elaboration_pass := false } in
    let target_decls_raw : List DeclS := target_module.decl_list in
    let target_decls_pre : List DeclS :=
        if check_deps then
            dict_paramed_flat
        else
            add_constraint_dict_params_decls_s
                (promote_instance_defs_s (resolve_infix_decls_s infixes target_decls_raw)) in
    let dep_mods : List (Pair ModulePath (List DeclS)) :=
        List.filter_map (fn (m : ModuleInfo) =>
            if modpath_eq m.path target_mp then Option.none
            else Option.some (Pair.pair m.path m.decl_list)) (get_loaded_all loaded) in
    let expansion_result : Result String GraphExpansionS :=
        expand_decls_graph_s scope dict_paramed_flat target_decls_pre target_decls_raw dep_mods in
    match expansion_result {
        Result.err e => Result.err e,
        Result.ok expansion =>
            let dict_paramed2_s : List DeclS := expansion.graph in
            let target_pre2_s : List DeclS := expansion.target in
            let did_change : Bool := expansion.changed in
            let scope2 : Scope :=
                if did_change then rebuild_target_scope target_mp dict_paramed2_s else scope in
            let elaborated_decls : List Checked.Decl := surface_decls_to_checked dict_paramed2_s in
            let known_names : List Identifier := names_of_checked_decls elaborated_decls in
            let target_decls : List Checked.Decl :=
                elaborate_def_typs_checked (surface_decls_to_checked target_pre2_s) known_names in
            let raw_changed : Bool := expansion.raw_changed in
            let loaded_main_patched : LoadedModules :=
                if raw_changed then replace_main_decls loaded target_mp expansion.raw_target else loaded in
            let loaded2 : LoadedModules := replace_dep_module_decls loaded_main_patched expansion.raw_all in
            let elaborated : ElaboratedModules :=
                { scope := scope2, target_decls := target_decls,
                    elaborated_decls := elaborated_decls, loaded := loaded2 } in
            Result.ok elaborated,
    }

// --- Batched check: one load + one elaboration per run -----------------
//
// `check_file_cached` reloads and re-elaborates the whole closure for every
// file, which is O(files x closure) and is why a corpus `check` takes
// minutes. This run-level entry loads each target's closure through the
// shared `ModuleInfoCache`, builds ONE union, gates each target, elaborates
// the union once, and then checks each target's own decls against the
// shared scope. It is the `check` analogue of build's one-pass front end.
//
// Two conservative fallbacks keep it honest: a target whose gate fails or
// that declares a macro/decl-gen beyond the first target falls back to the
// old per-file path for the whole run, so an order-sensitive or
// macro-expanding batch never silently changes an answer.

pub struct BatchCheckResult {
    results : List (Pair String FileCheckResult),
    cache : ModuleInfoCache,
}

struct LoadedBatch {
    loaded : LoadedModules,
    targets : List (Pair String ModulePath),
    cache : ModuleInfoCache,
}

struct LoadedTarget {
    file : String,
    loaded : LoadedModules,
    /// The mote root (`mote.toml`'s directory), or the file's own
    /// directory when it is not inside a mote. Files in one mote share
    /// one batch and therefore one scope; two motes never do.
    group : String,
}

struct LoadedTargets {
    targets : List LoadedTarget,
    cache : ModuleInfoCache,
}

/// Load every target's closure once through the shared parse cache and
/// tag it with its mote root.
#[partial]
def load_targets_go (files : List String) (cache : ModuleInfoCache) (verbose : Bool)
    (acc : List LoadedTarget) : IO (Result String LoadedTargets) :=
    match files {
        List.empty =>
            let out : LoadedTargets := { targets := acc, cache := cache } in
            IO.pure (Result.ok out),
        List.cons f rest => do {
            let lc <- load_file_modules_cached_go f Option.none cache verbose;
            match lc.loaded {
                Result.err e => IO.pure (Result.err e),
                Result.ok lm => do {
                    let base_dir : Path := base_dir_path (extract_directory f);
                    let man <- Mote.discover base_dir;
                    let key : String :=
                        match man {
                            Option.some m => Path.to_string m.dir,
                            Option.none => Path.to_string base_dir,
                        };
                    let target : LoadedTarget := { file := f, loaded := lm, group := key };
                    load_targets_go rest lc.cache verbose (List.append acc [target])
                },
            }
        },
    }

/// Split `rest` into the targets whose group equals `key` and the rest,
/// preserving input order in both halves.
#[partial]
def split_group (key : String) (rest : List LoadedTarget)
    (group : List LoadedTarget) (others : List LoadedTarget)
    : Pair (List LoadedTarget) (List LoadedTarget) :=
    match rest {
        List.empty => Pair.pair (List.reverse group) (List.reverse others),
        List.cons t tail =>
            if String.beq t.group key
            then split_group key tail (List.cons t group) others
            else split_group key tail group (List.cons t others),
    }

#[partial]
def batch_pair_file (pt : Pair String ModulePath) : String :=
    match pt { Pair.pair f _p => f }

#[partial]
def batch_pair_path (pt : Pair String ModulePath) : ModulePath :=
    match pt { Pair.pair _f p => p }

#[partial]
def batch_target_paths (targets : List (Pair String ModulePath)) : List ModulePath :=
    match targets {
        List.empty => List.empty,
        List.cons pt rest =>
            match pt {
                Pair.pair _f mp => List.cons mp (batch_target_paths rest),
            },
    }

/// The per-file gates, run once per target over a `LoadedModules` view
/// whose main is that target. The returned loaded set is unchanged; this
/// exists only to decide whether the batch may run.
#[partial]
def decls_declare_macros (decls : List Decl) : Bool :=
    Bool.not (List.is_empty (build_decl_gen_registry decls))
        || Bool.not (List.is_empty (build_term_macro_registry decls))

#[partial]
def insert_names (names : List Identifier) (seen : NamePathSet)
    : Option NamePathSet :=
    match names {
        List.empty => Option.some seen,
        List.cons n rest =>
            let key : NamePath := NamePath.mk (List.cons n List.empty) in
            if name_path_set_member key seen
            then Option.none
            else insert_names rest (name_path_set_insert key seen),
    }

#[partial]
def ctor_names (ctors : List InductConstructor) : List Identifier :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                InductConstructor.mk n _params _typ =>
                    List.cons (Identifier.id (show_name_path n)) (ctor_names rest),
            },
    }

#[partial]
def method_names (methods : List ClassDef) : List Identifier :=
    match methods {
        List.empty => List.empty,
        List.cons m rest =>
            match m {
                ClassDef.mk n _typ _default => List.cons n (method_names rest),
            },
    }

/// Every bare name a declaration introduces: its own name plus, for an
/// inductive, every constructor, and for a class, every method. A shared
/// scope resolves constructor and method names by bare name too, so the
/// collision gate must see them. Struct `mk` is deliberately absent: it is
/// the one universally shared constructor and is owner-disambiguated.
#[partial]
def decl_all_names (d : Decl) : List Identifier :=
    let own : List Identifier := names_of_decls (List.cons d List.empty) in
    match d {
        Decl.inductive_d i =>
            match i {
                Inductive.mk _name _params _typ ctors _attrs _vis =>
                    List.append own (ctor_names ctors),
            },
        Decl.class_d c =>
            match c {
                Class.mk _name _params _constraints methods _vis _sort _ =>
                    List.append own (method_names methods),
            },
        _ => own,
    }

#[partial]
def insert_decl_names (decls : List Decl) (seen : NamePathSet)
    : Option NamePathSet :=
    match decls {
        List.empty => Option.some seen,
        List.cons d rest =>
            match insert_names (decl_all_names d) seen {
                Option.none => Option.none,
                Option.some seen2 => insert_decl_names rest seen2,
            },
    }

#[partial]
def collect_module_names (mods : List ModuleInfo) (seen : NamePathSet)
    : Option NamePathSet :=
    match mods {
        List.empty => Option.some seen,
        List.cons m rest =>
            match insert_decl_names (module_decls_of m) seen {
                Option.none => Option.none,
                Option.some seen2 => collect_module_names rest seen2,
            },
    }

/// Whether two modules in this set declare the same bare name anywhere
/// (def, type, constructor, class, method). A shared scope cannot answer
/// such a name per module before the canonical-key work lands, so the
/// batch falls back to the per-file path for the whole group: same
/// diagnostics, no collision ever resolved by load order.
#[partial]
def group_has_name_collisions (mods : List ModuleInfo) : Bool :=
    match collect_module_names mods name_path_set_empty {
        Option.some _ => false,
        Option.none => true,
    }

#[partial]
def target_has_macros (t : LoadedTarget) : Bool :=
    let m : ModuleInfo := get_loaded_main t.loaded in
    decls_declare_macros (module_decls_of m)

/// Split a group into the targets the batch may elaborate together and the
/// ones that declare a macro/decl-gen. The latter are checked through the
/// ordinary per-file path: their expansion registers macros, and a shared
/// registry would make priority target-dependent. Excluding just those,
/// rather than the whole group, keeps a corpus with two macro snippets from
/// disabling the batch for every other file.
#[partial]
def split_macro_targets (targets : List LoadedTarget)
    (batchable : List LoadedTarget) (macro_targets : List LoadedTarget)
    : Pair (List LoadedTarget) (List LoadedTarget) :=
    match targets {
        List.empty => Pair.pair (List.reverse batchable) (List.reverse macro_targets),
        List.cons t rest =>
            if target_has_macros t
            then split_macro_targets rest batchable (List.cons t macro_targets)
            else split_macro_targets rest (List.cons t batchable) macro_targets,
    }

/// The infix table across every loaded module's OWN surface decls. The
/// batch checker resolves each target's raw declarations, and those still
/// carry `infix` declarations (a checked list does not).
#[partial]
def collect_infixes_loaded (mods : List ModuleInfo) : List Infix :=
    match mods {
        List.empty => List.empty,
        List.cons m rest => list_append (collect_infixes_s m.decl_list) (collect_infixes_loaded rest),
    }

#[partial]
def elaborated_scope_data (em : ElaboratedModules) : ScopeData := match em {
    ElaboratedModules.mk sc _td _ed _ld =>
        match sc {
            Scope.mk _mid sd _parent _inc => sd,
        },
}

#[partial]
def finish_batch (em : ElaboratedModules) (targets : List (Pair String ModulePath))
    (cache : ModuleInfoCache) (verbose : Bool) : IO BatchCheckResult :=
    let scope_data : ScopeData := elaborated_scope_data em in
    // `elaborated_decls` is checked now, and a checked list has no pre-check
    // forms, so the infix table comes from the loaded modules' surface trees
    // where the `infix` declarations still live.
    let infixes : List Infix := collect_infixes_loaded (get_loaded_all em.loaded) in
    let known : List Identifier := names_of_checked_decls em.elaborated_decls in
    finish_batch_go em targets (get_loaded_all em.loaded) scope_data infixes known cache verbose List.empty

#[partial]
def finish_batch_go (em : ElaboratedModules) (targets : List (Pair String ModulePath))
    (all : List ModuleInfo) (scope_data : ScopeData) (infixes : List Infix)
    (known : List Identifier) (cache : ModuleInfoCache) (verbose : Bool)
    (acc : List (Pair String FileCheckResult)) : IO BatchCheckResult :=
    match targets {
        List.empty =>
            let out : BatchCheckResult := { results := acc, cache := cache } in
            IO.pure out,
        List.cons pt rest => finish_batch_one em pt rest all scope_data infixes known cache verbose acc,
    }

#[partial]
def finish_batch_one (em : ElaboratedModules) (pt : Pair String ModulePath)
    (rest : List (Pair String ModulePath)) (all : List ModuleInfo)
    (scope_data : ScopeData) (infixes : List Infix) (known : List Identifier)
    (cache : ModuleInfoCache) (verbose : Bool)
    (acc : List (Pair String FileCheckResult)) : IO BatchCheckResult := do {
    let file : String := batch_pair_file pt;
    let mp : ModulePath := batch_pair_path pt;
    let empty_locs : LocalScope := { vars := List.empty, parent := Option.none };
    let result <- check_one_batch_target file mp all scope_data infixes known empty_locs verbose;
    finish_batch_go em rest all scope_data infixes known cache verbose
        (List.append acc [Pair.pair file result])
}

#[partial]
def check_one_batch_target (file : String) (mp : ModulePath) (all : List ModuleInfo)
    (scope_data : ScopeData) (infixes : List Infix) (known : List Identifier)
    (empty_locs : LocalScope) (verbose : Bool) : IO FileCheckResult :=
    match find_module_info all mp {
        Option.none =>
            let diags : List String := ["error: batch check: target module not found: " ++ file] in
            let r : FileCheckResult := { path := Path.unsafe file, diagnostics := diags, warnings := List.empty } in
            IO.pure r,
        Option.some info => do {
            // The target's own surface decls, run through the same
            // pre-check chain and embedded once for the checker.
            let raw : List DeclS := info.decl_list;
            let prepared : List DeclS :=
                add_constraint_dict_params_decls_s
                    (promote_instance_defs_s (resolve_infix_decls_s infixes raw));
            let decls : List Decl :=
                elaborate_def_typs (surface_decls_to_legacy prepared) known;
            let scope : Scope :=
                { module_id := mp, scope := scope_data, parent := Option.none, elaboration_pass := false };
            let policies <- Mote.policy_of_path (Path.unsafe file);
            let checked <- check_module_with_scope_policies policies scope decls empty_locs
                (Option.some file) verbose;
            let r : FileCheckResult :=
                { path := Path.unsafe file,
                    diagnostics := CheckDiagnostics.errors checked,
                    warnings := CheckDiagnostics.warnings checked };
            IO.pure r
        },
    }

#[partial]
def fallback_check_files (cache : ModuleInfoCache) (files : List String)
    (verbose : Bool) : IO BatchCheckResult :=
    fallback_check_files_go cache files verbose List.empty

#[partial]
def fallback_check_files_go (cache : ModuleInfoCache) (files : List String)
    (verbose : Bool) (acc : List (Pair String FileCheckResult)) : IO BatchCheckResult :=
    match files {
        List.empty =>
            let out : BatchCheckResult := { results := acc, cache := cache } in
            IO.pure out,
        List.cons f rest => do {
            let cc <- check_file_cached cache f verbose;
            match cc {
                FileCheckAndCache.mk result cache2 =>
                    fallback_check_files_go cache2 rest verbose
                        (List.append acc [Pair.pair f result]),
            }
        },
    }

#[partial]
def check_batch_loaded (batch : LoadedBatch) (files : List String)
    (verbose : Bool) : IO BatchCheckResult :=
    match elaborate_loaded_modules_pure_for_targets batch.loaded (batch_target_paths batch.targets) false {
        Result.err e => do {
            batch_fallback_note verbose (String.concat "elaboration failed: " e);
            fallback_check_files batch.cache files verbose
        },
        Result.ok em => finish_batch em batch.targets batch.cache verbose,
    }

#[partial]
def target_pair (t : LoadedTarget) : Pair String ModulePath :=
    let m : ModuleInfo := get_loaded_main t.loaded in
    Pair.pair t.file m.path

#[partial]
def group_target_pairs (group : List LoadedTarget) : List (Pair String ModulePath) :=
    match group {
        List.empty => List.empty,
        List.cons t rest => List.cons (target_pair t) (group_target_pairs rest),
    }

#[partial]
def group_files (group : List LoadedTarget) : List String :=
    match group {
        List.empty => List.empty,
        List.cons t rest => List.cons t.file (group_files rest),
    }

#[partial]
def group_modules_go (group : List LoadedTarget) (acc : List ModuleInfo) : List ModuleInfo :=
    match group {
        List.empty => acc,
        List.cons t rest =>
            group_modules_go rest (union_modules (get_loaded_all t.loaded) acc),
    }

/// The per-file gates, each against that target's OWN closure -- the same
/// loader view the per-file path used. Running them against the group's
/// union instead would rebuild the use-completeness index over every
/// module for every target, which is the one cost this batch must not
/// reintroduce.
#[partial]
def gate_group_targets (group : List LoadedTarget) : IO (Option String) :=
    match group {
        List.empty => IO.pure Option.none,
        List.cons t rest => do {
            let g <- gate_loaded_modules Option.none (Result.ok t.loaded);
            match g {
                Result.err e => IO.pure (Option.some e),
                Result.ok _ => gate_group_targets rest,
            }
        },
    }

#[partial]
def check_batch_group (main_target : LoadedTarget) (group : List LoadedTarget)
    (all : List ModuleInfo) (cache : ModuleInfoCache) (verbose : Bool)
    : IO BatchCheckResult := do {
    let main : ModuleInfo := get_loaded_main main_target.loaded;
    let loaded : LoadedModules := LoadedModules.mk main all;
    let target_pairs : List (Pair String ModulePath) := group_target_pairs group;
    let files : List String := group_files group;
    let batch : LoadedBatch := { loaded := loaded, targets := target_pairs, cache := cache };
    check_batch_loaded batch files verbose
}

/// Why a batch group fell back to the per-file path: each fallback
/// re-elaborates the whole closure once per file, so it must be visible.
def batch_fallback_note (verbose : Bool) (reason : String) : IO Unit :=
    if verbose then println (String.concat "  check batch: per-file fallback: " reason) else IO.pure unit

#[partial]
def fallback_group (group : List LoadedTarget) (cache : ModuleInfoCache)
    (acc : List (Pair String FileCheckResult))
    (pending_rest : List LoadedTarget) (verbose : Bool) (reason : String) : IO BatchCheckResult := do {
    batch_fallback_note verbose (String.concat reason (String.concat ", files: " (I64.to_string (List.length group))));
    let result <- fallback_check_files cache (group_files group) verbose;
    check_groups_go pending_rest result.cache verbose (List.append acc result.results)
}

#[partial]
def check_one_group (group : List LoadedTarget)
    (cache : ModuleInfoCache) (verbose : Bool)
    (acc : List (Pair String FileCheckResult))
    (pending_rest : List LoadedTarget) : IO BatchCheckResult := do {
    let split : Pair (List LoadedTarget) (List LoadedTarget) :=
        split_macro_targets group List.empty List.empty;
    match split {
        Pair.pair batchable macros =>
            match batchable {
                List.empty => fallback_group group cache acc pending_rest verbose "every target declares a macro",
                List.cons main_target batchable_rest => do {
                    let batchable_group : List LoadedTarget := List.cons main_target batchable_rest;
                    let all : List ModuleInfo := group_modules_go batchable_group List.empty;
                    if group_has_name_collisions all
                    then fallback_group group cache acc pending_rest verbose "two modules declare the same bare name"
                    else do {
                        let gate_err <- gate_group_targets batchable_group;
                        match gate_err {
                            Option.some e => fallback_group group cache acc pending_rest verbose (String.concat "gate failed: " e),
                            Option.none => do {
                                let bres <- check_batch_group main_target batchable_group all cache verbose;
                                let _note <- if List.is_empty macros then IO.pure unit
                                    else batch_fallback_note verbose (String.concat "macro-declaring targets: " (I64.to_string (List.length macros)));
                                let mres <- fallback_check_files bres.cache (group_files macros) verbose;
                                check_groups_go pending_rest mres.cache verbose
                                    (List.append (List.append acc bres.results) mres.results)
                            },
                        }
                    }
                },
            },
    }
}

#[partial]
def check_groups_go (pending : List LoadedTarget)
    (cache : ModuleInfoCache) (verbose : Bool)
    (acc : List (Pair String FileCheckResult)) : IO BatchCheckResult :=
    match pending {
        List.empty =>
            let out : BatchCheckResult := { results := acc, cache := cache } in
            IO.pure out,
        List.cons first rest =>
            let split : Pair (List LoadedTarget) (List LoadedTarget) :=
                split_group first.group rest List.empty List.empty in
            match split {
                Pair.pair group others =>
                    let group2 : List LoadedTarget := List.cons first group in
                    check_one_group group2 cache verbose acc others,
            },
    }

/// Check a whole run's files with one closure load and one elaboration
/// per distinct closure. Results are looked up by path, so grouping order
/// does not reach the caller; a load/gate/macro failure falls back to the
/// per-file path for that group, so the answer is the same either way.
#[partial]
pub def check_files_cached (cache : ModuleInfoCache) (files : List String)
    (verbose : Bool) : IO BatchCheckResult := do {
    let loaded <- load_targets_go files cache verbose List.empty;
    match loaded {
        Result.err e => do {
            batch_fallback_note verbose (String.concat "load failed: " e);
            fallback_check_files cache files verbose
        },
        Result.ok lt => check_groups_go lt.targets lt.cache verbose List.empty,
    }
}

#[test]
def test_flatten_for_targets_keeps_a_targets_priv : Bool :=
    let targets : List ModulePath :=
        List.cons (ModulePath.mk (List.cons (Identifier.id "Owner") List.empty)) List.empty in
    let groups : List DeclGroupS :=
        match embed_modules_and_groups false targets
            (List.cons priv_module_info List.empty) List.empty List.empty {
            Pair.pair _mods gs => gs,
        } in
    let flat : List DeclS := decl_groups_s_flatten groups in
    let names : List String :=
        List.map (fn (d : Decl) => show_name_path (Decl.to_name d)) (surface_decls_to_legacy flat) in
    List.any (fn (n : String) => String.beq n "hidden") names

#[partial]
def dummy_loaded_target (name : String) (group_key : String) : LoadedTarget :=
    let mp : ModulePath :=
        ModulePath.mk (List.cons (Identifier.id name) List.empty) in
    let file_name : String := String.concat name ".mo" in
    let mi : ModuleInfo := ModuleInfo.mk mp (Path.unsafe file_name) List.empty in
    let lm : LoadedModules := LoadedModules.mk mi (List.cons mi List.empty) in
    let t : LoadedTarget := { file := file_name, loaded := lm, group := group_key } in
    t

#[test]
def test_split_group_by_mote_preserves_order : Bool :=
    let b := dummy_loaded_target "b" "lang" in
    let c := dummy_loaded_target "c" "init" in
    let split : Pair (List LoadedTarget) (List LoadedTarget) :=
        split_group "lang" (List.cons b (List.cons c List.empty)) List.empty List.empty in
    match split {
        Pair.pair group others =>
            match group {
                List.cons g rest =>
                    String.beq g.file "b.mo" && List.is_empty rest
                        && (match others {
                            List.cons o orest => String.beq o.file "c.mo" && List.is_empty orest,
                            List.empty => false,
                        }),
                List.empty => false,
            },
    }

/// The three pre-elaboration gates the compiled pipeline runs over a
/// loaded set. Manifest enforcement (package-system.md 2a/5d) comes
/// first: a mote reaching into one it never declared, or one that names
/// no target that exists, is a manifest error -- and saying so beats
/// letting it surface as whatever name happens to go missing first.
///
/// Two sibling gates rather than one, each first-error-wins and each
/// independently revertable, so a bisect separates a bad dependency check
/// from a bad target check. The completeness gate needs the ORIGINAL
/// source (pre-expansion decls), so `source` is threaded here; it runs on
/// the main module only, exactly like its host-side twin.
#[partial]
pub def gate_loaded_modules (source : Option String)
    (r : Result String LoadedModules) : IO (Result String LoadedModules) := do {
    let checked_deps <- gate_declared_deps r;
    let targetted_result <- gate_mote_targets checked_deps;
    gate_use_completeness source targetted_result
}

/// The post-load half of the front end, shared by the disk path and the
/// in-memory-main path: gates, then `elaborate_loaded_modules_pure`.
#[partial]
pub def elaborate_loaded_set (source : Option String)
    (loaded_result : Result String LoadedModules) (check_deps : Bool)
    : IO (Result String ElaboratedModules) := do {
    let checked <- gate_loaded_modules source loaded_result;
    return (match checked {
        Result.err e => Result.err e,
        Result.ok loaded => elaborate_loaded_modules_pure loaded check_deps,
    })
}

/// The whole front end for an already-parsed main module: the standard
/// filesystem dependency walk, the same gates the compiled pipeline runs,
/// and the pure elaboration. This is `elaborate_loaded_modules`'s body
/// with the target supplied instead of read from disk, which an unsaved
/// session needs: `check_file_cached_from_source` cannot serve it, because
/// `load_module_with_info_from_source` resolves the target path on disk
/// first.
#[partial]
pub def elaborate_loaded_modules_from_main (main : ModuleInfo) (source : Option String)
    (check_deps : Bool) (cache : ModuleInfoCache) (verbose : Bool)
    : IO ElaboratedAndCache := do {
    let lc <- load_modules_from_main main cache verbose;
    let out_cache : ModuleInfoCache := lc.cache;
    let elaborated_result : Result String ElaboratedModules <- elaborate_loaded_set source lc.loaded check_deps;
    let out : ElaboratedAndCache := { elaborated := elaborated_result, cache := out_cache };
    return out
}

#[partial]
def elaborate_loaded_modules_cached_go (file_path : String) (check_deps : Bool) (source : Option String) (cache : ModuleInfoCache) (verbose : Bool) : IO ElaboratedAndCache := do {
    let t_load : I64 <- Bench.now;
    let lc <- load_file_modules_cached_go file_path source cache verbose;
    let out_cache : ModuleInfoCache := lc.cache;
    let _t_load_done : I64 <- bench_step verbose "  elab: load_file_modules (read+parse)" t_load 0;
    let t0 : I64 <- Bench.now;
    // Annotated local, never a bare literal in `return` position -- see
    // the identical note in `collect_dep_module_infos` above.
    let elaborated_result : Result String ElaboratedModules <- elaborate_loaded_set source lc.loaded check_deps;
    let _t_post : I64 <- bench_step verbose "  elab: post-load (pure)" t0 0;
    // The cache already holds the surface modules the load produced; there
    // is no second tree to replace it with (S5.7 deleted the raw embed).
    let out : ElaboratedAndCache := { elaborated := elaborated_result, cache := out_cache };
    return out
}

/// Backwards-compatible wrapper: elaborate with a fresh cache.
#[partial]
pub def elaborate_loaded_modules (file_path : String) (check_deps : Bool) (verbose : Bool) : IO (Result String ElaboratedModules) := do {
    let r <- elaborate_loaded_modules_cached file_path check_deps module_info_cache_empty verbose;
    return r.elaborated
}

// --- Tests: check_module_with_scope / check_file ---

#[test]
def test_check_module_with_scope_all_pass : IO Bool := do {
    let path : ModulePath := ModulePath.mk List.empty;
    let result : ParseResult Text (List Decl) :=
        parse_all_decls (Text.of_string "type Color { red, green }\ndef c : Color := red");
    match result {
        ParseResult.success _ decl_list => do {
            let sd : ScopeData := build_scope_from_decls path decl_list;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            let diags <- check_module_with_scope scope decl_list locals Option.none false;
            return (match diags {
                List.empty => true,
                List.cons _ _ => false
            })
        },
        ParseResult.fail _ => do { return false }
    }
}

/// Gap-5 regression test: a parameterized inductive's constructors
/// reference the inductive's own type parameter (`A` in `type Box A
/// { mk (a : A) : Box A }`) -- before `check_inductive_with_scope`
/// skolemized the inductive's params into `locals`, `mk`'s signature
/// checked with `A` unbound and failed `unknown variable 'A' in mk`.
/// Mirrors `test_check_module_with_scope_all_pass`'s own single-
/// declaration shape, just with a parametrized inductive instead.
#[test]
def test_check_module_with_scope_paramed_inductive : IO Bool := do {
    let path : ModulePath := ModulePath.mk List.empty;
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string "type Box A { mk (a : A) : Box A }");
    match result {
        ParseResult.success _ decl_list => do {
            let sd : ScopeData := build_scope_from_decls path decl_list;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            let diags <- check_module_with_scope scope decl_list locals Option.none false;
            return (match diags {
                List.empty => true,
                List.cons _ _ => false
            })
        },
        ParseResult.fail _ => do { return false }
    }
}

// --- Tests: strict positivity ---
//
// Synthetic, because the corpus has none: `non-strictly` appears in no
// `.mo` file, and a scan of all 162 inductive declarations across the repo
// found 0 the rule flags. This closes a soundness gap, so the test is the
// only thing holding the rule in place -- the sweep cannot.

/// The diagnostics `check_module_with_scope` reports for `src`, checked as
/// a module called `module_name` with no locals in scope. Every test below
/// is a one-line source plus the verdict, so they share this -- and so do
/// the hole-in-infer-position tests in the section after next, which is why
/// this trio is named for the checker rather than for either rule.
def check_diags_of_source (src : String) (module_name : String) : IO (List String) := do {
    let path : ModulePath := ModulePath.mk (List.cons (Identifier.id module_name) List.empty);
    match parse_all_decls (Text.of_string src) {
        ParseResult.success _ decl_list => do {
            let sd : ScopeData := build_scope_from_decls path decl_list;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            check_module_with_scope scope decl_list locals Option.none false
        },
        ParseResult.fail _ => do { return List.cons "PARSE FAILED" List.empty }
    }
}

#[partial]
def diags_contain (needle : String) (diags : List String) : Bool :=
    match diags {
        List.empty => false,
        List.cons d rest => if String.contains d needle then true else diags_contain needle rest,
    }

def diags_lack (needle : String) (diags : List String) : Bool :=
    if diags_contain needle diags then false else true

// --- Tests: the always-on affine rule (check_module_with_scope_affine) ---
//
// The M2 rule's first END-TO-END tests. Everything in `usage.mo`/
// `affine.mo` tests hand-built `Term`/`BinderUse` values; these parse real
// source through the real check driver and assert the RENDERED
// diagnostics, covering the whole chain no unit test reaches (parse ->
// scope build -> ordinary check -> affine::check_def -> render_type_error)
// — the same chain `monad check` runs.

/// `check_diags_of_source`'s affine sibling, so a test can call BOTH
/// and assert the rule's exact effect: ordinary clean, affine not.
///
/// Promotion first, like the real driver: `monad check` runs the
/// same elaborate order (`promote_instance_defs` before type-checking, so
/// a source with an `instance` grows `__Dict_*` value defs the walk must
/// gate). Without this the helper checks the raw decl list and the
/// dict-value gate has nothing to gate.
def check_affine_diags_of_source (src : String) (module_name : String) : IO (List String) := do {
    let path : ModulePath := ModulePath.mk (List.cons (Identifier.id module_name) List.empty);
    match parse_all_decls (Text.of_string src) {
        ParseResult.success _ decl_list => do {
            let promoted : List Decl := promote_instance_defs decl_list;
            let sd : ScopeData := build_scope_from_decls path promoted;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            check_module_with_scope_affine scope promoted locals Option.none false
        },
        ParseResult.fail _ => do { return List.cons "PARSE FAILED" List.empty }
    }
}

/// `check_diags_of_source` with the FULL decl preparation
/// `elaborate_loaded_modules` runs first: `promote_instance_defs` and then
/// `add_constraint_dict_params_decls`.
///
/// The plain harness checks the RAW parsed decls, which is fine for a fixture
/// that neither declares an instance nor a class constraint -- but a class
/// METHOD call is looked up against the instance registry (`Bag.put` needs the
/// instance's promoted method and dict value to exist) and a def's declared
/// constraint has to become a dictionary parameter for the call inside it to
/// forward. Without the preparation both shapes read as `no instance of ...`
/// at the call site, which the real pipeline accepts.
def check_diags_of_source_prepared (src : String) (module_name : String) : IO (List String) := do {
    let path : ModulePath := ModulePath.mk (List.cons (Identifier.id module_name) List.empty);
    match parse_all_decls (Text.of_string src) {
        ParseResult.success _ decl_list => do {
            let prepared : List Decl := add_constraint_dict_params_decls (promote_instance_defs decl_list);
            let sd : ScopeData := build_scope_from_decls path prepared;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            check_module_with_scope scope prepared locals Option.none false
        },
        ParseResult.fail _ => do { return List.cons "PARSE FAILED" List.empty }
    }
}

/// The corpus's dominant violation shape, end to end: an unannotated
/// binder handed to a callee twice. Both uses are call arguments
/// (non-owning, `usage.mo`'s `up_app_arg`), so the M2 rule's verdict
/// is `copy_required` — the borrow-shaped fix — not
/// `value_used_after_move`. The ordinary check passing is the flag's
/// whole semantics in one assertion: same file, one more rule.
#[test]
def test_affine_check_rejects_a_twice_used_binder : IO Bool := do {
    let src : String := "type T { mk }\ndef f (x : T) (y : T) : T := x\ndef twice (a : T) : T := f a a";
    let ordinary : List String <- check_diags_of_source src "probe";
    let affine : List String <- check_affine_diags_of_source src "probe";
    return (I64.beq (List.length ordinary) 0
        && diags_contain "is used 2 times but is affine" affine
        && I64.beq (List.length affine) 1)
}

/// Erased sort values need no instance: a type-level parameter passed as
/// an explicit term argument twice is Copy, because it never reaches run
/// time.
#[test]
def test_affine_check_allows_a_type_valued_binder_to_be_shared : IO Bool := do {
    let src : String :=
        "type T { mk }\n"
        ++ "def two (A : Type) (B : Type) : T := T.mk\n"
        ++ "def dup (A : Type) : T := two A A";
    let ordinary : List String <- check_diags_of_source src "probe";
    let affine : List String <- check_affine_diags_of_source src "probe";
    return (I64.beq (List.length ordinary) 0 && I64.beq (List.length affine) 0)
}

/// The rule is about sorts only. A function-typed value is an ordinary
/// run-time value, so two uses are still an affine violation.
#[test]
def test_affine_check_still_rejects_a_twice_used_function : IO Bool := do {
    let src : String :=
        "type T { mk }\n"
        ++ "def twof (F : Type -> Type) (G : Type -> Type) : T := T.mk\n"
        ++ "def dupf (F : Type -> Type) : T := twof F F";
    let ordinary : List String <- check_diags_of_source src "probe";
    let affine : List String <- check_affine_diags_of_source src "probe";
    return (I64.beq (List.length ordinary) 0
        && diags_contain "2 times" affine
        && I64.beq (List.length affine) 1)
}

/// The `#[shared]` marker, end to end. A type declared with it is what the
/// checker recognizes, so `Marked.of x` twice is two reads, not two owning
/// uses. The SAME source without the marker treats each `Marked.of x` as an
/// ordinary constructor store, so the second one is `value_used_after_move`
/// — which is what makes the marker, rather than the type's name, the
/// load-bearing thing (the rename trap this replaced).
#[test]
def test_affine_check_recognises_a_marked_shared_type : IO Bool := do {
    let body : String :=
        "type Marked A { of (value : A) }\n"
        ++ "def Marked.get (b : Marked A) : A := match b { of v => v }\n"
        ++ "type T { mk }\ntype P { mkp (l : T) (r : T) }\n"
        ++ "def f (b : Marked T) : T := Marked.get b\n"
        ++ "def twice (x : T) : P := P.mkp (f (Marked.of x)) (f (Marked.of x))";
    let marked : String := "#[shared]\n" ++ body;
    let marked_diags : List String <- check_affine_diags_of_source marked "probe";
    let plain_diags : List String <- check_affine_diags_of_source body "probe";
    return (I64.beq (List.length marked_diags) 0
        && diags_contain "is moved 2 times" plain_diags
        && I64.beq (List.length plain_diags) 1)
}

/// A list literal STORES its elements: `[v]` desugars to
/// `FromListLiteral.cons v FromListLiteral.empty`, a class-method call, but
/// every instance's `cons` builds a collection that holds `v`. So a borrowed
/// view inside a list literal escapes exactly as it does through the
/// constructor (`L.cons v L.nil`, the control), and a plain binder listed
/// twice is two owning uses.
#[test]
def test_affine_check_treats_a_list_literal_element_as_a_store : IO Bool := do {
    let prelude : String :=
        "#[shared]\ntype Marked A { of (value : A) }\n"
        ++ "def Marked.get (b : Marked A) : A := match b { of v => v }\n"
        ++ "type L A { nil, cons (h : A) (t : L A) }\n"
        ++ "class FromListLiteral (F : Type -> Type := L) {\n"
        ++ "    def cons (a : A) : F A -> F A\n    def empty : F A\n}\n"
        ++ "instance FromListLiteral L {\n"
        ++ "    def cons (a : A) (t : L A) : L A := L.cons a t\n    def empty : L A := L.nil\n}\n"
        ++ "type T { mk }\n";
    let lit : String := prelude ++ "def f (b : Marked T) : L T := let v : T := Marked.get b in [v]";
    let ctor : String := prelude ++ "def f (b : Marked T) : L T := let v : T := Marked.get b in L.cons v L.nil";
    let twice : String := prelude ++ "def f (x : T) : L T := [x, x]";
    let lit_diags : List String <- check_affine_diags_of_source lit "probe";
    let ctor_diags : List String <- check_affine_diags_of_source ctor "probe";
    let twice_diags : List String <- check_affine_diags_of_source twice "probe";
    return (diags_contain "is a borrowed view" ctor_diags
        && diags_contain "is a borrowed view" lit_diags
        && diags_contain "is moved 2 times" twice_diags)
}

/// A declared class constraint is enforced at the CALL site: once its
/// variable is solved to a concrete type, an instance must exist.
#[test]
def test_a_call_without_a_declared_instance_is_rejected : IO Bool := do {
    let src : String :=
        "class Foo A { def foo : A -> A }\n"
        ++ "def use_foo [Foo S] (s : S) : S := Foo.foo s\n"
        ++ "struct Pt { x : I64 }\n"
        ++ "def caller (p : Pt) : Pt := use_foo p";
    let diags : List String <- check_diags_of_source src "probe";
    return (diags_contain "no instance of `Foo` for" diags)
}

/// ...and the same call is accepted once the instance exists.
#[test]
def test_a_call_with_the_instance_is_accepted : IO Bool := do {
    let src : String :=
        "class Foo A { def foo : A -> A }\n"
        ++ "instance Foo I64 { def foo (x : I64) : I64 := x }\n"
        ++ "def use_foo [Foo S] (s : S) : S := Foo.foo s\n"
        ++ "def caller (x : I64) : I64 := use_foo x";
    let diags : List String <- check_diags_of_source src "probe";
    return (I64.beq (List.length diags) 0)
}

/// An unsolved constraint variable (a still-generic caller) is not
/// decidable, so it is not rejected -- guessing there would break
/// constraint forwarding.
#[test]
def test_an_unsolved_constraint_is_not_rejected : IO Bool := do {
    let src : String :=
        "class Foo A { def foo : A -> A }\n"
        ++ "def use_foo [Foo S] (s : S) : S := Foo.foo s\n"
        ++ "def generic_caller [Foo T] (t : T) : T := use_foo t";
    let diags : List String <- check_diags_of_source src "probe";
    return (I64.beq (List.length diags) 0)
}

/// The rule's other verdict, end to end: two CONSTRUCTOR stores of one
/// binder are two owning uses, so no shared view can help and the reported
/// error is `value_used_after_move` with its own wording.
#[test]
def test_affine_check_rejects_a_double_store : IO Bool := do {
    let src : String := "type T { mk }\ntype P { mkp (l : T) (r : T) }\ndef pair (a : T) : P := P.mkp a a";
    let ordinary : List String <- check_diags_of_source src "probe";
    let affine : List String <- check_affine_diags_of_source src "probe";
    // The needle follows `9b5d706f`, which reworded `value_used_after_move` to
    // lead with the fix and state that a view is not one.
    return (I64.beq (List.length ordinary) 0
        && diags_contain "is moved 2 times" affine
        && diags_contain "a view cannot fix this" affine
        && I64.beq (List.length affine) 1)
}

/// The negative space: a binder used exactly once (moved out as the
/// def's own result) is affine-legal, and the affine walk reports
/// NOTHING for it — the gate is the same empty-list-means-clean shape
/// the ordinary check uses, so this fails if the wiring ever confuses
/// "appending more diagnostics" with "always reporting".
#[test]
def test_affine_check_accepts_a_single_use : IO Bool := do {
    let src : String := "type T { mk }\ndef once (a : T) : T := a";
    let affine : List String <- check_affine_diags_of_source src "probe";
    return (I64.beq (List.length affine) 0)
}

/// A do-bind binder's WRITTEN type decides its `Copy`-ness (forge gap G3).
/// `get`'s declared payload is the bare `A`, so without the annotation the
/// binder is a type variable and two uses are an error (the control). With
/// `let v : T <- get t`, `Copy T` licenses them.
#[test]
def test_affine_check_honours_a_typed_do_bind : IO Bool := do {
    let prelude : String :=
        "type Pair (A : Type) (B : Type) { pair (l : A) (r : B) }\n"
        ++ "class Copy A {\n    def copy : A -> Pair A A\n}\n"
        ++ "type IO A { io (a : A) }\ntype T { mk }\n"
        ++ "instance Copy T {\n    def copy (x : T) : Pair T T := Pair.pair x x\n}\n"
        ++ "def get (x : A) : IO A := IO.io x\n"
        ++ "def both (a : T) (b : T) : IO T := IO.io a\n";
    let typed : String := prelude ++ "def run (t : T) : IO T := do { let v : T <- get t; both v v }";
    let untyped : String := prelude ++ "def run (t : T) : IO T := do { let v <- get t; both v v }";
    let typed_diags : List String <- check_affine_diags_of_source typed "probe";
    let untyped_diags : List String <- check_affine_diags_of_source untyped "probe";
    return (Bool.not (diags_contain "is used 2 times but is affine" typed_diags)
        && diags_contain "is used 2 times but is affine" untyped_diags)
}

/// An `instance`-bearing module synthesizes `__Dict_*` value defs (and the
/// promoted method defs) into the checked decl list -- promotion is in
/// `check_affine_diags_of_source` for exactly that reason, so this tests
/// the walk against the same decl shapes the real check driver sees.
/// Asserts both walks stay clean on them: the affine walk's `def_d` arm
/// gates dict value defs the same way the ordinary walk's does
/// (`is_dict_value_def` -- the synthetic bodies are codegen artifacts
/// `type_check` can mis-validate; the ordinary walk's own doc comment
/// records the `bound_var` failure that gate exists to prevent, which
/// arises in the full elaborate pipeline rather than this unit path).
#[test]
def test_affine_check_accepts_an_instance_module : IO Bool := do {
    let src : String := "type Pair (A : Type) (B : Type) { pair (l : A) (r : B) }\nclass Copy A {\n    def copy : A -> Pair A A\n}\ninstance Copy I64 {\n    def copy (x : I64) : Pair I64 I64 := Pair.pair x x\n}";
    let ordinary : List String <- check_diags_of_source src "probe";
    let affine : List String <- check_affine_diags_of_source src "probe";
    return (I64.beq (List.length ordinary) 0
        && Bool.not (diags_contain "bound_var" affine)
        && I64.beq (List.length affine) 0)
}

/// The rule's own case: a constructor field whose type is a function FROM
/// the type being declared. Rejected by the reference
/// (`rust/target/release/monad-rs check` on exactly this source, 2026-09-23).
/// Asserting the message, not just non-emptiness, is what makes this fail if
/// the diagnostic's wording drifts away from `TypeError::Generic`'s.
#[test]
def test_check_module_strict_pos_rejects_negative_self : IO Bool := do {
    let diags : List String <- check_diags_of_source "type Bad { mkBad (f : Bad -> I64) }" "probe";
    return (diags_contain "non-strictly positive occurrence of Bad" diags && I64.beq (List.length diags) 1)
}

/// Recursion in the codomain, one constructor field per shape: a direct
/// field, an arrow whose RESULT is the type, and an arrow whose DOMAIN is
/// itself an arrow (two flips, so positive). All three are accepted by the
/// reference on the same source.
#[test]
def test_check_module_strict_pos_accepts_positive_self : IO Bool := do {
    let src : String := "type Tree { leaf (n : I64), node (l : Tree) (r : Tree) }\ntype Fwd { mkFwd (k : I64 -> Fwd) }\ntype Neg { mkNeg (h : (Neg -> I64) -> I64) }";
    let diags : List String <- check_diags_of_source src "probe";
    return (I64.beq (List.length diags) 0)
}

/// The module half of a qualified reference, both directions. `probe::Q` IS
/// this module's `Q` and is rejected; `other::Q` is not, and is accepted
/// even though its name half matches. The reference was measured producing
/// exactly this split for this pair of spellings, and it is the reason its
/// own comparison is not name-half-only: the same source checked as a
/// different module gets the other verdict.
#[test]
def test_check_module_strict_pos_qualified_self_is_this_module : IO Bool := do {
    let diags : List String <- check_diags_of_source "type Q { mkQ (f : probe::Q -> I64) }" "probe";
    return (diags_contain "non-strictly positive occurrence of Q" diags)
}

#[test]
def test_check_module_strict_pos_qualified_other_module_is_not : IO Bool := do {
    let diags : List String <- check_diags_of_source "type Q { mkQ (f : other::Q -> I64) }" "probe";
    return (diags_lack "non-strictly positive occurrence" diags)
}

/// A dotted type name is compared whole -- the elaborator stores a bare
/// reference as the name's dotted `show_name_path` spelling, so `D.E` has to
/// match `D.E` and not just its last segment.
#[test]
def test_check_module_strict_pos_dotted_name : IO Bool := do {
    let diags : List String <- check_diags_of_source "type D.E { mkE (g : D.E -> I64) }" "probe";
    return (diags_contain "non-strictly positive occurrence of D.E" diags)
}

/// A struct with the same shape is NOT flagged: the reference runs this for
/// `Decl::Type` only, and `check_decl_with_scope` routes a struct to
/// `check_struct_with_scope` instead. Without this the check would be one
/// `Decl.struct_d` arm away from over-rejecting, and nothing else says so.
#[test]
def test_check_module_strict_pos_skips_structs : IO Bool := do {
    let diags : List String <- check_diags_of_source "struct S { f : S -> I64 }" "probe";
    return (diags_lack "non-strictly positive occurrence" diags)
}

// --- Tests: the hole-in-infer-position arm ---
//
// The reference's `App(Lam{param_typ: Hole}, arg)` arms
// (`rust/core/src/core_check.rs:1582-1593` in `check`, the twin at `:946-964` in
// `infer`) do not CHECK their argument against the unannotated parameter's
// type; they INFER it -- and `infer` on a hole is
// `InferError::CannotInferHole` (`:884`), rendered "cannot infer the type of
// a hole; add a type annotation". So the reference REJECTS
// `def k : I64 := (fn x => x) _`, while the self-hosted checker, which has no
// separate infer mode (`type_check a Term.hole` IS infer mode there),
// accepted it. `infer_position_hole` (`lang/typecheck/infer.mo`) is that arm
// ported, and these are its two halves.
//
// The arm is SYNTACTIC on the callee's term shape -- the reference's own test
// is a `matches!` on `fun.strip_ctx()` -- and that width is load-bearing
// rather than incidental, which is what three earlier candidate rules each
// got wrong. It is also why the producer half matters: the reference's
// bare-name lambda param is `param(i, Hole)` (`rust/core/src/parser.rs:464-466`),
// the port's was a bare sort at level 1 until this phase, and with a bare
// sort standing in for a placeholder, `infer_position_hole` could tell
// neither p6 nor the written-`Type` row apart.
//
// Synthetic, and the corpus cannot cover it: the divergence's own rows are
// programs the reference refuses, so no `.mo` file in the repo contains one.
// The other half is the must-keep-ACCEPTING set, which is what fails silently
// if the arm is widened by one construct -- and it was: three candidate rules
// each fit nearly all of the matrix and each is refuted by exactly one row
// (s2, because the curried case's inner callee is an app rather than a
// literal lambda; s1, because a declared `_` behaves exactly like an absent
// annotation; r1/r3, because the reference accepts both).
//
// Every row is measured against `rust/target/release/monad-rs check` on this same
// source, and against the compiled self-hosted binary. `T` is declared EMPTY
// (`type T {}`) so the rows need no constructor and no `open` -- each row's
// value is a lambda -- and `T` doubles as row r2's non-arrow type. That is
// also why the matrix's `I64` spellings are `T -> T` here: the arm is
// type-agnostic, and `I64` is not in scope with no dependency loaded.
//
// Two rows of the recorded 15-probe matrix are deliberately absent, for two
// different reasons:
//
//   * `p5` (`List.cons 1 _`) needs `std` in scope, which
//     `build_scope_from_decls` over a bare source string does not have. Rows
//     p3 and p4 cover its class: a non-lambda callee taking a hole argument,
//     accepted;
//   * `r2` (`def k : T := (fn x => x)`) is still ACCEPTED by the self-hosted
//     checker. A lambda checked against a non-function type is the separate
//     "the expected-type channel is a hint, not an obligation" unsoundness --
//     nine further positions are in that same family -- and not this arm's, so
//     it is recorded in `plans/bootstrapping/self-hosted-compiler-review-2.md`
//     rather than pinned here as intended behaviour.

/// The matrix's shared preamble: the three named callee shapes a row can
/// reach -- `apply`, whose second parameter is declared `T -> T`; `f1`, the
/// same declaration reached through an arrow head; and `f2`, whose parameter
/// is declared `_`.
def hole_infer_preamble : String := "type T {}\n\ndef apply (g : (T -> T) -> (T -> T)) (x : T -> T) : T -> T := g x\ndef f1 (x : T -> T) : T -> T := x\ndef f2 (x : _) : T -> T := (fn z => z)\n"

def hole_infer_src (row : String) : String := hole_infer_preamble ++ row

/// Row `p6`, the arm's own case. The argument is a bare hole and the callee is
/// a literal lambda that never wrote its parameter's type down, so
/// `app_arg_expected_type`'s answer for it is itself a hole -- which is the
/// whole point: a check *against* a hole succeeds, and the reference does not
/// check here at all, it infers.
///
/// The message is asserted, not merely non-emptiness, because it is what pins
/// the diagnostic to `TypeError::custom`'s rendering -- the reference's
/// `infer_error_location` returns `None` for `CannotInferHole`
/// (`core_check_module.rs`) and renders against the enclosing decl, which is
/// exactly what `TypeError.custom` does. The count is asserted too: a second
/// diagnostic would mean the arm also disturbed the ordinary check behind it.
#[test]
def test_hole_in_infer_position_rejects_unannotated_lam_param : IO Bool := do {
    let diags : List String <- check_diags_of_source (hole_infer_src "def p6 : T -> T := (fn x => x) _") "probe";
    return (diags_contain "cannot infer the type of a hole; add a type annotation" diags && I64.beq (List.length diags) 1)
}

/// Row `s1`: a *declared* `_` parameter rejects exactly like the absent
/// annotation of p6, because `let`/lambda desugaring produces `Term.hole` for
/// both spellings. This is the row that refutes "a declared `_` is rigid, so
/// only an absent annotation is unsolved".
#[test]
def test_hole_in_infer_position_rejects_declared_hole_lam_param : IO Bool := do {
    let diags : List String <- check_diags_of_source (hole_infer_src "def s1 : T -> T := (fn (x : _) => x) _") "probe";
    return (diags_contain "cannot infer the type of a hole; add a type annotation" diags && I64.beq (List.length diags) 1)
}

/// Row `s2`, the row that kills the obvious over-wide rule. The callee is
/// itself an *application*, not a literal lambda, so the arm is not reached at
/// all and the inner lambda's hole parameter is ordinary -- the reference
/// accepts, and its own arm's test is a syntactic `matches!` on the callee for
/// exactly this reason.
#[test]
def test_hole_in_infer_position_accepts_application_callee : IO Bool := do {
    let diags : List String <- check_diags_of_source (hole_infer_src "def s2 : T -> T := (fn x => fn y => x) (fn z => z) _") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Row `p1`: the callee is a named def whose second parameter is declared
/// `T -> T`, so its argument's expected type is informative and the hole is an
/// ordinary hole in a check. Accepted by the reference.
#[test]
def test_hole_in_infer_position_accepts_named_callee : IO Bool := do {
    let diags : List String <- check_diags_of_source (hole_infer_src "def p1 : T -> T := apply (fn x => x) _") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Row `p3`: the same shape with an atomic argument. Accepted.
#[test]
def test_hole_in_infer_position_accepts_named_callee_atomic_arg : IO Bool := do {
    let diags : List String <- check_diags_of_source (hole_infer_src "def p3 : T -> T := f1 _") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Row `p4`: a named callee whose own parameter is declared `_`. Distinct from
/// p1 because the callee's signature is uninformative -- and still accepted,
/// which is the half that says the arm keys on the *callee's term shape* and
/// not on the expected type being a hole.
#[test]
def test_hole_in_infer_position_accepts_named_callee_hole_param : IO Bool := do {
    let diags : List String <- check_diags_of_source (hole_infer_src "def p4 : T -> T := f2 _") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Row `p7`: a literal-lambda callee whose parameter type IS written down.
/// Accepted -- so the arm's `param_typ` test has to look at what the lambda
/// actually wrote, not merely at the callee being a lambda.
#[test]
def test_hole_in_infer_position_accepts_annotated_lam_param : IO Bool := do {
    let diags : List String <- check_diags_of_source (hole_infer_src "def p7 : T -> T := (fn (x : T -> T) => x) _") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Row `s3`: the argument is an ascription, which the parser desugars to an
/// application of an annotated identity lambda, so no hole is in infer
/// position. Accepted.
#[test]
def test_hole_in_infer_position_accepts_ascribed_arg : IO Bool := do {
    let diags <- check_diags_of_source (hole_infer_src "def s3 : T -> T := (fn x => x) (_ : T -> T)") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Row `p2`: a def body that is a bare hole. Not an application, so the arm is
/// never reached and the body's hole checks against the declared type, as the
/// reference does. Accepted.
#[test]
def test_hole_in_infer_position_accepts_bare_hole_body : IO Bool := do {
    let diags <- check_diags_of_source (hole_infer_src "def p2 : T -> T := _") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Rows `r1` and `p8` together. They are two rows of the recorded matrix --
/// an atomic argument and a compound one -- and they collapse into one case
/// once the concrete type is a lambda type, since a lambda is the only value
/// available with no dependency loaded. The property they pin is that a
/// non-hole argument is untouched by the arm, whatever its shape.
#[test]
def test_hole_in_infer_position_accepts_non_hole_arg : IO Bool := do {
    let diags <- check_diags_of_source (hole_infer_src "def r1 : T -> T := (fn x => x) (fn z => z)\ndef p8 : T -> T := (fn x => x) (fn z => z)") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Row `r3`: the lambda IS the value, with no application anywhere. Accepted,
/// and the row that refutes "the reference rejects inferring an unannotated
/// lambda" -- it is only the *argument* of a hole-parametered one that is
/// inferred.
#[test]
def test_hole_in_infer_position_accepts_bare_lam_value : IO Bool := do {
    let diags <- check_diags_of_source (hole_infer_src "def r3 : (T -> T) -> (T -> T) := (fn x => x)") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Row `r4`: a named callee with a lambda argument -- the combination of p1's
/// callee and r1's argument. Accepted.
#[test]
def test_hole_in_infer_position_accepts_named_callee_lam_arg : IO Bool := do {
    let diags <- check_diags_of_source (hole_infer_src "def r4 : T -> T := apply (fn x => x) (fn z => z)") "probe";
    return (I64.beq (List.length diags) 0)
}

/// Confirms `check_module_with_scope` *accumulates* — the failing
/// `bad` def doesn't stop `good` (before it) from being reported as
/// fine, and doesn't stop the walk from completing.
#[test]
def test_check_module_with_scope_accumulates_failures : IO Bool := do {
    let path : ModulePath := ModulePath.mk List.empty;
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string "type Color { red, green }\ndef good : Color := red\ndef bad : Color := nonexistent_name");
    match result {
        ParseResult.success _ decl_list => do {
            let sd : ScopeData := build_scope_from_decls path decl_list;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            let diags <- check_module_with_scope scope decl_list locals Option.none false;
            return (match diags {
                List.cons msg rest =>
                    String.contains msg "unknown variable" &&
                    match rest {
                        List.empty => true,
                        List.cons _ _ => false
                    },
                List.empty => false
            })
        },
        ParseResult.fail _ => do { return false }
    }
}

/// End-to-end proof that `lang/parser.mo`'s `variable_try_path`/
/// `field_access_chain` (the self-hosted mirror of the Rust reference's
/// `lower_core.rs::lower_var`'s `NameRef::P` hook) resolves `p.x`/`p.y`
/// dot field access on a locally-bound struct parameter through the full
/// parse -> resolve -> type-check pipeline, same shape as
/// `test_check_module_with_scope_all_pass` above.
#[test]
def test_check_module_with_scope_dot_field_access_resolves : IO Bool := do {
    let path : ModulePath := ModulePath.mk List.empty;
    let src : String := "type Color { red, green }\nstruct Point { x : Color, y : Color }\ndef getx (p : Point) : Color := p.x";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    match result {
        ParseResult.success _ decl_list => do {
            let sd : ScopeData := build_scope_from_decls path decl_list;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            let diags <- check_module_with_scope scope decl_list locals Option.none false;
            return (match diags {
                List.empty => true,
                List.cons _ _ => false
            })
        },
        ParseResult.fail _ => do { return false }
    }
}

/// Same as above, chained two levels deep (`l.to.x`) -- proves
/// `field_access_chain`'s recursive nesting resolves correctly through the
/// self-hosted pipeline, not just a single field.
#[test]
def test_check_module_with_scope_chained_dot_field_access_resolves : IO Bool := do {
    let path : ModulePath := ModulePath.mk List.empty;
    let src : String := "type Color { red, green }\nstruct Point { x : Color, y : Color }\nstruct Line { from : Point, to : Point }\ndef getx (l : Line) : Color := l.to.x";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    match result {
        ParseResult.success _ decl_list => do {
            let sd : ScopeData := build_scope_from_decls path decl_list;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            let diags <- check_module_with_scope scope decl_list locals Option.none false;
            return (match diags {
                List.empty => true,
                List.cons _ _ => false
            })
        },
        ParseResult.fail _ => do { return false }
    }
}

/// A dotted path whose first segment is NOT a local binding still
/// resolves as an ordinary qualified reference (regression guard on
/// `variable_try_path_global`'s fallback branch).
#[test]
def test_check_module_with_scope_dotted_module_path_still_resolves : IO Bool := do {
    let path : ModulePath := ModulePath.mk List.empty;
    let src : String := "type Color { red, green }\ndef c : Color := Color.red";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    match result {
        ParseResult.success _ decl_list => do {
            let sd : ScopeData := build_scope_from_decls path decl_list;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            let diags <- check_module_with_scope scope decl_list locals Option.none false;
            return (match diags {
                List.empty => true,
                List.cons _ _ => false
            })
        },
        ParseResult.fail _ => do { return false }
    }
}

// --- Tests: a field pattern's field types are substituted against the
// scrutinee (`plans/implementations/field-pattern-type-args-not-
// substituted.md`) ---
//
// A field read is not a projection: `field_access_chain` (`lang/src/
// parser/lower_parse.mo`) desugars `p.first` into a one-case BARE field
// pattern, so these rows drive the same `resolve_field_pattern_case` path
// a written `P.mk { first, .. }` takes, from source, through the whole
// parse -> scope -> check pipeline. They are source-level on purpose: the
// unit rows in `lang/src/tests/infer_tests.mo` pin the field's TYPE
// directly, and these pin what a program actually sees.
//
// `P`'s two parameters are instantiated with two DIFFERENT concrete types
// so that substituting the wrong one is a visible failure rather than an
// accident that still type-checks -- which is also what the `bad_first`
// row below exists to prove: a substitution that made everything pass
// would be no better than the defect.

def field_pattern_preamble : String :=
    "type T { t }\ntype U { u }\nstruct Mono { a : T, b : U }\ntype P A B { mk (first : A) (second : B) }\n"

def field_pattern_src (row : String) : String := field_pattern_preamble ++ row

/// The half that REPORTS: a generic field read meeting a declared return
/// type. Before the fix `p.first` was typed with `P`'s own parameter `A`
/// -- a free named sentinel nothing ever solves -- so this failed with
/// "type mismatch: expected A, found T". The message is asserted as well
/// as the count, so a rewording of the mismatch diagnostic cannot let
/// this row pass while the defect is back.
#[test]
def test_field_pattern_generic_first_is_substituted : IO Bool := do {
    let diags : List String <- check_diags_of_source (field_pattern_src "def first_of (p : P T U) : T := p.first") "probe";
    return (I64.beq (List.length diags) 0 && diags_lack "expected A" diags)
}

/// The SECOND parameter, which is what says the substitution is
/// positional in the right direction rather than mapping every parameter
/// to the first type argument.
#[test]
def test_field_pattern_generic_second_is_substituted : IO Bool := do {
    let diags : List String <- check_diags_of_source (field_pattern_src "def second_of (p : P T U) : U := p.second") "probe";
    return (I64.beq (List.length diags) 0 && diags_lack "expected B" diags)
}

/// The half that was SILENT, and the row that actually catches it. Where
/// no expected type is in play the wrong type was absorbed rather than
/// reported, so a diagnostic row cannot see it directly -- but a field read
/// THROUGH such a binding can: resolving `.a` needs `p.first`'s own type to
/// be a known inductive, and `A` never is. Not `id_t p.first`, which was
/// tried first and passes either way: an argument to a def with a
/// registered signature is inferred against `Term.hole` and its type then
/// SOLVED against the parameter (`def_call_check_args`/`solve_typevars`),
/// so the parameter absorbs `A` exactly as a hole would.
#[test]
def test_field_pattern_generic_read_nests : IO Bool := do {
    let diags : List String <- check_diags_of_source (field_pattern_src "def deep (p : P Mono U) : T := p.first.a") "probe";
    return (I64.beq (List.length diags) 0)
}

/// The substitution must still REJECT a genuine mismatch: `p.first` is
/// `T`, and this row declares `U`. Without this the three rows above
/// would also pass for a "fix" that typed every field as a hole.
#[test]
def test_field_pattern_generic_wrong_field_type_is_rejected : IO Bool := do {
    let diags : List String <- check_diags_of_source (field_pattern_src "def bad_first (p : P T U) : U := p.first") "probe";
    return (diags_contain "type mismatch" diags && I64.beq (List.length diags) 1)
}

/// The NAMED spelling (`P.mk { first, .. }`), which reaches
/// `resolve_field_pattern_case`'s other branch -- the bare form above goes
/// through `resolve_bare_field_pattern`, so one row cannot cover both.
#[test]
def test_field_pattern_named_form_is_substituted : IO Bool := do {
    let diags : List String <- check_diags_of_source (field_pattern_src "def named_of (p : P T U) : T := match p { P.mk { first, .. } => first }") "probe";
    return (I64.beq (List.length diags) 0 && diags_lack "expected A" diags)
}

/// The monomorphic control: a struct with no type parameters at all, whose
/// field types have nothing to substitute. This is the row that fails if
/// the substitution damages the common case -- every corpus field read is
/// this shape.
#[test]
def test_field_pattern_monomorphic_read_is_unaffected : IO Bool := do {
    let diags : List String <- check_diags_of_source (field_pattern_src "def geta (m : Mono) : T := m.a\ndef getb (m : Mono) : U := m.b") "probe";
    return (I64.beq (List.length diags) 0)
}

// --- An `if` condition's expected type ---------------------------------
//
// `type_check_if` (`lang/typecheck/infer.mo`) used to hand the condition
// the KIND `Type` as its expected type under the name `bool_typ`. Nearly
// every condition shape ignores an expectation, so only one shape could
// see it: a field access, which desugars to a `match` whose arm type
// `type_check_cases` unifies against it. These two rows are that shape and
// its guard -- `Bool` is declared in the source because
// `check_diags_of_source` builds its scope from the source alone.

def if_cond_preamble : String :=
    "type Bool { yes, no }\ntype T { t }\nstruct Flags { x : T, done : Bool }\n"

def if_cond_src (row : String) : String := if_cond_preamble ++ row

/// The reported shape: `if f.done` is ordinary code and must check. Before
/// the fix this failed with "type mismatch: expected Bool, found Type".
#[test]
def test_if_condition_field_access_checks : IO Bool := do {
    let diags : List String <- check_diags_of_source (if_cond_src "def ask (f : Flags) : T := if f.done then f.x else f.x") "probe";
    return (I64.beq (List.length diags) 0 && diags_lack "found Type" diags)
}

/// The guard: the expectation is really `Bool`, so a condition of another
/// type is still rejected. Without this the row above would also pass for
/// a "fix" that passed `Term.hole` and checked nothing.
#[test]
def test_if_condition_non_bool_is_rejected : IO Bool := do {
    let diags : List String <- check_diags_of_source (if_cond_src "def ask2 (f : Flags) : T := if f.x then f.x else f.x") "probe";
    return (diags_contain "type mismatch" diags && I64.beq (List.length diags) 1)
}

// --- A field read through a NON-LOCAL subject ---------------------------
//
// `lower_path_ids` (`lang/parser/lower_parse.mo`) settles the "module-
// qualified global, or field access?" ambiguity on one question only -- is
// the path's first segment a local binder? -- because the parser has no
// scope. So `p.first` on a parameter is a `FieldPattern` match by the time
// the checker sees it, while `vzero.x` on a top-level def kept its whole
// dotted spelling as ONE global name and was reported as
// `unknown variable 'vzero.x'`. `try_global_field_access`
// (`lang/typecheck/infer.mo`) is the recovery; these rows are what it
// accepts and, more importantly, what it must still refuse.
//
// `Vec3` declares one field and `Other2` a DIFFERENTLY named one, which is
// what makes the last row below a discriminator rather than a restatement:
// if the recovery ever stole a read whose subject is a local, that row
// would resolve `vzero` to the GLOBAL `Vec3` and report a missing field.
//
// The plain local-parameter case (`p.first` at zero diagnostics) needs no
// row here -- the `field_pattern_*` family above is all that shape, and
// `field_access_chain` moving modules is exactly the change that could
// have disturbed it.

def global_field_preamble : String :=
    "type T { t }\nstruct Vec3 { x : T }\nstruct Other2 { y : T }\ndef vzero : Vec3 := { x := T.t }\n"

def global_field_src (row : String) : String := global_field_preamble ++ row

/// The reported shape: `vzero` is a top-level def, not a binder, so no
/// field pattern was ever built and the read failed as an unknown name.
#[test]
def test_global_field_read_resolves : IO Bool := do {
    let diags : List String <- check_diags_of_source (global_field_src "def getx : T := vzero.x") "probe";
    return (I64.beq (List.length diags) 0 && diags_lack "vzero.x" diags)
}

/// The guard that keeps the recovery from degrading into "any dotted name
/// resolves": the same subject with a field `Vec3` does not declare is
/// still an error, not a hole.
#[test]
def test_global_field_read_of_a_missing_field_is_rejected : IO Bool := do {
    let diags : List String <- check_diags_of_source (global_field_src "def gety : T := vzero.y") "probe";
    return (I64.beq (List.length diags) 1 && diags_contain "doesn't have" diags)
}

/// The regression guard, and the one that actually pins the ORDER: a local
/// named `vzero` of a DIFFERENT struct type wins over the global of the
/// same name -- the read must be desugared at parse time against the
/// binder (the parser's gate), never reconstructed by the recovery against
/// the global. Had the recovery taken it, `vzero : Other2` would have
/// become `vzero : Vec3`, and the field `y` it reads is not `Vec3`'s.
#[test]
def test_global_field_recovery_does_not_steal_a_local : IO Bool := do {
    let diags : List String <- check_diags_of_source (global_field_src "def shadowed (vzero : Other2) : T := vzero.y") "probe";
    return (I64.beq (List.length diags) 0)
}

// --- A class method must be DECLARED by the class its qualifier names -----
//
// `Map.get` (`std/src/map.mo` declares `empty`/`insert`/`lookup`/`delete`
// and no `get`) used to type-check: `ref_names_class_method` only asked
// whether the qualifier NAMED a class, then looked the bare suffix up in
// EVERY class -- and `get` does exist, in `MonadState`
// (`init/src/prelude.mo`). The resolver had the matching hole, so a
// declared-but-absent method was rewritten to a mangled symbol nothing
// emits and reached `llc`, and no gate could see it (`validate_no_
// unresolved_class_calls` can only see refs that never resolved at all).
//
// The fixture below therefore needs a SECOND class, and that is measured,
// not decorative: with `Bag.zzz` alone -- no class anywhere declaring
// `zzz` -- the pre-fix checker reports the name as unknown too, because
// the bare-name scan comes up empty. The defect is precisely the scan
// FINDING an unrelated class's method, so a row without `Other` passes
// before and after and proves nothing.

def class_method_preamble : String :=
    "class Bag A {\n\tdef put (a : A) : A\n}\n\nclass Other A {\n\tdef zzz (a : A) : A\n}\n\n"

def class_method_src (row : String) : String := class_method_preamble ++ row

/// The positive control, and the row that keeps the tightening honest:
/// a method the qualifier's own class DOES declare still resolves, so the
/// fix cannot pass by rejecting qualified references wholesale. `put`
/// exists only on `Bag`, which is what makes it a control rather than a
/// restatement of the row below.
#[test]
def test_declared_class_method_still_resolves : IO Bool := do {
    let diags : List String <- check_diags_of_source (class_method_src "def ok_use (b : I64) : I64 := Bag.put b") "probe";
    return (I64.beq (List.length diags) 0)
}

/// The defect itself: `Bag` does not declare `zzz`, `Other` does, and the
/// pre-fix checker accepted `Bag.zzz` by finding `Other`'s.
#[test]
def test_class_method_of_another_class_is_not_borrowed : IO Bool := do {
    let diags : List String <- check_diags_of_source (class_method_src "def bad_use (b : I64) : I64 := Bag.zzz b") "probe";
    return (I64.beq (List.length diags) 1 && diags_contain "Bag.zzz" diags)
}

/// ...and a suffix no class declares is reported the same way, which is
/// the arm the row above reaches through: both land in `unknown variable`
/// rather than in some third, looser path.
#[test]
def test_class_method_declared_nowhere_is_reported : IO Bool := do {
    let diags : List String <- check_diags_of_source (class_method_src "def bad_use (b : I64) : I64 := Bag.nope b") "probe";
    return (I64.beq (List.length diags) 1 && diags_contain "Bag.nope" diags)
}

// --- A qualified reference's DOMAIN comes from the class it names ---------
//
// The rows above are about WHICH method a qualified reference resolves to.
// These are about which signature its argument position learns a lambda's
// binder from, and the defect they pin is the same shape one function over:
// `class_method_declared_sig` (`lang/src/typecheck/infer.mo`) stripped the
// qualifier and scanned every class for the bare method name, which answers
// with the LAST-DECLARED class declaring it -- `scope_data_add_class_def`
// PREPENDS (`lang/scope.mo`), so `class_defs` is in reverse declaration order
// and `Box` below, declared second, is what the scan finds. So `Bag.put` took
// its domain from a class the caller never named. Two classes declaring the
// same method name with different domains is all it takes.
//
// Three things about the fixture were measured, not assumed, and each one is
// what makes these rows discriminate where an obvious spelling does not:
//
//  * a synthetic scope has NO PRELUDE (`check_diags_of_source` builds one from
//    the source's own decls), so `I64` and `Bool` are unknown variables in it
//    and a domain mentioning one is rejected by `lam_binder_hint`'s
//    `mentions_unresolved_name` gate. The domains here are therefore DECLARED
//    types (`T`, `U`); written with `I64`/`Bool` the row passes with and
//    without the fix, because the wrong domain never reaches the binder.
//  * a field read through a binder whose type is still a HOLE is not an error
//    by itself: the checker's ambiguous-name fallback resolves the field
//    whenever exactly one type declares it. `TA`/`UA` exist only to make `t`
//    and `u` ambiguous, so a missing or wrong domain becomes visible instead
//    of being rescued.
//  * a body that only APPLIES its binder cannot discriminate: application
//    arguments are never checked against parameter types here (infer-only
//    checking), so `idT x` type-checks under any binder type at all. A field
//    read is the shape that must know the binder's type, which is why every
//    row below reads one.
def class_method_domain_preamble : String :=
    "type Z { z }\n\nstruct T { t : Z }\nstruct U { u : Z }\nstruct TA { t : Z }\nstruct UA { u : Z }\n\nclass Bag A {\n\tdef put (a : A) (f : A -> A) : A\n}\n\nclass Box A {\n\tdef put (a : A) (f : U -> U) : A\n}\n\n"

def class_method_domain_src (row : String) : String := class_method_domain_preamble ++ row

/// The row that fails before the fix and is the acceptance test for it. The
/// lambda's binder must be `Bag`'s own `A`, solved to `T` by the receiver, so
/// `x.t` resolves. Measured the other way: before the fix the binder is
/// `Box`'s `U` and this reports "field pattern names a field the constructor
/// doesn't have".
#[test]
def test_qualified_class_method_domain_comes_from_its_own_class : IO Bool := do {
    let diags : List String <- check_diags_of_source_prepared (class_method_domain_src "def useit [Bag T] (b : T) : Z := Bag.put b (fn x => x.t)") "probe";
    return (I64.beq (List.length diags) 0)
}

/// The converse, and the reason the row above is not enough on its own: it
/// reads the field the OTHER class declares. This reports nothing before the
/// fix, because the binder really was `Box`'s `U` and the read is then
/// correct -- a wrong domain silently accepted. After the fix the binder is
/// `T`, which has no `u`, so the row fails unless the domain changed. Together
/// the pair pins the binder to `Bag`'s `A` rather than merely to "some
/// resolution".
#[test]
def test_qualified_class_method_domain_is_not_borrowed : IO Bool := do {
    let diags : List String <- check_diags_of_source_prepared (class_method_domain_src "def useit [Bag T] (b : T) : Z := Bag.put b (fn x => x.u)") "probe";
    return (I64.beq (List.length diags) 1 && diags_contain "doesn't have" diags)
}

/// The control: a reference to the class the bare scan already preferred, so
/// the fix must change nothing here. It is what fails if honouring the
/// qualifier damages the case that worked by luck.
#[test]
def test_class_method_domain_of_the_declared_class_still_works : IO Bool := do {
    let diags : List String <- check_diags_of_source_prepared (class_method_domain_src "def useit2 [Box U] (b : U) : Z := Box.put b (fn x => x.u)") "probe";
    return (I64.beq (List.length diags) 0)
}

// --- An unannotated lambda argument's parameter type ---------------------
//
// Rows for `implementations/do-bind-binder-untyped.md`. `check_diags_of_source`
// builds a scope from the source's OWN decls only (no prelude), so these pin
// the MECHANISM -- a non-lambda callee, an argument that is an unannotated
// lambda, and a field read through that lambda's binder -- rather than the
// `do {}` spelling, which needs the real prelude and lives in
// `examples/do_block.mo` (where the corpus `check` gate covers it).
//
// `apply_r`'s `k : R -> T` is the shape a do-bind's continuation arrives in:
// `let x <- e` desugars to `Monad.bind e (fn x => <rest>)`, and the lambda is
// checked as an ARGUMENT of a callee that is not itself an inline lambda.
// `S` is a second struct declaring the same field `f`, so that a field name
// alone does not determine a unique type -- a guard against the checker's
// ambiguous-name fallback scan finding `R` and rescuing a lambda whose binder
// is still a hole.
//
// The discriminating rows below take their callee through a LOCAL binding
// (`k : (R -> T) -> T`), not `apply_r`, and that is not incidental: a call to a
// def with a REGISTERED signature never reaches the defective path at all,
// because `try_type_check_def_call` runs first and checks the lambda against
// the parameter type `R -> T` directly. `Monad.bind` is a CLASS method with no
// `def_sigs` entry, so a real do-bind gets no such rescue -- and the local
// callee is the synthetic-scope shape with that same property. The `apply_r`
// row below pins that rescued shape on purpose, so that the reason the
// discriminating rows cannot use it stays visible.
def hole_lam_arg_preamble : String :=
    "type T { t }\nstruct R { f : T }\nstruct S { f : T }\ndef apply_r (k : R -> T) (r : R) : T := k r\n"

def hole_lam_arg_src (row : String) : String := hole_lam_arg_preamble ++ row

/// The reported shape: a callee with no registered signature, an unannotated
/// lambda argument, and a field read through the lambda's binder. `q.f`
/// desugars to a bare one-case field pattern, which before the fix reached
/// `resolve_field_pattern_case` with `q`'s type a hole: "cannot resolve
/// `{ .. }`: the matched value's type isn't known here".
#[test]
def test_hole_lam_arg_learns_its_param_type : IO Bool := do {
    let diags <- check_diags_of_source (hole_lam_arg_src "def probe (k : (R -> T) -> T) (r : R) : T := k (fn q => q.f)") "probe";
    return (I64.beq (List.length diags) 0 && diags_lack "cannot resolve" diags)
}

/// The same path spelled as the explicit pattern `q.f` desugars to, so the
/// diagnosis is pinned to the surface the bug report used rather than to the
/// projection sugar alone.
#[test]
def test_hole_lam_arg_via_field_pattern : IO Bool := do {
    let diags <- check_diags_of_source (hole_lam_arg_src "def probe2 (k : (R -> T) -> T) (r : R) : T := k (fn q => match q { { f, .. } => f })") "probe";
    return (I64.beq (List.length diags) 0)
}

/// The ANNOTATED control, on the same signature-less callee: this took
/// `type_check_lam`'s correct branch all along, so it must be untouched by the
/// new domain discovery. It is what fails if that discovery damages the path
/// that already worked.
#[test]
def test_hole_lam_arg_annotated_still_checks : IO Bool := do {
    let diags <- check_diags_of_source (hole_lam_arg_src "def probe3 (k : (R -> T) -> T) (r : R) : T := k (fn (q : R) => q.f)") "probe";
    return (I64.beq (List.length diags) 0)
}

/// A callee with a REGISTERED signature, which the def-call path resolves
/// before the defective one is reached. Kept as the control that explains why
/// rows 1-2 cannot use `apply_r`: it passes with and without the fix, so a row
/// written on this shape would pin nothing. Note the argument here is also the
/// `apply_r` shape a reader is likeliest to reach for.
#[test]
def test_hole_lam_arg_named_callee_is_rescued_either_way : IO Bool := do {
    let diags <- check_diags_of_source (hole_lam_arg_src "def probe5 (r : R) : T := apply_r (fn q => q.f) r") "probe";
    return (I64.beq (List.length diags) 0)
}

/// The domain is REAL, not a wildcard: `q` is now `R`, and `R` has no field
/// `g`. Without this row a "fix" that handed the lambda the hole in a
/// different dress would pass the three above.
///
/// Measured: this row also FAILS before the fix, but for the other reason --
/// with `q` a hole the message is "cannot resolve `{ .. }`", and with `q : R`
/// it is "field pattern names a field the constructor doesn't have". So it is
/// a second discriminator on the MESSAGE, not only a guard: it is the row that
/// fails if the fix ever starts reporting the domain case via the
/// unknown-type path again.
#[test]
def test_hole_lam_arg_enforces_the_domain : IO Bool := do {
    let diags <- check_diags_of_source (hole_lam_arg_src "def bad (r : R) : T := apply_r (fn q => q.g) r") "probe";
    return (diags_contain "doesn't have" diags && I64.beq (List.length diags) 1)
}

#[test]
def test_check_file_reports_missing_file : IO Bool := do {
    let empty_cache : ModuleInfoCache := module_info_cache_empty;
    let result <- check_file_cached empty_cache "definitely/does/not/exist.mo" false;
    return (reports_missing_file result)
}

/// The pure half of `test_check_file_reports_missing_file`: does `result`
/// carry exactly one diagnostic, and does it say the file is missing?
///
/// The checked value arrives as a plain argument -- through `Monad.bind`,
/// not by matching its `io` constructor, which is deliberately not ambient.
def reports_missing_file (result : FileCheckAndCache) : Bool :=
    match result {
        FileCheckAndCache.mk fc_result _cache =>
            match fc_result {
                FileCheckResult.mk _path diags _warnings =>
                    match diags {
                        List.cons msg rest =>
                            String.contains msg "file not found" &&
                            match rest {
                                List.empty => true,
                                List.cons _ _ => false
                            },
                        List.empty => false
                    }
            }
    }

/// Runs the same elaboration steps `elaborate_loaded_modules` runs
/// (infix resolution -> instance-method promotion -> dict-param
/// threading -> scope build) over an inline source string instead of a
/// real file's transitive dependency graph -- a fast, synthetic
/// cross-check for `lang.typecheck.infer`'s `resolve_class_method`
/// rewrite (Stage 2 of `bootstrapping/unify-check-compile-test-
/// elaboration.md`) that doesn't pay `elaborate_loaded_modules`'s own
/// O(N·D) whole-prelude-reload cost.
#[partial]
def check_synthetic_source (src : String) : IO (List String) := do {
    let path : ModulePath := ModulePath.mk List.empty;
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    match result {
        ParseResult.success _ decl_list => do {
            let infixes := collect_infixes decl_list;
            let resolved := resolve_infix_decls infixes decl_list;
            let promoted := promote_instance_defs resolved;
            let dict_paramed := add_constraint_dict_params_decls promoted;
            let sd : ScopeData := build_scope_from_decls path dict_paramed;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            check_module_with_scope scope dict_paramed locals Option.none false
        },
        ParseResult.fail _ => do { return ["parse failed"] },
    }
}

/// `check_synthetic_source`'s elaborating twin: the pretty-printed decls the
/// checker hands to codegen, with no syntactic class-call pass in between.
#[partial]
def elaborate_synthetic_source (src : String) : IO String := do {
    let path : ModulePath := ModulePath.mk List.empty;
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    match result {
        ParseResult.success _ decl_list => do {
            let infixes := collect_infixes decl_list;
            let resolved := resolve_infix_decls infixes decl_list;
            let promoted := promote_instance_defs resolved;
            let dict_paramed := add_constraint_dict_params_decls promoted;
            let sd : ScopeData := build_scope_from_decls path dict_paramed;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            let report : BestEffortElab := elaborate_module_decls_reporting scope dict_paramed locals;
            return (show_decls (best_effort_decls report))
        },
        ParseResult.fail _ => do { return "parse failed" },
    }
}

/// What `check_module_with_scope` says about the decls `elaborate_synthetic_source`
/// produces -- the build's re-check of the checker's own output.
#[partial]
def recheck_elaborated_source (src : String) : IO (List String) := do {
    let path : ModulePath := ModulePath.mk List.empty;
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    match result {
        ParseResult.success _ decl_list => do {
            let infixes := collect_infixes decl_list;
            let resolved := resolve_infix_decls infixes decl_list;
            let promoted := promote_instance_defs resolved;
            let dict_paramed := add_constraint_dict_params_decls promoted;
            let sd : ScopeData := build_scope_from_decls path dict_paramed;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            let report : BestEffortElab := elaborate_module_decls_reporting scope dict_paramed locals;
            check_module_with_scope scope (best_effort_decls report) locals Option.none false
        },
        ParseResult.fail _ => do { return ["parse failed"] },
    }
}

/// Return-only carrier: `Pure.pure_ 3` has no argument mentioning `M`, so the
/// carrier must come from the expected result type through the method's own
/// signature. The checker used to leave this call for `resolve_class_calls_decls`.
#[test]
def test_elaborate_return_only_carrier_resolves : IO Bool := do {
    let src : String :=
        "type Box (A : Type) { box (a : A) }\n" ++
        "class Pure (M : Type -> Type) { def pure_ (a : I64) : M I64 }\n" ++
        "instance Pure Box { def pure_ (a : I64) : Box I64 := Box.box a }\n" ++
        "def g : Box I64 := Pure.pure_ 3";
    let out <- elaborate_synthetic_source src;
    return (not (String.contains out "Pure.pure_ 3"))
}

/// A partial expectation (`IO _`) handed to a do-bind's first operand fixes the
/// carrier but not the method's own variables; a `match` operand's arms must still
/// agree, so the inner bind's result variable may not stay a rigid `B`.
#[test]
def test_elaborate_partial_expectation_opens_method_vars : IO Bool := do {
    let src : String :=
        "type Box (A : Type) { box (a : A) }\n" ++
        "type Two { left, right }\n" ++
        "class Monad (M : Type -> Type) { def bind (ma : M A) (f : A -> M B) : M B\n def pure (a : A) : M A }\n" ++
        "instance Monad Box { def bind (ma : Box A) (f : A -> Box B) : Box B := match ma { Box.box a => f a }\n def pure (a : A) : Box A := Box.box a }\n" ++
        "def g (t : Two) (n : I64) : Box I64 := Monad.bind (match t { Two.left => Monad.pure 1, Two.right => Monad.bind (Monad.pure n) (fn x => Monad.pure 2) }) (fn y => Monad.pure y)";
    let out <- elaborate_synthetic_source src;
    return (not (String.contains out "Monad.bind") && not (String.contains out "Monad.pure"))
}

/// `Monad.bind`/`Monad.pure` name their class: `IndexedMonad` declares the same
/// method names later, and a bare-name scan used to pick it, leaving every
/// do-block bind unresolved for `resolve_class_calls_decls`.
#[test]
def test_elaborate_qualified_class_method_beats_same_named_method : IO Bool := do {
    let src : String :=
        "type Box (A : Type) { box (a : A) }\n" ++
        "class Monad (M : Type -> Type) { def bind (ma : M I64) (f : I64 -> M I64) : M I64\n def pure (a : I64) : M I64 }\n" ++
        "class IndexedMonad (M : Type -> Type) { def bind (ma : M I64) (f : I64 -> M I64) : M I64\n def pure (a : I64) : M I64 }\n" ++
        "instance Monad Box { def bind (ma : Box I64) (f : I64 -> Box I64) : Box I64 := f 0\n def pure (a : I64) : Box I64 := Box.box a }\n" ++
        "def g : Box I64 := Monad.bind (Box.box 1) (fn x => Monad.pure x)";
    let out <- elaborate_synthetic_source src;
    return (not (String.contains out "Monad.bind") && not (String.contains out "Monad.pure"))
}

/// The caller's own rigid `A` and the method's `A` share a spelling: `bind`
/// solves its `A` to `One` from the first operand and its `B` to the caller's
/// `A` from the continuation, and the second solution must not be rewritten by
/// the first (it made `std.concurrent.combine.race` report `IO Unit` vs `IO A`).
#[test]
def test_class_method_solution_does_not_rewrite_the_callers_same_named_variable : IO Bool := do {
    let src : String :=
        "type Box (A : Type) { box (a : A) }\n" ++
        "type Two { left, right }\n" ++
        "type One { one }\n" ++
        "class Monad (M : Type -> Type) { def bind (ma : M A) (f : A -> M B) : M B\n def pure (a : A) : M A }\n" ++
        "instance Monad Box { def bind (ma : Box A) (f : A -> Box B) : Box B := match ma { Box.box a => f a }\n def pure (a : A) : Box A := Box.box a }\n" ++
        "def unit_box : Box One := Box.box One.one\n" ++
        "def g (t : Two) (b : Box A) : Box A := match t { Two.left => Monad.bind unit_box (fn u => b), Two.right => b }";
    let diags <- check_synthetic_source src;
    return (match diags { List.empty => true, List.cons _ _ => false })
}

/// A do-bind continuation's body expectation solves the method's DECLARED
/// codomain once: `bind`'s `A -> M B` gets `M := Bx` and `B := Lst M`
/// (the CALLER's own `M`, a message type) together. Re-substituting the
/// already-solved `Bx (Lst M)` with `M := Bx` made it `Bx (Lst Bx)`, so the
/// generic `run_polls`'s `M` solved to the carrier and `acc` was rejected
/// (`expected (Lst Bx), found (Lst M)` -- `motes/tui`'s `run_poll` and the
/// `App S M` loop, against `IO`).
#[test]
def test_continuation_expectation_keeps_the_callers_same_named_variable : IO Bool := do {
    let src : String :=
        "type Bx (A : Type) { bx (a : A) }\n" ++
        "type Lst (A : Type) { nil, cns (a : A) (r : Lst A) }\n" ++
        "type Un { un }\n" ++
        "class Functor (F : Type -> Type) { def map (f : A -> B) (x : F A) : F B }\n" ++
        "class [Functor F] Applicative (F : Type -> Type) { def pure : A -> F A }\n" ++
        "class [Applicative M] Monad (M : Type -> Type) { def bind (a : M A) (f : A -> M B) : M B\n def pure : A -> M A }\n" ++
        "instance Functor Bx { def map (f : A -> B) (x : Bx A) : Bx B := match x { Bx.bx a => Bx.bx (f a) } }\n" ++
        "instance Applicative Bx { def pure (a : A) : Bx A := Bx.bx a }\n" ++
        "instance Monad Bx { def bind (a : Bx A) (f : A -> Bx B) : Bx B := match a { Bx.bx x => f x }\n def pure (a : A) : Bx A := Bx.bx a }\n" ++
        "def run_polls {M : Type} (actions : Lst (Un -> Bx M)) (acc : Lst M) : Bx (Lst M) := Bx.bx acc\n" ++
        "def run_poll {M : Type} (action : Un -> Bx M) (acc : Lst M) : Bx (Lst M) := Monad.bind (action Un.un) (fn msg => run_polls Lst.nil acc)\n";
    let diags <- check_synthetic_source src;
    return (List.is_empty diags)
}

/// An instance constraint is a dict parameter of the promoted def whether or
/// not the method body uses its evidence (decided from the declaration), so
/// the checker's call site passes it -- the count the def carries, no more
/// and no fewer (a mismatch applied a dict to the nullary
/// `Map_BTreeMap_empty` and crashed the test driver of every file that
/// builds a `BTreeMap`).
#[test]
def test_class_method_call_passes_the_dicts_the_def_carries : IO Bool := do {
    let src : String :=
        "type Box (A : Type) { box (a : A), none }\n" ++
        "class Keyed (A : Type) { def key (a : A) : I64 }\n" ++
        "instance Keyed I64 { def key (a : I64) : I64 := 1 }\n" ++
        "class Empty (M : Type -> Type) { def empty : M A }\n" ++
        "instance [Keyed A] Empty Box { def empty : Box A := Box.none }\n" ++
        "def g : Box I64 := Empty.empty";
    let out <- elaborate_synthetic_source src;
    return (not (String.contains out "Empty.empty") && String.contains out "Empty_Box_empty __Dict_Keyed_I64" &&
        String.contains out "Empty_Box_empty : (_ -> (Box A))")
}

/// D4: a class-method call at a CONCRETE carrier with a real matching
/// instance resolves cleanly -- `Speak.say d` (`d : Dog`) dispatches to
/// the promoted `Speak_Dog_say`, proving `resolve_class_method`'s new
/// `find_matching_instance`-based lookup (replacing the old, permanently-
/// stubbed `derive_instance_key`) actually works end to end.
#[test]
def test_dict_resolution_d4_concrete_instance_resolves : IO Bool := do {
    let src : String :=
        "class Speak A { def say (a : A) : String }\n" ++
        "type Dog { woof }\n" ++
        "instance Speak Dog { def say (a : Dog) : String := \"woof\" }\n" ++
        "def greet (d : Dog) : String := Speak.say d";
    let diags <- check_synthetic_source src;
    return (match diags { List.empty => true, List.cons _ _ => false })
}

/// D5: a class-method call FORWARDED through an already-bound dict
/// parameter (a constrained def's own body, `def speak_twice [Speak A]
/// (a : A) : String := Speak.say a`) resolves cleanly, rather than the
/// `unknown variable 'bound_var'` this used to report -- proves
/// `resolve_class_method`'s `local_dict_for_class` branch now calls
/// `build_dict_field_projection_checked` (the checker-facing sibling),
/// not the raw codegen-only `build_dict_field_projection`. This is the
/// exact shape a bridging instance's own promoted method body has
/// (`instance [HAdd A A A] Add A { def add a b := HAdd.add a b }`),
/// which was the concrete self-compile blocker this fix targets.
#[test]
def test_dict_resolution_d5_forwarding_resolves : IO Bool := do {
    let src : String :=
        "class Speak A { def say (a : A) : String }\n" ++
        "type Dog { woof }\n" ++
        "instance Speak Dog { def say (a : Dog) : String := \"woof\" }\n" ++
        "def speak_twice [Speak A] (a : A) : String := Speak.say a";
    let diags <- check_synthetic_source src;
    return (match diags { List.empty => true, List.cons _ _ => false })
}

/// A constraint on a CONCRETE carrier still resolves through a mutual
/// class bridge (`[Bar A A A] Foo A` / `[Foo A] Bar A A A`, mirroring
/// `init/src/prelude.mo`'s real `Add`/`HAdd`) to the one real terminal
/// instance it has to go through -- `constraints_resolve_without_cycle`
/// (`lang.scope`) must not reject this: `Foo.foo` on `Thing` has no
/// direct `Foo Thing` instance, only the bridge, whose own `[Bar A A A]`
/// constraint DOES have a concrete `Bar Thing Thing Thing` instance one
/// hop away.
#[test]
def test_dict_resolution_through_a_mutual_bridge_to_a_concrete_instance_resolves : IO Bool := do {
    let src : String :=
        "class Foo A { def foo : A -> A -> A }\n" ++
        "class Bar A B C { def bar : A -> B -> C }\n" ++
        "instance [Bar A A A] Foo A { def foo (a b : A) : A := Bar.bar a b }\n" ++
        "instance [Foo A] Bar A A A { def bar (a b : A) : A := Foo.foo a b }\n" ++
        "type Thing { mk }\n" ++
        "instance Bar Thing Thing Thing { def bar (a b : Thing) : Thing := a }\n" ++
        "def use_foo (a b : Thing) : Thing := Foo.foo a b";
    let diags <- check_synthetic_source src;
    return (match diags { List.empty => true, List.cons _ _ => false })
}

/// Stage 3's own load-bearing proof: `elaborate_module_decls`'s output
/// for `greet`'s body actually CONTAINS the resolved concrete reference
/// (`Speak_Dog_say`), not just "checks clean" -- codegen must consume
/// this rewritten term (not the original `Speak.say`) for Stage 3's
/// whole "codegen consumes the checker's own resolution" premise to mean
/// anything real.
#[test]
def test_elaborate_module_decls_rewrites_class_method_call : IO Bool := do {
    let src : String :=
        "class Speak A { def say (a : A) : String }\n" ++
        "type Dog { woof }\n" ++
        "instance Speak Dog { def say (a : Dog) : String := \"woof\" }\n" ++
        "def greet (d : Dog) : String := Speak.say d";
    let path : ModulePath := ModulePath.mk List.empty;
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    match result {
        ParseResult.success _ decl_list => do {
            let infixes := collect_infixes decl_list;
            let resolved := resolve_infix_decls infixes decl_list;
            let promoted := promote_instance_defs resolved;
            let dict_paramed := add_constraint_dict_params_decls promoted;
            let sd : ScopeData := build_scope_from_decls path dict_paramed;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            return (match elaborate_module_decls scope dict_paramed locals {
                Result.err _ => false,
                Result.ok elaborated => decl_list_has_greet_calling_speak_dog_say elaborated,
            })
        },
        ParseResult.fail _ => do { return false },
    }
}

/// A class method call with NO carrier-revealing arg at all
/// (`MakeEmpty.empty`, zero args -- the exact shape `std/derive.mo`'s
/// `lens_getter`'s own list-literal-desugared `FromListLiteral.empty`
/// call hits, confirmed via direct repro). Without the class's own
/// DECLARED default carrier (`C : Type -> Type := MyBox`) the checker
/// leaves the call unresolved and it stays literally `MakeEmpty.empty`
/// in the output, never becoming a real, directly-callable reference.
/// Pinned on the checker alone -- the old syntactic pass that first
/// covered this shape is retired.
#[test]
def test_elaborate_zero_arg_class_method_uses_class_declared_default_carrier : IO Bool := do {
    let src : String :=
        "class MakeEmpty (C : Type -> Type := MyBox) { def empty : C I64 }\n" ++
        "type MyBox A { mk (a : A) }\n" ++
        "instance MakeEmpty MyBox { def empty : MyBox I64 := MyBox.mk 0 }\n" ++
        "def use_it : MyBox I64 := MakeEmpty.empty";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    return (match result {
        ParseResult.success _ decl_list => do {
            let elaborated := elaborate_parsed_decls decl_list;
            decl_list_has_use_it_calling_makeempty_mybox_empty elaborated
        },
        ParseResult.fail _ => false,
    })
}

/// The checker-alone pipeline this section's synthetic tests run:
/// infix -> promote -> dict-param -> scope -> best-effort elaborate (the
/// caller does the parse). Shared so a change to the pass order is made
/// once.
def elaborate_parsed_decls (decl_list : List Decl) : List Decl :=
    let infixes := collect_infixes decl_list in
    let resolved := resolve_infix_decls infixes decl_list in
    let promoted := promote_instance_defs resolved in
    let dict_paramed := add_constraint_dict_params_decls promoted in
    let path : ModulePath := ModulePath.mk List.empty in
    let sd : ScopeData := build_scope_from_decls path dict_paramed in
    let scope : Scope := {
        module_id := path,
        scope := sd,
        parent := Option.none,
        elaboration_pass := false,
    } in
    elaborate_module_decls_best_effort scope dict_paramed empty_locals

/// One dict ARGUMENT per dict PARAMETER: `resolve_ordinary_constrained_
/// call` prepends a leading dict argument for every entry
/// `collect_def_constraints`'s table holds, so that table must record
/// exactly the constraints Phase 3 (`add_constraint_dict_params`) turned
/// into leading dict PARAMETERS -- `qualifying_dict_constraints`, the
/// same predicate both halves must share. Recording the RAW constraint
/// list instead hands a leading argument to every constrained CALLEE
/// whose constraint does not qualify (a multi-var constraint, a
/// method-less class, a native): the callee's parameters all
/// shifted left by one, its own continuation slot received the
/// dictionary, and the compiled driver called a field of the dictionary
/// as a function and died by signal -- MEASURED as `driver exited -1`
/// on `init/src/transformers_tests.mo` and `motes/tui/src/tests/
/// tuit_tests.mo`.
///
/// The rule reads the declaration, never the body: `refs_step` (its body
/// calls `Wrap.wrap`) and `norefs_step` (the bind_step shape -- its body
/// never mentions the class) both carry a `__dict_Wrap` parameter, and
/// both call sites prepend the `Wrap Id` dictionary. `tag_step` is a
/// body-less native, which takes no dictionary -- its call site must pass
/// through UNTOUCHED. Asserted against the REAL checker alone (`elaborate_module_
/// decls_best_effort`), so the checker reifies the call-site dictionary
/// from the argument-solved substitution.
#[test]
def test_elaborate_passes_dicts_by_declaration : IO Bool := do {
    let src : String :=
        "class Wrap (M : Type -> Type) { def wrap (m : M A) : M A }\n" ++
        "type Id A { id_mk (a : A) }\n" ++
        "instance Wrap Id { def wrap (m : Id A) : Id A := m }\n" ++
        "def refs_step [Wrap M] {A : Type} (m : M A) : M A := Wrap.wrap m\n" ++
        "def norefs_step [Wrap M] {B : Type} (m : M B) : M B := m\n" ++
        "#[native \"tag_step\"]\ndef tag_step [Wrap M] {B : Type} (m : M B) : M B\n" ++
        "def use_refs : Id I64 := refs_step (Id.id_mk 1)\n" ++
        "def use_norefs : Id I64 := norefs_step (Id.id_mk 2)\n" ++
        "def use_tag : Id I64 := tag_step (Id.id_mk 3)";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    return (match result {
        ParseResult.success _ decl_list => do {
            let elaborated := elaborate_parsed_decls decl_list;
            let refs_ok := decl_list_def_term_contains elaborated "use_refs" "__Dict_Wrap_Id";
            let norefs_ok := decl_list_def_term_contains elaborated "use_norefs" "__Dict_Wrap_Id";
            let tag_ok := Bool.not (decl_list_def_term_contains elaborated "use_tag" "__Dict_Wrap");
            // Non-vacuity: a failed elaboration would re-emit the
            // original body, making the negative assertion trivially true.
            let calls_tag := decl_list_def_term_contains elaborated "use_tag" "tag_step";
            refs_ok && norefs_ok && tag_ok && calls_tag
        },
        ParseResult.fail _ => false,
    })
}

/// A 0-arg constrained op, resolved from its annotated binding's own
/// type: `op` is constrained (so Phase 3 gave it a dict
/// parameter) but it has NO value arguments for carrier inference to
/// read a carrier from, and as a bare reference the var arm used to
/// hand it back untouched -- codegen then emitted a closure AWAITING
/// the dictionary where a fully-applied value belonged. The binding's
/// annotation is the one place the source pins the result type, and
/// `resolve_ordinary_constrained_call`'s expect fallback
/// (`resolve_constrained_call_from_expect`) matches the callee's
/// declared codomain against it to bind the constraint's variable
/// (`M := Id`) and prepend the dictionary. MEASURED on the TuiT probe:
/// `t_and_then t_op (t_map f t_op)` at an annotated
/// `let prog : T MockM I64 := ... in` left the dict off entirely, the
/// compiled callee received its first value argument in the dict slot,
/// and the driver died on entry -- the `TuiT.enter_raw_mode` shape of
/// `motes/tui/src/tests/tuit_tests.mo`'s lifecycle programs.
/// Asserted against the REAL checker alone (and then through the
/// syntactic pass over that output): the checker reifies the expectation
/// channel, binding `M` from the annotated binding's type (`Id I64`
/// against the callee's codomain `M I64`) and inserting the dictionary
/// at the BARE reference.
#[test]
def test_elaborate_expect_resolves_zero_arg_constrained_op : IO Bool := do {
    let src : String :=
        "class Wrappable (M : Type -> Type) { def mk (a : I64) : M I64 }\n" ++
        "type Id A { id_mk (a : A) }\n" ++
        "instance Wrappable Id { def mk (a : I64) : Id I64 := Id.id_mk a }\n" ++
        "def op [Wrappable M] : M I64 := Wrappable.mk 5\n" ++
        "def use_op : Id I64 := let x : Id I64 := op in x";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    return (match result {
        ParseResult.success _ decl_list => do {
            let elaborated := elaborate_parsed_decls decl_list;
            decl_list_def_term_contains elaborated "use_op" "__Dict_Wrappable_Id"
        },
        ParseResult.fail _ => false,
    })
}

/// A VARIABLE-HEADED instance must never override a dict-carrying scope's
/// own `__dict_<Cls>` (`dict_forwarding_override`): the prelude's
/// `instance {I} [IndexedMonad M] Monad (M I I)` matches any carrier whose
/// head is a type variable, and inside a `[Monad M]` def the call is checked
/// at the ARGUMENT's type (`r : R` here, `R`/`Option B` in
/// `init/src/transformers.mo`), which is exactly such a carrier. Diverting
/// there resolves the bridge's own `[IndexedMonad M]` -- impossible -- and
/// the call falls back to the abstract signature, staying unresolved.
/// MEASURED as `no instance found for prelude::Monad.pure` in every
/// `[Monad M]` def of `init/transformers.mo` once the syntactic pass stopped
/// covering for it. The local dictionary IS this class's own dictionary, so
/// forwarding is the answer; a CONCRETE-headed instance still diverts (the
/// `BEq (List A)` recursive-tail case the override exists for).
#[test]
def test_elaborate_forwards_dict_past_a_variable_headed_instance : IO Bool := do {
    let src : String :=
        "class IndexedMonad (M : Type -> Type -> Type -> Type) { def ipure (a : A) : M I I A }\n" ++
        "class Monad (M : Type -> Type) { def pure (a : A) : M A }\n" ++
        "instance {I : Type} [IndexedMonad M] Monad (M I I) { def pure (a : A) : M I I A := IndexedMonad.ipure a }\n" ++
        "def lift_pure [Monad M] {A : Type} {R : Type} (r : R) : M A := Monad.pure r";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    return (match result {
        ParseResult.success _ decl_list => do {
            let elaborated := elaborate_parsed_decls decl_list;
            // Non-vacuity: the def's body must still call the method at all.
            let calls_pure := decl_list_def_term_body_uses elaborated "lift_pure" "pure";
            let forwards := decl_list_def_term_body_uses elaborated "lift_pure" "__dict_Monad";
            Bool.and calls_pure forwards
        },
        ParseResult.fail _ => false,
    })
}

/// The four argument-carrier sources the retired syntactic pass's
/// `infer_carrier_type`/`infer_all_carriers_from_args_go` provided, pinned
/// on the checker alone -- every one of them left a class call unresolved
/// without the port:
///
///   * `some N.n` is typed `Opt N` from its ARGUMENT (`some`'s own parameter),
///     which is what lets `Fold.foldl`'s `T A` bind.
///   * `Fold.foldl`'s LAMBDA is checked against the parameter the call's LATER
///     arguments solve (`B := N` from `N.n`), so `HAdd.add acc x` resolves.
///   * `Bnd.max_bound` is a zero-argument class call in FIRST position; only
///     the chain's next domain (`N.n : N`) names its instance.
///   * `dfl`'s lambda is a DEF call's first argument, so the def's own
///     signature is pre-solved from its later arguments before pairing.
///
/// MEASURED without them: `std/src/array.mo`'s `test_array_foldl_sums`,
/// `init/src/foldable_tests.mo`'s `test_foldr_option_none` and
/// `std/src/base.mo`'s `test_bounded_max` all report `no instance found`
/// once `resolve_class_calls_decls` stops covering for the checker.
/// A def that reaches its class ONLY through a call to another
/// constrained def (`through` -> `step [Bind M]`) still takes the
/// dictionary, and forwards it: the parameter comes from the declaration,
/// so there is no body predicate to miss the call. MEASURED shape before
/// that rule: `motes/tui`'s `TuiT.enter_raw_mode` -> `tui_discard_bool
/// [Monad M]`, where the compiled callee received its first value
/// argument in the dict slot.
#[test]
def test_elaborate_see_through_constrained_callee : IO Bool := do {
    let src : String :=
        "class Bind (M : Type -> Type) { def bnd (m : M A) (f : A -> M A) : M A }\n" ++
        "type Id A { id_mk (a : A) }\n" ++
        "instance Bind Id { def bnd (m : Id A) (f : A -> Id A) : Id A := m }\n" ++
        "def step [Bind M] {A : Type} (m : M A) : M A := Bind.bnd m (fn (a : A) => m)\n" ++
        "def through [Bind M] {A : Type} (m : M A) : M A := step m";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    return (match result {
        ParseResult.success _ decl_list => do {
            let elaborated := elaborate_parsed_decls decl_list;
            // Phase 3 must give `through` the parameter, through the
            // callee's own constraint.
            let param_ok := decl_list_def_term_contains elaborated "through" "__dict_Bind";
            // Non-vacuity: the body still calls `step` (a swallowed def
            // re-emits its original term, which would pass below anyway).
            let calls_step := decl_list_def_term_body_uses elaborated "through" "step";
            // ... and the dict must actually reach the call, not merely be
            // declared: the checker's D5 tier answers from `through`'s own
            // binding.
            let forwards := decl_list_def_term_body_uses elaborated "through" "__dict_Bind";
            Bool.and (Bool.and param_ok calls_step) forwards
        },
        ParseResult.fail _ => false,
    })
}

/// Do-notation at EQUAL indices, with both the hand-written wrapper
/// `Monad (TI M I I)` and the prelude-shaped catch-all bridge
/// `Monad (M I I)` applicable to the carrier `TI MockM Rw Rw`. MEASURED
/// failure (motes/tui/src/tests/tuit_tests.mo,
/// `test_do_notation_at_equal_indices`/`prog_bridged`): the checker's
/// instance REGISTRY was not wildcard-refined, so the wrapper's
/// undeclared `I` matched no concrete carrier and the hint-channel
/// rewrite committed the do-block's `Monad.bind`/`Monad.pure` to the
/// BRIDGE -- the compiled driver then died calling
/// `prelude::Monad_M_I_I_bind` with an IndexedMonad dictionary, and the
/// syntactic pass (whose own instance list IS refined,
/// `resolve_class_calls_decls`) never got to disagree: the checker's
/// rewrite is final. Pins `refine_scope_instances`: elaboration must
/// not commit the bridge's `Monad_M_I_I_*` methods, and the dispatched
/// term must carry the wrapper's `Monad_TI_M_I_I_*` ones instead.
#[test]
def test_elaborate_do_at_equal_indices_picks_the_wrapper_instance : IO Bool := do {
    let src : String :=
        "class Monad (M : Type -> Type) {\n" ++
        "    def pure (a : A) : M A\n" ++
        "    def bind (ma : M A) (f : A -> M B) : M B\n" ++
        "}\n" ++
        "class IndexedMonad (M : Type -> Type -> Type -> Type) {\n" ++
        "    def pure (a : A) : M I I A\n" ++
        "    def bind (ma : M I J A) (f : A -> M J K B) : M I K B\n" ++
        "    def map (f : A -> B) (ma : M I J A) : M I J B\n" ++
        "    def and_then (x : M I J A) (y : M J K B) : M I K B\n" ++
        "    def lift (a : A) : M I I A\n" ++
        "}\n" ++
        "instance {I : Type} [IndexedMonad M] Monad (M I I) {\n" ++
        "    def pure (a : A) : M I I A := IndexedMonad.pure a\n" ++
        "    def bind (ma : M I I A) (f : A -> M I I B) : M I I B := IndexedMonad.bind ma f\n" ++
        "}\n" ++
        "type MockM A { mock_m (log : List String) (a : A) }\n" ++
        "def mock_pure {A : Type} (a : A) : MockM A :=\n" ++
        "    MockM.mock_m List.empty a\n" ++
        "def mock_bind_run {A : Type} {B : Type} (f : A -> MockM B) (log : List String) (a : A) : MockM B :=\n" ++
        "    match f a {\n" ++
        "        MockM.mock_m log2 b => MockM.mock_m (List.append log log2) b\n" ++
        "    }\n" ++
        "instance Monad MockM {\n" ++
        "    def pure (a : A) : MockM A := mock_pure a\n" ++
        "    def bind (ma : MockM A) (f : A -> MockM B) : MockM B :=\n" ++
        "        match ma { mock_m log a => mock_bind_run f log a }\n" ++
        "}\n" ++
        "type Rw {}\n" ++
        "type Term (M : Type -> Type) { term (size : M (Pair I64 I64)) }\n" ++
        "def Term.size {M : Type -> Type} (t : Term M) : M (Pair I64 I64) := match t { term s => s }\n" ++
        "type TI (M : Type -> Type) (I : Type) (J : Type) (A : Type) { ti_mk (action : Term M -> M A) }\n" ++
        "def TI.run {M : Type -> Type} {I : Type} {J : Type} {A : Type} (ma : TI M I J A) (t : Term M) : M A := match ma { ti_mk action => action t }\n" ++
        "instance [Monad M] IndexedMonad (TI M) {\n" ++
        "    def pure (a : A) : TI M I I A := TI.ti_mk (fn (_ : Term M) => Monad.pure a)\n" ++
        "    def bind (ma : TI M I J A) (f : A -> TI M J K B) : TI M I K B := TI.ti_mk (fn (t : Term M) => Monad.bind (TI.run ma t) (fn (a : A) => TI.run (f a) t))\n" ++
        "    def map (f : A -> B) (ma : TI M I J A) : TI M I J B := TI.ti_mk (fn (t : Term M) => Monad.bind (TI.run ma t) (fn (a : A) => Monad.pure (f a)))\n" ++
        "    def and_then (x : TI M I J A) (y : TI M J K B) : TI M I K B := TI.ti_mk (fn (t : Term M) => Monad.bind (TI.run x t) (fn (_ : A) => TI.run y t))\n" ++
        "    def lift (a : A) : TI M I I A := TI.ti_mk (fn (_ : Term M) => Monad.pure a)\n" ++
        "}\n" ++
        "instance [Monad M] Monad (TI M I I) {\n" ++
        "    def pure (a : A) : TI M I I A := TI.ti_mk (fn (_ : Term M) => Monad.pure a)\n" ++
        "    def bind (ma : TI M I I A) (f : A -> TI M I I B) : TI M I I B := TI.ti_mk (fn (t : Term M) => Monad.bind (TI.run ma t) (fn (a : A) => TI.run (f a) t))\n" ++
        "}\n" ++
        "def TI.size [Monad M] : TI M Rw Rw (Pair I64 I64) := TI.ti_mk Term.size\n" ++
        "def prog_do : TI MockM Rw Rw (Pair I64 I64) := do { let sz <- TI.size; return sz }\n";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    return (match result {
        ParseResult.success _ decl_list => do {
            let path : ModulePath := ModulePath.mk List.empty;
            let infixes := collect_infixes decl_list;
            let resolved := resolve_infix_decls infixes decl_list;
            let promoted := promote_instance_defs resolved;
            let dict_paramed := add_constraint_dict_params_decls promoted;
            // The registry refinement under test -- the whole-graph
            // pipeline sites (`elaborate_loaded_modules`,
            // `compile_input_of_modules`, `rebuild_target_scope`) apply
            // this same wrapper around their own scope build.
            let sd : ScopeData := refine_scope_instances dict_paramed (build_scope_from_decls path dict_paramed);
            let scope : Scope := {
                module_id := path,
                scope := sd,
                parent := Option.none,
                elaboration_pass := false,
            };
            let empty_locs : LocalScope := { vars := List.empty, parent := Option.none };
            let desugared := elaborate_def_typs dict_paramed (names_of_decls dict_paramed);
            let report := elaborate_module_decls_reporting scope desugared empty_locs;
            let elaborated := best_effort_decls report;
            // The checker's rewrite is final: once elaboration names the
            // bridge's method, nothing downstream revisits it.
            Bool.not (decl_list_def_term_contains elaborated "prog_do" "Monad_M_I_I_bind")
                && decl_list_def_term_contains elaborated "prog_do" "Monad_TI_M_I_I_bind"
                && decl_list_def_term_contains elaborated "prog_do" "Monad_TI_M_I_I_pure"
                && Bool.not (decl_list_def_term_contains elaborated "prog_do" "Monad_M_I_I_pure")
        },
        ParseResult.fail _ => false,
    })
}

#[partial]
def decl_list_has_use_it_calling_makeempty_mybox_empty (ds : List Decl) : Bool :=
    match ds {
        List.empty => false,
        List.cons d rest =>
            (match d {
                Decl.def_d df =>
                    String.beq (show_name_path df.name) "use_it" &&
                        String.contains (show_term df.term) "MakeEmpty_MyBox_empty",
                _ => false,
            }) || decl_list_has_use_it_calling_makeempty_mybox_empty rest,
    }

/// `f #Named.Instance args`: the hint picks WHICH same-class same-carrier
/// instance a class-method call dispatches through. Asserted against the
/// checker alone, then through the syntactic pass over its output (the
/// real codegen composition): the unhinted call takes the FIRST-declared
/// instance, the hinted one the pinned second. (The Rust host still
/// resolves duplicates last-declared; aligning it is a follow-up.)
/// Also proves the named-instance mangling keeps the two instances'
/// promoted methods distinct at all (without it both mint `Show_I64_show`
/// and silently collide). Dotted calls, not bare `show` -- `show #ShowB x`
/// would take `type_check_app`'s hint arm while the unhinted `Show.show x`
/// goes through the free-var path's `resolve_class_method`, and the point
/// here is that the two paths stay independent.
#[test]
def test_dict_hint_selects_named_instance : IO Bool := do {
    let src : String :=
        "class Show A { def show (a : A) : String }\n" ++
        "instance ShowA : Show I64 { def show (a : I64) : String := \"a\" }\n" ++
        "instance ShowB : Show I64 { def show (a : I64) : String := \"b\" }\n" ++
        "def auto_pick (x : I64) : String := Show.show x\n" ++
        "def hinted_pick (x : I64) : String := Show.show #ShowB x";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    return (match result {
        ParseResult.success _ decl_list => do {
            let infixes := collect_infixes decl_list;
            let resolved := resolve_infix_decls infixes decl_list;
            let promoted := promote_instance_defs resolved;
            let dict_paramed := add_constraint_dict_params_decls promoted;
            let path : ModulePath := { segments := List.empty };
            let sd : ScopeData := build_scope_from_decls path dict_paramed;
            let scope : Scope := {
                module_id := path,
                scope := sd,
                parent := Option.none,
                elaboration_pass := false,
            };
            let elaborated := elaborate_module_decls_best_effort scope dict_paramed empty_locals;
            let auto_ok : Bool := decl_list_def_term_contains elaborated "auto_pick" "Show_I64_show_ShowA";
            let hinted_ok : Bool := decl_list_def_term_contains elaborated "hinted_pick" "Show_I64_show_ShowB";
            Bool.and auto_ok hinted_ok
        },
        ParseResult.fail _ => false,
    })
}

#[partial]
def decl_list_def_term_contains (ds : List Decl) (nm : String) (frag : String) : Bool :=
    match ds {
        List.empty => false,
        List.cons d rest =>
            (match d {
                Decl.def_d df =>
                    String.beq (show_name_path df.name) nm &&
                        String.contains (show_term df.term) frag,
                _ => false,
            }) || decl_list_def_term_contains rest nm frag,
    }

/// `frag` appears in the def's term BELOW its leading lambda(s), i.e. in
/// the body rather than in a dict parameter's own binder name -- the
/// difference between "declared a dict parameter" and "used it".
#[partial]
def decl_list_def_term_body_uses (ds : List Decl) (nm : String) (frag : String) : Bool :=
    match ds {
        List.empty => false,
        List.cons d rest =>
            (match d {
                Decl.def_d df =>
                    String.beq (show_name_path df.name) nm &&
                        String.contains (show_term (def_body_under_lams df.term)) frag,
                _ => false,
            }) || decl_list_def_term_body_uses rest nm frag,
    }

/// Peel `Term.ctx` wrappers and every leading lambda (Phase 3 may
/// prepend several dict binders).
#[partial]
def def_body_under_lams (t : Term) : Term :=
    match t {
        Term.ctx _loc inner => def_body_under_lams inner,
        Term.lam _dbg _typ body => def_body_under_lams body,
        _ => t,
    }

/// The checker accepts a valid hinted call: two same-carrier instances,
/// the hint names one, the file checks clean.
#[test]
def test_dict_hint_valid_call_checks_clean : IO Bool := do {
    let src : String :=
        "class Show A { def show (a : A) : String }\n" ++
        "instance ShowA : Show I64 { def show (a : I64) : String := \"a\" }\n" ++
        "instance ShowB : Show I64 { def show (a : I64) : String := \"b\" }\n" ++
        "def pick (x : I64) : String := show #ShowB x";
    let diags <- check_synthetic_source src;
    return (match diags { List.empty => true, List.cons _ _ => false })
}

/// A hint naming an instance that does not exist is a check-time error
/// naming it -- not a silent fall-back to auto-resolution.
#[test]
def test_dict_hint_unknown_instance_errors : IO Bool := do {
    let src : String :=
        "class Show A { def show (a : A) : String }\n" ++
        "instance ShowA : Show I64 { def show (a : I64) : String := \"a\" }\n" ++
        "def pick (x : I64) : String := show #NoSuch x";
    let diags <- check_synthetic_source src;
    return (match diags {
        List.cons d _ => String.contains d "no instance named 'NoSuch'",
        List.empty => false,
    })
}

/// A class default using a SUPERCLASS method (`Functor.map` inside
/// `MyMonad.lift2`'s default, with `[Functor M]` on the class) checks clean,
/// and an instance omitting `lift2` still promotes, so a call to it checks.
#[test]
def test_class_default_uses_superclass_method : IO Bool := do {
    let src : String :=
        "class Functor F { def map (f : A -> B) (fa : F A) : F B }\n" ++
        "class [Functor M] MyMonad (M : Type -> Type) {\n" ++
        "    def bind (a : M A) (f : A -> M B) : M B\n" ++
        "    def lift2 (f : A -> B) (ma : M A) : M B := Functor.map f ma\n" ++
        "}\n" ++
        "type Box A { mk (a : A) }\n" ++
        "instance Functor Box { def map (f : A -> B) (fa : Box A) : Box B := match fa { mk a => Box.mk (f a) } }\n" ++
        "instance MyMonad Box { def bind (a : Box A) (f : A -> Box B) : Box B := match a { mk v => f v } }\n" ++
        "def use_lift2 (f : I64 -> I64) (b : Box I64) : Box I64 := MyMonad.lift2 f b";
    let diags <- check_synthetic_source src;
    return (match diags { List.empty => true, List.cons _ _ => false })
}

/// A def constrained only by a SUBCLASS entails its superclass: a
/// `[Mono A]` body may call a `[Semi A]`-constrained def.
///
/// The CHECKER half of this is what
/// `plans/implementations/superclass-constrained-defs-lose-the-superclass-dict.md`
/// records as misleading: the entailment resolves here, and then lowering and
/// codegen fail because nothing carries the superclass DICTIONARY. Pinned so a
/// future fix must keep this accepted -- rejecting it would break the
/// hierarchy the prelude already declares (`init/src/foldable.mo` and
/// `std/src/base.mo` both write `class [Semigroup A] Monoid A`).
#[test]
def test_subclass_constraint_entails_superclass : IO Bool := do {
    let src : String :=
        "class Semi A { def op (a : A) (b : A) : A }\n" ++
        "class [Semi A] Mono A { def e : A }\n" ++
        "def lift [Semi A] (x : A) (y : A) : A := op x y\n" ++
        "def via_mono [Mono A] (x : A) (y : A) : A := lift x y";
    let diags <- check_synthetic_source src;
    return (match diags { List.empty => true, List.cons _ _ => false })
}

/// A class default body is type-checked: an unbound name inside it is an
/// error (it used to be discarded unchecked).
#[test]
def test_class_default_body_is_checked : IO Bool := do {
    let src : String :=
        "class Speak A {\n" ++
        "    def say (a : A) : String\n" ++
        "    def say_twice (a : A) : String := this_name_does_not_exist a\n" ++
        "}";
    let diags <- check_synthetic_source src;
    return (match diags {
        List.cons d _ => String.contains d "this_name_does_not_exist",
        List.empty => false,
    })
}

/// An instance omitting a defaulted method is not dropped: its dict exists
/// and a call to the omitted method dispatches to the spliced default.
#[test]
def test_instance_omitting_defaulted_method_dispatches : IO Bool := do {
    let src : String :=
        "class Speak A {\n" ++
        "    def say (a : A) : String\n" ++
        "    def shout (a : A) : String := Speak.say a\n" ++
        "}\n" ++
        "type Dog { woof }\n" ++
        "instance Speak Dog { def say (a : Dog) : String := \"woof\" }\n" ++
        "def loud (d : Dog) : String := Speak.shout d";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    return (match result {
        ParseResult.success _ decl_list => do {
            let elaborated := elaborate_parsed_decls decl_list;
            decl_list_def_term_contains elaborated "loud" "Speak_Dog_shout"
        },
        ParseResult.fail _ => false,
    })
}

/// Return-type-only carrier: `Decode.decode s` mentions its carrier `D` only
/// in the result, so dispatch must read it from the ascription / the def's
/// declared return type (the JSON-deserializer shape).
#[test]
def test_return_only_carrier_dispatches : IO Bool := do {
    let src : String :=
        "class Decode D { def decode (s : String) : D }\n" ++
        "type Cat { meow }\n" ++
        "type Cow { moo }\n" ++
        "instance Decode Cat { def decode (s : String) : Cat := Cat.meow }\n" ++
        "instance Decode Cow { def decode (s : String) : Cow := Cow.moo }\n" ++
        "def as_cow (s : String) : Cow := Decode.decode s\n" ++
        "def as_cat (s : String) : Cat := let c : Cat := Decode.decode s in c";
    let result : ParseResult Text (List Decl) := parse_all_decls (Text.of_string src);
    return (match result {
        ParseResult.success _ decl_list => do {
            let elaborated := elaborate_parsed_decls decl_list;
            let cow_ok := decl_list_def_term_contains elaborated "as_cow" "Decode_Cow_decode";
            let cat_ok := decl_list_def_term_contains elaborated "as_cat" "Decode_Cat_decode";
            Bool.and cow_ok cat_ok
        },
        ParseResult.fail _ => false,
    })
}

#[partial]
def decl_list_has_greet_calling_speak_dog_say (ds : List Decl) : Bool :=
    match ds {
        List.empty => false,
        List.cons d rest =>
            (match d {
                Decl.def_d df =>
                    String.beq (show_name_path df.name) "greet" &&
                        String.contains (show_term df.term) "Speak_Dog_say",
                _ => false,
            }) || decl_list_has_greet_calling_speak_dog_say rest,
    }

// One more cross-check case was tried here and pulled pending follow-up
// (discovered live via a direct `cargo run -- run <fixture>.mo` debug
// script, not asserted as a passing test, to avoid landing a red test):
//
// "No matching instance is an error": `Speak.say` on a carrier with
// NO matching instance (`Cat`, deliberately given none) currently
// type-checks with ZERO diagnostics instead of failing. Traced to
// `type_check_free_var`'s existing abstract-signature fallback (the
// `err _ => ok (mk_typed (Term.var sentinel dbg) sig)` arm, unchanged
// by this rewrite) -- `Speak.say`'s abstract `A -> String` apparently
// unifies against ANY argument type rather than rejecting a rigid
// mismatch. Confirmed pre-existing, not a regression: `resolve_class_
// method` never succeeded at all before this rewrite (see Finding 1,
// `bootstrapping/unify-check-compile-test-elaboration.md`), so EVERY
// class-method call always hit this exact fallback previously too --
// this rewrite only changes when/whether real resolution succeeds,
// not this fallback's own (pre-existing, separately-scoped) leniency.
//
// D5 (a constrained def's own body forwarding its already-bound dict
// parameter, e.g. `def speak_twice [Speak A] (a : A) : String :=
// Speak.say a`) used to fail with `unknown variable 'bound_var'` --
// `local_dict_for_class`'s own lookup succeeded, but `build_dict_field_
// projection`'s returned term didn't re-typecheck cleanly, since that
// helper was built for the OLD codegen-only consumer (raw de-Bruijn
// index `0`, never meant to be re-run through the bidirectional
// checker). FIXED (2026-08-25): `lang.scope`'s `build_dict_field_
// projection_checked` sibling produces the same shape using the
// checker's real by-name free-variable convention instead, wired into
// `resolve_class_method`'s D5 branch ONLY -- the original codegen-facing
// `build_dict_field_projection` is untouched, since codegen's own
// consumer of it depends on the index-`0` shape and is confirmed
// working. See `test_dict_resolution_d5_forwarding_resolves` below.

/// End-to-end proof `elaborate_loaded_modules` actually resolves a file
/// with ZERO `use` decls (`std/test.mo`'s own `Test.assert`, whose body
/// references the ambient `Bool` type) -- the exact shape A3's diagnosis
/// showed `load_module_with_dependencies` used to fail on (it never
/// seeded prelude/init unless a file explicitly `use`d something that
/// transitively reached them). `elaborate_loaded_modules` always loads
/// via `load_file_modules`, which does seed them unconditionally.
/// `check_deps=false` here — this proves structural resolution of a
/// no-`use`-decls file, unrelated to dependency-body-checking; `true`
/// would just add prelude+init's full body-check cost to every run of
/// this fast, pre-commit-swept unit test for no benefit to what it's
/// actually testing.
#[test]
def test_elaborate_loaded_modules_resolves_file_with_no_use_decls : IO Bool := do {
    // RESOLVED, not spelled out. `std/src/test.mo` is a CWD-relative
    // literal, so it named a file only from the checkout root and this test
    // failed when the file was tested from inside `lang/`. Going through the
    // resolver keeps the point -- a file with no `use` declarations of its
    // own still needs the modules its SIBLINGS provide -- and holds wherever
    // the working directory is.
    let resolved <- resolve_module_file (Path.unsafe ".") std_test_module_path;
    match resolved {
        Option.none => return false,
        Option.some test_file => do {
            let result <- elaborate_loaded_modules (Path.to_string test_file) false false;
            match result {
                Result.err _ => return false,
                Result.ok em => do {
                    let locals : LocalScope := { vars := List.empty, parent := Option.none };
                    let target : List Decl := Checked.decls_to_decls em.target_decls;
                    let diags <- check_module_with_scope em.scope target locals Option.none false;
                    return (match diags {
                        List.empty => true,
                        List.cons _ _ => false,
                    })
                },
            }
        }
    }
}

// ─── Mote-root resolution ───────────────────────────────────────────
//
// Two defects made `monad check`/`monad test` from INSIDE a mote report a
// wall of "unknown variable" while the same file checked clean from the
// checkout root. Both are pinned here by their pure halves; the whole-mote
// case itself needs the CWD to change, which `std/src/io.mo` has no
// `set_current_dir` for, so it is verified by hand (see the Phase 9 notes).

/// A `mote.toml` body in this repo's own shape and spelling
/// (sub-table headers, not inline tables -- `lang/src/toml.mo` reads the
/// former).
def lang_manifest_fixture : String :=
    "[mote]\nname = \"lang\"\nversion = \"0.1.0\"\n\n[dependencies.init]\npath = \"../init\"\n\n[dependencies.std]\npath = \"../std\"\n\n[dependencies.llvm]\npath = \"../llvm\"\n"

/// A manifest declaring a NON-default `[lib] path`, which no manifest in this
/// tree does -- the default restated is indistinguishable from no declaration
/// at all, so only this shape can tell "the declaration won" from "the default
/// was returned".
def declared_lib_fixture : String :=
    "[mote]\nname = \"init\"\nversion = \"0.1.0\"\n\n[lib]\npath = \"lib/main.mo\"\n"

/// One candidate, checked as a single-element list -- every
/// `mote_dep_files` case below yields exactly one.
def sole_candidate_is (xs : List Path) (expected : String) : Bool :=
    match xs {
        List.cons x rest =>
            match rest {
                List.empty => String.beq (Path.to_string x) expected,
                List.cons _ _ => false,
            },
        List.empty => false,
    }

/// The `dir = ""` case -- a mote whose `mote.toml` IS the working
/// directory, which is every mote `Mote.discover` finds by walking up from
/// a relative path. `String.concat m.dir "/src"` gives `/src` here: an
/// ABSOLUTE path, so `mote_path_within` answers `use lang::x` with
/// `/src/x.mo` and misses every time. `raw_path_join`'s empty-component
/// rule is the fix, and it is the same rule the dependency paths already
/// follow (`test_manifest_reads_dependency_paths`, `Mote`'s own tests).
#[test]
def test_src_root_of_a_mote_at_the_working_directory : Bool :=
    match Mote.parse_manifest "" lang_manifest_fixture {
        Option.none => false,
        Option.some m => String.beq (Path.to_string (MoteManifest.src_root m)) "src"
    }

/// The named-directory case, which must not regress while fixing the above.
#[test]
def test_src_root_of_a_named_mote_dir : Bool :=
    match Mote.parse_manifest "lang" lang_manifest_fixture {
        Option.none => false,
        Option.some m => String.beq (Path.to_string (MoteManifest.src_root m)) "lang/src"
    }

/// `prelude` is the one module whose NAME is not its FILE name, and it
/// belongs to `init` -- which no mote declares as a dependency called
/// `prelude`. Without the special case, `dep_dir_of m "prelude"` is `none`
/// and the prelude is unreachable through the manifest at all, so a mote
/// loaded from inside its own directory never gets its prelude.
#[test]
def test_mote_dep_files_reaches_prelude_through_init : IO Bool := do {
    match Mote.parse_manifest "" lang_manifest_fixture {
        Option.none => return false,
        Option.some m => do {
            let xs <- mote_dep_files m prelude_module_path;
            return (sole_candidate_is xs "../init/src/prelude.mo")
        }
    }
}

/// A one-segment path means "that mote's own library root", the same rule
/// `mote_path_within` applies to the mote's own name. Nothing sits at
/// `../init` on disk here, so this is the no-manifest fallback; the DECLARED
/// case is the test below, where the answer is a file no default could name.
#[test]
def test_mote_dep_files_bare_name_is_that_motes_lib : IO Bool := do {
    match Mote.parse_manifest "" lang_manifest_fixture {
        Option.none => return false,
        Option.some m => do {
            let init_xs <- mote_dep_files m init_module_path;
            let std_xs <- mote_dep_files m std_module_path;
            return (sole_candidate_is init_xs "../init/src/lib.mo"
                && sole_candidate_is std_xs "../std/src/lib.mo")
        }
    }
}

/// A dependency's declared `[lib] path` is followed, joined onto the
/// DEPENDENCY's own directory rather than the importer's.
#[test]
def test_mote_dep_lib_files_follows_the_dependencys_declaration : Bool :=
    match Mote.parse_manifest "" lang_manifest_fixture {
        Option.none => false,
        Option.some m => match Mote.parse_manifest "../init" declared_lib_fixture {
            Option.none => false,
            Option.some dep =>
                sole_candidate_is (mote_dep_lib_files m "init" (Option.some dep)) "../init/lib/main.mo"
        }
    }

/// ...and the two cases where no declaration is read: a directory carrying no
/// manifest falls back to the convention, and an undeclared mote contributes
/// NOTHING so that the cascade's own answer stands.
#[test]
def test_mote_dep_lib_files_without_a_manifest : Bool :=
    match Mote.parse_manifest "" lang_manifest_fixture {
        Option.none => false,
        Option.some m =>
            sole_candidate_is (mote_dep_lib_files m "init" Option.none) "../init/src/lib.mo"
            && List.is_empty (mote_dep_lib_files m "jsonschema" Option.none)
    }

/// A qualified path names a file inside the dependency's `src/`.
#[test]
def test_mote_dep_files_qualified_path_names_the_dep_file : IO Bool := do {
    match Mote.parse_manifest "" lang_manifest_fixture {
        Option.none => return false,
        Option.some m => do {
            let list_xs <- mote_dep_files m (ModulePath.mk [Identifier.id "std", Identifier.id "list"]);
            let ir_xs <- mote_dep_files m (ModulePath.mk [Identifier.id "llvm", Identifier.id "ir"]);
            return (sole_candidate_is list_xs "../std/src/list.mo"
                && sole_candidate_is ir_xs "../llvm/src/ir.mo")
        }
    }
}

/// An undeclared mote contributes NOTHING, so the cascade's own answer
/// stands and the failure is the ordinary "module not found" rather than a
/// bogus manifest path.
#[test]
def test_mote_dep_files_is_empty_for_an_undeclared_mote : IO Bool := do {
    match Mote.parse_manifest "" lang_manifest_fixture {
        Option.none => return false,
        Option.some m => do {
            let xs <- mote_dep_files m (ModulePath.mk [Identifier.id "jsonschema", Identifier.id "schema"]);
            return (List.is_empty xs)
        }
    }
}

/// The prelude/init/std half: a CWD-relative candidate that MISSES must
/// fall through to the manifest rather than returning `none`.
///
/// This used to be three early returns of `first_existing [<cwd-relative
/// literal>]`, which never consulted `resolve_via_manifest` at all -- which
/// is why `monad check src/main.mo` from inside `cli/` reported a wall of
/// "unknown variable '++'" instead of loading its own prelude.
///
/// The candidate is deliberately bogus so the miss is forced; the manifest
/// half then reads the real `lang/mote.toml` and answers with the real
/// `init` path.
///
/// The answer is asserted to NAME `init`'s prelude and to be a file that
/// exists -- deliberately not to be one fixed string, because which string
/// it is is genuinely CWD-relative. From the checkout root the manifest's
/// join is `lang/../init/src/prelude.mo`, and `normalize_path` cancels the
/// `lang` segment, leaving `init/src/prelude.mo`: the very spelling the
/// cascade's own candidate for the prelude uses, so the two agree and
/// `dedup_modules_by_file` sees one file rather than two. From inside a
/// mote the dependency path is relative to that mote, so its leading `..`
/// survives (`../init/src/prelude.mo`). Pinning either spelling makes this
/// test pass in one working directory and fail in the other -- and it did
/// both, in that order. The property that has to hold everywhere is one
/// NORMALIZED spelling per file, and that is pinned by `normalize_path`'s
/// own tests below rather than by pinning a CWD's spelling here.
#[test]
def test_resolve_ambient_file_falls_through_to_the_manifest : IO Bool := do {
    let r <- resolve_ambient_file (Path.unsafe "lang/src") prelude_module_path ["init", "src", "__no_such_module__.mo"];
    match r {
        Option.none => return false,
        Option.some p => do {
            let exists <- file_exists p;
            if exists then return (String.ends_with (Path.to_string p) "init/src/prelude.mo") else return false
        }
    }
}

/// ...and the fall-through must not invent an answer where there is none:
/// a miss below a path that is no mote stops the walk-up
/// (`Mote.discover_go` at `/`), so resolution reports the miss it had.
///
/// The directory is ABSOLUTE, and that is load-bearing rather than
/// cosmetic. `parent_of` reads the empty parent of a name with no separator
/// as the WORKING DIRECTORY, so a relative `__no_such_mote_dir__` walks up
/// into whatever mote the test is being run from and finds one: run from
/// inside `lang/`, this test answered with a path and failed for that
/// reason alone. An absolute path outside every mote walks to `/` and
/// stops, from any working directory.
#[test]
def test_resolve_ambient_file_miss_outside_any_mote_stays_a_miss : IO Bool := do {
    let r <- resolve_ambient_file (Path.unsafe "/__no_such_mote_dir__") prelude_module_path ["init", "src", "__no_such_module__.mo"];
    match r {
        Option.none => return true,
        Option.some _ => return false
    }
}

/// Exactly three segments, spelled out. Every `mote_segments` answer is
/// three (a mote, `src`, a file), so this asserts the count as well as the
/// spelling.
def segments_are_three (segs : List String) (x : String) (y : String) (z : String) : Bool :=
    match segs {
        List.empty => false,
        List.cons a rest => match rest {
            List.empty => false,
            List.cons b rest2 => match rest2 {
                List.cons c rest3 => match rest3 {
                    List.empty => String.beq a x && String.beq b y && String.beq c z,
                    List.cons _ _ => false
                },
                List.empty => false
            }
        }
    }

/// The one reading of a module path as mote-relative segments -- shared by
/// the CWD-relative cascade (`mote_relative_file`) and the installed-
/// toolchain tier (`Mote.toolchain_candidates`), so a row here is a row
/// about both.
#[test]
def test_mote_segments_read_a_qualified_module : Bool :=
    let mp : ModulePath := ModulePath.mk [Identifier.id "std", Identifier.id "map"] in
    segments_are_three (mote_segments mp) "std" "src" "map.mo"

/// A lone name is that mote's LIBRARY root, not `<name>.mo` -- the rule
/// `mote_relative_file` already had, now stated in one place.
#[test]
def test_mote_segments_of_a_bare_name_is_its_lib_root : Bool :=
    segments_are_three (mote_segments init_module_path) "init" "src" "lib.mo"

/// The JOINED spelling is unchanged by that refactor, which is what makes
/// it behavior-preserving for `motes/<name>/src/...` and the cascade's own
/// `mote_path` candidate.
#[test]
def test_mote_relative_file_joins_the_segments : Bool :=
    let ir : ModulePath := ModulePath.mk [Identifier.id "llvm", Identifier.id "ir"] in
    if String.beq (mote_relative_file ir) "llvm/src/ir.mo"
    then String.beq (mote_relative_file init_module_path) "init/src/lib.mo"
    else false

/// The ambient trio's segment lists REPRODUCE the literals they replaced --
/// which is what keeps every working directory the old literals resolved in
/// resolving the same way now.
#[test]
def test_ambient_segments_join_to_the_old_literals : Bool :=
    if String.beq (join_path_segments ["init", "src", "prelude.mo"] "") "init/src/prelude.mo"
    then if String.beq (join_path_segments ["init", "src", "lib.mo"] "") "init/src/lib.mo"
        then String.beq (join_path_segments ["std", "src", "lib.mo"] "") "std/src/lib.mo"
        else false
    else false

/// The installed-toolchain tier with no root at all: a miss. That is the
/// ordinary state of a machine with no `~/.monad`, and the tier must not
/// build candidate paths off a root that is not there.
#[test]
def test_toolchain_first_existing_without_a_root_is_a_miss : IO Bool := do {
    let r <- toolchain_first_existing Option.none ["init", "src", "prelude.mo"];
    match r {
        Option.none => return true,
        Option.some _ => return false
    }
}

/// ...and with a root, it is the root's candidates that are probed: the
/// segments joined onto it, first existing wins.
///
/// The probe file is written by this row rather than named from the corpus,
/// because the spelling it is looked up under is root-relative and these
/// rows run from more than one working directory -- `<cwd>/init/src/
/// prelude.mo` would pass from the checkout root and fail from inside a
/// mote. `/tmp` is absolute, and the harness already depends on it
/// (`${TMPDIR:-/tmp}`).
///
/// Its NAME carries the pid, like every other file a test writes here: a
/// fixed `/tmp/monad_toolchain_probe.mo` is one name shared by every
/// concurrent `monad test` on the machine, so a sibling run's leftover file
/// would satisfy this row's lookup even if its own write never happened --
/// and the row would pass without having probed anything.
#[test]
def test_toolchain_first_existing_probes_the_root : IO Bool := do {
    let name := "monad_toolchain_probe_" ++ I64.to_string process_id ++ ".mo";
    let w <- IO.write_file (Path.path ("/tmp/" ++ name)) "// written by lang/src/module.mo's toolchain-root row\n";
    let r <- toolchain_first_existing (Option.some "/tmp") [name];
    match r {
        Option.none => return false,
        Option.some p => return (Result.is_ok w && String.ends_with p name)
    }
}

/// A mote the machine's toolchain root provides: a hit, and the shape it is
/// keyed on is the mote DIRECTORY holding a `mote.toml` -- the same thing
/// `mote_named_at` probes beside the working directory, said against the
/// root instead. Pid-named and written by this row for the same reason the
/// probe above is.
#[test]
def test_installed_mote_at_finds_a_provided_mote : IO Bool := do {
    let dir := "/tmp/monad_installed_" ++ I64.to_string process_id;
    exec_cmd "mkdir" ["-p", dir ++ "/probe"];
    let w <- IO.write_file (Path.path (dir ++ "/probe/mote.toml")) "[mote]\nname = \"probe\"\nversion = \"0.1.0\"\n";
    let found <- installed_mote_at (Option.some dir) "probe";
    return (Result.is_ok w && found)
}

/// No root, no provided motes: the ordinary state of a machine with no
/// `~/.monad`, where the gate must fall back to the working-directory probe
/// and its hint (rather than exempting every name as "installed").
#[test]
def test_installed_mote_at_without_a_root_is_a_miss : IO Bool := do {
    let found <- installed_mote_at Option.none "init";
    return (Bool.not found)
}

/// A root is not enough -- the manifest is what makes a directory a mote.
/// A name with no directory under the root (and a directory with no
/// manifest) must miss, or "provided" would mean "anything you can spell".
#[test]
def test_installed_mote_at_requires_the_manifest : IO Bool := do {
    let dir := "/tmp/monad_installed_" ++ I64.to_string process_id;
    exec_cmd "mkdir" ["-p", dir ++ "/bare"];
    let absent <- installed_mote_at (Option.some dir) "not_a_mote";
    let manifestless <- installed_mote_at (Option.some dir) "bare";
    return (Bool.not absent && Bool.not manifestless)
}

/// The sibling convention, and the one the hardcoded `../<name>` happened to
/// be right for: the manifest's own directory is one level below the working
/// directory, so the mote beside it is `../foo`. This repo is that layout
/// (`std/mote.toml` -> `path = "../init"`), which is why the old literal
/// survived -- it is wrong only for the layouts nothing here uses.
#[test]
def test_dep_path_hint_beside_the_manifest_dir : Bool :=
    match dep_path_hint "greet" "foo" {
        Option.none => false,
        Option.some p => String.beq p "../foo"
    }

/// The case that literal got wrong: the mote is beside the WORKING
/// directory while the manifest IS the working directory, so the value is
/// the mote's own name. `monad check` in a flat external layout is exactly
/// this, and `mote_named_at` finds the mote there first -- measured before
/// this changed, in `scripts/check-external-mote.sh`.
#[test]
def test_dep_path_hint_from_the_working_directory : Bool :=
    match dep_path_hint "" "foo" {
        Option.none => false,
        Option.some p => String.beq p "foo"
    }

/// Every real segment of the manifest's directory costs one `../`, and a
/// `motes/<name>` find keeps its own directory prefix -- one rule for both,
/// so a nested workspace and the repo's own `motes/` layout are the same
/// computation.
#[test]
def test_dep_path_hint_counts_every_level_down : Bool :=
    match dep_path_hint "greet/src" "motes/foo" {
        Option.none => false,
        Option.some p => String.beq p "../../motes/foo"
    }

/// A `.` names no level, so it contributes no `../`. Both spellings reach
/// the manifest in practice (a bare `monad check` passes `.` on some paths
/// and `""` on others), and the hint must not depend on which.
#[test]
def test_dep_path_hint_of_a_dot_dir_is_the_working_directory : Bool :=
    match dep_path_hint "." "foo" {
        Option.none => false,
        Option.some p => String.beq p "foo"
    }

/// The two shapes the two strings cannot be related across: a `..` segment,
/// and an absolute manifest directory (`monad check /abs/src/lib.mo`
/// discovers one). Refusing beats guessing here -- the caller says where the
/// mote is instead, since a plausible path that opens nothing is the one
/// failure a resolution hint must not have.
#[test]
def test_dep_path_hint_refuses_the_shapes_it_cannot_relate : Bool :=
    match dep_path_hint ".." "foo" {
        Option.none => match dep_path_hint "/abs/greet" "foo" {
            Option.none => true,
            Option.some _ => false
        },
        Option.some _ => false
    }

/// The undeclared message, rendered from the flat layout that used to print
/// `/mote.toml` and `../foo`: the manifest is the working directory's own
/// `mote.toml`, and the path is the mote's own name.
///
/// The locator half is asserted **whole** (`which is at `foo``), not by
/// substring: the two rows below once checked only "does it mention
/// mote.toml" and "does it mention the path", so a message that rendered as
/// `which is there at foo`` -- a stray backtick, and no opening one -- passed
/// this row and shipped. That defect was found by running the compiler in the
/// layout, not by reading it, which is what this assertion is here to spare
/// the next reader.
#[test]
def test_undeclared_mote_error_names_working_directory_paths : Bool :=
    match Mote.parse_manifest "" bare_depender_manifest_fixture {
        Option.none => false,
        Option.some m =>
            let info : ModuleInfo :=
                ModuleInfo.mk (ModulePath.mk [Identifier.id "lib"]) (Path.unsafe "src/lib.mo")
                    List.empty in
            let u : ModulePath := ModulePath.mk [Identifier.id "foo", Identifier.id "lib"] in
            let msg : String := undeclared_mote_error m info u "foo" "foo" in
            if String.contains msg "to mote.toml"
            then (if String.contains msg "which is at `foo`"
                then (if String.contains msg "path = \"foo\""
                    then Bool.not (String.contains msg "/mote.toml")
                    else false)
                else false)
            else false
    }

/// The sibling layout through the same renderer: the manifest's own
/// directory in the hint, so the two halves agree about where the file is.
#[test]
def test_undeclared_mote_error_names_a_nested_manifest : Bool :=
    match Mote.parse_manifest "greet" bare_depender_manifest_fixture {
        Option.none => false,
        Option.some m =>
            let info : ModuleInfo :=
                ModuleInfo.mk (ModulePath.mk [Identifier.id "lib"]) (Path.unsafe "greet/src/lib.mo")
                    List.empty in
            let u : ModulePath := ModulePath.mk [Identifier.id "foo", Identifier.id "lib"] in
            let msg : String := undeclared_mote_error m info u "foo" "foo" in
            if String.contains msg "to greet/mote.toml"
            then String.contains msg "path = \"../foo\""
            else false
    }

/// The depender's manifest, in its own shape: a lib target and no
/// dependencies -- which is what makes the `use foo::lib` above undeclared.
def bare_depender_manifest_fixture : String :=
    "[mote]\nname = \"game\"\nversion = \"0.1.0\"\n\n[lib]\npath = \"src/lib.mo\"\n"

/// `init`'s own manifest, in its real shape: `std` as a DEV-dependency
/// and, being the pure core, nothing else -- least of all itself.
def init_self_manifest_fixture : String :=
    "[mote]\nname = \"init\"\nversion = \"0.1.0\"\n\n[dev-dependencies.std]\npath = \"../std\"\n"

/// The self-reference arm of `dep_dir_of`, and why it is load-bearing
/// rather than a convenience: `prelude` belongs to `init`
/// (`mote_dep_files` routes it there, since `prelude` is the one module
/// whose NAME is not its FILE name) and `init` is exactly the mote that
/// cannot declare itself as a dependency. Without it the prelude of the
/// mote `init` is unreachable from inside `init/` -- `dep_dir_of` is
/// `none`, `mote_dep_files` is empty, `prelude` never loads, and every
/// check reports its names as `unknown variable`.
///
/// The candidate is `src/prelude.mo`, for the mote whose `mote.toml` sits
/// at the working directory (`dir` is `""`), which is the `raw_path_join`
/// empty rule the rest of this section is already pinned on.
#[test]
def test_mote_dep_files_prelude_within_init_itself : IO Bool := do {
    match Mote.parse_manifest "" init_self_manifest_fixture {
        Option.none => return false,
        Option.some m => do {
            let xs <- mote_dep_files m prelude_module_path;
            return (sole_candidate_is xs "src/prelude.mo")
        }
    }
}

/// The same arm reached by the mote's own NAME rather than through the
/// `prelude` re-spelling: a bare `<mote>` means that mote's library root, so
/// from inside `init/` its own lib root resolves to `src/lib.mo`.
#[test]
def test_mote_dep_files_own_name_within_itself : IO Bool := do {
    match Mote.parse_manifest "" init_self_manifest_fixture {
        Option.none => return false,
        Option.some m => do {
            let xs <- mote_dep_files m init_module_path;
            return (sole_candidate_is xs "src/lib.mo")
        }
    }
}

/// The loader is PATH-driven: hand it a file its module path could never
/// resolve to, and it still reads THAT file. This is the invariant
/// `load_module_with_info` relies on to resolve exactly once -- it records
/// the resolved path and then reads exactly that, where the old shape
/// handed the loader the resolved path's DIRECTORY and let it resolve a
/// second time, free to disagree with the first answer (see
/// `load_module_decls_at`'s own note for the `prelude`-inside-a-mote
/// defect that cost).
#[test]
def test_load_module_decls_at_reads_the_path_it_is_given : IO Bool := do {
    // Resolved rather than spelled out, for the plain reason that
    // `init/src/prelude.mo` is the CWD-relative spelling and so names a
    // file only from the checkout root. Resolving it first keeps the point
    // -- the LOADER is path-driven -- and holds from inside a mote too.
    let resolved <- resolve_module_file (Path.unsafe ".") prelude_module_path;
    match resolved {
        Option.none => return false,
        Option.some p => do {
            let decls <- load_module_decls_at p (ModulePath.mk [Identifier.id "definitely_not_prelude"]);
            match decls {
                Option.none => return false,
                Option.some ds => return (I64.gt (List.length ds) 0)
            }
        }
    }
}

/// ...and the resolver-driven entry point still reads the prelude through
/// the ordinary cascade from the worktree root, so the split above did not
/// change the path everything already takes.
#[test]
def test_load_module_decls_still_resolves_then_reads : IO Bool := do {
    let decls <- load_module_decls (Path.unsafe ".") prelude_module_path;
    match decls {
        Option.none => return false,
        Option.some ds => return (I64.gt (List.length ds) 0)
    }
}

/// `normalize_path`'s whole job: the two spellings of one file that
/// `dedup_modules_by_file` has to recognize as the same file. The first is
/// what `resolve_via_manifest` builds from inside a mote (`../lang` +
/// `../init` + `src/number.mo`), the second what the cascade answers from
/// the checkout root -- and they must not differ, because the dedup
/// compares them as strings.
#[test]
def test_normalize_path_collapses_the_manifest_join_to_the_cascade_spelling : Bool :=
    String.beq (normalize_path "../lang/../init/src/number.mo") "../init/src/number.mo"

/// The equality the qualification pass actually depends on, stated the way
/// it uses it rather than against a literal.
#[test]
def test_normalize_path_makes_both_spellings_of_one_file_agree : Bool :=
    String.beq (normalize_path "../lang/../init/src/number.mo")
        (normalize_path "../init/src/number.mo")

#[test]
def test_normalize_path_drops_a_leading_dot_segment : Bool :=
    String.beq (normalize_path "./src/main.mo") "src/main.mo"

#[test]
def test_normalize_path_collapses_repeated_separators : Bool :=
    String.beq (normalize_path "src//tests///main.mo") "src/tests/main.mo"

/// A leading `..` has nothing to cancel and must survive -- normalizing
/// `../init/src` to `init/src` would stop naming the file that was found.
#[test]
def test_normalize_path_keeps_a_leading_parent : Bool :=
    String.beq (normalize_path "../init/src") "../init/src"

#[test]
def test_normalize_path_keeps_every_leading_parent : Bool :=
    String.beq (normalize_path "../../std/src/list.mo") "../../std/src/list.mo"

/// `..` past the root of a relative path still cancels what precedes it,
/// and leaves the surplus: `a/../../b` is `../b`, not `b`.
#[test]
def test_normalize_path_keeps_a_parent_that_overshoots : Bool :=
    String.beq (normalize_path "a/../../b.mo") "../b.mo"

#[test]
def test_normalize_path_keeps_an_absolute_root : Bool :=
    String.beq (normalize_path "/a/../b.mo") "/b.mo"

#[test]
def test_normalize_path_is_idempotent : Bool :=
    String.beq (normalize_path (normalize_path "../lang/../init/src/number.mo")) "../init/src/number.mo"

/// A list literal is `FromListLiteral.cons`/`.empty`; the checker, not the
/// codegen carrier guesser, must resolve them -- in argument, let and return position.
#[test]
def test_elaborate_list_literal_resolves : IO Bool := do {
    let src : String :=
        "type List (A : Type) { empty, cons (a : A) (List A) }\n" ++
        "class FromListLiteral (L : Type -> Type := List) { def cons (a : A) (L A) : L A\n def empty : L A }\n" ++
        "instance FromListLiteral List { def cons (a : A) (l : List A) : List A := List.cons a l\n def empty : List A := List.empty }\n" ++
        "def len (xs : List I64) : I64 := 0\n" ++
        "def in_arg : I64 := len [1, 2]\n" ++
        "def in_ret : List I64 := [3]\n";
    let out <- elaborate_synthetic_source src;
    return (not (String.contains out "FromListLiteral.cons") && not (String.contains out "FromListLiteral.empty"))
}

/// A constructor has no stored signature, so a list literal or a `Map` call in its
/// argument position takes its carrier from the declared field type.
#[test]
def test_elaborate_ctor_argument_class_calls_resolve : IO Bool := do {
    let src : String :=
        "type List (A : Type) { empty, cons (a : A) (List A) }\n" ++
        "class FromListLiteral (L : Type -> Type := List) { def cons (a : A) (L A) : L A\n def empty : L A }\n" ++
        "instance FromListLiteral List { def cons (a : A) (l : List A) : List A := List.cons a l\n def empty : List A := List.empty }\n" ++
        "type BT K V { bt_empty, bt_node (key : K) (val : V) (l : BT K V) }\n" ++
        "class Map (M : (K : Type) -> (V : Type) -> Type := BT) { def insert (key : K) (val : V) (m : M K V) : M K V }\n" ++
        "instance Map BT { def insert (key : K) (val : V) (m : BT K V) : BT K V := BT.bt_node key val m }\n" ++
        "type J { arr (xs : List J), obj (m : BT I64 J), num (n : I64) }\n" ++
        "def a1 : J := J.arr [J.num 1, J.num 2]\n" ++
        "def a2 : J := J.obj (Map.insert 1 (J.num 1) BT.bt_empty)\n";
    let out <- elaborate_synthetic_source src;
    let diags <- recheck_elaborated_source src;
    return (List.is_empty diags && not (String.contains out "FromListLiteral.cons") && not (String.contains out "Map.insert") &&
        String.contains out "FromListLiteral_List_cons" && String.contains out "Map_BT_insert")
}

/// A bare constructor (`tt` after `open Bl`) names its type, and a nullary constructor of a
/// parameterized one (`BT.bt_empty`) still lets a class call read its carrier off the argument.
#[test]
def test_elaborate_constructor_reference_types_resolve_class_calls : IO Bool := do {
    let src : String :=
        "type Bl { tt, ff }\n" ++
        "open Bl {tt, ff}\n" ++
        "type BT K V { bt_empty, bt_node (key : K) (val : V) (l : BT K V) }\n" ++
        "type J { obj (m : BT I64 J), num (n : I64) }\n" ++
        "class Ser S { def ser (v : S) : J }\n" ++
        "instance Ser Bl { def ser (b : Bl) : J := J.num 1 }\n" ++
        "class Map (M : (K : Type) -> (V : Type) -> Type := BT) { def insert (key : K) (val : V) (m : M K V) : M K V }\n" ++
        "instance Map BT { def insert (key : K) (val : V) (m : BT K V) : BT K V := BT.bt_node key val m }\n" ++
        "def bare : J := Ser.ser tt\n" ++
        "def unannotated : J := let e := Map.insert 1 (J.num 1) BT.bt_empty in J.obj e\n";
    let out <- elaborate_synthetic_source src;
    let diags <- recheck_elaborated_source src;
    return (List.is_empty diags && not (String.contains out "Ser.ser") && not (String.contains out "Map.insert") &&
        String.contains out "Ser_Bl_ser tt" && String.contains out "Map_BT_insert")
}

/// A dotted class name (`Json.Serializer`) is one class-name segment but a multi-segment
/// instance head; instance lookup compares them by rendered name, not element-wise.
#[test]
def test_elaborate_dotted_class_name_resolves : IO Bool := do {
    let src : String :=
        "type Bl { tt, ff }\n" ++
        "open Bl {tt, ff}\n" ++
        "type J { num (n : I64) }\n" ++
        "class Json.Serializer S { def serialize (v : S) : J }\n" ++
        "instance Json.Serializer Bl { def serialize (b : Bl) : J := J.num 1 }\n" ++
        "def t : J := Json.Serializer.serialize tt\n";
    let out <- elaborate_synthetic_source src;
    let diags <- recheck_elaborated_source src;
    return (List.is_empty diags && not (String.contains out "Json.Serializer.serialize") &&
        String.contains out "Json.Serializer_Bl_serialize tt")
}

/// A list literal handed straight to a class method has no expected type to name its
/// collection; the class's declared default carrier (`L := List`) is the checker's choice.
/// The re-check must be CLEAN, D5 dictionary projection included: the
/// projection is an `Elim` over the class's synthetic dictionary inductive,
/// so it re-checks like any other elim (surface/core split S2b).
#[test]
def test_elaborate_list_literal_class_call_argument_resolves : IO Bool := do {
    let src : String :=
        "type Bl { tt, ff }\n" ++
        "open Bl {tt, ff}\n" ++
        "type J { num (n : I64) }\n" ++
        "type List (A : Type) { empty, cons (a : A) (List A) }\n" ++
        "class FromListLiteral (L : Type -> Type := List) { def cons (a : A) (L A) : L A\n def empty : L A }\n" ++
        "instance FromListLiteral List { def cons (a : A) (l : List A) : List A := List.cons a l\n def empty : List A := List.empty }\n" ++
        "class Ser S { def ser (v : S) : J }\n" ++
        "instance Ser I64 { def ser (b : I64) : J := J.num 1 }\n" ++
        "instance [Ser A] Ser (List A) { def ser (xs : List A) : J := match xs { List.empty => J.num 2, List.cons h _ => Ser.ser h } }\n" ++
        "def direct : J := Ser.ser [1, 2, 3]\n" ++
        "def bound : J := let xs := [1] in Ser.ser xs\n";
    let out <- elaborate_synthetic_source src;
    let diags <- recheck_elaborated_source src;
    return (List.is_empty diags && not (String.contains out "Ser.ser") && not (String.contains out "FromListLiteral.cons") &&
        String.contains out "Ser_List_A_ser __Dict_Ser_I64")
}

/// A constraint of another class than the matched instance's own
/// (`[Add A] HAdd A A A`) is resolved by the checker, not left to the syntactic pass.
#[test]
def test_elaborate_cross_class_instance_constraint_resolves : IO Bool := do {
    let src : String :=
        "class HAdd A B C { def add : A -> B -> C }\n" ++
        "class Add A { def add : A -> A -> A }\n" ++
        "instance [Add A] HAdd A A A { def add (a b : A) : A := Add.add a b }\n" ++
        "type N { mk_n (v : I64) }\n" ++
        "instance Add N { def add (a b : N) : N := a }\n" ++
        "def mix (a : N) (b : N) : N := HAdd.add a b\n";
    let out <- elaborate_synthetic_source src;
    return (not (String.contains out "HAdd.add") && String.contains out "__Dict_Add_N")
}

/// A def constrained only on the HOMOGENEOUS class reaches the bridge
/// through it: the def's `[Add A]` is a dictionary parameter (it is
/// declared), and the bridge `[Add A] HAdd A A A` resolves `HAdd.add` on
/// the abstract `A` with it -- in tail position and inside an annotated
/// `let` alike.
#[test]
def test_elaborate_generic_call_through_symmetric_bridge : IO Bool := do {
    let src : String :=
        "class HAdd A B C { def add : A -> B -> C }\n" ++
        "class Add A { def add : A -> A -> A }\n" ++
        "instance [Add A] HAdd A A A { def add (a b : A) : A := Add.add a b }\n" ++
        "def gd [Add A] (x : A) (y : A) : A := HAdd.add x y\n" ++
        "def gl [Add A] (x : A) (y : A) : A := let z : A := HAdd.add x y in z\n";
    let out <- elaborate_synthetic_source src;
    return (not (String.contains out "HAdd.add") && String.contains out "HAdd_A_A_A_add __dict_Add x y")
}

// `class_method_next_param`'s `expected_type`-solving (stage 11.3d, this
// fix) is verified correct by direct Term inspection -- solving a class
// method's remaining signature against a genuinely concrete `expected_type`
// recovers every one of its declared type variables. A direct regression
// test for it through `elaborate_synthetic_source` is NOT included here:
// three independent ways of giving a HOF argument's later sibling a
// concrete type (a bare constructor application, inline `(e : T)`
// ascription, a `let`-bound local) each ran into the SECOND argument's
// own type coming back a hole for reasons unrelated to this fix (a
// constructor application's own type parameter, `con_ref_result_type`;
// ascription's desugared-lambda type not propagating back out) -- see
// `monad-plans/bootstrapping/unify-check-compile-test-elaboration.md`'s
// "Gap 2 test coverage" note for the open follow-up. The real-world shape
// this fixes (`Comonad.extend` in `init/src/tests.mo`) is covered by that
// file's own test suite and passes end to end.

/// `Map`'s carrier `M` stands in the `m : M K V` argument, not in the first
/// argument (`K`) or the result (`Option V`), and `[BOrd K]` on `Map BT` binds `K`
/// from the call's own signature -- including through a match arm whose binders are untyped.
#[test]
def test_elaborate_map_class_calls_resolve : IO Bool := do {
    let src : String :=
        "type Opt V { no_opt, some_opt (v : V) }\n" ++
        "type Pr A B { mk_pr (a : A) (b : B) }\n" ++
        "type Bl { tt, ff }\n" ++
        "class BOrd K { def lt : K -> K -> Bl }\n" ++
        "instance BOrd I64 { def lt (a b : I64) : Bl := Bl.tt }\n" ++
        "type BT K V { bt_empty, bt_node (key : K) (val : V) (l : BT K V) }\n" ++
        "class Map (M : (K : Type) -> (V : Type) -> Type := BT) { def insert (key : K) (val : V) (m : M K V) : M K V\n def lookup (key : K) (m : M K V) : Opt V }\n" ++
        "instance [BOrd K] Map BT { def insert (key : K) (val : V) (m : BT K V) : BT K V := match BOrd.lt key key { Bl.tt => BT.bt_node key val m, Bl.ff => m }\n def lookup (key : K) (m : BT K V) : Opt V := match BOrd.lt key key { Bl.tt => Opt.no_opt, Bl.ff => Opt.no_opt } }\n" ++
        "def ins (k : I64) (v : I64) (acc : BT I64 I64) : BT I64 I64 := Map.insert k v acc\n" ++
        "def look (k : I64) (acc : BT I64 I64) : Opt I64 := Map.lookup k acc\n" ++
        "def ins2 (p : Pr I64 I64) (acc : BT I64 I64) : BT I64 I64 := match p { Pr.mk_pr k v => Map.insert k v acc }\n";
    let out <- elaborate_synthetic_source src;
    let diags <- recheck_elaborated_source src;
    return (List.is_empty diags && not (String.contains out "Map.insert") && not (String.contains out "Map.lookup") &&
        String.contains out "Map_BT_insert __Dict_BOrd_I64" && String.contains out "Map_BT_lookup __Dict_BOrd_I64")
}

// --- Tests: the classified driver (mote policy) ---------------------
//
// The policy path every `check`/`compile`/`test` call now takes: the same
// source and the same rule, split by `AffineMode`. `warn` must put the
// rule's diagnostics in `warnings` and leave `errors` empty; `error` must
// do the opposite.

def classified_probe (mode : AffineMode) (src : String) : IO CheckDiagnostics := do {
    let path : ModulePath := ModulePath.mk (List.cons (Identifier.id "probe") List.empty);
    match parse_all_decls (Text.of_string src) {
        ParseResult.success _ decl_list => do {
            let promoted : List Decl := promote_instance_defs decl_list;
            let sd : ScopeData := build_scope_from_decls path promoted;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            // Pinned to `termination_error` so the affine half of a probe is
            // measured in isolation: the termination ratchet's own halves are
            // pinned by `termination.mo`'s tests and the probes below.
            check_module_with_scope_classified mode TerminationMode.termination_error scope promoted
                locals Option.none false
        },
        ParseResult.fail _ => do {
            let d : CheckDiagnostics := { errors := ["parse failed"], warnings := List.empty };
            return d
        },
    }
}

/// A source that ordinary-checks cleanly in this unit scope (same shape
/// as `test_affine_check_rejects_a_double_store`): one binder, two
/// constructor stores, so the rule reports `value_used_after_move`.
def over_use_source : String :=
    "type T { mk }\ntype P { mkp (l : T) (r : T) }\ndef pair (a : T) : P := P.mkp a a"

#[test]
def test_classified_error_puts_the_rule_in_errors : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error over_use_source;
    return (I64.beq (List.length (CheckDiagnostics.errors d)) 1
        && List.is_empty (CheckDiagnostics.warnings d))
}

#[test]
def test_classified_warn_puts_the_rule_in_warnings : IO Bool := do {
    let d <- classified_probe AffineMode.affine_warn over_use_source;
    return (List.is_empty (CheckDiagnostics.errors d)
        && I64.beq (List.length (CheckDiagnostics.warnings d)) 1)
}

// --- Tests: the `!`/`?`/`%` prefixes are gone from the grammar --------
//
// A def parameter carrying one is now a PARSE error, before any rule ever
// sees it. These run the STRICT parser -- the same `check`-path parse that
// reports a real diagnostic -- because the lenient `parse_all_decls`
// truncates on failure and would silently report success with the decl
// dropped (`decls_try`'s own KNOWN GAP).

#[test]
def test_a_linear_parameter_used_twice_is_rejected : Bool :=
    match try_parse_decls_strict
        "type T { mk }\ntype P { mkp (l : T) (r : T) }\ndef pair (!a : T) : P := P.mkp a a" Option.none {
        Result.ok _ => false,
        Result.err _ => true
    }

#[test]
def test_a_linear_parameter_left_unused_is_rejected : Bool :=
    match try_parse_decls_strict "def skip (!x : I64) : I64 := 0" Option.none {
        Result.ok _ => false,
        Result.err _ => true
    }

#[test]
def test_an_affine_parameter_may_be_dropped : Bool :=
    match try_parse_decls_strict "def skip (?x : I64) : I64 := 0" Option.none {
        Result.ok _ => false,
        Result.err _ => true
    }

#[test]
def test_a_linear_parameter_used_once_is_accepted : Bool :=
    match try_parse_decls_strict "def id_ (!x : I64) : I64 := x" Option.none {
        Result.ok _ => false,
        Result.err _ => true
    }

/// The control: the same sources WITHOUT the prefix still parse clean,
/// so the four rejections above cannot pass by rejecting everything.
#[test]
def test_unprefixed_params_still_parse : Bool :=
    match try_parse_decls_strict "def skip (x : I64) : I64 := 0\ndef id_ (x : I64) : I64 := x" Option.none {
        Result.ok decls => I64.beq (List.length decls) 2,
        Result.err _ => false
    }

// --- Tests: view/proof safety rules --------------------------------
//
// These run through `classified_probe`, so they pin the whole driver:
// kind classification, the affine forcing, and `view_rules`' diagnostics
// landing in `errors` in BOTH modes (a safety rule may not be a
// warning).

#[test]
def test_a_copy_instance_for_a_linear_type_is_rejected : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "#[linear] type Cell { }\ninstance Copy Cell { def copy (c : Cell) : Pair Cell Cell := Pair.pair c c }";
    return (diags_contain "not allowed for the linear or proof type" (CheckDiagnostics.errors d))
}

/// C2 INVERTED THIS. Weakening is free even for a linear binder: an unused
/// linear value is discharged by its destructor, which is what makes a leak
/// impossible -- so dropping one is NOT an error. The test used to assert the
/// opposite (`linear_unused`), which is why it failed after C2 retired the
/// rule (`affine.mo`'s `test_linear_unused_is_consumed_by_its_destructor`
/// carries the same inversion; this pair was missed).
#[test]
def test_a_linear_type_may_be_dropped : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "#[linear] type Cell { }\ndef drop_it (c : Cell) : I64 := 0";
    return (I64.beq (List.length (CheckDiagnostics.errors d)) 0)
}

/// The struct half of the marker rule, tested where it can actually be seen.
///
/// The fixture's scope is built from the source's OWN decls (no prelude), so a
/// field typed `I64` reports `unknown variable 'I64' in fd` and never reaches
/// the affine judgement at all -- which is what the previous version of this
/// test was silently doing. It uses a locally-declared field type instead, and
/// pins the marker by the one thing it still does under C2: a `Copy` instance
/// for the struct is rejected. (Dropping an unused linear struct is now LEGAL
/// -- C2 -- so that half is pinned by `test_a_linear_type_may_be_dropped`.)
#[test]
def test_a_linear_struct_keeps_its_marker : IO Bool := do {
    let src : String :=
        "type T { mk }\n"
        ++ "#[linear] struct Handle { fd : T }\n"
        ++ "instance Copy Handle { def copy (h : Handle) : Pair Handle Handle := Pair.pair h h }";
    let d <- classified_probe AffineMode.affine_error src;
    return (diags_contain "not allowed for the linear or proof type" (CheckDiagnostics.errors d))
}

#[test]
def test_a_linear_type_used_twice_is_rejected : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "#[linear] type Cell { }\ntype P { mkp (l : Cell) (r : Cell) }\ndef dup (c : Cell) : P := P.mkp c c";
    return (diags_contain "is moved 2 times" (CheckDiagnostics.errors d))
}

#[test]
def test_a_linear_value_captured_by_a_closure_is_rejected : IO Bool := do {
    // The closure is dropped, so the affine budget sees exactly one use;
    // only the capture rule rejects it.
    let d <- classified_probe AffineMode.affine_error
        "#[linear] type Cell { }\ndef leak (c : Cell) : Unit := let f := fn (u : Unit) => c in unit";
    return (diags_contain "is captured by a closure" (CheckDiagnostics.errors d))
}

#[test]
def test_a_linear_value_stored_in_shared_is_rejected : IO Bool := do {
    // A local `#[shared]` type, so the probe scope resolves the borrow
    // without loading init.
    let d <- classified_probe AffineMode.affine_error
        "#[shared] type Shared A { of (value : A) }\n#[linear] type Cell { }\ndef leak (c : Cell) : Unit := let s := c in unit";
    return (diags_contain "is stored in a re-readable container" (CheckDiagnostics.errors d))
}

#[test]
def test_a_shared_of_a_linear_type_in_a_signature_is_rejected : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "#[shared] type Shared A { of (value : A) }\n#[linear] type Cell { }\ndef bad (s : Shared Cell) : I64 := 0";
    return (diags_contain "wraps a linear or proof type" (CheckDiagnostics.errors d))
}

#[test]
def test_a_proof_parameter_is_rejected : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "#[proof] type At { }\ndef use_p (p : At) : I64 := 0";
    return (diags_contain "has no run-time representation" (CheckDiagnostics.errors d))
}

// The `?`/`%` spellings these two used to pin are gone from the grammar:
// a proof parameter carrying either is now a PARSE error, reported before
// the rule's own diagnostic can fire. The rule's forced-linear behaviour
// is still pinned by `test_a_proof_parameter_is_rejected` above (an
// UNANNOTATED proof binder is rejected by the rule, not the parser).
#[test]
def test_a_proof_parameter_may_not_be_affine : Bool :=
    match try_parse_decls_strict "#[proof] type At { }\ndef bad (?p : At) : I64 := 0" Option.none {
        Result.ok _ => false,
        Result.err _ => true
    }

#[test]
def test_a_proof_parameter_may_not_be_erased : Bool :=
    match try_parse_decls_strict "#[proof] type At { }\ndef bad (%p : At) : I64 := 0" Option.none {
        Result.ok _ => false,
        Result.err _ => true
    }

// --- Tests: opaque native types and empty types --------------------
//
// A type with no constructors is False; a native may not return one, and
// an `#[opaque]` value type must declare exactly one nullary witness that
// source may neither construct nor match.

#[test]
def test_an_empty_opaque_type_is_rejected : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error "#[opaque] type T { }";
    return (diags_contain "has no constructors; declare exactly one nullary witness" (CheckDiagnostics.errors d))
}

#[test]
def test_an_opaque_witness_must_be_nullary : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error "#[opaque] type T { w (x : I64) }";
    return (diags_contain "witness constructor must be nullary" (CheckDiagnostics.errors d))
}

#[test]
def test_an_opaque_witness_may_not_be_constructed : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "#[opaque] type T { w }\ndef bad : T := w";
    return (diags_contain "witness constructor; it may be neither constructed nor matched" (CheckDiagnostics.errors d))
}

#[test]
def test_an_opaque_struct_is_rejected : IO Bool := do {
    // A struct literal constructs the constructor without naming it,
    // bypassing the witness ban; opaque types must be `type` declarations.
    let d <- classified_probe AffineMode.affine_error "#[opaque] struct S2 { x : I64 }";
    return (diags_contain "must be declared as a `type` with one nullary witness" (CheckDiagnostics.errors d))
}

#[test]
def test_an_opaque_type_may_not_be_matched : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "#[opaque] type T { w }\ndef m (x : T) : I64 := match x { w => 1 }";
    return (diags_contain "cannot match on the opaque type" (CheckDiagnostics.errors d))
}

#[test]
def test_a_native_may_not_return_an_empty_type : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "type EmptyT { }\n#[native \"x\"] def bad : EmptyT";
    return (diags_contain "returns the empty type" (CheckDiagnostics.errors d))
}

#[test]
def test_a_native_may_return_an_inhabited_type : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "type T { w }\n#[native \"x\"] def ok : T";
    return (List.is_empty (CheckDiagnostics.errors d))
}

#[test]
def test_a_native_returning_raw_io_of_an_empty_type_is_rejected : IO Bool := do {
    let d <- classified_probe AffineMode.affine_error
        "type EmptyT { }\n#[native \"x\"] def bad : RawIO EmptyT";
    return (diags_contain "returns the empty type" (CheckDiagnostics.errors d))
}

#[test]
def test_view_errors_survive_a_warn_mote : IO Bool := do {
    // The same capture fixture under `affine_warn`: the safety rule must
    // still be an ERROR. A linear `!x` issue would be a warning here, so
    // the fixture deliberately uses only the capture rule.
    let d <- classified_probe AffineMode.affine_warn
        "#[linear] type Cell { }\ndef leak (c : Cell) : Unit := let f := fn (u : Unit) => c in unit";
    return (diags_contain "is captured by a closure" (CheckDiagnostics.errors d))
}

// --- Tests: `[termination] mode` (T4) --------------------------------
//
// The termination ratchet is the AFFINE one's shape, with a narrower meaning:
// `warn` demotes exactly one verdict (an exemption with no measure), and a
// measure that does not HOLD fails in both modes. Both halves are pinned here,
// because a `warn` that also swallowed a false measure would be an escape from
// the check rather than a migration window for it.

/// `check_module_with_scope_classified` under an explicit termination mode, on
/// parsed source. The affine policy is pinned to `error` so the two rules do not
/// interfere: these tests are about the termination channel only.
def termination_probe (mode : TerminationMode) (src : String) : IO CheckDiagnostics := do {
    let path : ModulePath := ModulePath.mk (List.cons (Identifier.id "probe") List.empty);
    match parse_all_decls (Text.of_string src) {
        ParseResult.success _ decl_list => do {
            let promoted : List Decl := promote_instance_defs decl_list;
            let sd : ScopeData := build_scope_from_decls path promoted;
            let scope : Scope := { module_id := path, scope := sd, parent := Option.none, elaboration_pass := false };
            let locals : LocalScope := { vars := List.empty, parent := Option.none };
            check_module_with_scope_classified AffineMode.affine_error mode scope promoted locals Option.none false
        },
        ParseResult.fail _ => do {
            let d : CheckDiagnostics := { errors := ["parse failed"], warnings := List.empty };
            IO.pure d
        },
    }
}

/// `#[terminating]` on a def the structural rule cannot justify is an unverified
/// assertion. At `error` it fails; at `warn` it is counted and the build
/// proceeds. This is the migration window T4 opens, and the thing every mote
/// must reach zero of before it deletes its table.
#[test]
def test_termination_error_mode_rejects_a_bare_attribute : IO Bool := do {
    let src := "#[terminating]\ndef spin (n : I64) : I64 := spin n\n";
    let strict <- termination_probe TerminationMode.termination_error src;
    return (I64.beq (List.length strict.errors) 1
        && diags_contain "unverified assertion" strict.errors
        && List.is_empty strict.warnings)
}

#[test]
def test_termination_warn_mode_demotes_a_bare_attribute : IO Bool := do {
    let src := "#[terminating]\ndef spin (n : I64) : I64 := spin n\n";
    let lax <- termination_probe TerminationMode.termination_warn src;
    return (List.is_empty lax.errors
        && I64.beq (List.length lax.warnings) 1
        && diags_contain "unverified assertion" lax.warnings)
}

/// The load-bearing distinction: a WRITTEN measure that is false is an error in
/// `warn` mode too. `warn` is a window onto migration debt, not onto lies.
#[test]
def test_termination_warn_mode_still_rejects_a_false_measure : IO Bool := do {
    let src := "#[terminating n]\ndef spin (n : I64) : I64 := spin n\n";
    let lax <- termination_probe TerminationMode.termination_warn src;
    return (I64.beq (List.length lax.errors) 1
        && List.is_empty lax.warnings)
}

/// A def whose recursion the structural rule already proves needs no attribute
/// and produces no diagnostic in either mode. Without this, `warn` and `error`
/// could not be told apart on any clean source -- and every structural def in
/// the corpus is this shape.
///
/// Judged through `check_termination_all_mode` rather than the classified path:
/// termination is a pure function of the DECLARATIONS (it reads patterns and
/// parameters, never types), so it needs no elaboration, and this is the unit
/// T4 changes. The classified path's OWN half is pinned by the three tests
/// above, which do go through it.
#[test]
def test_termination_is_clean_on_a_structural_def : IO Bool := do {
    let src := "def sum (xs : List I64) : I64 :=\n"
        ++ "    match xs {\n        List.empty => 0i64,\n"
        ++ "        List.cons x t => I64.add x (sum t),\n    }\n";
    let decls : List Decl := parsed_decls_or_empty src;
    let strict := check_termination_decls TerminationMode.termination_error decls;
    let lax := check_termination_decls TerminationMode.termination_warn decls;
    return (List.is_empty strict.errors && List.is_empty strict.warnings
        && List.is_empty lax.errors && List.is_empty lax.warnings)
}

/// A VERIFIED measure is accepted in `error` mode: the whole point of T2 is that
/// this attribute is no longer a claim the checker believes, so it must be a
/// claim the checker can confirm.
#[test]
def test_termination_error_mode_accepts_a_verified_measure : IO Bool := do {
    let src := "#[terminating n]\ndef down (n : Nat) : Nat :=\n    match n {\n"
        ++ "        Nat.zero => Nat.zero,\n        Nat.succ m => down m,\n    }\n";
    let decls : List Decl := parsed_decls_or_empty src;
    let strict := check_termination_decls TerminationMode.termination_error decls;
    return (List.is_empty strict.errors && List.is_empty strict.warnings)
}

/// The declarations `src` parses to, or none. Termination reads only a def's
/// `name`, `term` and `attrs`, so an unelaborated parse is the whole input.
def parsed_decls_or_empty (src : String) : List Decl :=
    match parse_all_decls (Text.of_string src) {
        ParseResult.success _ decl_list => decl_list,
        ParseResult.fail _ => List.empty,
    }

/// `check_termination_all_mode` as a value, for a pin that wants BOTH channels.
def check_termination_decls (mode : TerminationMode) (decls : List Decl) : CheckTermination :=
    check_termination_all_mode mode decls
