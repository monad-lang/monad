/// The decl-level entry point — `expand_decls`, mirroring the Rust
/// reference's own `expand_macros` (`rust/core/src/eval/macro_expand.rs`):
/// one module's own already-parsed decl_list in, decl_list with every macro
/// resolved out.
///
/// Builds a macro registry directly from the decl_list list itself (bare
/// name -> definition, matching how [[lang/typecheck/macro_expand.mo]]'s
/// `expand_term`/`resolve_quote` already expect their own `lookup`
/// argument shaped), then walks the list once: `Decl.def_macro_d`/
/// `Decl.decl_gen_d` are macro DEFINITIONS, folded into the registry and
/// RETAINED in the output (they carry no runtime code, but the whole-graph
/// pass needs the definition to resolve a macro declared in another
/// module); `Decl.macro_call_d` is resolved against the
/// decl-gen registry and replaced by its expansion; every other decl
/// kind is kept, with its own embedded `Term` fields run through
/// `expand_term` (so term-position macro calls inside an ordinary
/// `def`/`struct`/... get resolved too).
///
/// **Single-pass, not fixpoint** — a deliberate, explicitly-flagged
/// scope-narrowing (see the macro-expansion plan's own Step 6 note):
/// the reference's `expand_macros` uses a work-queue that re-queues a
/// `Decl.macro_call_d`'s own expansion result at the QUEUE FRONT, so a
/// decl-gen template whose own body itself contains a nested decl-
/// position macro call gets fully resolved, however deep. This
/// version expands a `macro_call_d`'s result's own `Term` fields
/// (so a *term*-position macro nested inside a decl-gen template's
/// output still resolves) but does NOT re-scan the result for further
/// NESTED *decl*-position macro calls. `std/derive.mo` — the one real
/// corpus target this whole effort has — doesn't need that: its own
/// four decl-gen templates each produce exactly one
/// `reflect_type_info!` call and nothing nests inside it. Flagged
/// here, not silently assumed sufficient forever — genuine fixpoint
/// requeuing is a follow-up if a real template ever needs it.
use std::list {List.any}
use lang::types {
    AttrArg, Attribute, Class, ClassDef, DebugName, Decl, Def, Identifier, InductConstructor,
    Inductive, Instance, ModulePath, NamePath, Param, SortLevel, Struct, StructField, Term,
    TypeConstraint, binder_anon, concrete, empty_attrs, id_eq, level_const, many,
    named,
    package_private, sentinel, show_identifier, show_module_path, show_name_path, unnamed,
}
use lib::typecheck::macro_apply {expand_decl_gen_call, expand_decl_gen_call_s}
use lib::typecheck::macro_expand {
    expand_term, macro_call_head, scan_live_call, surface_expand_term,
    surface_map_children_res, surface_macro_call_head, surface_scan_live_call,
}
use lib::typecheck::traverse {result_bind, term_map_children_result}
use lib::surface {
    ClassDefS, ClassS, DeclS, DefS, InductConstructorS, InductiveS, InstanceS, ParamS,
    StructFieldS, StructS, Surface,
}

// ─── Registry ───────────────────────────────────────────────────────

type TermMacroEntry { tm_entry (name : Identifier) (body : Term) }
type DeclGenEntry { dg_entry (name : Identifier) (params : List Param) (decl_list : List Decl) (targets : List Identifier) }

/// A decl NAME's own last segment (`Def`/`DeclGenDef` names are
/// `NamePath`s since the qualified-names split) -- the bare name a
/// registry entry is keyed by.
#[partial]
def name_path_last (np : NamePath) : Option Identifier :=
    match np { NamePath.mk ids => List.last ids }

// ─── `#[at ...]` / `#[returns ...]` ──────────────────────────────────
//
// Mirrors `rust/core/src/eval/macro_expand.rs:298-367`: `#[at decl]`,
// `#[at term]` or `#[at [decl, term]]`; ABSENT means both (what every
// macro written before the attribute existed relies on). The registries
// below drop a macro that does not permit the position they serve, so a
// mis-positioned call is never applied; `check_macro_declarations` turns
// a contradictory DECLARATION into an error in the macro's own file.

#[partial]
def attr_arg_strings (args : List AttrArg) : List String :=
    match args {
        List.empty => List.empty,
        List.cons a rest => List.append (attr_one_string a) (attr_arg_strings rest),
    }

def attr_one_string (a : AttrArg) : List String :=
    match a {
        AttrArg.ident id => List.cons (show_identifier id) List.empty,
        AttrArg.group items => attr_arg_strings items,
        AttrArg.str v => List.cons v List.empty,
        AttrArg.num _ => List.empty,
        AttrArg.named _ _ => List.empty,
    }

/// Every bare name the attributes called `want` list, across all of them.
#[partial]
def attr_strings_named (attrs : List Attribute) (want : String) : List String :=
    match attrs {
        List.empty => List.empty,
        List.cons a rest =>
            match a {
                Attribute.mk name args =>
                    if id_eq name (Identifier.id want) then
                        List.append (attr_arg_strings args) (attr_strings_named rest want)
                    else attr_strings_named rest want,
            },
    }

/// Whether a macro carrying `attrs` may be used at `position` (`"decl"`
/// or `"term"`). Absent `#[at]` means both.
def macro_permits (attrs : List Attribute) (position : String) : Bool :=
    let declared : List String := attr_strings_named attrs "at" in
    if List.is_empty declared then true
    else List.any (fn (s : String) => String.beq s position) declared

/// The first `#[at ...]` name that is neither `decl` nor `term`.
#[partial]
def bad_at_name (attrs : List Attribute) : Option String :=
    match attr_strings_named attrs "at" {
        List.empty => Option.none,
        List.cons s rest =>
            if String.beq s "decl" then bad_at_name_from rest
            else if String.beq s "term" then bad_at_name_from rest
            else Option.some s,
    }

#[partial]
def bad_at_name_from (names : List String) : Option String :=
    match names {
        List.empty => Option.none,
        List.cons s rest =>
            if String.beq s "decl" then bad_at_name_from rest
            else if String.beq s "term" then bad_at_name_from rest
            else Option.some s,
    }

/// Definition-site check of one macro's `#[at]`/`#[returns]`, against the
/// form its BODY actually produces (`"expr"` for `defmacro` + `quote`,
/// `"decls"` for `defmacro` + `decls { ... }`).
def check_one_macro_declaration (name : String) (attrs : List Attribute) (body_form : String) : Option String :=
    match bad_at_name attrs {
        Option.some bad =>
            Option.some ("macro `" ++ name ++ "` declares `#[at " ++ bad
                ++ "]`, which is neither `decl` nor `term`"),
        Option.none =>
            match attr_strings_named attrs "returns" {
                List.empty => Option.none,
                List.cons only rest =>
                    if Bool.not (List.is_empty rest) then
                        Option.some ("macro `" ++ name ++ "` declares `#[returns]` more than once")
                    else if String.beq only body_form then Option.none
                    else Option.some ("macro `" ++ name ++ "` declares `#[returns " ++ only
                        ++ "]` but its body produces " ++ form_description body_form),
            },
    }

def form_description (form : String) : String :=
    if String.beq form "expr" then "an expression" else "declarations"

/// Every macro DECLARATION in `decls`, checked; first error wins.
#[partial]
pub def check_macro_declarations (decls : List Decl) : Option String :=
    match decls {
        List.empty => Option.none,
        List.cons d rest =>
            match check_one_declaration d {
                Option.some e => Option.some e,
                Option.none => check_macro_declarations rest,
            },
    }

def check_one_declaration (d : Decl) : Option String :=
    match d {
        Decl.def_macro_d d_val =>
            match d_val {
                Def.mk {name, attrs, ..} => check_one_macro_declaration (show_name_path name) attrs "expr",
            },
        Decl.decl_gen_d name _params _decls attrs =>
            check_one_macro_declaration (show_name_path name) attrs "decls",
        _ => Option.none,
    }

// ─── Use-site `#[at]` checks ─────────────────────────────────────────
//
// The registries are position-FILTERED, so a mis-positioned call is never
// applied — but "never applied" alone would either pass through silently
// (a decl-position call is otherwise ignored) or surface as a generic
// unresolved-term error. These checks name the macro and the position the
// author actually wrote, like the reference's `require_position`/
// `require_decl_position` (`rust/core/src/eval/macro_expand.rs:400-433`).

struct MacroUseInfo {
    mui_name : Identifier,
    mui_decl : Bool,
    mui_term : Bool,
}

def macro_use_info (id : Identifier) (attrs : List Attribute) : MacroUseInfo :=
    let built : MacroUseInfo := {
        mui_name := id,
        mui_decl := macro_permits attrs "decl",
        mui_term := macro_permits attrs "term",
    } in
    built

#[partial]
def build_macro_use_table (decls : List Decl) : List MacroUseInfo :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                Decl.def_macro_d d_val =>
                    match d_val {
                        Def.mk {name, attrs, ..} =>
                            match name_path_last name {
                                Option.some id => List.cons (macro_use_info id attrs) (build_macro_use_table rest),
                                Option.none => build_macro_use_table rest,
                            },
                    },
                Decl.decl_gen_d name _params _decls attrs =>
                    match name_path_last name {
                        Option.some id => List.cons (macro_use_info id attrs) (build_macro_use_table rest),
                        Option.none => build_macro_use_table rest,
                    },
                _ => build_macro_use_table rest,
            },
    }

#[partial]
def lookup_use_info (table : List MacroUseInfo) (name : Identifier) : Option MacroUseInfo :=
    match table {
        List.empty => Option.none,
        List.cons info rest =>
            if id_eq info.mui_name name then Option.some info else lookup_use_info rest name,
    }

/// Walk `t`, erroring at the first `name!` call whose macro excludes TERM
/// position. Unknown names are left alone: an unresolved macro name is not
/// an error in this compiler (matching `expand_term`).
#[partial]
def check_term_positions (table : List MacroUseInfo) (t : Term) : Result String Term :=
    match t {
        Term.app _ _ =>
            match macro_call_head t {
                Option.some name =>
                    match lookup_use_info table name {
                        Option.some info =>
                            if info.mui_term then term_map_children_result (check_term_positions table) t
                            else Result.err ("macro `" ++ show_identifier name
                                ++ "` is declared `#[at decl]` but was used at term position"),
                        Option.none => term_map_children_result (check_term_positions table) t,
                    },
                Option.none => term_map_children_result (check_term_positions table) t,
            },
        _ => term_map_children_result (check_term_positions table) t,
    }

def check_one_use (table : List MacroUseInfo) (d : Decl) : Option String :=
    match d {
        Decl.macro_call_d name _ =>
            match lookup_use_info table name {
                Option.some info =>
                    if info.mui_decl then Option.none
                    else Option.some ("macro `" ++ show_identifier name
                        ++ "` is declared `#[at term]` but was used at declaration position"),
                Option.none => Option.none,
            },
        _ =>
            // Macro DEFINITIONS pass through this walk untouched: their
            // quote bodies are templates, not live calls.
            match expand_decl_terms_res (check_term_positions table) d {
                Result.err message => Option.some message,
                Result.ok _ => Option.none,
            },
    }

#[partial]
pub def check_macro_uses (decls : List Decl) : Option String :=
    check_macro_uses_go (build_macro_use_table decls) decls

/// A `#[derive X]` that resolves to NO macro at all.
///
/// This is §4.3's footgun, and it is the worst kind: `#[derive Copy]` in a
/// file that never imports `std::derive` used to produce NO diagnostic at
/// all. The attribute was a silent no-op, so the type simply had no
/// instance and the failure surfaced much later as "no instance of `Copy`"
/// at some unrelated call site -- or at codegen, or not at all.
///
/// `derive_macro_names_of_targets` drops an unregistered target by design
/// ("unresolved is not an error"), which is right for the DISPATCH path:
/// expansion must not invent a macro it does not have. But the USE is almost
/// never intentional, so the drop is reported here instead of being silent.
/// `#[derive]` is not an open namespace: a target nobody handles is a
/// mistake.
///
/// The test is on the RESOLVED macro -- `derive_handler_for_target` against
/// the decl-gen registry that expansion actually reads -- not on the raw
/// `#[derive_handler]` registrations. Those are not the same set: a target
/// can be registered graph-wide while its macro is unreachable from this
/// file, which is precisely the missing-import case. Checking the resolver
/// catches both "no handler anywhere" and "handler exists but is not
/// imported here", which share one fix.
#[partial]
pub def check_derive_targets_registered (registry : List DeclGenEntry) (decls : List Decl) : Option String :=
    check_derive_targets_go registry decls

#[partial]
def check_derive_targets_go (registry : List DeclGenEntry) (decls : List Decl) : Option String :=
    match decls {
        List.empty => Option.none,
        List.cons d rest =>
            match check_one_derive_registered registry d {
                Option.some e => Option.some e,
                Option.none => check_derive_targets_go registry rest,
            },
    }

#[partial]
def check_one_derive_registered (registry : List DeclGenEntry) (d : Decl) : Option String :=
    match unregistered_derive_target registry (decl_type_attrs d) {
        Option.some t =>
            Option.some ("`#[derive " ++ show_identifier t ++ "]` generates nothing: no reachable"
                ++ " `#[derive_handler " ++ show_identifier t ++ "]` macro claims it, so the attribute"
                ++ " is silently a no-op and the type gets no instance"
                ++ " -- import the handler's macro (for the std derives,"
                ++ " `use std::derive {derive_" ++ String.to_lowercase (show_identifier t) ++ "}`)"),
        Option.none => Option.none,
    }

/// The first target in a `#[derive ...]` attribute that resolves to no
/// macro. Attributes are walked one at a time so the message can name the
/// specific target that failed.
#[partial]
def unregistered_derive_target (registry : List DeclGenEntry) (attrs : List Attribute) : Option Identifier :=
    match attrs {
        List.empty => Option.none,
        List.cons a rest =>
            match a {
                Attribute.mk name args =>
                    if id_eq name (Identifier.id "derive") then
                        match first_unresolved_target registry (derive_targets_of_args args) {
                            Option.some t => Option.some t,
                            Option.none => unregistered_derive_target registry rest,
                        }
                    else unregistered_derive_target registry rest,
            },
    }

#[partial]
def first_unresolved_target (registry : List DeclGenEntry) (targets : List Identifier) : Option Identifier :=
    match targets {
        List.empty => Option.none,
        List.cons t rest =>
            match derive_handler_for_target registry t {
                Option.some _ => first_unresolved_target registry rest,
                Option.none => Option.some t,
            },
    }

#[partial]
def check_macro_uses_go (table : List MacroUseInfo) (decls : List Decl) : Option String :=
    match decls {
        List.empty => Option.none,
        List.cons d rest =>
            match check_one_use table d {
                Option.some e => Option.some e,
                Option.none => check_macro_uses_go table rest,
            },
    }

#[partial]
def build_term_macro_registry (decl_list : List Decl) : List TermMacroEntry :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                Decl.def_macro_d d_val =>
                    match d_val {
                        Def.mk {name, term, attrs, ..} =>
                            match name_path_last name {
                                Option.some id =>
                                    if macro_permits attrs "term" then
                                        List.cons (TermMacroEntry.tm_entry id term) (build_term_macro_registry rest)
                                    else build_term_macro_registry rest,
                                Option.none => build_term_macro_registry rest,
                            },
                    },
                _ => build_term_macro_registry rest,
            },
    }

/// The bare target names a `defmacro`'s `#[derive_handler ...]`
/// attribute(s) declared — `derive_targets_of_args`' registration-side
/// twin (same two arg shapes accepted, same silent-drop for anything
/// that is not a bare name; the reference ERRORS on those instead, a
/// known divergence for a shape no real registration writes).
#[partial]
def derive_handler_targets_of_attrs (attrs : List Attribute) : List Identifier :=
    match attrs {
        List.empty => List.empty,
        List.cons a rest =>
            match a {
                Attribute.mk name args =>
                    if id_eq name (Identifier.id "derive_handler") then
                        List.append (derive_targets_of_args args) (derive_handler_targets_of_attrs rest)
                    else derive_handler_targets_of_attrs rest,
            },
    }

#[partial]
def build_decl_gen_registry (decl_list : List Decl) : List DeclGenEntry :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                Decl.decl_gen_d name params gen_decls attrs =>
                    match name_path_last name {
                        Option.some id =>
                            if macro_permits attrs "decl" then
                                List.cons (DeclGenEntry.dg_entry id params gen_decls (derive_handler_targets_of_attrs attrs)) (build_decl_gen_registry rest)
                            else build_decl_gen_registry rest,
                        Option.none => build_decl_gen_registry rest,
                    },
                _ => build_decl_gen_registry rest,
            },
    }

/// One `#[derive_handler <Target> ...]` registration, attributed to the
/// module whose own decl list carries it. The graph registry itself
/// (`DeclGenEntry`) carries no module attribution and duplicate
/// diagnostics need it, so the validation walk below carries its own
/// entries.
pub struct DeriveHandlerReg {
    dr_target : Identifier,
    dr_macro : Identifier,
    dr_module : ModulePath,
}

/// One module's own decls -> its registrations, tagged with that
/// module's path — the per-module step `lang/module.mo`'s duplicate
/// validation folds over the whole graph with.
#[partial]
pub def derive_handler_regs_of_decls (module : ModulePath) (decls : List Decl) : List DeriveHandlerReg :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                Decl.decl_gen_d name _ _ attrs =>
                    match name_path_last name {
                        Option.some macro_name =>
                            List.append (derive_handler_regs_of_targets module macro_name (derive_handler_targets_of_attrs attrs))
                                (derive_handler_regs_of_decls module rest),
                        Option.none => derive_handler_regs_of_decls module rest,
                    },
                _ => derive_handler_regs_of_decls module rest,
            },
    }

#[partial]
def derive_handler_regs_of_targets (module : ModulePath) (macro_name : Identifier) (targets : List Identifier) : List DeriveHandlerReg :=
    match targets {
        List.empty => List.empty,
        List.cons t rest =>
            let reg : DeriveHandlerReg := { dr_target := t, dr_macro := macro_name, dr_module := module } in
            List.cons reg (derive_handler_regs_of_targets module macro_name rest),
    }

/// The first target two DIFFERENT registration macros both claim, as
/// the two conflicting registrations (their `dr_target`s match, their
/// `dr_macro`s differ). Two sites would otherwise resolve last-wins —
/// silently wrong across module load order — so
/// `lang/module.mo`'s `expand_decls_graph` turns a `some` here into a
/// compile error, mirroring the Rust host's `register_derive_handler`.
/// The SAME macro re-registering a target is idempotent, not a
/// conflict: the same physical file can sit in the graph under two
/// module paths at once (a multi-file check names the target module by
/// its file path while dependents import it by its mote-qualified
/// path), and that double-load must not error — dispatch is by macro
/// name, so same-name registrations are functionally identical.
#[partial]
pub def find_duplicate_derive_target (regs : List DeriveHandlerReg) : Option (Pair DeriveHandlerReg DeriveHandlerReg) :=
    match regs {
        List.empty => Option.none,
        List.cons r rest =>
            match derive_reg_conflicts r rest {
                Option.some dup => Option.some (Pair.pair r dup),
                Option.none => find_duplicate_derive_target rest,
            },
    }

#[partial]
def derive_reg_conflicts (r : DeriveHandlerReg) (rest : List DeriveHandlerReg) : Option DeriveHandlerReg :=
    match rest {
        List.empty => Option.none,
        List.cons o more =>
            if id_eq r.dr_target o.dr_target && not (id_eq r.dr_macro o.dr_macro) then Option.some o
            else derive_reg_conflicts r more,
    }

#[partial]
def lookup_term_macro (registry : List TermMacroEntry) (target : Identifier) : Option Term :=
    match registry {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                TermMacroEntry.tm_entry name body =>
                    if id_eq name target then Option.some body else lookup_term_macro rest target,
            },
    }

#[partial]
def lookup_decl_gen (registry : List DeclGenEntry) (target : Identifier) : Option DeclGenEntry :=
    match registry {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                DeclGenEntry.dg_entry name _ _ _ =>
                    if id_eq name target then Option.some e else lookup_decl_gen rest target,
            },
    }

// ─── Term-position expansion of an ordinary decl's own fields ────────
//
// Same per-Decl-variant field coverage as
// [[lang/typecheck/name_subst.mo]]'s own `name_subst_decl` family
// (`Def`/`Inductive`/`Struct`/`Class`/`Instance`, their nested
// `Param`/`InductConstructor`/`StructField`/`ClassDef` shapes) — here
// applying `expand_term lookup` to each embedded `Term` field instead
// of substituting a name. `Decl.def_macro_d`/`decl_gen_d`/
// `macro_call_d` are handled separately by `expand_decls_go` itself
// (registry consumption / decl-position resolution), not here.

#[partial]
def param_terms_expand (lookup : Identifier -> Option Term) (p : Param) : Param :=
    match p {
        Param.mk name typ mult default attrs =>
            Param.mk name (expand_term lookup typ) mult (opt_term_expand lookup default) attrs,
    }

#[partial]
def params_terms_expand (lookup : Identifier -> Option Term) (params : List Param) : List Param :=
    match params {
        List.empty => List.empty,
        List.cons p rest => List.cons (param_terms_expand lookup p) (params_terms_expand lookup rest),
    }

#[partial]
def opt_term_expand (lookup : Identifier -> Option Term) (t : Option Term) : Option Term :=
    match t {
        Option.some x => Option.some (expand_term lookup x),
        Option.none => Option.none,
    }

#[partial]
def terms_expand (lookup : Identifier -> Option Term) (ts : List Term) : List Term :=
    match ts {
        List.empty => List.empty,
        List.cons x rest => List.cons (expand_term lookup x) (terms_expand lookup rest),
    }

#[partial]
def induct_constructor_terms_expand (lookup : Identifier -> Option Term) (ctor : InductConstructor) : InductConstructor :=
    match ctor {
        InductConstructor.mk name params typ =>
            InductConstructor.mk name (params_terms_expand lookup params) (expand_term lookup typ),
    }

#[partial]
def induct_constructors_terms_expand (lookup : Identifier -> Option Term) (ctors : List InductConstructor) : List InductConstructor :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest => List.cons (induct_constructor_terms_expand lookup c) (induct_constructors_terms_expand lookup rest),
    }

#[partial]
def struct_field_terms_expand (lookup : Identifier -> Option Term) (f : StructField) : StructField :=
    match f {
        StructField.mk name typ default mult =>
            StructField.mk name (expand_term lookup typ) (opt_term_expand lookup default) mult,
    }

#[partial]
def struct_fields_terms_expand (lookup : Identifier -> Option Term) (fields : List StructField) : List StructField :=
    match fields {
        List.empty => List.empty,
        List.cons f rest => List.cons (struct_field_terms_expand lookup f) (struct_fields_terms_expand lookup rest),
    }

#[partial]
def class_def_terms_expand (lookup : Identifier -> Option Term) (cd : ClassDef) : ClassDef :=
    match cd {
        ClassDef.mk name typ default => ClassDef.mk name (expand_term lookup typ) (opt_term_expand lookup default),
    }

#[partial]
def class_defs_terms_expand (lookup : Identifier -> Option Term) (cds : List ClassDef) : List ClassDef :=
    match cds {
        List.empty => List.empty,
        List.cons cd rest => List.cons (class_def_terms_expand lookup cd) (class_defs_terms_expand lookup rest),
    }

#[partial]
def def_terms_expand (lookup : Identifier -> Option Term) (d : Def) : Def :=
    match d {
        Def.mk {name, typ, term, constraints, attrs, vis, params, ..} =>
            Def.mk name (expand_term lookup typ) (expand_term lookup term) constraints attrs vis params,
    }

#[partial]
def inductive_terms_expand (lookup : Identifier -> Option Term) (ind : Inductive) : Inductive :=
    match ind {
        Inductive.mk name params typ constructors attrs vis =>
            Inductive.mk name (params_terms_expand lookup params) (expand_term lookup typ)
                (induct_constructors_terms_expand lookup constructors) attrs vis,
    }

#[partial]
def struct_terms_expand (lookup : Identifier -> Option Term) (s : Struct) : Struct :=
    match s { Struct.mk name fields attrs vis => Struct.mk name (struct_fields_terms_expand lookup fields) attrs vis }

#[partial]
def class_terms_expand (lookup : Identifier -> Option Term) (cls : Class) : Class :=
    match cls {
        Class.mk name params constraints methods vis sort determined =>
            Class.mk name (params_terms_expand lookup params) constraints (class_defs_terms_expand lookup methods) vis sort determined,
    }

#[partial]
def instance_terms_expand (lookup : Identifier -> Option Term) (ins : Instance) : Instance :=
    match ins {
        Instance.mk name cls constraints args vis implicit_params defs =>
            Instance.mk name cls constraints (terms_expand lookup args) vis (params_terms_expand lookup implicit_params) (defs_terms_expand lookup defs),
    }

/// Expands every method Def in an instance's own body (`Instance.defs`)
/// -- mirrors `class_defs_terms_expand`'s identical role for
/// `Class.methods`, reusing the already-existing per-Def
/// `def_terms_expand`.
#[partial]
def defs_terms_expand (lookup : Identifier -> Option Term) (defs : List Def) : List Def :=
    match defs {
        List.empty => List.empty,
        List.cons d rest => List.cons (def_terms_expand lookup d) (defs_terms_expand lookup rest),
    }

/// Expand every `Term` field embedded in one ordinary (non-macro)
/// decl. `Decl.def_macro_d`/`decl_gen_d`/`macro_call_d` pass through
/// unchanged here — `expand_decls_go` never calls this on them (they
/// get their own, separate treatment: registry consumption or
/// decl-position resolution).
#[partial]
def expand_decl_terms (lookup : Identifier -> Option Term) (d : Decl) : Decl :=
    match d {
        Decl.def_d d_val => Decl.def_d (def_terms_expand lookup d_val),
        Decl.inductive_d ind => Decl.inductive_d (inductive_terms_expand lookup ind),
        Decl.struct_d s => Decl.struct_d (struct_terms_expand lookup s),
        Decl.class_d cls => Decl.class_d (class_terms_expand lookup cls),
        Decl.instance_d ins => Decl.instance_d (instance_terms_expand lookup ins),
        Decl.infix_d op path vis => Decl.infix_d op path vis,
        Decl.use_d path filter public => Decl.use_d path filter public,
        Decl.open_d path filter => Decl.open_d path filter,
        Decl.scoped_open_d path filter inner => Decl.scoped_open_d path filter (expand_decl_terms lookup inner),
        Decl.def_macro_d d_val => Decl.def_macro_d d_val,
        Decl.decl_gen_d name params gen_decls attrs => Decl.decl_gen_d name params gen_decls attrs,
        Decl.macro_call_d name args => Decl.macro_call_d name args,
        // `#![mote { ... }]` holds an `Attribute`, which contains no
        // `Term` at all, so there is nothing for this pass to rewrite --
        // but the arm is REQUIRED, not optional: this match has no
        // wildcard, so an unmatched `mote_d` is a runtime
        // `NonExhaustiveMatch`, and this pass runs over every decl of
        // every loaded module.
        Decl.mote_d attr => Decl.mote_d attr,
    }

#[partial]
def expand_decls_terms_only (lookup : Identifier -> Option Term) (decl_list : List Decl) : List Decl :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest => List.cons (expand_decl_terms lookup d) (expand_decls_terms_only lookup rest),
    }

// ─── The Result-returning twin (whole-graph term/meta pass) ─────────
//
// Same walk, but the expander can FAIL (`meta!` evaluation, the depth
// limit), so every level short-circuits. Used by `module.mo`'s
// `expand_decls_graph`: once with `macro_expand.scan_live_call` as the
// expander (detection only), then with `expand_term_with_meta` to do the
// real work. `def_macro_d`/`decl_gen_d` pass through unchanged — their
// bodies are TEMPLATES, and expanding the `meta!` inside a template's
// quote would consume the intrinsic at definition time instead of at a
// call site.

#[partial]
def param_terms_expand_res (expand : Term -> Result String Term) (p : Param) : Result String Param :=
    match p {
        Param.mk name typ mult default attrs =>
            result_bind (expand typ) (fn (typ2 : Term) =>
                result_bind (opt_term_expand_res expand default) (fn (default2 : Option Term) =>
                    Result.ok (Param.mk name typ2 mult default2 attrs))),
    }

#[partial]
def params_terms_expand_res (expand : Term -> Result String Term) (params : List Param) : Result String (List Param) :=
    match params {
        List.empty => Result.ok List.empty,
        List.cons p rest =>
            result_bind (param_terms_expand_res expand p) (fn (p2 : Param) =>
                result_bind (params_terms_expand_res expand rest) (fn (rest2 : List Param) =>
                    Result.ok (List.cons p2 rest2))),
    }

#[partial]
def opt_term_expand_res (expand : Term -> Result String Term) (t : Option Term) : Result String (Option Term) :=
    match t {
        Option.some x =>
            result_bind (expand x) (fn (x2 : Term) =>
                Result.ok (Option.some x2)),
        Option.none => Result.ok Option.none,
    }

#[partial]
def terms_expand_res (expand : Term -> Result String Term) (ts : List Term) : Result String (List Term) :=
    match ts {
        List.empty => Result.ok List.empty,
        List.cons x rest =>
            result_bind (expand x) (fn (x2 : Term) =>
                result_bind (terms_expand_res expand rest) (fn (rest2 : List Term) =>
                    Result.ok (List.cons x2 rest2))),
    }

#[partial]
def induct_constructor_terms_expand_res (expand : Term -> Result String Term) (ctor : InductConstructor) : Result String InductConstructor :=
    match ctor {
        InductConstructor.mk name params typ =>
            result_bind (params_terms_expand_res expand params) (fn (params2 : List Param) =>
                result_bind (expand typ) (fn (typ2 : Term) =>
                    Result.ok (InductConstructor.mk name params2 typ2))),
    }

#[partial]
def induct_constructors_terms_expand_res (expand : Term -> Result String Term) (ctors : List InductConstructor) : Result String (List InductConstructor) :=
    match ctors {
        List.empty => Result.ok List.empty,
        List.cons c rest =>
            result_bind (induct_constructor_terms_expand_res expand c) (fn (c2 : InductConstructor) =>
                result_bind (induct_constructors_terms_expand_res expand rest) (fn (rest2 : List InductConstructor) =>
                    Result.ok (List.cons c2 rest2))),
    }

#[partial]
def struct_field_terms_expand_res (expand : Term -> Result String Term) (f : StructField) : Result String StructField :=
    match f {
        StructField.mk name typ default mult =>
            result_bind (expand typ) (fn (typ2 : Term) =>
                result_bind (opt_term_expand_res expand default) (fn (default2 : Option Term) =>
                    Result.ok (StructField.mk name typ2 default2 mult))),
    }

#[partial]
def struct_fields_terms_expand_res (expand : Term -> Result String Term) (fields : List StructField) : Result String (List StructField) :=
    match fields {
        List.empty => Result.ok List.empty,
        List.cons f rest =>
            result_bind (struct_field_terms_expand_res expand f) (fn (f2 : StructField) =>
                result_bind (struct_fields_terms_expand_res expand rest) (fn (rest2 : List StructField) =>
                    Result.ok (List.cons f2 rest2))),
    }

#[partial]
def class_def_terms_expand_res (expand : Term -> Result String Term) (cd : ClassDef) : Result String ClassDef :=
    match cd {
        ClassDef.mk name typ default =>
            result_bind (expand typ) (fn (typ2 : Term) =>
                result_bind (opt_term_expand_res expand default) (fn (default2 : Option Term) =>
                    Result.ok (ClassDef.mk name typ2 default2))),
    }

#[partial]
def class_defs_terms_expand_res (expand : Term -> Result String Term) (cds : List ClassDef) : Result String (List ClassDef) :=
    match cds {
        List.empty => Result.ok List.empty,
        List.cons cd rest =>
            result_bind (class_def_terms_expand_res expand cd) (fn (cd2 : ClassDef) =>
                result_bind (class_defs_terms_expand_res expand rest) (fn (rest2 : List ClassDef) =>
                    Result.ok (List.cons cd2 rest2))),
    }

#[partial]
def def_terms_expand_res (expand : Term -> Result String Term) (d : Def) : Result String Def :=
    match d {
        Def.mk {name, typ, term, constraints, attrs, vis, params, ..} =>
            result_bind (expand typ) (fn (typ2 : Term) =>
                result_bind (expand term) (fn (term2 : Term) =>
                    Result.ok (Def.mk name typ2 term2 constraints attrs vis params))),
    }

#[partial]
def defs_terms_expand_res (expand : Term -> Result String Term) (defs : List Def) : Result String (List Def) :=
    match defs {
        List.empty => Result.ok List.empty,
        List.cons d rest =>
            result_bind (def_terms_expand_res expand d) (fn (d2 : Def) =>
                result_bind (defs_terms_expand_res expand rest) (fn (rest2 : List Def) =>
                    Result.ok (List.cons d2 rest2))),
    }

#[partial]
def inductive_terms_expand_res (expand : Term -> Result String Term) (ind : Inductive) : Result String Inductive :=
    match ind {
        Inductive.mk name params typ constructors attrs vis =>
            result_bind (params_terms_expand_res expand params) (fn (params2 : List Param) =>
                result_bind (expand typ) (fn (typ2 : Term) =>
                    result_bind (induct_constructors_terms_expand_res expand constructors)
                    (fn (ctors2 : List InductConstructor) =>
                        Result.ok (Inductive.mk name params2 typ2 ctors2 attrs vis)))),
    }

#[partial]
def struct_terms_expand_res (expand : Term -> Result String Term) (s : Struct) : Result String Struct :=
    match s {
        Struct.mk name fields attrs vis =>
            result_bind (struct_fields_terms_expand_res expand fields) (fn (fields2 : List StructField) =>
                Result.ok (Struct.mk name fields2 attrs vis)),
    }

#[partial]
def class_terms_expand_res (expand : Term -> Result String Term) (cls : Class) : Result String Class :=
    match cls {
        Class.mk name params constraints methods vis sort determined =>
            result_bind (params_terms_expand_res expand params) (fn (params2 : List Param) =>
                result_bind (class_defs_terms_expand_res expand methods) (fn (methods2 : List ClassDef) =>
                    Result.ok (Class.mk name params2 constraints methods2 vis sort determined))),
    }

#[partial]
def instance_terms_expand_res (expand : Term -> Result String Term) (ins : Instance) : Result String Instance :=
    match ins {
        Instance.mk name cls constraints args vis implicit_params defs =>
            result_bind (terms_expand_res expand args) (fn (args2 : List Term) =>
                result_bind (params_terms_expand_res expand implicit_params) (fn (params2 : List Param) =>
                    result_bind (defs_terms_expand_res expand defs) (fn (defs2 : List Def) =>
                        Result.ok (Instance.mk name cls constraints args2 vis params2 defs2)))),
    }

#[partial]
def expand_decl_terms_res (expand : Term -> Result String Term) (d : Decl) : Result String Decl :=
    match d {
        Decl.def_d d_val =>
            result_bind (def_terms_expand_res expand d_val) (fn (d2 : Def) => Result.ok (Decl.def_d d2)),
        Decl.inductive_d ind =>
            result_bind (inductive_terms_expand_res expand ind) (fn (ind2 : Inductive) => Result.ok (Decl.inductive_d ind2)),
        Decl.struct_d s =>
            result_bind (struct_terms_expand_res expand s) (fn (s2 : Struct) => Result.ok (Decl.struct_d s2)),
        Decl.class_d cls =>
            result_bind (class_terms_expand_res expand cls) (fn (cls2 : Class) => Result.ok (Decl.class_d cls2)),
        Decl.instance_d ins =>
            result_bind (instance_terms_expand_res expand ins) (fn (ins2 : Instance) => Result.ok (Decl.instance_d ins2)),
        Decl.scoped_open_d path filter inner =>
            result_bind (expand_decl_terms_res expand inner) (fn (inner2 : Decl) =>
                Result.ok (Decl.scoped_open_d path filter inner2)),
        Decl.infix_d op path vis => Result.ok (Decl.infix_d op path vis),
        Decl.use_d path filter public => Result.ok (Decl.use_d path filter public),
        Decl.open_d path filter => Result.ok (Decl.open_d path filter),
        Decl.def_macro_d d_val => Result.ok (Decl.def_macro_d d_val),
        Decl.decl_gen_d name params gen_decls attrs => Result.ok (Decl.decl_gen_d name params gen_decls attrs),
        Decl.macro_call_d name args => Result.ok (Decl.macro_call_d name args),
        Decl.mote_d attr => Result.ok (Decl.mote_d attr),
    }

#[partial]
pub def expand_decls_terms_res (expand : Term -> Result String Term) (decl_list : List Decl) : Result String (List Decl) :=
    match decl_list {
        List.empty => Result.ok List.empty,
        List.cons d rest =>
            result_bind (expand_decl_terms_res expand d) (fn (d2 : Decl) =>
                result_bind (expand_decls_terms_res expand rest) (fn (rest2 : List Decl) =>
                    Result.ok (List.cons d2 rest2))),
    }

/// Whether any decl's own terms still contain a call the whole-graph
/// pass could expand (an intrinsic, or a macro the graph-wide registry
/// knows). Uses the Result walk's short-circuit as the scan.
pub def decls_have_live_term_call (lookup : Identifier -> Option Term) (decl_list : List Decl) : Bool :=
    match expand_decls_terms_res (scan_live_call lookup) decl_list {
        Result.ok _ => false,
        Result.err _ => true,
    }

// ─── The work-queue itself ─────────────────────────────────────────

/// Entry point: expand every macro call (term- and decl-position) in
/// one module's own decl_list list. Registry is built from THIS list only
/// — cross-module macro imports (a macro `def_macro_d`/`decl_gen_d`
/// declared in a DIFFERENT, already-loaded module) are out of scope
/// for this single-pass version, matching the same scope-narrowing
/// this file's own doc comment already flags for nested decl-position
/// calls.
#[partial]
pub def expand_decls (decl_list : List Decl) : List Decl :=
    let term_registry : List TermMacroEntry := build_term_macro_registry decl_list in
    let decl_gen_registry : List DeclGenEntry := build_decl_gen_registry decl_list in
    let lookup : Identifier -> Option Term := fn id => lookup_term_macro term_registry id in
    expand_decls_go lookup decl_gen_registry decl_list

#[partial]
def expand_decls_go (lookup : Identifier -> Option Term) (decl_gen_registry : List DeclGenEntry) (decl_list : List Decl) : List Decl :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                // Macro DEFINITIONS -- folded into the registry built once
                // at `expand_decls`'s own entry, but RETAINED in the output
                // for the same reason `decl_gen_d` is retained just below:
                // a term macro declared in a DIFFERENT, later-loaded module
                // is resolved only by the whole-graph pass
                // (`module.mo`'s `expand_decls_graph`), which needs the
                // definition to still be in that module's `decl_list`. The
                // Rust reference keeps `Decl::DefMacro` in its output too.
                Decl.def_macro_d _ => List.cons d (expand_decls_go lookup decl_gen_registry rest),
                // Retained in the output, exactly like `def_macro_d`
                // above -- a decl-gen template may never be invoked
                // within its OWN file (e.g. every
                // `defmacro derive_lens T := ...` in `std/derive.mo` is
                // only ever invoked from a DIFFERENT, later-loaded file).
                // Dropping it here would make it permanently unresolvable
                // once this file's own per-file `expand_decls` pass has
                // run -- a later, whole-graph pass (`expand_decls_graph`)
                // needs to still see it. Still folded into
                // `decl_gen_registry` for same-file resolution, exactly as
                // before.
                Decl.decl_gen_d name params gen_decls attrs =>
                    List.cons d (expand_decls_go lookup decl_gen_registry rest),
                Decl.macro_call_d name args =>
                    match lookup_decl_gen decl_gen_registry name {
                        Option.some entry =>
                            match entry {
                                DeclGenEntry.dg_entry _ params gen_decls _ =>
                                    match expand_decl_gen_call params gen_decls args {
                                        Option.some expanded =>
                                            List.append (expand_decls_terms_only lookup expanded) (expand_decls_go lookup decl_gen_registry rest),
                                        // Arity mismatch -- can't expand; leave the
                                        // call unresolved rather than silently
                                        // dropping it (a later pipeline-wiring pass
                                        // is the right place to turn this into a
                                        // real diagnostic).
                                        Option.none => List.cons d (expand_decls_go lookup decl_gen_registry rest),
                                    },
                            },
                        // Unregistered decl-position macro name -- NOT
                        // an error here either (mirrors expand_term's
                        // own "unresolved is not an error" rule).
                        Option.none => List.cons d (expand_decls_go lookup decl_gen_registry rest),
                    },
                _ => List.cons (expand_decl_terms lookup d) (expand_decls_go lookup decl_gen_registry rest),
            },
    }

// ─── Attribute → macro bridge (`#[derive ...]`) ────────────────────
//
// Mirrors `rust/core/src/eval/macro_expand.rs`'s `Decl::Type(induct)` arm: an
// attributed type declaration is not a macro CALL in the source at all,
// so nothing in `expand_decls_go` above would ever look at it — the
// attribute has to be read back off the decl and turned into the
// decl-gen macro call the user could have written by hand
// (`derive_beq! Point` for `#[derive BEq]`). Three pieces, in the
// reference's own order:
//
//   1. `derive_attribute_targets`'s equivalent — flatten a `derive`
//      attribute's own args (bare-word `#[derive BEq BOrd]` and the
//      bracketed-group `#[derive [BEq, BOrd]]` both parse, so both are
//      accepted here too) into target names, and resolve each through
//      the registry's `#[derive_handler ...]` registrations
//      (`BEq` -> `derive_beq`, …); the old `#[derive_cli]` special case
//      is gone — clap registers `Cli` on its own `derive_cli` macro, so
//      `#[derive Cli]` goes through this same table.
//   2. Synthesize the macro call exactly as `named_ref` shapes a
//      type-name argument (`lang/typecheck/name_subst.mo`), then run it
//      through the SAME registry lookup/template substitution a written
//      `derive_beq! Point` goes through.
//   3. The type decl itself is emitted UNCHANGED and its attributes are
//      left in place (the reference's own choice — it pushes the type
//      straight to `batch` and only avoids regenerating by never
//      re-queueing it). Safe here for the same structural reason: this
//      bridge lives in `lang/module.mo`'s `decl_gen_subst_decls`, which
//      `expand_decls_graph` runs exactly ONCE per elaboration, and the
//      per-file `expand_decls` above deliberately does NOT bridge — so
//      there is no second pass to regenerate from the still-present
//      attribute. Putting it in `expand_decls_go` as well WOULD double
//      every generated instance (parse-time pass, then graph pass).
//
// Not carried over from the reference: its hard error on an unknown
// `#[derive Foo]` target. An unregistered macro name is not an error
// anywhere else in this file (`expand_decls_go`'s own "unresolved is
// not an error" rule), and an unregistered target simply resolves to
// nothing — the same silent shape `#[derive]`-on-a-multi-constructor-
// type's `derive_lens` already has.

/// `#[derive <Target>]` target name -> the macro that registered it via
/// `#[derive_handler <Target> ...]` (the entry's own name), looked up in
/// the graph registry — the registry-driven replacement for the old
/// hardcoded four-entry `derive_macro_name` map. `Option.none` for
/// anything unregistered, which per the section note below simply
/// contributes nothing.
#[partial]
pub def derive_handler_for_target (registry : List DeclGenEntry) (target : Identifier) : Option Identifier :=
    match registry {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                DeclGenEntry.dg_entry name _ _ targets =>
                    (if List.any (fn (t : Identifier) => id_eq t target) targets then Option.some name
                        else derive_handler_for_target rest target),
            },
    }

/// One `#[derive ...]` attribute's own args -> its target names.
/// `AttrArg.group` recurses (the bracketed form); every other arg kind
/// (`str`/`num`/`named`) is not a target name and contributes nothing —
/// the reference errors on those instead, see this section's own note.
#[partial]
def derive_targets_of_args (args : List AttrArg) : List Identifier :=
    match args {
        List.empty => List.empty,
        List.cons a rest =>
            match a {
                AttrArg.ident id => List.cons id (derive_targets_of_args rest),
                AttrArg.group items => List.append (derive_targets_of_args items) (derive_targets_of_args rest),
                _ => derive_targets_of_args rest,
            },
    }

/// Target names -> macro names, dropping the ones no registered handler
/// declared (the "unresolved is not an error" rule).
#[partial]
def derive_macro_names_of_targets (registry : List DeclGenEntry) (targets : List Identifier) : List Identifier :=
    match targets {
        List.empty => List.empty,
        List.cons t rest =>
            match derive_handler_for_target registry t {
                Option.some m => List.cons m (derive_macro_names_of_targets registry rest),
                Option.none => derive_macro_names_of_targets registry rest,
            },
    }

/// One attribute -> the macros it asks for: `#[derive ...]` resolves its
/// target names through the registry; anything else (including the old
/// `#[derive_cli]` spelling, replaced by `#[derive Cli]` + clap's own
/// `#[derive_handler Cli]` registration) asks for nothing.
#[partial]
def derive_macro_names_of_attr (registry : List DeclGenEntry) (attr : Attribute) : List Identifier :=
    match attr {
        Attribute.mk name args =>
            if id_eq name (Identifier.id "derive") then derive_macro_names_of_targets registry (derive_targets_of_args args)
            else List.empty,
    }

#[partial]
def derive_macro_names_of_attrs (registry : List DeclGenEntry) (attrs : List Attribute) : List Identifier :=
    match attrs {
        List.empty => List.empty,
        List.cons a rest => List.append (derive_macro_names_of_attr registry a) (derive_macro_names_of_attrs registry rest),
    }

/// The attributes an attributed TYPE declaration carries — the two decl
/// shapes the reference's `Decl::Type` arm covers. NOTE the self-hosted
/// split the reference doesn't have: `struct` is its OWN `Decl` variant
/// here, where the reference represents both as one `Inductive` with
/// `variant: Struct` (`rust/core/src/term.rs`), which is why `#[derive ...]`
/// on a `struct` needs a parser change (`ParseStruct`/`Struct`'s own
/// `attrs` slot) as well as this bridge.
pub def decl_type_attrs (d : Decl) : List Attribute :=
    match d {
        Decl.struct_d s => match s { Struct.mk _ _ attrs _ => attrs },
        Decl.inductive_d ind => match ind { Inductive.mk _ _ _ _ attrs _ => attrs },
        _ => List.empty,
    }

/// Every macro name an attributed type declaration asks for.
pub def decl_derive_macro_names (registry : List DeclGenEntry) (d : Decl) : List Identifier :=
    derive_macro_names_of_attrs registry (decl_type_attrs d)

/// Whether any macro name in the list is registered.
#[partial]
def macro_names_registered (registry : List DeclGenEntry) (names : List Identifier) : Bool :=
    match names {
        List.empty => false,
        List.cons n rest =>
            match lookup_decl_gen registry n {
                Option.some _ => true,
                Option.none => macro_names_registered registry rest,
            },
    }

/// Whether `d` is an attributed type declaration whose derive would
/// actually EXPAND — i.e. at least one of its macro names is in the
/// registry. The registry-dependence is what keeps the flag honest: an
/// `#[derive BEq]` in a file that never brings `derive_beq` into the
/// graph generates nothing, so it must not count as a graph change
/// (`lang/module.mo`'s `raw_changed`/`changed` consumers would otherwise
/// splice an unexpanded `macro_call_d` into the codegen decl list).
pub def decl_derive_expands (registry : List DeclGenEntry) (d : Decl) : Bool :=
    macro_names_registered registry (decl_derive_macro_names registry d)

#[partial]
pub def has_derive_expansion (registry : List DeclGenEntry) (decls : List Decl) : Bool :=
    match decls {
        List.empty => false,
        List.cons d rest => if decl_derive_expands registry d then true else has_derive_expansion registry rest,
    }

/// The `Term` a synthesized macro call passes as its type argument —
/// the free (sentinel-indexed, `DebugName.named`) variable reference
/// `lang/typecheck/name_subst.mo`'s own `named_ref` builds, and the
/// shape `lang/module.mo`'s `term_free_var_name` reads the type's bare
/// name back out of.
pub def derive_name_ref (id : Identifier) : Term := Term.var (0 - 1) (DebugName.named id)

/// One synthesized `derive_*! <T>` call -> its expansion, via the same
/// registry lookup + `expand_decl_gen_call` template substitution
/// `expand_decls_go` gives a written call. An unregistered name (or an
/// arity mismatch) yields `List.empty` rather than a leftover
/// `macro_call_d` — unlike a written call, this one was never in the
/// source, so there is nothing to preserve on failure.
#[partial]
def derive_bridge_one (registry : List DeclGenEntry) (name : Identifier) (arg : Term) : List Decl :=
    match lookup_decl_gen registry name {
        Option.some entry =>
            match entry {
                DeclGenEntry.dg_entry _ params gen_decls _ =>
                    match expand_decl_gen_call params gen_decls (List.cons arg List.empty) {
                        Option.some expanded => expanded,
                        Option.none => List.empty,
                    },
            },
        Option.none => List.empty,
    }

#[partial]
def derive_bridge_names (registry : List DeclGenEntry) (arg : Term) (names : List Identifier) : List Decl :=
    match names {
        List.empty => List.empty,
        List.cons n rest => List.append (derive_bridge_one registry n arg) (derive_bridge_names registry arg rest),
    }

/// The decls an attributed type declaration generates — empty for every
/// other decl kind, and for an attributed type whose derive macros this
/// graph doesn't have. The type decl itself is NOT part of the result;
/// its own list already carries it (`lang/module.mo`'s
/// `decl_gen_subst_decls` appends these right after it).
#[partial]
pub def derive_bridge_decls (registry : List DeclGenEntry) (d : Decl) : List Decl :=
    match d {
        Decl.struct_d s =>
            match s {
                Struct.mk name _fields attrs _vis =>
                    derive_bridge_names registry (derive_name_ref name) (derive_macro_names_of_attrs registry attrs),
            },
        Decl.inductive_d ind =>
            match ind {
                Inductive.mk name _params _typ _cons attrs _vis =>
                    match name_path_last name {
                        Option.some id => derive_bridge_names registry (derive_name_ref id) (derive_macro_names_of_attrs registry attrs),
                        Option.none => List.empty,
                    },
            },
        _ => List.empty,
    }

// ─── The `Surface` registry and the per-file pass (S4) ───────────────
//
// S4 runs this pass BEFORE the embed, so its registries hold `Surface`
// bodies and its output is `DeclS`. Every rule is the legacy registry's:
// the same `#[at]` filter (`macro_permits` is shared -- it reads only
// attributes), the same `#[derive_handler]` targets (also shared), the same
// "definitions pass through unchanged" contract that leaves the graph pass
// its templates, and the same arity-check-then-substitute decl-gen call.

pub type TermMacroEntryS { tm_entry_s (name : Identifier) (body : Surface) }
pub type DeclGenEntryS {
    dg_entry_s (name : Identifier) (params : List ParamS) (decl_list : List DeclS) (targets : List Identifier),
}

#[partial]
def build_term_macro_registry_s (decl_list : List DeclS) : List TermMacroEntryS :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                DeclS.def_macro_ds d_val =>
                    match name_path_last d_val.name {
                        Option.some id =>
                            if macro_permits d_val.attrs "term" then
                                List.cons (TermMacroEntryS.tm_entry_s id d_val.term) (build_term_macro_registry_s rest)
                            else build_term_macro_registry_s rest,
                        Option.none => build_term_macro_registry_s rest,
                    },
                _ => build_term_macro_registry_s rest,
            },
    }

#[partial]
def build_decl_gen_registry_s (decl_list : List DeclS) : List DeclGenEntryS :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                DeclS.decl_gen_ds name params gen_decls attrs =>
                    match name_path_last name {
                        Option.some id =>
                            if macro_permits attrs "decl" then
                                List.cons (DeclGenEntryS.dg_entry_s id params gen_decls
                                    (derive_handler_targets_of_attrs attrs)) (build_decl_gen_registry_s rest)
                            else build_decl_gen_registry_s rest,
                        Option.none => build_decl_gen_registry_s rest,
                    },
                _ => build_decl_gen_registry_s rest,
            },
    }

#[partial]
def lookup_term_macro_s (registry : List TermMacroEntryS) (target : Identifier) : Option Surface :=
    match registry {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                TermMacroEntryS.tm_entry_s name body =>
                    if id_eq name target then Option.some body else lookup_term_macro_s rest target,
            },
    }

#[partial]
def lookup_decl_gen_s (registry : List DeclGenEntryS) (target : Identifier) : Option DeclGenEntryS :=
    match registry {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                DeclGenEntryS.dg_entry_s name params gen_decls targets =>
                    if id_eq name target then Option.some e else lookup_decl_gen_s rest target,
            },
    }

// ─── Term-position expansion of an ordinary decl's own fields ────────
//
// The field coverage mirrors `expand_decl_terms` exactly, including the
// fields it deliberately leaves alone (`DefS.params` -- already folded into
// `typ` by `wrap_implicit_params` -- and `ClassS.sort`/`determined`).

def param_terms_expand_s (lookup : Identifier -> Option Surface) (p : ParamS) : ParamS :=
    ParamS.mk p.name (surface_expand_term lookup p.type_) p.mult (opt_surface_expand_s lookup p.default) p.attrs

#[partial]
def params_terms_expand_s (lookup : Identifier -> Option Surface) (params : List ParamS) : List ParamS :=
    match params {
        List.empty => List.empty,
        List.cons p rest => List.cons (param_terms_expand_s lookup p) (params_terms_expand_s lookup rest),
    }

def opt_surface_expand_s (lookup : Identifier -> Option Surface) (t : Option Surface) : Option Surface :=
    match t {
        Option.some x => Option.some (surface_expand_term lookup x),
        Option.none => Option.none,
    }

#[partial]
def terms_expand_s (lookup : Identifier -> Option Surface) (ts : List Surface) : List Surface :=
    match ts {
        List.empty => List.empty,
        List.cons x rest => List.cons (surface_expand_term lookup x) (terms_expand_s lookup rest),
    }

def induct_constructor_terms_expand_s (lookup : Identifier -> Option Surface)
    (ctor : InductConstructorS) : InductConstructorS :=
    InductConstructorS.mk ctor.name (params_terms_expand_s lookup ctor.params) (surface_expand_term lookup ctor.typ)

#[partial]
def induct_constructors_terms_expand_s (lookup : Identifier -> Option Surface)
    (ctors : List InductConstructorS) : List InductConstructorS :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest =>
            List.cons (induct_constructor_terms_expand_s lookup c)
                (induct_constructors_terms_expand_s lookup rest),
    }

def struct_field_terms_expand_s (lookup : Identifier -> Option Surface) (f : StructFieldS) : StructFieldS :=
    StructFieldS.mk f.name (surface_expand_term lookup f.typ) (opt_surface_expand_s lookup f.default) f.mult

#[partial]
def struct_fields_terms_expand_s (lookup : Identifier -> Option Surface)
    (fields : List StructFieldS) : List StructFieldS :=
    match fields {
        List.empty => List.empty,
        List.cons f rest => List.cons (struct_field_terms_expand_s lookup f) (struct_fields_terms_expand_s lookup rest),
    }

def class_def_terms_expand_s (lookup : Identifier -> Option Surface) (cd : ClassDefS) : ClassDefS :=
    ClassDefS.mk cd.name (surface_expand_term lookup cd.typ) (opt_surface_expand_s lookup cd.default)

#[partial]
def class_defs_terms_expand_s (lookup : Identifier -> Option Surface) (cds : List ClassDefS) : List ClassDefS :=
    match cds {
        List.empty => List.empty,
        List.cons cd rest => List.cons (class_def_terms_expand_s lookup cd) (class_defs_terms_expand_s lookup rest),
    }

def def_terms_expand_s (lookup : Identifier -> Option Surface) (d : DefS) : DefS :=
    DefS.mk d.name (surface_expand_term lookup d.typ) (surface_expand_term lookup d.term)
        d.constraints d.attrs d.vis d.params

#[partial]
def defs_terms_expand_s (lookup : Identifier -> Option Surface) (defs : List DefS) : List DefS :=
    match defs {
        List.empty => List.empty,
        List.cons d rest => List.cons (def_terms_expand_s lookup d) (defs_terms_expand_s lookup rest),
    }

def inductive_terms_expand_s (lookup : Identifier -> Option Surface) (ind : InductiveS) : InductiveS :=
    InductiveS.mk ind.name (params_terms_expand_s lookup ind.params) (surface_expand_term lookup ind.typ)
        (induct_constructors_terms_expand_s lookup ind.constructors) ind.attrs ind.vis

def struct_terms_expand_s (lookup : Identifier -> Option Surface) (s : StructS) : StructS :=
    StructS.mk s.name (struct_fields_terms_expand_s lookup s.fields) s.attrs s.vis

def class_terms_expand_s (lookup : Identifier -> Option Surface) (cls : ClassS) : ClassS :=
    ClassS.mk cls.name (params_terms_expand_s lookup cls.params) cls.constraints
        (class_defs_terms_expand_s lookup cls.methods) cls.vis cls.sort cls.determined

def instance_terms_expand_s (lookup : Identifier -> Option Surface) (ins : InstanceS) : InstanceS :=
    InstanceS.mk ins.name ins.cls ins.constraints (terms_expand_s lookup ins.args) ins.vis
        (params_terms_expand_s lookup ins.implicit_params) (defs_terms_expand_s lookup ins.defs)

/// Expand every `Surface` field embedded in one ordinary decl. The
/// template/macro kinds pass through unchanged -- their bodies are
/// templates, and `expand_decls_go_s` retires a `macro_call_ds` itself.
#[partial]
def expand_decl_terms_s (lookup : Identifier -> Option Surface) (d : DeclS) : DeclS :=
    match d {
        DeclS.def_ds d_val => DeclS.def_ds (def_terms_expand_s lookup d_val),
        DeclS.inductive_ds ind => DeclS.inductive_ds (inductive_terms_expand_s lookup ind),
        DeclS.struct_ds s => DeclS.struct_ds (struct_terms_expand_s lookup s),
        DeclS.class_ds cls => DeclS.class_ds (class_terms_expand_s lookup cls),
        DeclS.instance_ds ins => DeclS.instance_ds (instance_terms_expand_s lookup ins),
        DeclS.scoped_open_ds path filter inner => DeclS.scoped_open_ds path filter (expand_decl_terms_s lookup inner),
        DeclS.infix_ds op path vis => DeclS.infix_ds op path vis,
        DeclS.use_ds path filter public => DeclS.use_ds path filter public,
        DeclS.open_ds path filter => DeclS.open_ds path filter,
        DeclS.def_macro_ds d_val => DeclS.def_macro_ds d_val,
        DeclS.decl_gen_ds name params gen_decls attrs => DeclS.decl_gen_ds name params gen_decls attrs,
        DeclS.macro_call_ds name args => DeclS.macro_call_ds name args,
        DeclS.mote_ds attr => DeclS.mote_ds attr,
    }

#[partial]
def expand_decls_terms_only_s (lookup : Identifier -> Option Surface) (decl_list : List DeclS) : List DeclS :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest => List.cons (expand_decl_terms_s lookup d) (expand_decls_terms_only_s lookup rest),
    }

/// Entry point: expand every macro call (term- and decl-position) in one
/// module's own `DeclS` list, registries built from THIS list only --
/// `expand_decls`'s twin, with the same single-pass scope.
pub def expand_decls_s (decl_list : List DeclS) : List DeclS :=
    let term_registry : List TermMacroEntryS := build_term_macro_registry_s decl_list in
    let decl_gen_registry : List DeclGenEntryS := build_decl_gen_registry_s decl_list in
    let lookup : Identifier -> Option Surface := fn id => lookup_term_macro_s term_registry id in
    expand_decls_go_s lookup decl_gen_registry decl_list

#[partial]
def expand_decls_go_s (lookup : Identifier -> Option Surface) (decl_gen_registry : List DeclGenEntryS)
    (decl_list : List DeclS) : List DeclS :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                // Definitions are retained in the output for the same reason
                // `expand_decls_go` retains them: the whole-graph pass needs
                // a later-loaded module's own templates still in its list.
                DeclS.def_macro_ds _ => List.cons d (expand_decls_go_s lookup decl_gen_registry rest),
                DeclS.decl_gen_ds name params gen_decls attrs =>
                    List.cons d (expand_decls_go_s lookup decl_gen_registry rest),
                DeclS.macro_call_ds name args =>
                    match lookup_decl_gen_s decl_gen_registry name {
                        Option.some entry =>
                            match entry {
                                DeclGenEntryS.dg_entry_s { params, decl_list, .. } =>
                                    match expand_decl_gen_call_s params decl_list args {
                                        Option.some expanded =>
                                            List.append (expand_decls_terms_only_s lookup expanded)
                                                (expand_decls_go_s lookup decl_gen_registry rest),
                                        // An arity mismatch leaves the call
                                        // unresolved rather than dropping it.
                                        Option.none => List.cons d (expand_decls_go_s lookup decl_gen_registry rest),
                                    },
                            },
                        Option.none => List.cons d (expand_decls_go_s lookup decl_gen_registry rest),
                    },
                _ => List.cons (expand_decl_terms_s lookup d) (expand_decls_go_s lookup decl_gen_registry rest),
            },
    }

// ─── The graph pass over `DeclS` (S5.4) ─────────────────────────────
//
// The whole-graph pass (`lang/module.mo`'s `expand_decls_graph_s`) runs on
// the surface tree from S5.4 on, so every check, registry read and bridge
// it drives has its `DeclS` twin here: the same rules, the same
// "unregistered is not an error" contract, and the same order.

/// `derive_handler_for_target`'s surface twin.
#[partial]
pub def derive_handler_for_target_s (registry : List DeclGenEntryS) (target : Identifier) : Option Identifier :=
    match registry {
        List.empty => Option.none,
        List.cons e rest =>
            match e {
                DeclGenEntryS.dg_entry_s { name, targets, .. } =>
                    if List.any (fn (t : Identifier) => id_eq t target) targets
                    then Option.some name
                    else derive_handler_for_target_s rest target,
            },
    }

/// `check_derive_targets_registered`'s surface twin (§4.3).
#[partial]
pub def check_derive_targets_registered_s (registry : List DeclGenEntryS) (decls : List DeclS) : Option String :=
    match decls {
        List.empty => Option.none,
        List.cons d rest =>
            match check_one_derive_registered_s registry d {
                Option.some e => Option.some e,
                Option.none => check_derive_targets_registered_s registry rest,
            },
    }

#[partial]
def check_one_derive_registered_s (registry : List DeclGenEntryS) (d : DeclS) : Option String :=
    match first_unresolved_target_s registry (derive_targets_of_attrs_s (decl_type_attrs_s d)) {
        Option.some t =>
            Option.some ("`#[derive " ++ show_identifier t ++ "]` generates nothing: no reachable"
                ++ " `#[derive_handler " ++ show_identifier t ++ "]` macro claims it, so the attribute"
                ++ " is silently a no-op and the type gets no instance"
                ++ " -- import the handler's macro (for the std derives,"
                ++ " `use std::derive {derive_" ++ String.to_lowercase (show_identifier t) ++ "}`)"),
        Option.none => Option.none,
    }

#[partial]
def first_unresolved_target_s (registry : List DeclGenEntryS) (targets : List Identifier) : Option Identifier :=
    match targets {
        List.empty => Option.none,
        List.cons t rest =>
            match derive_handler_for_target_s registry t {
                Option.some _ => first_unresolved_target_s registry rest,
                Option.none => Option.some t,
            },
    }

/// Every `#[derive ...]` target named by a surface decl's attributes, in
/// source order. Unlike the elaboration-side twin this returns ALL targets
/// rather than the first bad one, because `first_unresolved_target_s` does
/// the filtering and an empty list means "nothing to check".
#[partial]
def derive_targets_of_attrs_s (attrs : List Attribute) : List Identifier :=
    match attrs {
        List.empty => List.empty,
        List.cons a rest =>
            match a {
                Attribute.mk name args =>
                    if id_eq name (Identifier.id "derive") then
                        List.append (derive_targets_of_args args) (derive_targets_of_attrs_s rest)
                    else derive_targets_of_attrs_s rest,
            },
    }

#[partial]
def derive_macro_names_of_targets_s (registry : List DeclGenEntryS) (targets : List Identifier) : List Identifier :=
    match targets {
        List.empty => List.empty,
        List.cons t rest =>
            match derive_handler_for_target_s registry t {
                Option.some m => List.cons m (derive_macro_names_of_targets_s registry rest),
                Option.none => derive_macro_names_of_targets_s registry rest,
            },
    }

def derive_macro_names_of_attr_s (registry : List DeclGenEntryS) (attr : Attribute) : List Identifier :=
    match attr {
        Attribute.mk name args =>
            if id_eq name (Identifier.id "derive")
            then derive_macro_names_of_targets_s registry (derive_targets_of_args args)
            else List.empty,
    }

#[partial]
def derive_macro_names_of_attrs_s (registry : List DeclGenEntryS) (attrs : List Attribute) : List Identifier :=
    match attrs {
        List.empty => List.empty,
        List.cons a rest =>
            List.append (derive_macro_names_of_attr_s registry a) (derive_macro_names_of_attrs_s registry rest),
    }

/// `decl_type_attrs`'s surface twin -- the two attributed type shapes.
pub def decl_type_attrs_s (d : DeclS) : List Attribute :=
    match d {
        DeclS.struct_ds s => s.attrs,
        DeclS.inductive_ds ind => ind.attrs,
        _ => List.empty,
    }

#[partial]
def macro_names_registered_s (registry : List DeclGenEntryS) (names : List Identifier) : Bool :=
    match names {
        List.empty => false,
        List.cons n rest =>
            match lookup_decl_gen_s registry n {
                Option.some _ => true,
                Option.none => macro_names_registered_s registry rest,
            },
    }

pub def decl_derive_expands_s (registry : List DeclGenEntryS) (d : DeclS) : Bool :=
    macro_names_registered_s registry (derive_macro_names_of_attrs_s registry (decl_type_attrs_s d))

/// The `Surface` a synthesized macro call passes as its type argument --
/// `derive_name_ref`'s twin.
pub def derive_name_ref_s (id : Identifier) : Surface := Surface.var (0 - 1) (DebugName.named id)

/// `derive_bridge_one`'s surface twin: an unregistered name (or an arity
/// mismatch) yields nothing rather than a leftover call.
def derive_bridge_one_s (registry : List DeclGenEntryS) (name : Identifier) (arg : Surface) : List DeclS :=
    match lookup_decl_gen_s registry name {
        Option.some entry =>
            match entry {
                DeclGenEntryS.dg_entry_s { params, decl_list, .. } =>
                    match expand_decl_gen_call_s params decl_list (List.cons arg List.empty) {
                        Option.some expanded => expanded,
                        Option.none => List.empty,
                    },
            },
        Option.none => List.empty,
    }

#[partial]
def derive_bridge_names_s (registry : List DeclGenEntryS) (arg : Surface) (names : List Identifier) : List DeclS :=
    match names {
        List.empty => List.empty,
        List.cons n rest =>
            List.append (derive_bridge_one_s registry n arg) (derive_bridge_names_s registry arg rest),
    }

/// `derive_bridge_decls`'s surface twin: the decls an attributed type
/// declaration generates, in the reference's order.
pub def derive_bridge_decls_s (registry : List DeclGenEntryS) (d : DeclS) : List DeclS :=
    match d {
        DeclS.struct_ds s =>
            derive_bridge_names_s registry (derive_name_ref_s s.name)
                (derive_macro_names_of_attrs_s registry s.attrs),
        DeclS.inductive_ds ind =>
            match name_path_last ind.name {
                Option.some id =>
                    derive_bridge_names_s registry (derive_name_ref_s id)
                        (derive_macro_names_of_attrs_s registry ind.attrs),
                Option.none => List.empty,
            },
        _ => List.empty,
    }

/// One module's own surface decls -> its `#[derive_handler ...]`
/// registrations, tagged with that module's path.
#[partial]
pub def derive_handler_regs_of_decls_s (module : ModulePath) (decls : List DeclS) : List DeriveHandlerReg :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                DeclS.decl_gen_ds name _params _gen_decls attrs =>
                    match name_path_last name {
                        Option.some macro_name =>
                            List.append
                                (derive_handler_regs_of_targets module macro_name
                                    (derive_handler_targets_of_attrs attrs))
                                (derive_handler_regs_of_decls_s module rest),
                        Option.none => derive_handler_regs_of_decls_s module rest,
                    },
                _ => derive_handler_regs_of_decls_s module rest,
            },
    }

def check_one_declaration_s (d : DeclS) : Option String :=
    match d {
        DeclS.def_macro_ds d_val =>
            check_one_macro_declaration (show_name_path d_val.name) d_val.attrs "expr",
        DeclS.decl_gen_ds name _params _decls attrs =>
            check_one_macro_declaration (show_name_path name) attrs "decls",
        _ => Option.none,
    }

/// `check_macro_declarations`'s surface twin.
#[partial]
pub def check_macro_declarations_s (decls : List DeclS) : Option String :=
    match decls {
        List.empty => Option.none,
        List.cons d rest =>
            match check_one_declaration_s d {
                Option.some e => Option.some e,
                Option.none => check_macro_declarations_s rest,
            },
    }

#[partial]
def build_macro_use_table_s (decls : List DeclS) : List MacroUseInfo :=
    match decls {
        List.empty => List.empty,
        List.cons d rest =>
            match d {
                DeclS.def_macro_ds d_val =>
                    match name_path_last d_val.name {
                        Option.some id => List.cons (macro_use_info id d_val.attrs) (build_macro_use_table_s rest),
                        Option.none => build_macro_use_table_s rest,
                    },
                DeclS.decl_gen_ds name _params _decls attrs =>
                    match name_path_last name {
                        Option.some id => List.cons (macro_use_info id attrs) (build_macro_use_table_s rest),
                        Option.none => build_macro_use_table_s rest,
                    },
                _ => build_macro_use_table_s rest,
            },
    }

#[partial]
def check_term_positions_s (table : List MacroUseInfo) (s : Surface) : Result String Surface :=
    match s {
        Surface.app _ _ =>
            match surface_macro_call_head s {
                Option.some name =>
                    match lookup_use_info table name {
                        Option.some info =>
                            if info.mui_term
                            then surface_map_children_res (check_term_positions_s table) s
                            else Result.err ("macro `" ++ show_identifier name
                                ++ "` is declared `#[at decl]` but was used at term position"),
                        Option.none => surface_map_children_res (check_term_positions_s table) s,
                    },
                Option.none => surface_map_children_res (check_term_positions_s table) s,
            },
        _ => surface_map_children_res (check_term_positions_s table) s,
    }

def check_one_use_s (table : List MacroUseInfo) (d : DeclS) : Option String :=
    match d {
        DeclS.macro_call_ds name _ =>
            match lookup_use_info table name {
                Option.some info =>
                    if info.mui_decl then Option.none
                    else Option.some ("macro `" ++ show_identifier name
                        ++ "` is declared `#[at term]` but was used at declaration position"),
                Option.none => Option.none,
            },
        _ =>
            match expand_decl_terms_res_s (check_term_positions_s table) d {
                Result.err message => Option.some message,
                Result.ok _ => Option.none,
            },
    }

/// `check_macro_uses`'s surface twin.
pub def check_macro_uses_s (decls : List DeclS) : Option String :=
    check_macro_uses_go_s (build_macro_use_table_s decls) decls

#[partial]
def check_macro_uses_go_s (table : List MacroUseInfo) (decls : List DeclS) : Option String :=
    match decls {
        List.empty => Option.none,
        List.cons d rest =>
            match check_one_use_s table d {
                Option.some e => Option.some e,
                Option.none => check_macro_uses_go_s table rest,
            },
    }

// The `Result`-returning field expansion over `DeclS` -- the twin of
// `expand_decl_terms_res`'s family, with `expand` in place of the
// option-based walk's lookup.

def param_terms_expand_res_s (expand : Surface -> Result String Surface) (p : ParamS) : Result String ParamS :=
    result_bind (expand p.type_) (fn (typ2 : Surface) =>
        result_bind (opt_surface_expand_res_s expand p.default) (fn (default2 : Option Surface) =>
            Result.ok (ParamS.mk p.name typ2 p.mult default2 p.attrs)))

#[partial]
def params_terms_expand_res_s (expand : Surface -> Result String Surface)
    (params : List ParamS) : Result String (List ParamS) :=
    match params {
        List.empty => Result.ok List.empty,
        List.cons p rest =>
            result_bind (param_terms_expand_res_s expand p) (fn (p2 : ParamS) =>
                result_bind (params_terms_expand_res_s expand rest) (fn (rest2 : List ParamS) =>
                    Result.ok (List.cons p2 rest2))),
    }

def opt_surface_expand_res_s (expand : Surface -> Result String Surface)
    (t : Option Surface) : Result String (Option Surface) :=
    match t {
        Option.some x => result_bind (expand x) (fn (x2 : Surface) => Result.ok (Option.some x2)),
        Option.none => Result.ok Option.none,
    }

#[partial]
def terms_expand_res_s (expand : Surface -> Result String Surface) (ts : List Surface) : Result String (List Surface) :=
    match ts {
        List.empty => Result.ok List.empty,
        List.cons x rest =>
            result_bind (expand x) (fn (x2 : Surface) =>
                result_bind (terms_expand_res_s expand rest) (fn (rest2 : List Surface) =>
                    Result.ok (List.cons x2 rest2))),
    }

def induct_constructor_terms_expand_res_s (expand : Surface -> Result String Surface)
    (ctor : InductConstructorS) : Result String InductConstructorS :=
    result_bind (params_terms_expand_res_s expand ctor.params) (fn (params2 : List ParamS) =>
        result_bind (expand ctor.typ) (fn (typ2 : Surface) =>
            Result.ok (InductConstructorS.mk ctor.name params2 typ2)))

#[partial]
def induct_constructors_terms_expand_res_s (expand : Surface -> Result String Surface)
    (ctors : List InductConstructorS) : Result String (List InductConstructorS) :=
    match ctors {
        List.empty => Result.ok List.empty,
        List.cons c rest =>
            result_bind (induct_constructor_terms_expand_res_s expand c) (fn (c2 : InductConstructorS) =>
                result_bind (induct_constructors_terms_expand_res_s expand rest)
                (fn (rest2 : List InductConstructorS) =>
                    Result.ok (List.cons c2 rest2))),
    }

def struct_field_terms_expand_res_s (expand : Surface -> Result String Surface)
    (f : StructFieldS) : Result String StructFieldS :=
    result_bind (expand f.typ) (fn (typ2 : Surface) =>
        result_bind (opt_surface_expand_res_s expand f.default) (fn (default2 : Option Surface) =>
            Result.ok (StructFieldS.mk f.name typ2 default2 f.mult)))

#[partial]
def struct_fields_terms_expand_res_s (expand : Surface -> Result String Surface)
    (fields : List StructFieldS) : Result String (List StructFieldS) :=
    match fields {
        List.empty => Result.ok List.empty,
        List.cons f rest =>
            result_bind (struct_field_terms_expand_res_s expand f) (fn (f2 : StructFieldS) =>
                result_bind (struct_fields_terms_expand_res_s expand rest) (fn (rest2 : List StructFieldS) =>
                    Result.ok (List.cons f2 rest2))),
    }

def class_def_terms_expand_res_s (expand : Surface -> Result String Surface)
    (cd : ClassDefS) : Result String ClassDefS :=
    result_bind (expand cd.typ) (fn (typ2 : Surface) =>
        result_bind (opt_surface_expand_res_s expand cd.default) (fn (default2 : Option Surface) =>
            Result.ok (ClassDefS.mk cd.name typ2 default2)))

#[partial]
def class_defs_terms_expand_res_s (expand : Surface -> Result String Surface)
    (cds : List ClassDefS) : Result String (List ClassDefS) :=
    match cds {
        List.empty => Result.ok List.empty,
        List.cons cd rest =>
            result_bind (class_def_terms_expand_res_s expand cd) (fn (cd2 : ClassDefS) =>
                result_bind (class_defs_terms_expand_res_s expand rest) (fn (rest2 : List ClassDefS) =>
                    Result.ok (List.cons cd2 rest2))),
    }

def def_terms_expand_res_s (expand : Surface -> Result String Surface) (d : DefS) : Result String DefS :=
    result_bind (expand d.typ) (fn (typ2 : Surface) =>
        result_bind (expand d.term) (fn (term2 : Surface) =>
            Result.ok (DefS.mk d.name typ2 term2 d.constraints d.attrs d.vis d.params)))

#[partial]
def defs_terms_expand_res_s (expand : Surface -> Result String Surface)
    (defs : List DefS) : Result String (List DefS) :=
    match defs {
        List.empty => Result.ok List.empty,
        List.cons d rest =>
            result_bind (def_terms_expand_res_s expand d) (fn (d2 : DefS) =>
                result_bind (defs_terms_expand_res_s expand rest) (fn (rest2 : List DefS) =>
                    Result.ok (List.cons d2 rest2))),
    }

def inductive_terms_expand_res_s (expand : Surface -> Result String Surface)
    (ind : InductiveS) : Result String InductiveS :=
    result_bind (params_terms_expand_res_s expand ind.params) (fn (params2 : List ParamS) =>
        result_bind (expand ind.typ) (fn (typ2 : Surface) =>
            result_bind (induct_constructors_terms_expand_res_s expand ind.constructors)
            (fn (ctors2 : List InductConstructorS) =>
                Result.ok (InductiveS.mk ind.name params2 typ2 ctors2 ind.attrs ind.vis))))

def struct_terms_expand_res_s (expand : Surface -> Result String Surface) (s : StructS) : Result String StructS :=
    result_bind (struct_fields_terms_expand_res_s expand s.fields) (fn (fields2 : List StructFieldS) =>
        Result.ok (StructS.mk s.name fields2 s.attrs s.vis))

def class_terms_expand_res_s (expand : Surface -> Result String Surface) (cls : ClassS) : Result String ClassS :=
    result_bind (params_terms_expand_res_s expand cls.params) (fn (params2 : List ParamS) =>
        result_bind (class_defs_terms_expand_res_s expand cls.methods) (fn (methods2 : List ClassDefS) =>
            Result.ok (ClassS.mk cls.name params2 cls.constraints methods2 cls.vis cls.sort cls.determined)))

def instance_terms_expand_res_s (expand : Surface -> Result String Surface)
    (ins : InstanceS) : Result String InstanceS :=
    result_bind (terms_expand_res_s expand ins.args) (fn (args2 : List Surface) =>
        result_bind (params_terms_expand_res_s expand ins.implicit_params) (fn (params2 : List ParamS) =>
            result_bind (defs_terms_expand_res_s expand ins.defs) (fn (defs2 : List DefS) =>
                Result.ok (InstanceS.mk ins.name ins.cls ins.constraints args2 ins.vis params2 defs2))))

#[partial]
def expand_decl_terms_res_s (expand : Surface -> Result String Surface) (d : DeclS) : Result String DeclS :=
    match d {
        DeclS.def_ds d_val =>
            result_bind (def_terms_expand_res_s expand d_val) (fn (d2 : DefS) => Result.ok (DeclS.def_ds d2)),
        DeclS.inductive_ds ind =>
            result_bind (inductive_terms_expand_res_s expand ind)
                (fn (ind2 : InductiveS) => Result.ok (DeclS.inductive_ds ind2)),
        DeclS.struct_ds s =>
            result_bind (struct_terms_expand_res_s expand s) (fn (s2 : StructS) => Result.ok (DeclS.struct_ds s2)),
        DeclS.class_ds cls =>
            result_bind (class_terms_expand_res_s expand cls) (fn (cls2 : ClassS) => Result.ok (DeclS.class_ds cls2)),
        DeclS.instance_ds ins =>
            result_bind (instance_terms_expand_res_s expand ins)
                (fn (ins2 : InstanceS) => Result.ok (DeclS.instance_ds ins2)),
        DeclS.scoped_open_ds path filter inner =>
            result_bind (expand_decl_terms_res_s expand inner) (fn (inner2 : DeclS) =>
                Result.ok (DeclS.scoped_open_ds path filter inner2)),
        DeclS.infix_ds op path vis => Result.ok (DeclS.infix_ds op path vis),
        DeclS.use_ds path filter public => Result.ok (DeclS.use_ds path filter public),
        DeclS.open_ds path filter => Result.ok (DeclS.open_ds path filter),
        DeclS.def_macro_ds d_val => Result.ok (DeclS.def_macro_ds d_val),
        DeclS.decl_gen_ds name params gen_decls attrs => Result.ok (DeclS.decl_gen_ds name params gen_decls attrs),
        DeclS.macro_call_ds name args => Result.ok (DeclS.macro_call_ds name args),
        DeclS.mote_ds attr => Result.ok (DeclS.mote_ds attr),
    }

#[partial]
pub def expand_decls_terms_res_s (expand : Surface -> Result String Surface)
    (decl_list : List DeclS) : Result String (List DeclS) :=
    match decl_list {
        List.empty => Result.ok List.empty,
        List.cons d rest =>
            result_bind (expand_decl_terms_res_s expand d) (fn (d2 : DeclS) =>
                result_bind (expand_decls_terms_res_s expand rest) (fn (rest2 : List DeclS) =>
                    Result.ok (List.cons d2 rest2))),
    }

/// `decls_have_live_term_call`'s surface twin.
pub def decls_have_live_term_call_s (lookup : Identifier -> Option Surface) (decl_list : List DeclS) : Bool :=
    match expand_decls_terms_res_s (surface_scan_live_call lookup) decl_list {
        Result.ok _ => false,
        Result.err _ => true,
    }

// ─── Tests ───────────────────────────────────────────────────────────
//
// Hand-built `Decl` lists — same convention as the rest of this
// effort's `lang/typecheck/*.mo` tests, no pipeline wiring.

#[partial]
def term_type_level (t : Term) : I64 :=
    match t {
        // A sort with an unresolved level (a `var`, or a `succ`/`max` over
        // one) has no I64 to report, so it answers the free-variable
        // sentinel rather than a guessed level.
        Term.sort l => match level_const l {
            Option.some n => n,
            Option.none => sentinel,
        },
        // A private test-canary helper: decodes a `Term.sort N` canary
        // value after it has run through the transformation under test.
        // Any other shape has no level to report either, so it is the
        // same "nothing to report" sentinel, not a guess.
        _ => sentinel,
    }

def empty_constraints : List TypeConstraint := List.empty
def dummy_path : NamePath := NamePath.mk (List.cons (Identifier.id "dummy") List.empty)

#[test]
def test_expand_decls_retains_term_macro_definitions : Bool :=
    // `defmacro double x := x` on its own -- folded into the registry but
    // RETAINED in the output. A term macro declared here may be invoked
    // from a different, later-loaded module, and the whole-graph pass
    // needs the definition to still be in this module's `decl_list`. The
    // Rust reference keeps `Decl::DefMacro` in its output too.
    let double_name : NamePath := NamePath.mk (List.cons (Identifier.id "double") List.empty) in
    let body : Term := Term.lam binder_anon Term.hole (Term.var 0 DebugName.unnamed) in
    let macro_def : Decl := Decl.def_macro_d (Def.mk double_name Term.hole body empty_constraints empty_attrs Visibility.package_private List.empty) in
    match expand_decls (List.cons macro_def List.empty) {
        List.cons only rest =>
            (match rest { List.empty => true, List.cons _ _ => false }) &&
            match only { Decl.def_macro_d _ => true, _ => false },
        List.empty => false,
    }

#[test]
def test_expand_decls_expands_term_position_macro_call_inside_a_def : Bool :=
    // `defmacro double x := x` + `def y : Hole := double! 9` -- the
    // ordinary def's own `term` field gets its macro call resolved, and
    // the macro DEFINITION is retained ahead of it (see
    // `test_expand_decls_retains_term_macro_definitions`).
    let double_name : NamePath := NamePath.mk (List.cons (Identifier.id "double") List.empty) in
    let body : Term := Term.lam binder_anon Term.hole (Term.var 0 DebugName.unnamed) in
    let macro_def : Decl := Decl.def_macro_d (Def.mk double_name Term.hole body empty_constraints empty_attrs Visibility.package_private List.empty) in
    let call : Term := Term.app (Term.var_macro (0 - 1) (DebugName.named (Identifier.id "double"))) (Term.sort (SortLevel.concrete 9)) in
    let y_def : Decl := Decl.def_d (Def.mk dummy_path Term.hole call empty_constraints empty_attrs Visibility.package_private List.empty) in
    match expand_decls (List.cons macro_def (List.cons y_def List.empty)) {
        List.cons first rest =>
            (match first { Decl.def_macro_d _ => true, _ => false }) &&
            match rest {
                List.cons second rest2 =>
                    (match rest2 { List.empty => true, List.cons _ _ => false }) &&
                    match second {
                        Decl.def_d d_val =>
                            match d_val { Def.mk {term, ..} => I64.beq (term_type_level term) 9 },
                        _ => false,
                    },
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_expand_decls_resolves_std_derive_shape_end_to_end : Bool :=
    // The real `std/derive.mo` shape, both decl_list together:
    // `defmacro derive_lens T := decls { reflect_type_info! T
    // derive_lens_meta }` followed by `derive_lens! Point` --
    // expands `derive_lens! Point` to the template's own
    // `reflect_type_info!` call with `T` substituted by `Point`. Unlike
    // before the cross-module decl-gen fix, the `decl_gen_d` DEFINITION
    // itself now SURVIVES this per-file pass (it may be invoked only
    // from a different, later-loaded file -- see `expand_decls_go`'s
    // own doc comment on the `decl_gen_d` arm) -- so the output is TWO
    // decls: the still-present template, then the resolved
    // `reflect_type_info!` call. Only the original `macro_call_d
    // "derive_lens"` invocation itself is gone, consumed into its
    // expansion.
    let lens_name : NamePath := NamePath.mk (List.cons (Identifier.id "derive_lens") List.empty) in
    let t_param : Param := Param.mk (Identifier.id "T") Term.hole Multiplicity.many Option.none List.empty in
    let named_t : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "T")) in
    let meta_ref : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "derive_lens_meta")) in
    let template_decls : List Decl :=
        List.cons (Decl.macro_call_d (Identifier.id "reflect_type_info") (List.cons named_t (List.cons meta_ref List.empty))) List.empty in
    let gen_def : Decl := Decl.decl_gen_d lens_name (List.cons t_param List.empty) template_decls List.empty in
    let point_ref : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "Point")) in
    let invocation : Decl := Decl.macro_call_d (Identifier.id "derive_lens") (List.cons point_ref List.empty) in
    match expand_decls (List.cons gen_def (List.cons invocation List.empty)) {
        List.cons first_decl rest =>
            (match first_decl {
                Decl.decl_gen_d name _ _ _ =>
                    match name_path_last name {
                        Option.some id => id_eq id (Identifier.id "derive_lens"),
                        Option.none => false,
                    },
                _ => false,
            }) &&
            match rest {
                List.cons only_decl rest2 =>
                    (match rest2 { List.empty => true, List.cons _ _ => false }) &&
                    match only_decl {
                        Decl.macro_call_d call_name args =>
                            id_eq call_name (Identifier.id "reflect_type_info") &&
                            match args {
                                List.cons a1 rest_args =>
                                    (match a1 { Term.var _ dbg => match dbg { DebugName.named id => id_eq id (Identifier.id "Point"), DebugName.unnamed => false }, _ => false }) &&
                                    match rest_args {
                                        List.cons a2 _ =>
                                            match a2 { Term.var _ dbg => match dbg { DebugName.named id => id_eq id (Identifier.id "derive_lens_meta"), DebugName.unnamed => false }, _ => false },
                                        List.empty => false,
                                    },
                                List.empty => false,
                            },
                        _ => false,
                    },
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_expand_decls_leaves_unregistered_macro_call_unresolved : Bool :=
    // An unregistered decl-position macro call -- NOT an error,
    // passed through unresolved (mirrors expand_term's own rule).
    let call : Decl := Decl.macro_call_d (Identifier.id "totally_unknown") List.empty in
    match expand_decls (List.cons call List.empty) {
        List.cons only_decl rest =>
            (match rest { List.empty => true, List.cons _ _ => false }) &&
            match only_decl { Decl.macro_call_d name _ => id_eq name (Identifier.id "totally_unknown"), _ => false },
        List.empty => false,
    }

#[test]
def test_expand_decls_arity_mismatch_leaves_call_unresolved : Bool :=
    // `decl_gen_d` now survives its own file's `expand_decls` pass
    // (see the `decl_gen_d` arm's own doc comment) -- so the output is
    // TWO decls: the still-present template, then the still-unresolved
    // (arity-mismatched) `macro_call_d`.
    let gen_name : NamePath := NamePath.mk (List.cons (Identifier.id "needs_one") List.empty) in
    let one_param : Param := Param.mk (Identifier.id "T") Term.hole Multiplicity.many Option.none List.empty in
    let gen_def : Decl := Decl.decl_gen_d gen_name (List.cons one_param List.empty) List.empty List.empty in
    let no_args : List Term := List.empty in
    let invocation : Decl := Decl.macro_call_d (Identifier.id "needs_one") no_args in
    match expand_decls (List.cons gen_def (List.cons invocation List.empty)) {
        List.cons first_decl rest =>
            (match first_decl { Decl.decl_gen_d _ _ _ _ => true, _ => false }) &&
            match rest {
                List.cons only_decl rest2 =>
                    (match rest2 { List.empty => true, List.cons _ _ => false }) &&
                    match only_decl { Decl.macro_call_d name _ => id_eq name (Identifier.id "needs_one"), _ => false },
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_expand_decls_ordinary_decl_with_no_macros_is_unchanged : Bool :=
    let ordinary : Decl := Decl.def_d (Def.mk dummy_path Term.hole (Term.sort (SortLevel.concrete 4)) empty_constraints empty_attrs Visibility.package_private List.empty) in
    match expand_decls (List.cons ordinary List.empty) {
        List.cons only_decl rest =>
            (match rest { List.empty => true, List.cons _ _ => false }) &&
            match only_decl {
                Decl.def_d d_val => match d_val { Def.mk {term, ..} => I64.beq (term_type_level term) 4 },
                _ => false,
            },
        List.empty => false,
    }

// ─── Attribute → macro bridge ───────────────────────────────────────

/// The `derive_*! <T>` template shape `std/derive.mo` really has, minus
/// the other three: one param `T`, one `reflect_type_info! T <meta>`
/// call. `meta` is named after the macro so `bridge_call_arg_name`'s own
/// assertions can also tell the templates apart by their meta-def.
def bridge_template (macro_name : String) : Decl :=
    let t_param : Param := Param.mk (Identifier.id "T") Term.hole Multiplicity.many Option.none List.empty in
    let own_name : NamePath := NamePath.mk (List.cons (Identifier.id macro_name) List.empty) in
    let meta_name : String := String.concat macro_name "_meta" in
    let body : Decl :=
        Decl.macro_call_d (Identifier.id "reflect_type_info")
            (List.cons (derive_name_ref (Identifier.id "T")) (List.cons (derive_name_ref (Identifier.id meta_name)) List.empty)) in
    Decl.decl_gen_d own_name (List.cons t_param List.empty) (List.cons body List.empty) List.empty

/// `bridge_template`, plus the `#[derive_handler <Target> ...]`
/// registration that lets the bridge resolve any of `targets` to this
/// macro — the shape `std/derive.mo`'s and `clap/args.mo`'s own
/// `defmacro`s now really carry.
def bridge_registered_template (macro_name : String) (targets : List Identifier) : Decl :=
    let t : Decl := bridge_template macro_name in
    match t {
        Decl.decl_gen_d name params decl_list _ =>
            Decl.decl_gen_d name params decl_list (List.cons (Attribute.mk (Identifier.id "derive_handler") (attr_args_of_targets targets)) List.empty),
        _ => t,
    }

/// `Identifier` args -> the `AttrArg.ident` form `Attribute.mk` takes.
#[partial]
def attr_args_of_targets (targets : List Identifier) : List AttrArg :=
    match targets {
        List.empty => List.empty,
        List.cons t rest => List.cons (AttrArg.ident t) (attr_args_of_targets rest),
    }

/// `#[derive BEq BOrd]` -- the bare-word form (one attribute, two
/// positional ident args), the form `examples/derive.mo` writes.
def bridge_derive_attr : Attribute :=
    Attribute.mk (Identifier.id "derive")
        (List.cons (AttrArg.ident (Identifier.id "BEq")) (List.cons (AttrArg.ident (Identifier.id "BOrd")) List.empty))

/// `#[derive [Debug, Lens]]` -- the bracketed-group form, which
/// `attr_arg_parser` also accepts (the reference accepts both).
def bridge_derive_group_attr : Attribute :=
    Attribute.mk (Identifier.id "derive")
        (List.cons (AttrArg.group
            (List.cons (AttrArg.ident (Identifier.id "Debug")) (List.cons (AttrArg.ident (Identifier.id "Lens")) List.empty)))
            List.empty)

def bridge_struct (attrs : List Attribute) : Decl :=
    let fld : StructField := StructField.mk (Identifier.id "x") (Term.sort (SortLevel.concrete 0)) Option.none Multiplicity.many in
    Decl.struct_d (Struct.mk (Identifier.id "Point") (List.cons fld List.empty) attrs Visibility.package_private)

/// The type-name argument of a bridge result's first generated call —
/// what `lang/module.mo`'s `term_free_var_name` reads back out to name
/// the reflected type.
#[partial]
def bridge_call_arg_name (ds : List Decl) : Option String :=
    match ds {
        List.empty => Option.none,
        List.cons d _ =>
            match d {
                Decl.macro_call_d _ args =>
                    match args {
                        List.cons a _ =>
                            match a {
                                Term.var _ dbg =>
                                    match dbg {
                                        DebugName.named id => Option.some (show_identifier id),
                                        DebugName.unnamed => Option.none,
                                    },
                                _ => Option.none,
                            },
                        List.empty => Option.none,
                    },
                _ => Option.none,
            },
    }

/// The meta-def name a bridge result's own generated `reflect_type_info!`
/// call names — the second argument, i.e. which of the four `derive_*`
/// macros actually produced it.
#[partial]
def bridge_call_meta_name (d : Decl) : Option String :=
    match d {
        Decl.macro_call_d name args =>
            if id_eq name (Identifier.id "reflect_type_info") then
                match args {
                    List.cons _ rest =>
                        match rest {
                            List.cons m _ =>
                                match m {
                                    Term.var _ dbg =>
                                        match dbg {
                                            DebugName.named id => Option.some (show_identifier id),
                                            DebugName.unnamed => Option.none,
                                        },
                                    _ => Option.none,
                                },
                            List.empty => Option.none,
                        },
                    List.empty => Option.none,
                }
            else Option.none,
        _ => Option.none,
    }

#[test]
def test_derive_handler_registration_builds_target_entries : Bool :=
    // `build_decl_gen_registry` reads `#[derive_handler ...]` off
    // `decl_gen_d`'s attrs (previously dropped) into the entry's own
    // `targets` — one attr may register several targets, and an
    // unattributed template registers none.
    let registered : Decl := bridge_registered_template "derive_focus" (List.cons (Identifier.id "Focus") (List.cons (Identifier.id "Focus2") List.empty)) in
    let plain : Decl := bridge_template "derive_lens" in
    match build_decl_gen_registry (List.cons registered (List.cons plain List.empty)) {
        List.cons first rest =>
            (match first {
                DeclGenEntry.dg_entry name _ _ targets =>
                    (match name_path_last (NamePath.mk (List.cons name List.empty)) { Option.some id => id_eq id (Identifier.id "derive_focus"), Option.none => false }) &&
                    I64.beq (List.length targets) 2 &&
                    (match targets {
                        List.cons t1 _ => id_eq t1 (Identifier.id "Focus"),
                        List.empty => false,
                    }),
                _ => false,
            }) &&
            match rest {
                List.cons second _ =>
                    match second {
                        DeclGenEntry.dg_entry _ _ _ targets => I64.beq (List.length targets) 0,
                        _ => false,
                    },
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_derive_handler_for_target_resolves_registered_macro : Bool :=
    // `#[derive Focus]` resolves to the REGISTERING macro's own name —
    // including a novel target no compiler change would ever have
    // known about, and the bracketed registration form.
    let reg : List DeclGenEntry := build_decl_gen_registry
        (List.cons (bridge_registered_template "derive_focus" (List.cons (Identifier.id "Focus") List.empty))
            (List.cons (bridge_registered_template "derive_cli" (List.cons (Identifier.id "Cli") List.empty)) List.empty)) in
    (match derive_handler_for_target reg (Identifier.id "Focus") { Option.some m => id_eq m (Identifier.id "derive_focus"), Option.none => false }) &&
    (match derive_handler_for_target reg (Identifier.id "Cli") { Option.some m => id_eq m (Identifier.id "derive_cli"), Option.none => false }) &&
    // Unregistered (incl. the pre-registry hardcoded spellings with no
    // registration behind them) resolves to nothing.
    (match derive_handler_for_target reg (Identifier.id "BEq") { Option.some _ => false, Option.none => true }) &&
    (match derive_handler_for_target List.empty (Identifier.id "Lens") { Option.some _ => false, Option.none => true })

#[test]
def test_derive_handler_regs_of_decls_tags_module : Bool :=
    // The duplicate-validation walk's per-module step: a module's own
    // decls -> one `DeriveHandlerReg` per registered target, each tagged
    // with the macro's name and the module's path. Unregistered
    // templates contribute nothing.
    let mp : ModulePath := ModulePath.mk (List.cons (Identifier.id "clap") List.empty) in
    let decls : List Decl :=
        List.cons (bridge_registered_template "derive_cli" (List.cons (Identifier.id "Cli") List.empty))
            (List.cons (bridge_template "derive_lens") List.empty) in
    match derive_handler_regs_of_decls mp decls {
        List.cons only rest =>
            (match rest { List.empty => true, List.cons _ _ => false }) &&
            (id_eq only.dr_target (Identifier.id "Cli")) &&
            (id_eq only.dr_macro (Identifier.id "derive_cli")) &&
            (String.beq (show_module_path only.dr_module) "clap"),
        List.empty => false,
    }

#[test]
def test_find_duplicate_derive_target_reports_both_sites : Bool :=
    // Two sites claiming the same target -> the earlier registration
    // first, the offender second (their targets match, their macros
    // differ). Distinct targets and empty input both resolve to none --
    // and the SAME macro registering the same target twice (a repeated
    // target within one attribute, or the same file loaded under two
    // module paths) is idempotent, not a conflict.
    let mp_a : ModulePath := ModulePath.mk (List.cons (Identifier.id "std") List.empty) in
    let mp_b : ModulePath := ModulePath.mk (List.cons (Identifier.id "clap") List.empty) in
    let lens_a : List DeriveHandlerReg := derive_handler_regs_of_decls mp_a (List.cons (bridge_registered_template "derive_lens" (List.cons (Identifier.id "Lens") List.empty)) List.empty) in
    let lens_b : List DeriveHandlerReg := derive_handler_regs_of_decls mp_b (List.cons (bridge_registered_template "my_lens" (List.cons (Identifier.id "Lens") List.empty)) List.empty) in
    let lens_b_same_macro : List DeriveHandlerReg := derive_handler_regs_of_decls mp_b (List.cons (bridge_registered_template "derive_lens" (List.cons (Identifier.id "Lens") List.empty)) List.empty) in
    let cli_b : List DeriveHandlerReg := derive_handler_regs_of_decls mp_b (List.cons (bridge_registered_template "derive_cli" (List.cons (Identifier.id "Cli") List.empty)) List.empty) in
    let dup_in_one_attr : List DeriveHandlerReg :=
        derive_handler_regs_of_decls mp_a (List.cons (bridge_registered_template "derive_lens" (List.cons (Identifier.id "Lens") (List.cons (Identifier.id "Lens") List.empty))) List.empty) in
    (match find_duplicate_derive_target (List.append lens_a (List.append lens_b cli_b)) {
        Option.some dup =>
            match dup {
                Pair.pair first second =>
                    (id_eq first.dr_target (Identifier.id "Lens")) &&
                    (id_eq first.dr_macro (Identifier.id "derive_lens")) &&
                    (String.beq (show_module_path first.dr_module) "std") &&
                    (id_eq second.dr_macro (Identifier.id "my_lens")) &&
                    (String.beq (show_module_path second.dr_module) "clap"),
            },
        Option.none => false,
    }) &&
    (match find_duplicate_derive_target (List.append lens_a cli_b) { Option.some _ => false, Option.none => true }) &&
    (match find_duplicate_derive_target List.empty { Option.some _ => false, Option.none => true }) &&
    (match find_duplicate_derive_target dup_in_one_attr { Option.some _ => false, Option.none => true }) &&
    (match find_duplicate_derive_target (List.append lens_a lens_b_same_macro) { Option.some _ => false, Option.none => true })

#[test]
def test_derive_bridge_bare_word_form_generates_one_call_per_target : Bool :=
    // `#[derive BEq BOrd] struct Point {...}` with both macros
    // registered (via `#[derive_handler ...]`) in the registry -> two
    // generated decls, each a `reflect_type_info!` call naming `Point`,
    // in attribute order.
    let a : Decl := bridge_registered_template "derive_beq" (List.cons (Identifier.id "BEq") List.empty) in
    let b : Decl := bridge_registered_template "derive_bord" (List.cons (Identifier.id "BOrd") List.empty) in
    let registry : List DeclGenEntry := build_decl_gen_registry (List.cons a (List.cons b List.empty)) in
    let generated : List Decl := derive_bridge_decls registry (bridge_struct (List.cons bridge_derive_attr List.empty)) in
    I64.beq (List.length generated) 2 &&
    match bridge_call_arg_name generated {
        Option.some n => String.beq n "Point",
        Option.none => false,
    } &&
    match generated {
        List.cons first rest =>
            (match bridge_call_meta_name first { Option.some m => String.beq m "derive_beq_meta", Option.none => false }) &&
            match rest {
                List.cons second _ =>
                    match bridge_call_meta_name second { Option.some m => String.beq m "derive_bord_meta", Option.none => false },
                List.empty => false,
            },
        List.empty => false,
    }

#[test]
def test_derive_bridge_group_form_flattens : Bool :=
    // `#[derive [Debug, Lens]]` -- one `AttrArg.group` of two idents,
    // same two generated decls as the bare-word form.
    let a : Decl := bridge_registered_template "derive_debug" (List.cons (Identifier.id "Debug") List.empty) in
    let b : Decl := bridge_registered_template "derive_lens" (List.cons (Identifier.id "Lens") List.empty) in
    let registry : List DeclGenEntry := build_decl_gen_registry (List.cons a (List.cons b List.empty)) in
    let generated : List Decl := derive_bridge_decls registry (bridge_struct (List.cons bridge_derive_group_attr List.empty)) in
    I64.beq (List.length generated) 2 &&
    match generated {
        List.cons first _ =>
            match bridge_call_meta_name first { Option.some m => String.beq m "derive_debug_meta", Option.none => false },
        List.empty => false,
    }

#[test]
def test_derive_bridge_derive_cli_via_registered_target : Bool :=
    // The old `#[derive_cli]` special case is gone; clap's
    // `#[derive_handler Cli]` registration carries `#[derive Cli]`
    // through the same table as every other target.
    let tmpl : Decl := bridge_registered_template "derive_cli" (List.cons (Identifier.id "Cli") List.empty) in
    let registry : List DeclGenEntry := build_decl_gen_registry (List.cons tmpl List.empty) in
    let attr : Attribute := Attribute.mk (Identifier.id "derive") (List.cons (AttrArg.ident (Identifier.id "Cli")) List.empty) in
    let generated : List Decl := derive_bridge_decls registry (bridge_struct (List.cons attr List.empty)) in
    I64.beq (List.length generated) 1 &&
    match bridge_call_arg_name generated { Option.some n => String.beq n "Point", Option.none => false }

#[test]
def test_derive_bridge_ignores_unregistered_and_unknown : Bool :=
    // Two independent "generates nothing" cases: a target no macro
    // registered (`Clone`), and a real target whose registering macro
    // this graph does not have (`BEq` with only an UNregistered
    // template -- `build_decl_gen_registry` gives it no targets, so the
    // bridge cannot know `BEq` means it). The second is why
    // `decl_derive_expands` is registry-dependent -- an unexpandable
    // attribute must not count as a graph change.
    let clone_attr : Attribute := Attribute.mk (Identifier.id "derive") (List.cons (AttrArg.ident (Identifier.id "Clone")) List.empty) in
    let clone_decl : Decl := bridge_struct (List.cons clone_attr List.empty) in
    let beq_decl : Decl := bridge_struct (List.cons bridge_derive_attr List.empty) in
    let tmpl : Decl := bridge_registered_template "derive_beq" (List.cons (Identifier.id "BEq") List.empty) in
    let with_beq : List DeclGenEntry := build_decl_gen_registry (List.cons tmpl List.empty) in
    I64.beq (List.length (derive_bridge_decls with_beq clone_decl)) 0 &&
    I64.beq (List.length (derive_bridge_decls List.empty beq_decl)) 0 &&
    not (decl_derive_expands List.empty beq_decl) &&
    decl_derive_expands with_beq beq_decl

#[test]
def test_derive_bridge_ignores_unattributed_and_non_type_decls : Bool :=
    // The common case by a wide margin: an ordinary undecorated struct,
    // and an attributed `def` (whose attrs are `#[test]`/`#[arg]`-class,
    // not type-level) both generate nothing.
    let plain : Decl := bridge_struct List.empty in
    let d : Decl := Decl.def_d (Def.mk dummy_path Term.hole (Term.sort (SortLevel.concrete 1)) empty_constraints [bridge_derive_attr] Visibility.package_private List.empty) in
    I64.beq (List.length (derive_bridge_decls List.empty plain)) 0 &&
    I64.beq (List.length (derive_bridge_decls List.empty d)) 0 &&
    not (has_derive_expansion List.empty (List.cons plain (List.cons d List.empty)))

#[test]
def test_decl_type_attrs_reads_struct_and_inductive_only : Bool :=
    // The two decl shapes the reference's `Decl::Type` arm covers --
    // and note the self-hosted split: a `struct` is its OWN variant here
    // (`Struct`'s own `attrs` slot is what `#[derive ...] struct` needs
    // on top of the `Inductive` one that `#[derive Cli] type` uses).
    let attr : Attribute := Attribute.mk (Identifier.id "derive") (List.cons (AttrArg.ident (Identifier.id "Cli")) List.empty) in
    let struct_decl : Decl := bridge_struct (List.cons attr List.empty) in
    let ind : Inductive := Inductive.mk (NamePath.mk (List.cons (Identifier.id "Cmd") List.empty)) List.empty Term.hole List.empty (List.cons attr List.empty) Visibility.package_private in
    let def_decl : Decl := Decl.def_d (Def.mk dummy_path Term.hole (Term.sort (SortLevel.concrete 1)) empty_constraints List.empty Visibility.package_private List.empty) in
    I64.beq (List.length (decl_type_attrs struct_decl)) 1 &&
    I64.beq (List.length (decl_type_attrs (Decl.inductive_d ind))) 1 &&
    I64.beq (List.length (decl_type_attrs def_decl)) 0 &&
    // `decl_derive_macro_names` needs the registration on the other
    // side too: with `Cli` registered, both attributed types ask for
    // exactly that macro.
    (let reg : List DeclGenEntry := build_decl_gen_registry (List.cons (bridge_registered_template "derive_cli" (List.cons (Identifier.id "Cli") List.empty)) List.empty) in
        I64.beq (List.length (decl_derive_macro_names reg (Decl.inductive_d ind))) 1 &&
        I64.beq (List.length (decl_derive_macro_names reg struct_decl)) 1)

// ── The `Surface` pass ──

#[partial]
def surface_level_of_mq (s : Surface) : I64 :=
    match s {
        Surface.sort l => match level_const l { Option.some n => n, Option.none => sentinel },
        _ => sentinel,
    }

/// A decl-gen template is RETAINED and its call expands in place: one
/// template + one expanded decl, with the param substituted into the
/// template's nested call args. The count is the pin -- expansion is the
/// one count-changing pass.
#[test]
def test_expand_decls_s_retains_the_template_and_expands_the_call : Bool :=
    let t_param : ParamS := ParamS.mk (Identifier.id "T") Surface.hole Multiplicity.many Option.none List.empty in
    let named_t : Surface := Surface.var (0 - 1) (DebugName.named (Identifier.id "T")) in
    let template : List DeclS := [DeclS.macro_call_ds (Identifier.id "combine") [named_t]] in
    let decls : List DeclS := [
        DeclS.decl_gen_ds (NamePath.mk [Identifier.id "make"]) [t_param] template List.empty,
        DeclS.macro_call_ds (Identifier.id "make") [Surface.sort (SortLevel.concrete 7)],
    ] in
    // Exactly two decls: the retained template and the expansion. The
    // shape below enforces the count (one element, then empty).
    match (expand_decls_s decls) {
        List.cons first rest =>
            (match first {
                DeclS.decl_gen_ds gen_name gen_params gen_decls gen_attrs => true,
                _ => false,
            }) &&
            match rest {
                List.cons second more =>
                    match more {
                        List.empty =>
                            match second {
                                DeclS.macro_call_ds call_name args =>
                                    match args {
                                        List.cons a rest_args =>
                                            match rest_args {
                                                List.empty => I64.beq (surface_level_of_mq a) 7,
                                                List.cons _ _ => false,
                                            },
                                        List.empty => false,
                                    },
                                _ => false,
                            },
                        List.cons _ _ => false,
                    },
                List.empty => false,
            },
        List.empty => false,
    }
