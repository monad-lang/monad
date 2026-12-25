/// Stage 0c on the surface tree: give every source declaration its
/// module-qualified name, and re-point every reference at the module that
/// owns it.
///
/// This is the S5.1 twin of `codegen/qualify.mo`. The pre-check chain has
/// to run on the SURFACE tree (promotion reads an instance's module from
/// its qualified name, and qualification must therefore precede it), and
/// there is no `Term -> Surface` inverse, so the pass is ported rather
/// than reached through an embed. The legacy entry stays in codegen until
/// S5.7 flips `ModuleInfo`; this module is the machinery that flip uses.
///
/// The rules are identical to the legacy pass, and deliberately so:
///
///   1. a module declares the name            -> that module owns it
///   2. an explicit `use`/`open X {name}`      -> `X`
///   3. exactly one module declares it         -> that module
///   4. otherwise                              -> an error naming the
///      candidates
///
/// A name exactly one module declares is rewritten through one global
/// table; only genuinely ambiguous names need per-module work, and only a
/// module that REFERENCES an unresolvable one is an error.
///
/// Diagnostics are rendered strings, matching `codegen`'s
/// `CodegenDiagnostic.render` byte for byte (`qualify_tests.mo` pins the
/// two entries against each other). The entry is pure: the legacy one is
/// `IO` only because it carries `Bench` timing.
use std::path {Path}
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}
use std::map {HashMap}
use std::list {List.intercalate}
use lang::types {
    DebugName, FieldPattern, FieldPatternEntry, Identifier, ModulePath,
    NamePath, binder_is_explicit, binder_name, module_path_to_string_colon,
    qn_of, qualified_symbol_name, show_identifier, show_module_path, show_name_path, union_ids,
}
use lib::surface {
    ClassS, DeclS, DefS, InductConstructorS, InductiveS, InstanceS, SCon, SMatchCase,
    SStructLitField, StructS, Surface,
}
use lang::scope {
    OpenAlias, alias_map_empty, alias_map_insert, alias_map_lookup,
    collect_open_aliases_s, decl_def_name_s, modpath_eq, modpath_of,
    resolve_open_alias_decls_s, str_list_contains,
}

/// One module as the entry sees it: its identity, its file (for the
/// same-file dedup the loader forces on us) and its surface declarations.
pub struct QualifyModule {
    path : ModulePath,
    file_path : Path,
    decls : List DeclS,
}

def bare_npath (name : String) : NamePath :=
    NamePath.mk (List.cons (Identifier.id name) List.empty)

// --- Names -------------------------------------------------------------

/// The name `n`, declared in module `M`, is emitted under: `M::n`, as one
/// single-segment `NamePath`. `::` and not `.`: a def name may itself
/// contain dots (`def String.beq`) and a module path is dotted too, so a
/// dot separator would not say where one ends and the other begins.
def qualified_def_name (modpath : ModulePath) (n : NamePath) : NamePath :=
    bare_npath (qualified_def_name_str modpath n)

def qualified_def_name_str (modpath : ModulePath) (n : NamePath) : String :=
    qualified_symbol_name (qn_of modpath n)

// --- Ownership ---------------------------------------------------------

#[partial]
def collect_def_owners_s (modules : List QualifyModule)
    (acc : HashMap String (List ModulePath)) : HashMap String (List ModulePath) :=
    match modules {
        List.empty => acc,
        List.cons m rest =>
            collect_def_owners_s rest (collect_def_owners_decls_s m.path m.decls acc),
    }

#[partial]
def collect_def_owners_decls_s (path : ModulePath) (decls : List DeclS)
    (acc : HashMap String (List ModulePath)) : HashMap String (List ModulePath) :=
    match decls {
        List.empty => acc,
        List.cons d rest =>
            collect_def_owners_decls_s path rest (add_def_owner_s (decl_def_name_s d) path acc),
    }

def add_def_owner_s (name : Option NamePath) (path : ModulePath)
    (acc : HashMap String (List ModulePath)) : HashMap String (List ModulePath) :=
    match name {
        Option.none => acc,
        Option.some n =>
            let key := show_name_path n in
            let prev := match str_map_lookup key acc {
                Option.some ps => ps,
                Option.none => List.empty,
            } in
            // Deduplicated by module, not by declaration: a module that
            // declares one name twice must not read here as AMBIGUOUS.
            if modpath_list_contains prev path
            then acc
            else str_map_insert key (List.cons path prev) acc,
    }

#[partial]
def modpath_list_contains (ps : List ModulePath) (p : ModulePath) : Bool := match ps {
    List.empty => false,
    List.cons hd rest => if modpath_eq hd p then true else modpath_list_contains rest p,
}

def owners_for (name : String) (owners_map : HashMap String (List ModulePath)) : List ModulePath :=
    match str_map_lookup name owners_map {
        Option.some ps => ps,
        Option.none => List.empty,
    }

// --- Import paths ------------------------------------------------------

/// The module paths a module imports, in any form. Used only to
/// disambiguate a name several modules declare.
#[partial]
def module_import_paths_s (decls : List DeclS) : List ModulePath := match decls {
    List.empty => List.empty,
    List.cons d rest => List.append (import_paths_of_decl_s d) (module_import_paths_s rest),
}

#[partial]
def import_paths_of_decl_s (d : DeclS) : List ModulePath := match d {
    DeclS.use_ds path _filter _public => List.cons path List.empty,
    DeclS.open_ds path _filter => List.cons (modpath_of path) List.empty,
    DeclS.scoped_open_ds path _filter inner =>
        List.cons (modpath_of path) (import_paths_of_decl_s inner),
    _ => List.empty,
}

#[partial]
def explicit_import_owners_s (own_aliases : List OpenAlias) (name : String)
    (owners : List ModulePath) : List ModulePath :=
    match owners {
        List.empty => List.empty,
        List.cons o rest =>
            let rest_hits := explicit_import_owners_s own_aliases name rest in
            if alias_list_names_s own_aliases name
                (String.concat (show_module_path o) (String.concat "." name))
            then List.cons o rest_hits
            else rest_hits,
    }

#[partial]
def alias_list_names_s (aliases : List OpenAlias) (bare : String) (qualified : String) : Bool :=
    match aliases {
        List.empty => false,
        List.cons a rest =>
            match a {
                { bare_name := b, qualified_name := q } =>
                    if String.beq b bare && String.beq q qualified
                    then true
                    else alias_list_names_s rest bare qualified,
            },
    }

#[partial]
def modpath_list_intersect (a : List ModulePath) (b : List ModulePath) : List ModulePath :=
    match a {
        List.empty => List.empty,
        List.cons hd rest =>
            let rest_hits := modpath_list_intersect rest b in
            if modpath_list_contains b hd then List.cons hd rest_hits else rest_hits,
    }

// --- Owner resolution --------------------------------------------------

def resolve_owner_s (mpath : ModulePath) (own_aliases : List OpenAlias)
    (imports : List ModulePath) (name : String) (owners : List ModulePath)
    : Result String ModulePath :=
    let explicit := explicit_import_owners_s own_aliases name owners in
    if modpath_list_contains owners mpath
    then
        // Declaring a name AND explicitly importing the same name from
        // another declarer is contradictory source; say so rather than
        // silently picking a side.
        match explicit {
            List.empty => Result.ok mpath,
            List.cons e _ =>
                Result.err (render_declared_and_imported_s
                    (module_path_to_string_colon mpath) name (module_path_to_string_colon e)),
        }
    else match explicit {
        List.cons e erest =>
            match erest {
                List.empty => Result.ok e,
                List.cons _ _ => Result.err (ambiguous_owner_msg_s mpath name explicit),
            },
        List.empty =>
            match owners {
                List.cons o orest =>
                    match orest {
                        List.empty => Result.ok o,
                        List.cons _ _ =>
                            let imported := modpath_list_intersect owners imports in
                            match imported {
                                List.cons i irest =>
                                    match irest {
                                        List.empty => Result.ok i,
                                        List.cons _ _ =>
                                            Result.err (ambiguous_owner_msg_s mpath name imported),
                                    },
                                List.empty => Result.err (ambiguous_owner_msg_s mpath name owners),
                            },
                    },
                List.empty => Result.err (render_no_declarer_s name),
            },
    }

pub def ambiguous_owner_msg_s (mpath : ModulePath) (name : String)
    (candidates : List ModulePath) : String :=
    render_ambiguous_owner_s name (module_path_to_string_colon mpath) (join_modpaths candidates)

def join_modpaths (ps : List ModulePath) : String :=
    List.intercalate ", " (List.map module_path_to_string_colon ps)

// The rendered diagnostics, byte-identical to `CodegenDiagnostic.render`
// for the three qualification findings.
def render_declared_and_imported_s (module : String) (name : String)
    (imported_from : String) : String :=
    String.concat "module " (String.concat module
        (String.concat " both declares `" (String.concat name
            (String.concat "` and imports it from " (String.concat imported_from
                " -- drop one, they are not interchangeable")))))

def render_ambiguous_owner_s (name : String) (from : String) (candidates : String) : String :=
    String.concat "`" (String.concat name
        (String.concat "` is referenced from " (String.concat from
            (String.concat " but declared in " (String.concat candidates
                (String.concat " -- add an explicit `use <module> {" (String.concat name "}` to say which")))))))

def render_no_declarer_s (name : String) : String :=
    String.concat "no module declares `" (String.concat name "`")

// --- Declared names ----------------------------------------------------

def all_declared_names_s (modules : List QualifyModule) : List String :=
    all_declared_names_go_s modules str_map_empty

#[partial]
def all_declared_names_go_s (modules : List QualifyModule) (seen : HashMap String Bool)
    : List String :=
    match modules {
        List.empty => List.empty,
        List.cons m rest =>
            match declared_names_in_decls_s m.decls seen {
                Pair.pair here seen2 => List.append here (all_declared_names_go_s rest seen2),
            },
    }

/// Accumulator-passing (and reversed once at the end) for the same reason
/// the legacy pass is: a declaration-per-frame recursion over a large
/// module is both a stack risk and a Boehm slowdown. Declaration order is
/// load-bearing -- it is the order handed to `build_global_rename_map`.
def declared_names_in_decls_s (decls : List DeclS) (seen : HashMap String Bool)
    : Pair (List String) (HashMap String Bool) :=
    match declared_names_in_decls_go_s decls seen List.empty {
        Pair.pair rev seen2 => Pair.pair (List.reverse rev) seen2,
    }

#[partial]
def declared_names_in_decls_go_s (decls : List DeclS) (seen : HashMap String Bool)
    (acc : List String) : Pair (List String) (HashMap String Bool) :=
    match decls {
        List.empty => Pair.pair acc seen,
        List.cons d rest =>
            match decl_def_name_s d {
                Option.none => declared_names_in_decls_go_s rest seen acc,
                Option.some n =>
                    let key := show_name_path n in
                    match str_map_lookup key seen {
                        Option.some _ => declared_names_in_decls_go_s rest seen acc,
                        Option.none =>
                            declared_names_in_decls_go_s rest
                                (str_map_insert key true seen) (List.cons key acc),
                    },
            },
    }

/// `name -> qualified name` for every name exactly ONE module declares.
/// Computed once for the whole program, because the answer cannot differ
/// between modules -- which is also what keeps this pass linear.
#[partial]
def build_global_rename_map_s (names : List String)
    (owners_map : HashMap String (List ModulePath)) (acc : HashMap String String)
    : HashMap String String :=
    match names {
        List.empty => acc,
        List.cons n rest =>
            match owners_for n owners_map {
                List.cons o orest =>
                    match orest {
                        List.empty =>
                            build_global_rename_map_s rest owners_map
                                (alias_map_insert n (qualified_def_name_str o (bare_npath n)) acc),
                        List.cons _ _ => build_global_rename_map_s rest owners_map acc,
                    },
                List.empty => build_global_rename_map_s rest owners_map acc,
            },
    }

/// The names two or more modules declare -- the only ones whose rewrite
/// target depends on which module is doing the referencing. Accumulated
/// reversed, then reversed once to keep declaration order.
def ambiguous_declared_names_s (names : List String)
    (owners_map : HashMap String (List ModulePath)) : List String :=
    List.reverse (ambiguous_declared_names_go_s names owners_map List.empty)

#[partial]
def ambiguous_declared_names_go_s (names : List String)
    (owners_map : HashMap String (List ModulePath)) (acc : List String) : List String :=
    match names {
        List.empty => acc,
        List.cons n rest =>
            match owners_for n owners_map {
                List.cons _ orest =>
                    match orest {
                        List.empty => ambiguous_declared_names_go_s rest owners_map acc,
                        List.cons _ _ => ambiguous_declared_names_go_s rest owners_map (List.cons n acc),
                    },
                List.empty => ambiguous_declared_names_go_s rest owners_map acc,
            },
    }

// --- The rewrite -------------------------------------------------------

#[partial]
def qualify_decl_names_s (mpath : ModulePath) (renames : HashMap String String)
    (decls : List DeclS) : List DeclS := match decls {
    List.empty => List.empty,
    List.cons d rest =>
        List.cons (qualify_one_decl_name_s mpath renames d) (qualify_decl_names_s mpath renames rest),
}

/// Every place a declaration NAMES itself takes the module prefix; every
/// place it NAMES something else is a reference and goes through the
/// rename table (the same table the reference rewriter uses).
def qualify_one_decl_name_s (mpath : ModulePath) (renames : HashMap String String)
    (d : DeclS) : DeclS := match d {
    DeclS.def_ds dd =>
        let q : DefS := { dd with name := qualified_def_name mpath dd.name } in
        DeclS.def_ds q,
    DeclS.inductive_ds ind =>
        let q : InductiveS := { ind with name := qualified_def_name mpath ind.name } in
        DeclS.inductive_ds q,
    DeclS.struct_ds st =>
        let q : StructS :=
            { st with name := Identifier.id
                (qualified_def_name_str mpath (bare_npath (show_identifier st.name))) } in
        DeclS.struct_ds q,
    DeclS.class_ds cls =>
        let q : ClassS :=
            { cls with name := Identifier.id
                (qualified_def_name_str mpath (bare_npath (show_identifier cls.name))) } in
        DeclS.class_ds q,
    // An instance carries the module it was declared in via its own name,
    // so promotion (which runs on the flat list, where module identity is
    // gone) can still qualify the methods and dictionary it mints. `cls`
    // is a REFERENCE to another module's class, hence the rename.
    DeclS.instance_ds ins =>
        let q : InstanceS :=
            { ins with
                name := Identifier.id
                    (qualified_def_name_str mpath (bare_npath (show_identifier ins.name))),
                cls := rename_npath_s renames ins.cls } in
        DeclS.instance_ds q,
    // An `infix (+) := HAdd.add` names its target by SOURCE name and the
    // infix resolver splices that name into call sites AFTER this pass, so
    // the target must be mapped here or the splice names nothing.
    DeclS.infix_ds op path vis => DeclS.infix_ds op (rename_npath_s renames path) vis,
    _ => d,
}

def rename_npath_s (renames : HashMap String String) (p : NamePath) : NamePath :=
    match alias_map_lookup (show_name_path p) renames {
        Option.some q => bare_npath q,
        Option.none => p,
    }

// --- Per-module rename tables -----------------------------------------

#[partial]
def module_rename_map_s (mpath : ModulePath) (own_aliases : List OpenAlias)
    (imports : List ModulePath) (owners_map : HashMap String (List ModulePath))
    (ambig : List String) (acc : HashMap String String) : HashMap String String :=
    match ambig {
        List.empty => acc,
        List.cons n rest =>
            match resolve_owner_s mpath own_aliases imports n (owners_for n owners_map) {
                Result.ok o =>
                    module_rename_map_s mpath own_aliases imports owners_map rest
                        (alias_map_insert n (qualified_def_name_str o (bare_npath n)) acc),
                // Unresolvable here: leave it out of the table rather than
                // guessing; `unresolved_refs_in_module_s` decides whether
                // this module actually cares.
                Result.err _ => module_rename_map_s mpath own_aliases imports owners_map rest acc,
            },
    }

#[partial]
def unresolvable_names_s (mpath : ModulePath) (own_aliases : List OpenAlias)
    (imports : List ModulePath) (owners_map : HashMap String (List ModulePath))
    (ambig : List String) : List String :=
    match ambig {
        List.empty => List.empty,
        List.cons n rest =>
            let tail := unresolvable_names_s mpath own_aliases imports owners_map rest in
            match resolve_owner_s mpath own_aliases imports n (owners_for n owners_map) {
                Result.ok _ => tail,
                Result.err _ => List.cons n tail,
            },
    }

#[partial]
def unresolved_messages_s (mpath : ModulePath) (own_aliases : List OpenAlias)
    (imports : List ModulePath) (owners_map : HashMap String (List ModulePath))
    (unresolved : List String) (referenced : HashMap String Bool) : List String :=
    match unresolved {
        List.empty => List.empty,
        List.cons n rest =>
            let tail := unresolved_messages_s mpath own_aliases imports owners_map rest referenced in
            match str_map_lookup n referenced {
                Option.none => tail,
                Option.some _ =>
                    match resolve_owner_s mpath own_aliases imports n (owners_for n owners_map) {
                        Result.ok _ => tail,
                        Result.err msg => List.cons msg tail,
                    },
            },
    }

/// The ambiguous names this module leaves unresolved AND actually
/// references. Only computed when something was unresolvable, so the
/// common module pays nothing for it.
def unresolved_refs_in_module_s (mpath : ModulePath) (own_aliases : List OpenAlias)
    (imports : List ModulePath) (owners_map : HashMap String (List ModulePath))
    (ambig : List String) (decls : List DeclS) : List String :=
    let unresolved := unresolvable_names_s mpath own_aliases imports owners_map ambig in
    match unresolved {
        List.empty => List.empty,
        List.cons _ _ =>
            let referenced := decls_referenced_names_s decls in
            unresolved_messages_s mpath own_aliases imports owners_map unresolved referenced,
    }

// --- Referenced names (for the error report only) ----------------------

def decls_referenced_names_s (decls : List DeclS) : HashMap String Bool :=
    decls_referenced_names_go_s decls str_map_empty

#[partial]
def decls_referenced_names_go_s (decls : List DeclS)
    (acc : HashMap String Bool) : HashMap String Bool :=
    match decls {
        List.empty => acc,
        List.cons d rest => decls_referenced_names_go_s rest (decl_referenced_names_s d acc),
    }

/// Binder-AWARE, unlike a plain reference walk: a match field named like
/// some module's def must not count as a reference (the legacy pass has
/// the same note; over-collecting once reported an ambiguity that did not
/// exist and failed the whole compile).
#[partial]
def decl_referenced_names_s (d : DeclS) (acc : HashMap String Bool) : HashMap String Bool := match d {
    DeclS.def_ds dd =>
        insert_all_names (identifier_names (surface_free_names List.empty dd.term)) acc,
    DeclS.instance_ds ins => instance_defs_referenced_names_s ins.defs acc,
    DeclS.scoped_open_ds _p _f inner => decl_referenced_names_s inner acc,
    _ => acc,
}

#[partial]
def instance_defs_referenced_names_s (defs : List DefS)
    (acc : HashMap String Bool) : HashMap String Bool :=
    match defs {
        List.empty => acc,
        List.cons d rest =>
            instance_defs_referenced_names_s rest
                (insert_all_names (identifier_names (surface_free_names List.empty d.term)) acc),
    }

#[partial]
pub def identifier_names (ids : List Identifier) : List String := match ids {
    List.empty => List.empty,
    List.cons i rest => List.cons (show_identifier i) (identifier_names rest),
}

#[partial]
def insert_all_names (names : List String) (acc : HashMap String Bool) : HashMap String Bool :=
    match names {
        List.empty => acc,
        List.cons n rest => insert_all_names rest (str_map_insert n true acc),
    }

#[partial]
def ident_member_s (xs : List Identifier) (x : Identifier) : Bool := match xs {
    List.empty => false,
    List.cons hd rest => if ident_beq_s hd x then true else ident_member_s rest x,
}

def ident_beq_s (a : Identifier) (b : Identifier) : Bool :=
    String.beq (show_identifier a) (show_identifier b)

def add_bound_s (bound : List Identifier) (dbg : DebugName) : List Identifier := match dbg {
    DebugName.named id_ => List.cons id_ bound,
    DebugName.unnamed => bound,
}

def free_of_dbg_s (bound : List Identifier) (dbg : DebugName) : List Identifier := match dbg {
    DebugName.named id_ =>
        if ident_member_s bound id_ then List.empty else List.cons id_ List.empty,
    DebugName.unnamed => List.empty,
}

/// `free_names_of_term`'s surface twin: every name a `Surface` term
/// references without binding it first. Used only by the ambiguity error
/// report, but kept binder-aware so it reports exactly what the legacy
/// pass reports.
#[partial]
def surface_free_names (bound : List Identifier) (t : Surface) : List Identifier := match t {
    Surface.var _idx dbg => free_of_dbg_s bound dbg,
    Surface.var_macro _idx dbg => free_of_dbg_s bound dbg,
    Surface.lam b typ body =>
        union_ids (surface_free_names bound typ)
            (surface_free_names (add_bound_s bound (binder_name b)) body),
    // A quantifier binds its own name over its body and an arrow does not.
    Surface.pi b arg ret =>
        if binder_is_explicit b
        then union_ids (surface_free_names bound arg) (surface_free_names bound ret)
        else union_ids (surface_free_names bound arg)
            (surface_free_names (add_bound_s bound (binder_name b)) ret),
    Surface.app fun_ arg_ => union_ids (surface_free_names bound fun_) (surface_free_names bound arg_),
    Surface.lit _ => List.empty,
    Surface.sort _ => List.empty,
    Surface.quote_ inner => surface_free_names bound inner,
    Surface.ctx _loc inner => surface_free_names bound inner,
    Surface.hole => List.empty,
    Surface.match_ value cases =>
        union_ids (surface_free_names bound value) (surface_free_names_cases bound cases),
    Surface.if_ one two three =>
        union_ids (surface_free_names bound one)
            (union_ids (surface_free_names bound two) (surface_free_names bound three)),
    Surface.struct_lit fields type_name =>
        union_ids (surface_free_names_fields bound fields) (surface_free_names_opt bound type_name),
    Surface.struct_update base fields =>
        union_ids (surface_free_names bound base) (surface_free_names_fields bound fields),
    // The constructor's own name is the TAG, not a variable reference.
    Surface.con c =>
        match c {
            SCon.mk { name := _, typ_name := _, num_args := _, args := args } =>
                surface_free_names_opts bound args,
        },
}

#[partial]
def surface_free_names_opts (bound : List Identifier) (args : List (Option Surface))
    : List Identifier := match args {
    List.empty => List.empty,
    List.cons opt_ rest =>
        match opt_ {
            Option.some t => union_ids (surface_free_names bound t) (surface_free_names_opts bound rest),
            Option.none => surface_free_names_opts bound rest,
        },
}

def surface_free_names_opt (bound : List Identifier) (ot : Option Surface) : List Identifier :=
    match ot {
        Option.some t => surface_free_names bound t,
        Option.none => List.empty,
    }

#[partial]
def surface_free_names_fields (bound : List Identifier) (fields : List SStructLitField)
    : List Identifier := match fields {
    List.empty => List.empty,
    List.cons f rest =>
        match f {
            SStructLitField.mk { name := _name, value := value } =>
                union_ids (surface_free_names bound value) (surface_free_names_fields bound rest),
        },
}

/// A case's own `args` (and its field-pattern binders) shadow `bound`
/// inside that case's `body` only, not its siblings.
#[partial]
def surface_free_names_cases (bound : List Identifier) (cases : List SMatchCase)
    : List Identifier := match cases {
    List.empty => List.empty,
    List.cons case_ rest =>
        match case_ {
            SMatchCase.mk { name := _name, args := args, body := body_,
                field_pattern := field_pattern, typ_name := _tn } =>
                let bound2 := add_field_pattern_bound_s (List.append args bound) field_pattern in
                union_ids (surface_free_names bound2 body_)
                    (surface_free_names_cases bound rest),
        },
}

def add_field_pattern_bound_s (bound : List Identifier) (fp : Option FieldPattern)
    : List Identifier := match fp {
    Option.some pat =>
        match pat {
            FieldPattern.mk { fields := fields, rest := _rest } =>
                add_field_pattern_entries_s bound fields,
        },
    Option.none => bound,
}

#[partial]
def add_field_pattern_entries_s (bound : List Identifier) (entries : List FieldPatternEntry)
    : List Identifier := match entries {
    List.empty => bound,
    List.cons e rest =>
        match e {
            FieldPatternEntry.mk { field := _field, binder := binder } =>
                add_field_pattern_entries_s (List.cons binder bound) rest,
        },
}

// --- Same-file dedup ---------------------------------------------------

/// One module per source FILE. The loader can register the same file
/// under more than one module path (`init/string.mo` arrived as both
/// `string` and `init.string`); qualification makes that visible and,
/// left alone, wrong twice over (every `String.*` would look ambiguous,
/// and both copies would compile under different symbols). The longest
/// path wins: it describes where the file lives and does not depend on
/// which importer the loader reached first. A module with no file path
/// (a synthesized driver) is never deduplicated.
def dedup_modules_by_file_s (modules : List QualifyModule) : List QualifyModule :=
    let best := best_path_per_file_s modules str_map_empty in
    keep_canonical_modules_s modules best str_map_empty

#[partial]
def best_path_per_file_s (modules : List QualifyModule)
    (acc : HashMap String String) : HashMap String String :=
    match modules {
        List.empty => acc,
        List.cons m rest =>
            let file := Path.to_string m.file_path in
            if String.beq file ""
            then best_path_per_file_s rest acc
            else
                let candidate := show_module_path m.path in
                let next := match str_map_lookup file acc {
                    Option.none => str_map_insert file candidate acc,
                    Option.some current =>
                        if I64.gt (String.length candidate) (String.length current)
                        then str_map_insert file candidate acc
                        else acc,
                } in
                best_path_per_file_s rest next,
    }

#[partial]
def keep_canonical_modules_s (modules : List QualifyModule) (best : HashMap String String)
    (seen : HashMap String Bool) : List QualifyModule :=
    match modules {
        List.empty => List.empty,
        List.cons m rest =>
            let file := Path.to_string m.file_path in
            if String.beq file ""
            then List.cons m (keep_canonical_modules_s rest best seen)
            else
                let is_best := match str_map_lookup file best {
                    Option.some b => String.beq b (show_module_path m.path),
                    Option.none => true,
                } in
                let already := match str_map_lookup file seen {
                    Option.some _ => true,
                    Option.none => false,
                } in
                if is_best && Bool.not already
                then List.cons m (keep_canonical_modules_s rest best (str_map_insert file true seen))
                else keep_canonical_modules_s rest best seen,
    }

// --- The entry ---------------------------------------------------------

#[partial]
def collect_qualify_errors_s (modules : List QualifyModule)
    (owners_map : HashMap String (List ModulePath)) (ambig : List String) : List String :=
    match modules {
        List.empty => List.empty,
        List.cons m rest =>
            let here := unresolved_refs_in_module_s m.path (collect_open_aliases_s m.decls)
                (module_import_paths_s m.decls) owners_map ambig m.decls in
            List.append here (collect_qualify_errors_s rest owners_map ambig),
    }

#[partial]
def qualify_modules_go_s (modules : List QualifyModule)
    (owners_map : HashMap String (List ModulePath)) (global_map : HashMap String String)
    (ambig : List String) : List QualifyModule :=
    match modules {
        List.empty => List.empty,
        List.cons m rest =>
            List.cons (qualify_one_module_s m owners_map global_map ambig)
                (qualify_modules_go_s rest owners_map global_map ambig),
    }

/// The (constructor, owner-type) name pairs a module's inductive
/// declarations introduce -- what `protect_own_ctors_s` needs and owner
/// collection cannot see (`decl_def_name_s` returns an inductive's TYPE
/// name, never its constructors). Both halves are source spellings.
def own_ctor_names_s (decls : List DeclS) : List (Pair String String) :=
    own_ctor_names_go_s decls List.empty

def own_ctor_names_go_s (decls : List DeclS) (acc : List (Pair String String)) : List (Pair String String) :=
    match decls {
        List.empty => acc,
        List.cons d rest =>
            match d {
                DeclS.inductive_ds ind =>
                    own_ctor_names_go_s rest
                        (own_ctor_names_of_s (show_name_path ind.name) ind.constructors acc),
                _ => own_ctor_names_go_s rest acc,
            },
    }

def own_ctor_names_of_s (type_name : String) (cns : List InductConstructorS)
    (acc : List (Pair String String)) : List (Pair String String) :=
    match cns {
        List.empty => acc,
        List.cons cn rest =>
            own_ctor_names_of_s type_name rest
                (List.cons (Pair.pair (show_name_path cn.name) type_name) acc),
    }

/// The module's own top-level DEF name keys -- the spellings the rename
/// table keys on. A bare reference the module itself defines as a def
/// keeps pointing at that def (owner rule 1), so `protect_own_ctors_s`
/// must not override it with a constructor spelling: weaver.tui_app
/// declares both the `DetailAction.detail_refresh` constructor and a
/// `def detail_refresh`, and its bare `detail_refresh st.store t.id`
/// call means the def.
def own_def_keys_s (decls : List DeclS) : List String :=
    own_def_keys_go_s decls List.empty

def own_def_keys_go_s (decls : List DeclS) (acc : List String) : List String :=
    match decls {
        List.empty => acc,
        List.cons d rest =>
            match d {
                DeclS.def_ds dd => own_def_keys_go_s rest (List.cons (show_name_path dd.name) acc),
                _ => own_def_keys_go_s rest acc,
            },
    }

/// Keep a module's own constructor references on its own constructors.
///
/// Owner collection counts only defs (and type/class names), so the global
/// rename map re-points EVERY bare reference to a singly-owned name --
/// including references that mean a module's OWN inductive constructor.
/// Live case (PR #361): tui gained a top-level `def table`, and toml.mo's
/// bare `table (...)` -- its own `Toml.Value.table` constructor -- was
/// re-pointed at tui's def, failing weaver's build with `expected
/// Toml.Value, found Widget`. The rewrite target is the DOTTED
/// type-qualified spelling (`Toml.Value.table`), the same shape a
/// source-written `Option.some` reference takes: the build's scope stamps
/// every decl with the TARGET's module path (prepare_decl_groups' one-owner
/// rule), so a module-qualified `toml.toml::table` spelling cannot resolve
/// there, while the dotted spelling resolves through the inductive lookup's
/// unique-suffix fallback. Insert it for each own-ctor name the table
/// already targets (the contested ones -- an uncontested name still
/// resolves bare and stays untouched), EXCEPT names the module also
/// declares as a def: there the bare reference means the def (rule 1) and
/// the table already points at it.
///
/// Known limits, both pre-existing: a cross-module `open T {c}` reference
/// is still stealable (owner rule 2 matches only module-spelled aliases),
/// and two constructors sharing a bare name in one closure still collide
/// on the scope's bare key.
def protect_own_ctors_s (mi : QualifyModule) (renames : HashMap String String) : HashMap String String :=
    match mi {
        QualifyModule.mk _path _fp decls =>
            protect_own_ctors_go_s (own_ctor_names_s decls) (own_def_keys_s decls) renames,
    }

def protect_own_ctors_go_s (names : List (Pair String String)) (own_defs : List String)
    (renames : HashMap String String) : HashMap String String :=
    match names {
        List.empty => renames,
        List.cons p rest =>
            match p {
                Pair.pair ctor type_name =>
                    if str_list_contains own_defs ctor
                    then protect_own_ctors_go_s rest own_defs renames
                    else
                        match alias_map_lookup ctor renames {
                            Option.some _ =>
                                protect_own_ctors_go_s rest own_defs
                                    (alias_map_insert ctor
                                        (String.concat type_name (String.concat "." ctor)) renames),
                            Option.none => protect_own_ctors_go_s rest own_defs renames,
                        },
            },
    }

def qualify_one_module_s (mi : QualifyModule) (owners_map : HashMap String (List ModulePath))
    (global_map : HashMap String String) (ambig : List String) : QualifyModule :=
    let renames0 := module_rename_map_s mi.path (collect_open_aliases_s mi.decls)
        (module_import_paths_s mi.decls) owners_map ambig global_map in
    let renames := protect_own_ctors_s mi renames0 in
    // References first, then definitions: the rewriter matches a reference
    // by its BARE name, and only `Def.name`-shaped fields are renamed by
    // the definition half, so the two steps stay independent.
    let rewritten := resolve_open_alias_decls_s renames mi.decls in
    let out : QualifyModule := { mi with decls := qualify_decl_names_s mi.path renames rewritten } in
    out

/// Stage 0c over every module: dedup, owners, the global rename table,
/// the ambiguous set, the unresolved-reference errors, then the rewrite.
/// Returns the input order (the loader's), with each module qualified.
pub def qualify_modules_s (all_modules : List QualifyModule)
    : Result String (List QualifyModule) :=
    let modules := dedup_modules_by_file_s all_modules in
    let owners_map := collect_def_owners_s modules str_map_empty in
    let names := all_declared_names_s modules in
    let global_map := build_global_rename_map_s names owners_map alias_map_empty in
    let ambig := ambiguous_declared_names_s names owners_map in
    let msgs := collect_qualify_errors_s modules owners_map ambig in
    match msgs {
        List.cons _ _ => Result.err (List.intercalate "; " msgs),
        List.empty => Result.ok (qualify_modules_go_s modules owners_map global_map ambig),
    }
