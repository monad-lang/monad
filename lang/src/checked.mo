/// The post-check declaration table.
///
/// `CheckedDecl` is what a TYPE-CHECKED program owns: exactly the five
/// declarations codegen emits, with their terms already elaborated to
/// core `Term` and their names already qualified. Every other
/// declaration form (`infix`, `use`, `open`, `scoped_open`, the macro
/// forms, `mote`) is PRE-check only -- infix resolution (S4 C6), macro
/// expansion and alias resolution consume it -- and has no representation
/// here at all. That is the point: once a program reaches this table,
/// "everything is resolved" is a property of the type, not a promise a
/// later pass has to keep.
///
/// The table is FLAT and INDEXED. `decls` keeps declaration order (codegen
/// depends on it: module order, then source order); the string-keyed
/// indexes are built once, so a lookup is a hash probe rather than a scan
/// of every declaration, and no later pass has to rename anything.
///
/// Key spelling: an index key is `show_name_path` of the QUALIFIED name
/// (`std.process.process_id`). Constructor and class-method keys extend
/// that spelling with one more `.` segment (`Maybe.some`, `Show.show`),
/// which is also how source spells them. Inputs must already be qualified
/// (the `DeclS -> CheckedDecl` boundary owns that) and deduplicated by
/// file (the loader can register one file under two module paths).
use lang::types {
    Attribute, Class, ClassDef, Decl, DeclGroup, Def, Identifier, InductConstructor,
    Inductive, Instance, Multiplicity, ModulePath, NamePath, Param, SortLevel, Struct,
    StructField, Term, TypeConstraint, Visibility, show_identifier, show_module_path,
    show_name_path,
}
use lang::name_text {unqualify_def_name}
use std::map {HashMap, HashMap.to_list}
use llvm::strmap {str_map_empty, str_map_insert, str_map_lookup}

// --- The checked declaration family ------------------------------------

pub struct CheckedParam {
    name : Identifier,
    type_ : Term,
    mult : Multiplicity,
    default : Option Term,
    attrs : List Attribute,
}

pub struct CheckedDef {
    /// Fully qualified.
    name : NamePath,
    typ : Term,
    term : Term,
    constraints : List TypeConstraint,
    attrs : List Attribute,
    vis : Visibility,
    params : List CheckedParam,
}

pub struct CheckedInductConstructor {
    /// The constructor's own local name (`some`); the qualified spelling
    /// is the owning inductive's name plus this one.
    name : NamePath,
    params : List CheckedParam,
    typ : Term,
}

pub struct CheckedInductive {
    /// Fully qualified.
    name : NamePath,
    params : List CheckedParam,
    typ : Term,
    constructors : List CheckedInductConstructor,
    attrs : List Attribute,
    vis : Visibility,
}

pub struct CheckedClassDef {
    name : Identifier,
    typ : Term,
    default : Option Term,
}

pub struct CheckedClass {
    /// Fully qualified (a class's `Identifier` carries its dots already,
    /// exactly like a `def String.beq`'s `NamePath` does).
    name : NamePath,
    params : List CheckedParam,
    constraints : List TypeConstraint,
    methods : List CheckedClassDef,
    vis : Visibility,
    sort : Option Term,
    determined : List CheckedParam,
}

pub struct CheckedStructField {
    name : Identifier,
    typ : Term,
    default : Option Term,
    mult : Multiplicity,
}

pub struct CheckedStruct {
    /// Fully qualified.
    name : NamePath,
    fields : List CheckedStructField,
    attrs : List Attribute,
    vis : Visibility,
}

pub struct CheckedInstance {
    /// Fully qualified. An unnamed instance qualifies to its module's
    /// prefix; instances are matched structurally, never by name.
    name : NamePath,
    cls : NamePath,
    constraints : List TypeConstraint,
    args : List Term,
    vis : Visibility,
    implicit_params : List CheckedParam,
    defs : List CheckedDef,
}

/// Exactly the five post-check declaration forms. Adding a sixth is a
/// design change, not a refactor: anything else belongs to a pre-check
/// pass (see this module's header).
pub type CheckedDecl {
    def_cd (CheckedDef),
    inductive_cd (CheckedInductive),
    struct_cd (CheckedStruct),
    class_cd (CheckedClass),
    instance_cd (CheckedInstance),
}

pub def checked_decl_name (d : CheckedDecl) : NamePath :=
    match d {
        CheckedDecl.def_cd x => x.name,
        CheckedDecl.inductive_cd x => x.name,
        CheckedDecl.struct_cd x => x.name,
        CheckedDecl.class_cd x => x.name,
        CheckedDecl.instance_cd x => x.name,
    }

// --- The conversion off the post-check `Decl` --------------------------
//
// `Option.none` is the DROP: a pre-check form has no post-check
// existence. This deliberately matches what codegen consumes today --
// `codegen/decls.mo`'s `extract_defs`/`extract_inductives`/... filter the
// same five constructors, and `Decl.scoped_open_d` is already invisible
// there (its own comment calls that a deliberate gap; the scope build is
// what makes its contents reachable, not the emitter).

#[terminating]
pub def checked_params_of_params (ps : List Param) : List CheckedParam :=
    match ps {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Param.mk { name, type_, mult, default, attrs } =>
                    List.cons (CheckedParam.mk name type_ mult default attrs)
                        (checked_params_of_params rest),
            },
    }

#[terminating]
pub def checked_defs_of_defs (ds : List Def) : List CheckedDef :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (checked_def_of_def d) (checked_defs_of_defs rest),
    }

pub def checked_def_of_def (d : Def) : CheckedDef :=
    match d {
        Def.mk { name, typ, term, constraints, attrs, vis, params } =>
            CheckedDef.mk name typ term constraints attrs vis (checked_params_of_params params),
    }

#[terminating]
pub def checked_ctors_of_ctors (cs : List InductConstructor) : List CheckedInductConstructor :=
    match cs {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                InductConstructor.mk { name, params, typ } =>
                    List.cons (CheckedInductConstructor.mk name (checked_params_of_params params) typ)
                        (checked_ctors_of_ctors rest),
            },
    }

pub def checked_inductive_of_inductive (i : Inductive) : CheckedInductive :=
    match i {
        Inductive.mk { name, params, typ, constructors, attrs, vis } =>
            CheckedInductive.mk name (checked_params_of_params params) typ
                (checked_ctors_of_ctors constructors) attrs vis,
    }

#[terminating]
pub def checked_class_defs_of_class_defs (ms : List ClassDef) : List CheckedClassDef :=
    match ms {
        List.empty => List.empty,
        List.cons m rest =>
            match m {
                ClassDef.mk { name, typ, default } =>
                    List.cons (CheckedClassDef.mk name typ default)
                        (checked_class_defs_of_class_defs rest),
            },
    }

pub def checked_class_of_class (c : Class) : CheckedClass :=
    match c {
        Class.mk { name, params, constraints, methods, vis, sort, determined } =>
            CheckedClass.mk (NamePath.mk (List.cons name List.empty))
                (checked_params_of_params params) constraints
                (checked_class_defs_of_class_defs methods) vis sort
                (checked_params_of_params determined),
    }

#[terminating]
pub def checked_fields_of_fields (fs : List StructField) : List CheckedStructField :=
    match fs {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                StructField.mk { name, typ, default, mult } =>
                    List.cons (CheckedStructField.mk name typ default mult)
                        (checked_fields_of_fields rest),
            },
    }

pub def checked_struct_of_struct (s : Struct) : CheckedStruct :=
    match s {
        Struct.mk { name, fields, attrs, vis } =>
            CheckedStruct.mk (NamePath.mk (List.cons name List.empty))
                (checked_fields_of_fields fields) attrs vis,
    }

pub def checked_instance_of_instance (i : Instance) : CheckedInstance :=
    match i {
        Instance.mk { name, cls, constraints, args, vis, implicit_params, defs } =>
            CheckedInstance.mk (NamePath.mk (List.cons name List.empty)) cls constraints
                args vis (checked_params_of_params implicit_params) (checked_defs_of_defs defs),
    }

pub def checked_decl_of_decl (d : Decl) : Option CheckedDecl :=
    match d {
        Decl.def_d def_ => Option.some (CheckedDecl.def_cd (checked_def_of_def def_)),
        Decl.inductive_d i => Option.some (CheckedDecl.inductive_cd (checked_inductive_of_inductive i)),
        Decl.struct_d s => Option.some (CheckedDecl.struct_cd (checked_struct_of_struct s)),
        Decl.class_d c => Option.some (CheckedDecl.class_cd (checked_class_of_class c)),
        Decl.instance_d i => Option.some (CheckedDecl.instance_cd (checked_instance_of_instance i)),
        _ => Option.none,
    }

// --- The inverse bridge (transitional) ---------------------------------
//
// Elaboration produces `CheckedDecl` because a body's elaborated form is a
// core `Term` and there is no `Term -> Surface` inverse. Consumers that
// still take the legacy `Decl` list -- the checker, codegen and the bench
// walkers, until S5.6 hands them the table -- convert back here. The five
// forms round-trip exactly (a pre-check-only form was already dropped on
// the way in, which is what codegen's extractors did all along). Delete
// with the legacy family in S5.8.

#[terminating]
pub def checked_params_to_params (ps : List CheckedParam) : List Param :=
    match ps {
        List.empty => List.empty,
        List.cons p rest => List.cons (checked_param_to_param p) (checked_params_to_params rest),
    }

pub def checked_param_to_param (p : CheckedParam) : Param :=
    match p {
        CheckedParam.mk { name, type_, mult, default, attrs } =>
            Param.mk name type_ mult default attrs,
    }

#[terminating]
pub def checked_defs_to_defs (ds : List CheckedDef) : List Def :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (checked_def_to_def d) (checked_defs_to_defs rest),
    }

pub def checked_def_to_def (d : CheckedDef) : Def :=
    match d {
        CheckedDef.mk { name, typ, term, constraints, attrs, vis, params } =>
            Def.mk name typ term constraints attrs vis (checked_params_to_params params),
    }

#[terminating]
pub def checked_ctors_to_ctors (cs : List CheckedInductConstructor) : List InductConstructor :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.cons (checked_ctor_to_ctor c) (checked_ctors_to_ctors rest),
    }

pub def checked_ctor_to_ctor (c : CheckedInductConstructor) : InductConstructor :=
    match c {
        CheckedInductConstructor.mk { name, params, typ } =>
            InductConstructor.mk name (checked_params_to_params params) typ,
    }

pub def checked_inductive_to_inductive (i : CheckedInductive) : Inductive :=
    match i {
        CheckedInductive.mk { name, params, typ, constructors, attrs, vis } =>
            Inductive.mk name (checked_params_to_params params) typ
                (checked_ctors_to_ctors constructors) attrs vis,
    }

#[terminating]
pub def checked_class_defs_to_class_defs (ms : List CheckedClassDef) : List ClassDef :=
    match ms {
        List.empty => List.empty,
        List.cons m rest =>
            List.cons (checked_class_def_to_class_def m) (checked_class_defs_to_class_defs rest),
    }

pub def checked_class_def_to_class_def (m : CheckedClassDef) : ClassDef :=
    match m {
        CheckedClassDef.mk { name, typ, default } => ClassDef.mk name typ default,
    }

/// A checked class's `name` is the qualified `NamePath`; the legacy
/// `Class.name` is the same spelling as one dotted `Identifier`.
pub def checked_class_to_class (c : CheckedClass) : Class :=
    match c {
        CheckedClass.mk { name, params, constraints, methods, vis, sort, determined } =>
            Class.mk (identifier_of_name_path name) (checked_params_to_params params) constraints
                (checked_class_defs_to_class_defs methods) vis sort
                (checked_params_to_params determined),
    }

#[terminating]
pub def checked_fields_to_fields (fs : List CheckedStructField) : List StructField :=
    match fs {
        List.empty => List.empty,
        List.cons f rest => List.cons (checked_field_to_field f) (checked_fields_to_fields rest),
    }

pub def checked_field_to_field (f : CheckedStructField) : StructField :=
    match f {
        CheckedStructField.mk { name, typ, default, mult } =>
            StructField.mk name typ default mult,
    }

pub def checked_struct_to_struct (s : CheckedStruct) : Struct :=
    match s {
        CheckedStruct.mk { name, fields, attrs, vis } =>
            Struct.mk (identifier_of_name_path name) (checked_fields_to_fields fields) attrs vis,
    }

pub def checked_instance_to_instance (i : CheckedInstance) : Instance :=
    match i {
        CheckedInstance.mk { name, cls, constraints, args, vis, implicit_params, defs } =>
            Instance.mk (identifier_of_name_path name) cls constraints args vis
                (checked_params_to_params implicit_params) (checked_defs_to_defs defs),
    }

/// The name a struct/class/instance is stored under, spelled as the
/// dotted `Identifier` the legacy family stores.
pub def identifier_of_name_path (name : NamePath) : Identifier :=
    Identifier.id (show_name_path name)

pub def checked_decl_to_decl (d : CheckedDecl) : Decl :=
    match d {
        CheckedDecl.def_cd def_ => Decl.def_d (checked_def_to_def def_),
        CheckedDecl.inductive_cd i => Decl.inductive_d (checked_inductive_to_inductive i),
        CheckedDecl.struct_cd s => Decl.struct_d (checked_struct_to_struct s),
        CheckedDecl.class_cd c => Decl.class_d (checked_class_to_class c),
        CheckedDecl.instance_cd i => Decl.instance_d (checked_instance_to_instance i),
    }

#[terminating]
pub def checked_decls_to_decls (ds : List CheckedDecl) : List Decl :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (checked_decl_to_decl d) (checked_decls_to_decls rest),
    }

/// The forward direction as a total list map: the pre-check-only forms
/// (infix/use/open/scoped-open/macro/mote) are DROPPED, which is exactly
/// what the post-check table can hold. Callers that still need those
/// forms keep their `Decl` list; this is the boundary the table lives on.
#[partial]
pub def checked_decls_of_decls (ds : List Decl) : List CheckedDecl :=
    match ds {
        List.empty => List.empty,
        List.cons d rest =>
            match checked_decl_of_decl d {
                Option.none => checked_decls_of_decls rest,
                Option.some cd => List.cons cd (checked_decls_of_decls rest),
            },
    }

// --- The synthetic inductives ------------------------------------------
//
// Byte-exact checked twins of `lang/src/scope.mo`'s `struct_synthetic_inductive`
// and `dict_synthetic_inductive`. Codegen's `elim_inductives` needs them over
// the checked family: the D5 dictionary inductive is named by a `Term.elim`,
// and a struct's implicit `mk` contributes an arity claim. The only structural
// difference is the name: a checked struct/class carries its qualified
// `NamePath`, where the legacy payload carries the same spelling as one
// dotted `Identifier` -- `checked_struct_of_struct`/`checked_class_of_class`
// built it that way, so the two spellings agree.

pub def checked_param_many (name : Identifier) (type_ : Term) : CheckedParam :=
    let none : Option Term := Option.none in
    let no_attrs : List Attribute := List.empty in
    CheckedParam.mk name type_ Multiplicity.many none no_attrs

#[terminating]
def checked_struct_fields_to_params (fields : List CheckedStructField) : List CheckedParam :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                CheckedStructField.mk { name, typ, default, mult } =>
                    let no_attrs : List Attribute := List.empty in
                    List.cons (CheckedParam.mk name typ mult default no_attrs)
                        (checked_struct_fields_to_params rest),
            },
    }

/// The one-constructor inductive a struct stands for: `mk` over its fields.
/// `attrs` is load-bearing (`#[linear]`/`#[proof]` must survive into the
/// synthetic inductive, exactly as `scope.mo`'s twin documents).
pub def checked_struct_synthetic_inductive (s : CheckedStruct) : CheckedInductive :=
    match s {
        CheckedStruct.mk { name, fields, attrs, vis } =>
            let mk_np : NamePath := NamePath.mk (List.cons (Identifier.id "mk") List.empty) in
            let mk_params : List CheckedParam := checked_struct_fields_to_params fields in
            let mk_con : CheckedInductConstructor := CheckedInductConstructor.mk mk_np mk_params Term.hole in
            let struct_kind : Term := Term.sort (SortLevel.concrete 1) in
            CheckedInductive.mk name List.empty struct_kind (List.cons mk_con List.empty) attrs vis,
    }

/// The type an instance dictionary inhabits (D5). The BARE class name,
/// deliberately: see `scope.mo`'s `dict_type_name` for why the qualified
/// spelling cannot be used here.
pub def checked_dict_type_name (c : CheckedClass) : NamePath :=
    match c {
        CheckedClass.mk { name, .. } =>
            NamePath.mk (List.cons
                (Identifier.id (String.concat "__Dict_" (unqualify_def_name (show_name_path name))))
                List.empty),
    }

#[terminating]
def checked_class_method_names (ms : List CheckedClassDef) : List Identifier :=
    match ms {
        List.empty => List.empty,
        List.cons m rest =>
            match m {
                CheckedClassDef.mk { name, .. } => List.cons name (checked_class_method_names rest),
            },
    }

#[terminating]
def checked_dict_field_params (names : List Identifier) : List CheckedParam :=
    match names {
        List.empty => List.empty,
        List.cons n rest =>
            List.cons (checked_param_many n Term.hole) (checked_dict_field_params rest),
    }

/// One constructor `mk` with one hole-typed field per class method, in the
/// class's declared order -- the shape `struct_synthetic_inductive` gives a
/// struct and `scope.mo`'s twin gives a class.
pub def checked_dict_synthetic_inductive (c : CheckedClass) : CheckedInductive :=
    let mk_np : NamePath := NamePath.mk (List.cons (Identifier.id "mk") List.empty) in
    let mk_params : List CheckedParam :=
        checked_dict_field_params (checked_class_method_names c.methods) in
    let mk_con : CheckedInductConstructor := CheckedInductConstructor.mk mk_np mk_params Term.hole in
    CheckedInductive.mk (checked_dict_type_name c) List.empty
        (Term.sort (SortLevel.concrete 1)) (List.cons mk_con List.empty) List.empty c.vis

// --- The table ---------------------------------------------------------

pub struct CheckedTable {
    /// Declaration order: module order, then source order.
    decls : List CheckedDecl,
    /// Qualified name -> declaration. The kind-specific indexes below are
    /// views of the same entries.
    by_name : HashMap String CheckedDecl,
    /// Module path (dotted) -> that module's declarations, in order.
    by_module : HashMap String (List CheckedDecl),
    defs : HashMap String CheckedDef,
    inductives : HashMap String CheckedInductive,
    /// Qualified constructor spelling (`Maybe.some`) -> constructor.
    constructors : HashMap String CheckedInductConstructor,
    structs : HashMap String CheckedStruct,
    classes : HashMap String CheckedClass,
    /// Qualified class-method spelling (`Show.show`) -> method.
    class_methods : HashMap String CheckedClassDef,
    /// Instances stay a LIST: they are dispatched structurally, and their
    /// order is instance-resolution order.
    instances : List CheckedInstance,
}

struct TableAcc {
    decls : List CheckedDecl,
    by_name : HashMap String CheckedDecl,
    by_module : HashMap String (List CheckedDecl),
    defs : HashMap String CheckedDef,
    inductives : HashMap String CheckedInductive,
    constructors : HashMap String CheckedInductConstructor,
    structs : HashMap String CheckedStruct,
    classes : HashMap String CheckedClass,
    class_methods : HashMap String CheckedClassDef,
    instances : List CheckedInstance,
}

def table_acc_empty : TableAcc :=
    let no_decl : HashMap String CheckedDecl := str_map_empty in
    let no_bucket : HashMap String (List CheckedDecl) := str_map_empty in
    let no_def : HashMap String CheckedDef := str_map_empty in
    let no_ind : HashMap String CheckedInductive := str_map_empty in
    let no_ctor : HashMap String CheckedInductConstructor := str_map_empty in
    let no_struct : HashMap String CheckedStruct := str_map_empty in
    let no_class : HashMap String CheckedClass := str_map_empty in
    let no_method : HashMap String CheckedClassDef := str_map_empty in
    { decls := List.empty,
        by_name := no_decl,
        by_module := no_bucket,
        defs := no_def,
        inductives := no_ind,
        constructors := no_ctor,
        structs := no_struct,
        classes := no_class,
        class_methods := no_method,
        instances := List.empty }

def ctor_key (typ_name : NamePath) (ctor : NamePath) : String :=
    String.concat (String.concat (show_name_path typ_name) ".") (show_name_path ctor)

def method_key (cls : NamePath) (method : Identifier) : String :=
    String.concat (String.concat (show_name_path cls) ".") (show_identifier method)

#[partial]
def table_acc_add_ctors (acc : TableAcc) (typ_name : NamePath) (cs : List CheckedInductConstructor) : TableAcc :=
    match cs {
        List.empty => acc,
        List.cons c rest =>
            let next : TableAcc :=
                { acc with constructors := str_map_insert (ctor_key typ_name c.name) c acc.constructors } in
            table_acc_add_ctors next typ_name rest,
    }

#[partial]
def table_acc_add_methods (acc : TableAcc) (cls : NamePath) (ms : List CheckedClassDef) : TableAcc :=
    match ms {
        List.empty => acc,
        List.cons m rest =>
            let next : TableAcc :=
                { acc with class_methods := str_map_insert (method_key cls m.name) m acc.class_methods } in
            table_acc_add_methods next cls rest,
    }

/// A duplicate qualified name is a bug in qualification, not a legal
/// program: reject it with the offending key. `decls` is accumulated
/// REVERSED (the reverse happens once, at the end).
///
/// An INSTANCE is the one exception, and deliberately so: instances are
/// dispatched structurally and never reached by name, and an unnamed one
/// qualifies to `<module>._`, which several instances in one module
/// legitimately share. Instances therefore enter `decls`, `by_module` and
/// `instances`, but never `by_name`.
def table_acc_add_decl (acc : TableAcc) (d : CheckedDecl) : Result String TableAcc :=
    match d {
        CheckedDecl.instance_cd x =>
            let added : TableAcc :=
                { acc with
                    decls := List.cons d acc.decls,
                    instances := List.cons x acc.instances } in
            Result.ok added,
        _ =>
            let key : String := show_name_path (checked_decl_name d) in
            match str_map_lookup key acc.by_name {
                Option.some _ => Result.err (String.concat "duplicate checked declaration: " key),
                Option.none =>
                    let added : TableAcc :=
                        { acc with
                            decls := List.cons d acc.decls,
                            by_name := str_map_insert key d acc.by_name } in
                    match d {
                        CheckedDecl.def_cd x =>
                            let indexed : TableAcc :=
                                { added with defs := str_map_insert key x added.defs } in
                            Result.ok indexed,
                        CheckedDecl.inductive_cd x =>
                            let with_ind : TableAcc :=
                                { added with inductives := str_map_insert key x added.inductives } in
                            Result.ok (table_acc_add_ctors with_ind x.name x.constructors),
                        CheckedDecl.struct_cd x =>
                            let indexed : TableAcc :=
                                { added with structs := str_map_insert key x added.structs } in
                            Result.ok indexed,
                        CheckedDecl.class_cd x =>
                            let with_cls : TableAcc :=
                                { added with classes := str_map_insert key x added.classes } in
                            Result.ok (table_acc_add_methods with_cls x.name x.methods),
                        CheckedDecl.instance_cd _ => Result.ok added,
                    },
            },
    }

#[partial]
def table_build_decls (acc : TableAcc) (ds : List Decl) (bucket : List CheckedDecl)
    : Result String (Pair TableAcc (List CheckedDecl)) :=
    match ds {
        List.empty => Result.ok (Pair.pair acc bucket),
        List.cons d rest =>
            match checked_decl_of_decl d {
                Option.none => table_build_decls acc rest bucket,
                Option.some cd =>
                    match table_acc_add_decl acc cd {
                        Result.err e => Result.err e,
                        Result.ok next => table_build_decls next rest (List.cons cd bucket),
                    },
            },
    }

/// `Pair`'s two halves. Both take the pair as a DECLARED parameter so the
/// constructor `Pair.mk` can resolve (the bare name is ambiguous with
/// every other `mk` in the global table).
def table_acc_of_pair (p : Pair TableAcc (List CheckedDecl)) : TableAcc :=
    match p {
        Pair.pair a _ => a,
    }

def bucket_of_pair (p : Pair TableAcc (List CheckedDecl)) : List CheckedDecl :=
    match p {
        Pair.pair _ b => b,
    }

#[partial]
def table_build_groups (acc : TableAcc) (groups : List DeclGroup) : Result String TableAcc :=
    match groups {
        List.empty => Result.ok acc,
        List.cons g rest =>
            match g {
                DeclGroup.mk path decls =>
                    match table_build_decls acc decls List.empty {
                        Result.err e => Result.err e,
                        Result.ok pair =>
                            let next : TableAcc := table_acc_of_pair pair in
                            let bucket : List CheckedDecl := List.reverse (bucket_of_pair pair) in
                            let mod_key : String := show_module_path path in
                            let prev : List CheckedDecl := match str_map_lookup mod_key next.by_module {
                                Option.some ps => ps,
                                Option.none => List.empty,
                            } in
                            let merged : List CheckedDecl := List.append prev bucket in
                            let added : TableAcc :=
                                { next with by_module := str_map_insert mod_key merged next.by_module } in
                            table_build_groups added rest,
                    },
            },
    }

pub def checked_table_of_groups (groups : List DeclGroup) : Result String CheckedTable :=
    match table_build_groups table_acc_empty groups {
        Result.err e => Result.err e,
        Result.ok acc =>
            Result.ok (CheckedTable.mk (List.reverse acc.decls) acc.by_name acc.by_module
                acc.defs acc.inductives acc.constructors acc.structs acc.classes
                acc.class_methods (List.reverse acc.instances)),
    }

// --- Building from a flat, qualified list -------------------------------
//
// The build path's decls are already qualified by Stage 0c, but the
// per-module grouping is gone once they are flattened. The module half of
// a qualified name (`init.string::String.beq`) is the record of ownership,
// so the `by_module` bucket is recovered from the name instead of from a
// group. A name with no `::` is unqualified, which breaks the type's
// contract and is reported rather than silently bucketed.

def qualified_module_key (name : NamePath) : Result String String :=
    let spelled : String := show_name_path name in
    match String.split spelled "::" {
        List.cons m rest =>
            match rest {
                List.empty => Result.err (String.concat "unqualified checked declaration: " spelled),
                List.cons _ _ => Result.ok m,
            },
        List.empty => Result.err (String.concat "unqualified checked declaration: " spelled),
    }

def table_acc_add_with_module (acc : TableAcc) (mod_key : String) (cd : CheckedDecl)
    : Result String TableAcc :=
    match table_acc_add_decl acc cd {
        Result.err e => Result.err e,
        Result.ok next =>
            let prev : List CheckedDecl :=
                match str_map_lookup mod_key next.by_module {
                    Option.some ps => ps,
                    Option.none => List.empty,
                } in
            let added : TableAcc :=
                { next with by_module := str_map_insert mod_key (List.cons cd prev) next.by_module } in
            Result.ok added,
    }

def table_build_one (acc : TableAcc) (cd : CheckedDecl) : Result String TableAcc :=
    match qualified_module_key (checked_decl_name cd) {
        Result.err e => Result.err e,
        Result.ok mod_key => table_acc_add_with_module acc mod_key cd,
    }

/// `table_acc_add_decl` accumulates `decls` reversed; the module buckets
/// accumulate reversed too and are reversed here, once each.
#[partial]
def table_build_checked (acc : TableAcc) (ds : List CheckedDecl) : Result String TableAcc :=
    match ds {
        List.empty => Result.ok acc,
        List.cons cd rest =>
            match table_build_one acc cd {
                Result.err e => Result.err e,
                Result.ok next => table_build_checked next rest,
            },
    }

#[partial]
def reverse_buckets (ms : List (Pair String (List CheckedDecl)))
    (acc : HashMap String (List CheckedDecl)) : HashMap String (List CheckedDecl) :=
    match ms {
        List.empty => acc,
        List.cons p rest =>
            match p {
                Pair.pair k ds => reverse_buckets rest (str_map_insert k (List.reverse ds) acc),
            },
    }

/// The table from a FLAT, already-qualified checked program (the build
/// path after elaboration). This is the pipeline's own entry: the decls
/// are already post-check, so nothing is converted or dropped here.
pub def checked_table_of_checked_decls (ds : List CheckedDecl) : Result String CheckedTable :=
    let built := table_build_checked table_acc_empty ds in
    match built {
        Result.err e => Result.err e,
        Result.ok acc =>
            let buckets : HashMap String (List CheckedDecl) :=
                reverse_buckets (HashMap.to_list acc.by_module) str_map_empty in
            Result.ok (CheckedTable.mk (List.reverse acc.decls) acc.by_name buckets
                acc.defs acc.inductives acc.constructors acc.structs acc.classes
                acc.class_methods (List.reverse acc.instances)),
    }

/// Build the table from a FLAT, already-qualified decl list (the build
/// path after qualification and elaboration). Declaration order is kept
/// exactly as given; `by_module` is recovered from each name's `::` half.
/// The conversion drops the pre-check-only forms, which the table cannot
/// represent (and which codegen's extractors already ignore).
pub def checked_table_of_decls (ds : List Decl) : Result String CheckedTable :=
    checked_table_of_checked_decls (checked_decls_of_decls ds)

// --- Lookups -----------------------------------------------------------

/// Qualified name -> any declaration.
pub def checked_table_find (t : CheckedTable) (name : NamePath) : Option CheckedDecl :=
    str_map_lookup (show_name_path name) t.by_name

pub def checked_table_def (t : CheckedTable) (name : NamePath) : Option CheckedDef :=
    str_map_lookup (show_name_path name) t.defs

pub def checked_table_inductive (t : CheckedTable) (name : NamePath) : Option CheckedInductive :=
    str_map_lookup (show_name_path name) t.inductives

pub def checked_table_struct (t : CheckedTable) (name : NamePath) : Option CheckedStruct :=
    str_map_lookup (show_name_path name) t.structs

pub def checked_table_class (t : CheckedTable) (name : NamePath) : Option CheckedClass :=
    str_map_lookup (show_name_path name) t.classes

pub def checked_table_ctor (t : CheckedTable) (typ_name : NamePath) (ctor : NamePath)
    : Option CheckedInductConstructor :=
    str_map_lookup (ctor_key typ_name ctor) t.constructors

pub def checked_table_class_method (t : CheckedTable) (cls : NamePath) (method : Identifier)
    : Option CheckedClassDef :=
    str_map_lookup (method_key cls method) t.class_methods

pub def checked_table_decls_of_module (t : CheckedTable) (path : ModulePath) : List CheckedDecl :=
    match str_map_lookup (show_module_path path) t.by_module {
        Option.some ds => ds,
        Option.none => List.empty,
    }

// --- The gate ----------------------------------------------------------

/// Every declaration must be reachable through its own qualified name and
/// carry its own kind in the index. A `CheckedDecl` cannot carry a
/// pre-check form (the type has five variants), so what remains to check
/// is that the indexes and the flat list describe the same program; this
/// is the assertion that makes a table lookup equivalent to the list scan
/// it replaces.
///
/// Instances are exempt from the name half (see `table_acc_add_decl`);
/// the module-bucket count still covers them.
#[partial]
def validate_checked_decls_go (ds : List CheckedDecl) (t : CheckedTable) (acc : List String) : List String :=
    match ds {
        List.empty => acc,
        List.cons d rest =>
            match d {
                CheckedDecl.instance_cd _ => validate_checked_decls_go rest t acc,
                _ =>
                    let key : String := show_name_path (checked_decl_name d) in
                    match str_map_lookup key t.by_name {
                        Option.none =>
                            validate_checked_decls_go rest t
                                (List.cons (String.concat "unindexed: " key) acc),
                        Option.some found =>
                            if checked_decl_is_same_kind d found
                            then validate_checked_decls_go rest t acc
                            else validate_checked_decls_go rest t
                                (List.cons (String.concat "kind mismatch: " key) acc),
                    },
            },
    }

def checked_decl_is_same_kind (a : CheckedDecl) (b : CheckedDecl) : Bool :=
    match a {
        CheckedDecl.def_cd _ => match b { CheckedDecl.def_cd _ => true, _ => false },
        CheckedDecl.inductive_cd _ => match b { CheckedDecl.inductive_cd _ => true, _ => false },
        CheckedDecl.struct_cd _ => match b { CheckedDecl.struct_cd _ => true, _ => false },
        CheckedDecl.class_cd _ => match b { CheckedDecl.class_cd _ => true, _ => false },
        CheckedDecl.instance_cd _ => match b { CheckedDecl.instance_cd _ => true, _ => false },
    }

def bucket_len (p : Pair String (List CheckedDecl)) : I64 :=
    match p {
        Pair.pair _ ds => List.length ds,
    }

#[partial]
def count_module_buckets (ms : List (Pair String (List CheckedDecl))) : I64 :=
    match ms {
        List.empty => 0,
        List.cons p rest => I64.add (bucket_len p) (count_module_buckets rest),
    }

pub def validate_checked_decls (t : CheckedTable) : List String :=
    let problems := validate_checked_decls_go t.decls t List.empty in
    let total : I64 := count_module_buckets (HashMap.to_list t.by_module) in
    if I64.beq total (List.length t.decls)
    then problems
    else List.cons "module buckets do not cover the table exactly once" problems
