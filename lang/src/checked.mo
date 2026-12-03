/// The post-check declaration table.
///
/// `Checked.Decl` is what a TYPE-CHECKED program owns: exactly the five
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
/// (the `DeclS -> Checked.Decl` boundary owns that) and deduplicated by
/// file (the loader can register one file under two module paths).
use lang::types {
    Attribute, Class, ClassDef, Decl, DeclGroup, Def, Identifier, InductConstructor,
    Inductive, Instance, Multiplicity, ModulePath, NamePath, Param, QualifiedName, SortLevel,
    Struct, StructField, Term, TypeConstraint, Visibility, modpath_map_empty, modpath_map_insert,
    modpath_map_lookup, npath_extend, qn_map_empty, qn_map_insert, qn_map_lookup, qn_of,
    qualified_name_of_npath, qualified_symbol_name, show_name_path,
}
use lang::name_text {unqualify_def_name}
use std::map {HashMap, HashMap.to_list}

// --- The checked declaration family ------------------------------------

pub struct Checked.Param {
    name : Identifier,
    type_ : Term,
    mult : Multiplicity,
    default : Option Term,
    attrs : List Attribute,
}

pub struct Checked.Def {
    /// Fully qualified.
    name : NamePath,
    typ : Term,
    term : Term,
    constraints : List TypeConstraint,
    attrs : List Attribute,
    vis : Visibility,
    params : List Checked.Param,
}

pub struct Checked.InductConstructor {
    /// The constructor's own local name (`some`); the qualified spelling
    /// is the owning inductive's name plus this one.
    name : NamePath,
    params : List Checked.Param,
    typ : Term,
}

pub struct Checked.Inductive {
    /// Fully qualified.
    name : NamePath,
    params : List Checked.Param,
    typ : Term,
    constructors : List Checked.InductConstructor,
    attrs : List Attribute,
    vis : Visibility,
}

pub struct Checked.ClassDef {
    name : Identifier,
    typ : Term,
    default : Option Term,
}

pub struct Checked.Class {
    /// Fully qualified (a class's `Identifier` carries its dots already,
    /// exactly like a `def String.beq`'s `NamePath` does).
    name : NamePath,
    params : List Checked.Param,
    constraints : List TypeConstraint,
    methods : List Checked.ClassDef,
    vis : Visibility,
    sort : Option Term,
    determined : List Checked.Param,
}

pub struct Checked.StructField {
    name : Identifier,
    typ : Term,
    default : Option Term,
    mult : Multiplicity,
}

pub struct Checked.Struct {
    /// Fully qualified.
    name : NamePath,
    fields : List Checked.StructField,
    attrs : List Attribute,
    vis : Visibility,
}

pub struct Checked.Instance {
    /// Fully qualified. An unnamed instance qualifies to its module's
    /// prefix; instances are matched structurally, never by name.
    name : NamePath,
    cls : NamePath,
    constraints : List TypeConstraint,
    args : List Term,
    vis : Visibility,
    implicit_params : List Checked.Param,
    defs : List Checked.Def,
}

/// Exactly the five post-check declaration forms. Adding a sixth is a
/// design change, not a refactor: anything else belongs to a pre-check
/// pass (see this module's header).
pub type Checked.Decl {
    def_cd (Checked.Def),
    inductive_cd (Checked.Inductive),
    struct_cd (Checked.Struct),
    class_cd (Checked.Class),
    instance_cd (Checked.Instance),
}

// --- The table ---------------------------------------------------------

pub struct Checked.Table {
    /// Declaration order: module order, then source order.
    decls : List Checked.Decl,
    /// Qualified name -> declaration. The kind-specific indexes below are
    /// views of the same entries.
    by_name : HashMap QualifiedName Checked.Decl,
    /// Module path -> that module's declarations, in order.
    by_module : HashMap ModulePath (List Checked.Decl),
    defs : HashMap QualifiedName Checked.Def,
    inductives : HashMap QualifiedName Checked.Inductive,
    /// Qualified constructor name (`Maybe.some`) -> constructor.
    constructors : HashMap QualifiedName Checked.InductConstructor,
    structs : HashMap QualifiedName Checked.Struct,
    classes : HashMap QualifiedName Checked.Class,
    /// Qualified class-method name (`Show.show`) -> method.
    class_methods : HashMap QualifiedName Checked.ClassDef,
    /// Instances stay a LIST: they are dispatched structurally, and their
    /// order is instance-resolution order.
    instances : List Checked.Instance,
}

struct TableAcc {
    decls : List Checked.Decl,
    by_name : HashMap QualifiedName Checked.Decl,
    by_module : HashMap ModulePath (List Checked.Decl),
    defs : HashMap QualifiedName Checked.Def,
    inductives : HashMap QualifiedName Checked.Inductive,
    constructors : HashMap QualifiedName Checked.InductConstructor,
    structs : HashMap QualifiedName Checked.Struct,
    classes : HashMap QualifiedName Checked.Class,
    class_methods : HashMap QualifiedName Checked.ClassDef,
    instances : List Checked.Instance,
}

with Checked {
    pub def decl_name (d : Checked.Decl) : NamePath :=
    match d {
        Checked.Decl.def_cd x => x.name,
        Checked.Decl.inductive_cd x => x.name,
        Checked.Decl.struct_cd x => x.name,
        Checked.Decl.class_cd x => x.name,
        Checked.Decl.instance_cd x => x.name,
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
    pub def params_of_params (ps : List Param) : List Checked.Param :=
    match ps {
        List.empty => List.empty,
        List.cons p rest =>
            match p {
                Param.mk { name, type_, mult, default, attrs } =>
                    List.cons (Checked.Param.mk name type_ mult default attrs)
                        (params_of_params rest),
            },
    }

    #[terminating]
    pub def defs_of_defs (ds : List Def) : List Checked.Def :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (def_of_def d) (defs_of_defs rest),
    }

    pub def def_of_def (d : Def) : Checked.Def :=
    match d {
        Def.mk { name, typ, term, constraints, attrs, vis, params } =>
            Checked.Def.mk name typ term constraints attrs vis (params_of_params params),
    }

    #[terminating]
    pub def ctors_of_ctors (cs : List InductConstructor) : List Checked.InductConstructor :=
    match cs {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                InductConstructor.mk { name, params, typ } =>
                    List.cons (Checked.InductConstructor.mk name (params_of_params params) typ)
                        (ctors_of_ctors rest),
            },
    }

    pub def inductive_of_inductive (i : Inductive) : Checked.Inductive :=
    match i {
        Inductive.mk { name, params, typ, constructors, attrs, vis } =>
            Checked.Inductive.mk name (params_of_params params) typ
                (ctors_of_ctors constructors) attrs vis,
    }

    #[terminating]
    pub def class_defs_of_class_defs (ms : List ClassDef) : List Checked.ClassDef :=
    match ms {
        List.empty => List.empty,
        List.cons m rest =>
            match m {
                ClassDef.mk { name, typ, default } =>
                    List.cons (Checked.ClassDef.mk name typ default)
                        (class_defs_of_class_defs rest),
            },
    }

    pub def class_of_class (c : Class) : Checked.Class :=
    match c {
        Class.mk { name, params, constraints, methods, vis, sort, determined } =>
            Checked.Class.mk (NamePath.mk (List.cons name List.empty))
                (params_of_params params) constraints
                (class_defs_of_class_defs methods) vis sort
                (params_of_params determined),
    }

    #[terminating]
    pub def fields_of_fields (fs : List StructField) : List Checked.StructField :=
    match fs {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                StructField.mk { name, typ, default, mult } =>
                    List.cons (Checked.StructField.mk name typ default mult)
                        (fields_of_fields rest),
            },
    }

    pub def struct_of_struct (s : Struct) : Checked.Struct :=
    match s {
        Struct.mk { name, fields, attrs, vis } =>
            Checked.Struct.mk (NamePath.mk (List.cons name List.empty))
                (fields_of_fields fields) attrs vis,
    }

    pub def instance_of_instance (i : Instance) : Checked.Instance :=
    match i {
        Instance.mk { name, cls, constraints, args, vis, implicit_params, defs } =>
            Checked.Instance.mk (NamePath.mk (List.cons name List.empty)) cls constraints
                args vis (params_of_params implicit_params) (defs_of_defs defs),
    }

    pub def decl_of_decl (d : Decl) : Option Checked.Decl :=
    match d {
        Decl.def_d def_ => Option.some (Checked.Decl.def_cd (def_of_def def_)),
        Decl.inductive_d i => Option.some (Checked.Decl.inductive_cd (inductive_of_inductive i)),
        Decl.struct_d s => Option.some (Checked.Decl.struct_cd (struct_of_struct s)),
        Decl.class_d c => Option.some (Checked.Decl.class_cd (class_of_class c)),
        Decl.instance_d i => Option.some (Checked.Decl.instance_cd (instance_of_instance i)),
        _ => Option.none,
    }

    // --- The inverse bridge (transitional) ---------------------------------
    //
    // Elaboration produces `Checked.Decl` because a body's elaborated form is a
    // core `Term` and there is no `Term -> Surface` inverse. Consumers that
    // still take the legacy `Decl` list -- the checker, codegen and the bench
    // walkers, until S5.6 hands them the table -- convert back here. The five
    // forms round-trip exactly (a pre-check-only form was already dropped on
    // the way in, which is what codegen's extractors did all along). Delete
    // with the legacy family in S5.8.

    #[terminating]
    pub def params_to_params (ps : List Checked.Param) : List Param :=
    match ps {
        List.empty => List.empty,
        List.cons p rest => List.cons (param_to_param p) (params_to_params rest),
    }

    pub def param_to_param (p : Checked.Param) : Param :=
    match p {
        Checked.Param.mk { name, type_, mult, default, attrs } =>
            Param.mk name type_ mult default attrs,
    }

    #[terminating]
    pub def defs_to_defs (ds : List Checked.Def) : List Def :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (def_to_def d) (defs_to_defs rest),
    }

    pub def def_to_def (d : Checked.Def) : Def :=
    match d {
        Checked.Def.mk { name, typ, term, constraints, attrs, vis, params } =>
            Def.mk name typ term constraints attrs vis (params_to_params params),
    }

    #[terminating]
    pub def ctors_to_ctors (cs : List Checked.InductConstructor) : List InductConstructor :=
    match cs {
        List.empty => List.empty,
        List.cons c rest => List.cons (ctor_to_ctor c) (ctors_to_ctors rest),
    }

    pub def ctor_to_ctor (c : Checked.InductConstructor) : InductConstructor :=
    match c {
        Checked.InductConstructor.mk { name, params, typ } =>
            InductConstructor.mk name (params_to_params params) typ,
    }

    pub def inductive_to_inductive (i : Checked.Inductive) : Inductive :=
    match i {
        Checked.Inductive.mk { name, params, typ, constructors, attrs, vis } =>
            Inductive.mk name (params_to_params params) typ
                (ctors_to_ctors constructors) attrs vis,
    }

    #[terminating]
    pub def class_defs_to_class_defs (ms : List Checked.ClassDef) : List ClassDef :=
    match ms {
        List.empty => List.empty,
        List.cons m rest =>
            List.cons (class_def_to_class_def m) (class_defs_to_class_defs rest),
    }

    pub def class_def_to_class_def (m : Checked.ClassDef) : ClassDef :=
    match m {
        Checked.ClassDef.mk { name, typ, default } => ClassDef.mk name typ default,
    }

    /// A checked class's `name` is the qualified `NamePath`; the legacy
    /// `Class.name` is the same spelling as one dotted `Identifier`.
    pub def class_to_class (c : Checked.Class) : Class :=
    match c {
        Checked.Class.mk { name, params, constraints, methods, vis, sort, determined } =>
            Class.mk (identifier_of_name_path name) (params_to_params params) constraints
                (class_defs_to_class_defs methods) vis sort
                (params_to_params determined),
    }

    #[terminating]
    pub def fields_to_fields (fs : List Checked.StructField) : List StructField :=
    match fs {
        List.empty => List.empty,
        List.cons f rest => List.cons (field_to_field f) (fields_to_fields rest),
    }

    pub def field_to_field (f : Checked.StructField) : StructField :=
    match f {
        Checked.StructField.mk { name, typ, default, mult } =>
            StructField.mk name typ default mult,
    }

    pub def struct_to_struct (s : Checked.Struct) : Struct :=
    match s {
        Checked.Struct.mk { name, fields, attrs, vis } =>
            Struct.mk (identifier_of_name_path name) (fields_to_fields fields) attrs vis,
    }

    pub def instance_to_instance (i : Checked.Instance) : Instance :=
    match i {
        Checked.Instance.mk { name, cls, constraints, args, vis, implicit_params, defs } =>
            Instance.mk (identifier_of_name_path name) cls constraints args vis
                (params_to_params implicit_params) (defs_to_defs defs),
    }

    /// The name a struct/class/instance is stored under, spelled as the
    /// dotted `Identifier` the legacy family stores.
    pub def identifier_of_name_path (name : NamePath) : Identifier :=
    Identifier.id (show_name_path name)

    pub def decl_to_decl (d : Checked.Decl) : Decl :=
    match d {
        Checked.Decl.def_cd def_ => Decl.def_d (def_to_def def_),
        Checked.Decl.inductive_cd i => Decl.inductive_d (inductive_to_inductive i),
        Checked.Decl.struct_cd s => Decl.struct_d (struct_to_struct s),
        Checked.Decl.class_cd c => Decl.class_d (class_to_class c),
        Checked.Decl.instance_cd i => Decl.instance_d (instance_to_instance i),
    }

    #[terminating]
    pub def decls_to_decls (ds : List Checked.Decl) : List Decl :=
    match ds {
        List.empty => List.empty,
        List.cons d rest => List.cons (decl_to_decl d) (decls_to_decls rest),
    }

    /// The forward direction as a total list map: the pre-check-only forms
    /// (infix/use/open/scoped-open/macro/mote) are DROPPED, which is exactly
    /// what the post-check table can hold. Callers that still need those
    /// forms keep their `Decl` list; this is the boundary the table lives on.
    #[partial]
    pub def decls_of_decls (ds : List Decl) : List Checked.Decl :=
    match ds {
        List.empty => List.empty,
        List.cons d rest =>
            match decl_of_decl d {
                Option.none => decls_of_decls rest,
                Option.some cd => List.cons cd (decls_of_decls rest),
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
    // dotted `Identifier` -- `struct_of_struct`/`class_of_class`
    // built it that way, so the two spellings agree.

    pub def param_many (name : Identifier) (type_ : Term) : Checked.Param :=
    let none : Option Term := Option.none in
    let no_attrs : List Attribute := List.empty in
    Checked.Param.mk name type_ Multiplicity.many none no_attrs

    #[terminating]
    def struct_fields_to_params (fields : List Checked.StructField) : List Checked.Param :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            match f {
                Checked.StructField.mk { name, typ, default, mult } =>
                    let no_attrs : List Attribute := List.empty in
                    List.cons (Checked.Param.mk name typ mult default no_attrs)
                        (struct_fields_to_params rest),
            },
    }

    /// The one-constructor inductive a struct stands for: `mk` over its fields.
    /// `attrs` is load-bearing (`#[linear]`/`#[proof]` must survive into the
    /// synthetic inductive, exactly as `scope.mo`'s twin documents).
    pub def struct_synthetic_inductive (s : Checked.Struct) : Checked.Inductive :=
    match s {
        Checked.Struct.mk { name, fields, attrs, vis } =>
            let mk_np : NamePath := NamePath.mk (List.cons (Identifier.id "mk") List.empty) in
            let mk_params : List Checked.Param := struct_fields_to_params fields in
            let mk_con : Checked.InductConstructor := Checked.InductConstructor.mk mk_np mk_params Term.hole in
            let struct_kind : Term := Term.sort (SortLevel.concrete 1) in
            Checked.Inductive.mk name List.empty struct_kind (List.cons mk_con List.empty) attrs vis,
    }

    /// The type an instance dictionary inhabits (D5). The BARE class name,
    /// deliberately: see `scope.mo`'s `dict_type_name` for why the qualified
    /// spelling cannot be used here.
    pub def dict_type_name (c : Checked.Class) : NamePath :=
    match c {
        Checked.Class.mk { name, .. } =>
            NamePath.mk (List.cons
                (Identifier.id (String.concat "__Dict_" (unqualify_def_name (show_name_path name))))
                List.empty),
    }

    #[terminating]
    def class_method_names (ms : List Checked.ClassDef) : List Identifier :=
    match ms {
        List.empty => List.empty,
        List.cons m rest =>
            match m {
                Checked.ClassDef.mk { name, .. } => List.cons name (class_method_names rest),
            },
    }

    #[terminating]
    def dict_field_params (names : List Identifier) : List Checked.Param :=
    match names {
        List.empty => List.empty,
        List.cons n rest =>
            List.cons (param_many n Term.hole) (dict_field_params rest),
    }

    /// One constructor `mk` with one hole-typed field per class method, in the
    /// class's declared order -- the shape `struct_synthetic_inductive` gives a
    /// struct and `scope.mo`'s twin gives a class.
    pub def dict_synthetic_inductive (c : Checked.Class) : Checked.Inductive :=
    let mk_np : NamePath := NamePath.mk (List.cons (Identifier.id "mk") List.empty) in
    let mk_params : List Checked.Param :=
        dict_field_params (class_method_names c.methods) in
    let mk_con : Checked.InductConstructor := Checked.InductConstructor.mk mk_np mk_params Term.hole in
    Checked.Inductive.mk (dict_type_name c) List.empty
        (Term.sort (SortLevel.concrete 1)) (List.cons mk_con List.empty) List.empty c.vis

    /// The `QualifiedName` a declaration is indexed under. The loader
    /// qualifies every name to `module::name` (Stage 0c); a name with no
    /// `::` breaks the table's contract and is reported, never guessed.
    def decl_key (d : Checked.Decl) : Result String QualifiedName :=
    match qualified_name_of_npath (decl_name d) {
        Option.some qn => Result.ok qn,
        Option.none => Result.err
            (String.concat "unqualified checked declaration: " (show_name_path (decl_name d))),
    }

    /// A constructor's qualified name: the owning type's `qname` with the
    /// constructor's own spelling as one more segment.
    def ctor_key (typ : QualifiedName) (ctor : NamePath) : QualifiedName :=
    qn_of typ.qmod (npath_extend typ.qname (Identifier.id (show_name_path ctor)))

    def method_key (cls : QualifiedName) (method : Identifier) : QualifiedName :=
    qn_of cls.qmod (npath_extend cls.qname method)

    def table_acc_empty : TableAcc :=
    let no_decl : HashMap QualifiedName Checked.Decl := qn_map_empty in
    let no_bucket : HashMap ModulePath (List Checked.Decl) := modpath_map_empty in
    let no_def : HashMap QualifiedName Checked.Def := qn_map_empty in
    let no_ind : HashMap QualifiedName Checked.Inductive := qn_map_empty in
    let no_ctor : HashMap QualifiedName Checked.InductConstructor := qn_map_empty in
    let no_struct : HashMap QualifiedName Checked.Struct := qn_map_empty in
    let no_class : HashMap QualifiedName Checked.Class := qn_map_empty in
    let no_method : HashMap QualifiedName Checked.ClassDef := qn_map_empty in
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

    #[partial]
    def table_acc_add_ctors (acc : TableAcc) (typ : QualifiedName) (cs : List Checked.InductConstructor) : TableAcc :=
    match cs {
        List.empty => acc,
        List.cons c rest =>
            let next : TableAcc :=
                { acc with constructors := qn_map_insert (ctor_key typ c.name) c acc.constructors } in
            table_acc_add_ctors next typ rest,
    }

    #[partial]
    def table_acc_add_methods (acc : TableAcc) (cls : QualifiedName) (ms : List Checked.ClassDef) : TableAcc :=
    match ms {
        List.empty => acc,
        List.cons m rest =>
            let next : TableAcc :=
                { acc with class_methods := qn_map_insert (method_key cls m.name) m acc.class_methods } in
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
    def table_acc_add_decl (acc : TableAcc) (d : Checked.Decl) : Result String TableAcc :=
    match d {
        Checked.Decl.instance_cd x =>
            let added : TableAcc :=
                { acc with
                    decls := List.cons d acc.decls,
                    instances := List.cons x acc.instances } in
            Result.ok added,
        _ =>
            match decl_key d {
                Result.err e => Result.err e,
                Result.ok key =>
                    match qn_map_lookup key acc.by_name {
                        Option.some _ => Result.err
                            (String.concat "duplicate checked declaration: " (qualified_symbol_name key)),
                        Option.none =>
                            let added : TableAcc :=
                                { acc with
                                    decls := List.cons d acc.decls,
                                    by_name := qn_map_insert key d acc.by_name } in
                            match d {
                                Checked.Decl.def_cd x =>
                                    let indexed : TableAcc :=
                                        { added with defs := qn_map_insert key x added.defs } in
                                    Result.ok indexed,
                                Checked.Decl.inductive_cd x =>
                                    let with_ind : TableAcc :=
                                        { added with inductives := qn_map_insert key x added.inductives } in
                                    Result.ok (table_acc_add_ctors with_ind key x.constructors),
                                Checked.Decl.struct_cd x =>
                                    let indexed : TableAcc :=
                                        { added with structs := qn_map_insert key x added.structs } in
                                    Result.ok indexed,
                                Checked.Decl.class_cd x =>
                                    let with_cls : TableAcc :=
                                        { added with classes := qn_map_insert key x added.classes } in
                                    Result.ok (table_acc_add_methods with_cls key x.methods),
                                Checked.Decl.instance_cd _ => Result.ok added,
                            },
                    },
            },
    }

    #[partial]
    def table_build_decls (acc : TableAcc) (ds : List Decl) (bucket : List Checked.Decl)
    : Result String (Pair TableAcc (List Checked.Decl)) :=
    match ds {
        List.empty => Result.ok (Pair.pair acc bucket),
        List.cons d rest =>
            match decl_of_decl d {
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
    def table_acc_of_pair (p : Pair TableAcc (List Checked.Decl)) : TableAcc :=
    match p {
        Pair.pair a _ => a,
    }

    def bucket_of_pair (p : Pair TableAcc (List Checked.Decl)) : List Checked.Decl :=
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
                            let bucket : List Checked.Decl := List.reverse (bucket_of_pair pair) in
                            let prev : List Checked.Decl :=
                                match modpath_map_lookup path next.by_module {
                                    Option.some ps => ps,
                                    Option.none => List.empty,
                                } in
                            let merged : List Checked.Decl := List.append prev bucket in
                            let added : TableAcc :=
                                { next with by_module := modpath_map_insert path merged next.by_module } in
                            table_build_groups added rest,
                    },
            },
    }

    pub def table_of_groups (groups : List DeclGroup) : Result String Checked.Table :=
    match table_build_groups table_acc_empty groups {
        Result.err e => Result.err e,
        Result.ok acc =>
            Result.ok (Checked.Table.mk (List.reverse acc.decls) acc.by_name acc.by_module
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

    def table_acc_add_with_module (acc : TableAcc) (mod_path : ModulePath) (cd : Checked.Decl)
    : Result String TableAcc :=
    match table_acc_add_decl acc cd {
        Result.err e => Result.err e,
        Result.ok next =>
            let prev : List Checked.Decl :=
                match modpath_map_lookup mod_path next.by_module {
                    Option.some ps => ps,
                    Option.none => List.empty,
                } in
            let added : TableAcc :=
                { next with by_module := modpath_map_insert mod_path (List.cons cd prev) next.by_module } in
            Result.ok added,
    }

    def table_build_one (acc : TableAcc) (cd : Checked.Decl) : Result String TableAcc :=
    match decl_key cd {
        Result.err e => Result.err e,
        Result.ok key => table_acc_add_with_module acc key.qmod cd,
    }

    /// `table_acc_add_decl` accumulates `decls` reversed; the module buckets
    /// accumulate reversed too and are reversed here, once each.
    #[partial]
    def table_build_checked (acc : TableAcc) (ds : List Checked.Decl) : Result String TableAcc :=
    match ds {
        List.empty => Result.ok acc,
        List.cons cd rest =>
            match table_build_one acc cd {
                Result.err e => Result.err e,
                Result.ok next => table_build_checked next rest,
            },
    }

    #[partial]
    def reverse_buckets (ms : List (Pair ModulePath (List Checked.Decl)))
    (acc : HashMap ModulePath (List Checked.Decl)) : HashMap ModulePath (List Checked.Decl) :=
    match ms {
        List.empty => acc,
        List.cons p rest =>
            match p {
                Pair.pair k ds => reverse_buckets rest (modpath_map_insert k (List.reverse ds) acc),
            },
    }

    /// The table from a FLAT, already-qualified checked program (the build
    /// path after elaboration). This is the pipeline's own entry: the decls
    /// are already post-check, so nothing is converted or dropped here.
    pub def table_of_decls (ds : List Checked.Decl) : Result String Checked.Table :=
    let built := table_build_checked table_acc_empty ds in
    match built {
        Result.err e => Result.err e,
        Result.ok acc =>
            let buckets : HashMap ModulePath (List Checked.Decl) :=
                reverse_buckets (HashMap.to_list acc.by_module) modpath_map_empty in
            Result.ok (Checked.Table.mk (List.reverse acc.decls) acc.by_name buckets
                acc.defs acc.inductives acc.constructors acc.structs acc.classes
                acc.class_methods (List.reverse acc.instances)),
    }

    /// Build the table from a FLAT, already-qualified decl list (the build
    /// path after qualification and elaboration). Declaration order is kept
    /// exactly as given; `by_module` is recovered from each name's `::` half.
    /// The conversion drops the pre-check-only forms, which the table cannot
    /// represent (and which codegen's extractors already ignore).
    pub def table_of_legacy_decls (ds : List Decl) : Result String Checked.Table :=
    table_of_decls (decls_of_decls ds)

    // --- Lookups -----------------------------------------------------------

    /// Qualified name -> any declaration.
    pub def table_find (t : Checked.Table) (key : QualifiedName) : Option Checked.Decl :=
    qn_map_lookup key t.by_name

    pub def table_def (t : Checked.Table) (key : QualifiedName) : Option Checked.Def :=
    qn_map_lookup key t.defs

    pub def table_inductive (t : Checked.Table) (key : QualifiedName) : Option Checked.Inductive :=
    qn_map_lookup key t.inductives

    pub def table_struct (t : Checked.Table) (key : QualifiedName) : Option Checked.Struct :=
    qn_map_lookup key t.structs

    pub def table_class (t : Checked.Table) (key : QualifiedName) : Option Checked.Class :=
    qn_map_lookup key t.classes

    pub def table_ctor (t : Checked.Table) (typ : QualifiedName) (ctor : NamePath)
    : Option Checked.InductConstructor :=
    qn_map_lookup (ctor_key typ ctor) t.constructors

    pub def table_class_method (t : Checked.Table) (cls : QualifiedName) (method : Identifier)
    : Option Checked.ClassDef :=
    qn_map_lookup (method_key cls method) t.class_methods

    pub def table_decls_of_module (t : Checked.Table) (path : ModulePath) : List Checked.Decl :=
    match modpath_map_lookup path t.by_module {
        Option.some ds => ds,
        Option.none => List.empty,
    }

    // --- The gate ----------------------------------------------------------

    /// Every declaration must be reachable through its own qualified name and
    /// carry its own kind in the index. A `Checked.Decl` cannot carry a
    /// pre-check form (the type has five variants), so what remains to check
    /// is that the indexes and the flat list describe the same program; this
    /// is the assertion that makes a table lookup equivalent to the list scan
    /// it replaces.
    ///
    /// Instances are exempt from the name half (see `table_acc_add_decl`);
    /// the module-bucket count still covers them.
    #[partial]
    def validate_table_go (ds : List Checked.Decl) (t : Checked.Table) (acc : List String) : List String :=
    match ds {
        List.empty => acc,
        List.cons d rest =>
            match d {
                Checked.Decl.instance_cd _ => validate_table_go rest t acc,
                _ =>
                    match decl_key d {
                        Result.err e => validate_table_go rest t (List.cons e acc),
                        Result.ok key =>
                            match qn_map_lookup key t.by_name {
                                Option.none =>
                                    validate_table_go rest t
                                        (List.cons (String.concat "unindexed: " (qualified_symbol_name key)) acc),
                                Option.some found =>
                                    if decl_is_same_kind d found
                                    then validate_table_go rest t acc
                                    else validate_table_go rest t
                                        (List.cons (String.concat "kind mismatch: " (qualified_symbol_name key)) acc),
                            },
                    },
            },
    }

    def decl_is_same_kind (a : Checked.Decl) (b : Checked.Decl) : Bool :=
    match a {
        Checked.Decl.def_cd _ => match b { Checked.Decl.def_cd _ => true, _ => false },
        Checked.Decl.inductive_cd _ => match b { Checked.Decl.inductive_cd _ => true, _ => false },
        Checked.Decl.struct_cd _ => match b { Checked.Decl.struct_cd _ => true, _ => false },
        Checked.Decl.class_cd _ => match b { Checked.Decl.class_cd _ => true, _ => false },
        Checked.Decl.instance_cd _ => match b { Checked.Decl.instance_cd _ => true, _ => false },
    }

    def bucket_len (p : Pair ModulePath (List Checked.Decl)) : I64 :=
    match p {
        Pair.pair _ ds => List.length ds,
    }

    #[partial]
    def count_module_buckets (ms : List (Pair ModulePath (List Checked.Decl))) : I64 :=
    match ms {
        List.empty => 0,
        List.cons p rest => I64.add (bucket_len p) (count_module_buckets rest),
    }

    pub def validate_table (t : Checked.Table) : List String :=
    let problems := validate_table_go t.decls t List.empty in
    let total : I64 := count_module_buckets (HashMap.to_list t.by_module) in
    if I64.beq total (List.length t.decls)
    then problems
    else List.cons "module buckets do not cover the table exactly once" problems

}
