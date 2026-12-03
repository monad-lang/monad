/// Pins on the post-check declaration table (`lang::checked`): the
/// conversion drops every pre-check form, the indexes answer exactly what
/// the flat list says, and the gate catches an index that lost entries.
use lang::types {
    Class, ClassDef, Decl, DeclGroup, Def, Identifier, InductConstructor, Inductive,
    Instance, ModulePath, Multiplicity, NamePath, OpenFilter, Operator, Struct, StructField,
    Term, UseFilter, Visibility, qn_map_empty, qn_of, show_name_path,
}
use lib::checked {
    Checked.Decl, Checked.InductConstructor, Checked.Inductive, Checked.Table,
    Checked.class_of_class, Checked.decl_name, Checked.dict_synthetic_inductive,
    Checked.struct_of_struct, Checked.struct_synthetic_inductive, Checked.table_class,
    Checked.table_class_method, Checked.table_ctor, Checked.table_decls_of_module,
    Checked.table_def, Checked.table_find, Checked.table_inductive, Checked.table_of_legacy_decls,
    Checked.table_of_groups, Checked.table_struct, Checked.validate_table,
}
use lib::scope {dict_synthetic_inductive, struct_synthetic_inductive}
use std::list {List.any}

def np1 (s : String) : NamePath := NamePath.mk [Identifier.id s]
def np2 (a : String) (b : String) : NamePath := NamePath.mk [Identifier.id a, Identifier.id b]
def mp1 (s : String) : ModulePath := ModulePath.mk [Identifier.id s]

def a_def (name : String) : Decl :=
    Decl.def_d (Def.mk (np1 name) Term.hole Term.hole List.empty List.empty Visibility.pub_ List.empty)

def a_macro_def (name : String) : Decl :=
    Decl.def_macro_d
        (Def.mk (np1 name) Term.hole Term.hole List.empty List.empty Visibility.pub_ List.empty)

def an_inductive (name : String) (ctor : String) : Decl :=
    let c : InductConstructor := InductConstructor.mk (np1 ctor) List.empty Term.hole in
    Decl.inductive_d (Inductive.mk (np1 name) List.empty Term.hole [c] List.empty Visibility.pub_)

def a_class (name : String) (method : String) : Decl :=
    let m : ClassDef := ClassDef.mk (Identifier.id method) Term.hole Option.none in
    Decl.class_d (Class.mk (Identifier.id name) List.empty List.empty [m] Visibility.pub_
        Option.none List.empty)

def a_struct (name : String) (field : String) : Decl :=
    let f : StructField :=
        StructField.mk (Identifier.id field) Term.hole Option.none Multiplicity.many in
    Decl.struct_d (Struct.mk (Identifier.id name) [f] List.empty Visibility.pub_)

def an_instance (name : String) (cls : String) : Decl :=
    Decl.instance_d (Instance.mk (Identifier.id name) (np1 cls) List.empty List.empty
        Visibility.pub_ List.empty List.empty)

/// Every pre-check form, plus one of each form that must survive: five
/// survive, five are dropped.
def mixed_decls : List Decl :=
    [a_def "a::foo",
        Decl.use_d (mp1 "a") UseFilter.use_bare true,
        Decl.open_d (np1 "a") OpenFilter.open_all,
        Decl.infix_d (Operator.mk "+") (np1 "a::foo") Visibility.pub_,
        a_macro_def "m",
        an_inductive "a::Maybe" "some",
        a_class "a::Show" "show",
        a_struct "a::Point" "x",
        an_instance "a::show_i64" "a::Show"]

def vis_same (a : Visibility) (b : Visibility) : Bool :=
    match a {
        Visibility.pub_ => match b { Visibility.pub_ => true, _ => false },
        Visibility.priv_ => match b { Visibility.priv_ => true, _ => false },
        Visibility.package_private =>
            match b { Visibility.package_private => true, _ => false },
    }

/// The synthetic builders must agree on everything codegen reads: the name,
/// the parameter lists, the constructor names and their arities, the attrs
/// and the visibility. `typ` is deliberately not compared -- a synthetic
/// inductive's kind lives in the same place in both families.
def same_checked_inductive (a : Inductive) (b : Checked.Inductive) : Bool :=
    match a {
        Inductive.mk { name := an, params := ap, constructors := ac, attrs := aa, vis := av, .. } =>
            match b {
                Checked.Inductive.mk { name := bn, params := bp, constructors := bc, attrs := ba, vis := bv, .. } =>
                    String.beq (show_name_path an) (show_name_path bn)
                        && I64.beq (List.length ap) (List.length bp)
                        && I64.beq (List.length aa) (List.length ba)
                        && vis_same av bv
                        && same_ctors ac bc,
            },
    }

def same_ctors (a : List InductConstructor) (b : List Checked.InductConstructor) : Bool :=
    match a {
        List.empty => match b { List.empty => true, _ => false },
        List.cons ac arest =>
            match b {
                List.empty => false,
                List.cons bc brest =>
                    match ac {
                        InductConstructor.mk { name := an, params := ap, .. } =>
                            match bc {
                                Checked.InductConstructor.mk { name := bn, params := bp, .. } =>
                                    String.beq (show_name_path an) (show_name_path bn)
                                        && I64.beq (List.length ap) (List.length bp)
                                        && same_ctors arest brest,
                            },
                    },
            },
    }

def has_named (ds : List Checked.Decl) (name : String) : Bool :=
    List.any (fn (d : Checked.Decl) => String.beq (show_name_path (Checked.decl_name d)) name) ds

#[test]
def test_conversion_drops_precheck_forms : Bool :=
    match Checked.table_of_groups [DeclGroup.mk (mp1 "a") mixed_decls] {
        Result.err _ => false,
        Result.ok t =>
            I64.beq (List.length t.decls) 5
                && has_named t.decls "a::foo"
                && has_named t.decls "a::Maybe"
                && has_named t.decls "a::Show"
                && has_named t.decls "a::Point"
                && has_named t.decls "a::show_i64",
    }

#[test]
def test_clean_table_validates : Bool :=
    match Checked.table_of_groups [DeclGroup.mk (mp1 "a") mixed_decls] {
        Result.err _ => false,
        Result.ok t => I64.beq (List.length (Checked.validate_table t)) 0,
    }

/// Two modules declaring the same BARE name stay distinct: the key is the
/// qualified spelling, so each lookup answers its own module's def, and
/// each module bucket holds exactly its own declaration.
#[test]
def test_indexes_agree_with_the_flat_list : Bool :=
    let groups : List DeclGroup :=
        [DeclGroup.mk (mp1 "a") [a_def "a::foo"], DeclGroup.mk (mp1 "b") [a_def "b::foo"]] in
    match Checked.table_of_groups groups {
        Result.err _ => false,
        Result.ok t =>
            let a_def_ := Checked.table_def t (qn_of (mp1 "a") (np1 "foo")) in
            let b_def_ := Checked.table_def t (qn_of (mp1 "b") (np1 "foo")) in
            let a_bucket := Checked.table_decls_of_module t (mp1 "a") in
            let b_bucket := Checked.table_decls_of_module t (mp1 "b") in
            let found_a := match a_def_ { Option.some _ => true, Option.none => false } in
            let found_b := match b_def_ { Option.some _ => true, Option.none => false } in
            let any_ := match Checked.table_find t (qn_of (mp1 "a") (np1 "foo")) {
                Option.some _ => true,
                Option.none => false,
            } in
            found_a && found_b && any_
                && I64.beq (List.length a_bucket) 1
                && I64.beq (List.length b_bucket) 1
                && has_named a_bucket "a::foo"
                && has_named b_bucket "b::foo"
                && I64.beq (List.length (Checked.validate_table t)) 0,
    }

#[test]
def test_duplicate_qualified_name_is_rejected : Bool :=
    let doubled : List Decl := [a_def "a::foo", a_def "a::foo"] in
    match Checked.table_of_groups [DeclGroup.mk (mp1 "a") doubled] {
        Result.ok _ => false,
        Result.err msg => String.beq msg "duplicate checked declaration: a::foo",
    }

#[test]
def test_kind_indexes : Bool :=
    match Checked.table_of_groups [DeclGroup.mk (mp1 "a") mixed_decls] {
        Result.err _ => false,
        Result.ok t =>
            let ctor := match Checked.table_ctor t (qn_of (mp1 "a") (np1 "Maybe")) (np1 "some") {
                Option.some _ => true,
                Option.none => false,
            } in
            let method_ := match Checked.table_class_method t (qn_of (mp1 "a") (np1 "Show")) (Identifier.id "show") {
                Option.some _ => true,
                Option.none => false,
            } in
            let ind := match Checked.table_inductive t (qn_of (mp1 "a") (np1 "Maybe")) {
                Option.some _ => true,
                Option.none => false,
            } in
            let cls := match Checked.table_class t (qn_of (mp1 "a") (np1 "Show")) {
                Option.some _ => true,
                Option.none => false,
            } in
            let st := match Checked.table_struct t (qn_of (mp1 "a") (np1 "Point")) {
                Option.some _ => true,
                Option.none => false,
            } in
            ctor && method_ && ind && cls && st
                && I64.beq (List.length t.instances) 1,
    }

/// The gate exists to catch an index that silently lost its entries.
#[test]
def test_gate_catches_a_lost_index : Bool :=
    match Checked.table_of_groups [DeclGroup.mk (mp1 "a") mixed_decls] {
        Result.err _ => false,
        Result.ok t =>
            let broken : Checked.Table := { t with by_name := qn_map_empty } in
            I64.gt (List.length (Checked.validate_table broken)) 0,
    }

/// Two unnamed instances in one module both qualify to `a._`; an instance
/// is dispatched structurally and never looked up by name, so that is not
/// a duplicate.
#[test]
def test_unnamed_instances_do_not_collide : Bool :=
    let decls : List Decl := [an_instance "_" "a.Show", an_instance "_" "a.Eq"] in
    match Checked.table_of_groups [DeclGroup.mk (mp1 "a") decls] {
        Result.err _ => false,
        Result.ok t =>
            I64.beq (List.length t.instances) 2
                && I64.beq (List.length t.decls) 2
                && I64.beq (List.length (Checked.validate_table t)) 0,
    }

// --- The flat builder (the build path's input) -------------------------

/// The build path hands over a flat, qualified list with no group
/// structure; the module half of each name is the only ownership record.
/// Both modules' buckets come out right, and declaration order is kept.
#[test]
def test_flat_builder_recovers_module_buckets : Bool :=
    let decls : List Decl := [a_def "a::foo", a_def "b::bar", a_def "a::baz"] in
    match Checked.table_of_legacy_decls decls {
        Result.err _ => false,
        Result.ok t =>
            let names := List.map (fn (d : Checked.Decl) => show_name_path (Checked.decl_name d)) t.decls in
            let a_bucket := Checked.table_decls_of_module t (mp1 "a") in
            let b_bucket := Checked.table_decls_of_module t (mp1 "b") in
            let order_ok := match names {
                List.cons n0 rest =>
                    match rest {
                        List.cons n1 rest2 =>
                            match rest2 {
                                List.cons n2 _ =>
                                    String.beq n0 "a::foo" && String.beq n1 "b::bar"
                                        && String.beq n2 "a::baz",
                                List.empty => false,
                            },
                        List.empty => false,
                    },
                List.empty => false,
            } in
            let found := match Checked.table_def t (qn_of (mp1 "a") (np1 "baz")) {
                Option.some _ => true,
                Option.none => false,
            } in
            order_ok && found
                && has_named a_bucket "a::foo" && has_named a_bucket "a::baz"
                && has_named b_bucket "b::bar"
                && I64.beq (List.length a_bucket) 2
                && I64.beq (List.length b_bucket) 1
                && I64.beq (List.length (Checked.validate_table t)) 0,
    }

/// An unqualified name breaks the contract (`by_module` would be a lie),
/// so the builder reports it rather than bucketing it under a bare name.
#[test]
def test_flat_builder_rejects_an_unqualified_name : Bool :=
    match Checked.table_of_legacy_decls [a_def "foo"] {
        Result.ok _ => false,
        Result.err msg => String.beq msg "unqualified checked declaration: foo",
    }

/// Duplicate detection is the same on the flat path as on the grouped one.
#[test]
def test_flat_builder_rejects_a_duplicate : Bool :=
    match Checked.table_of_legacy_decls [a_def "a::foo", a_def "a::foo"] {
        Result.ok _ => false,
        Result.err msg => String.beq msg "duplicate checked declaration: a::foo",
    }

/// The checked synthetic inductive a struct stands for must be the legacy
/// one's twin: codegen's `elim_inductives` builds it from `Checked.Struct`
/// now, and a name/ctor/attr drift would change emitted tags and arities.
#[test]
def test_checked_struct_synthetic_matches_legacy : Bool :=
    let f : StructField :=
        StructField.mk (Identifier.id "x") Term.hole Option.none Multiplicity.many in
    let s : Struct := Struct.mk (Identifier.id "a.Point") [f] List.empty Visibility.pub_ in
    let legacy : Inductive := struct_synthetic_inductive s in
    let checked : Checked.Inductive :=
        Checked.struct_synthetic_inductive (Checked.struct_of_struct s) in
    same_checked_inductive legacy checked

/// The same for a class's D5 dictionary inductive (`__Dict_<Cls>`, one
/// hole-typed field per method).
#[test]
def test_checked_dict_synthetic_matches_legacy : Bool :=
    let m : ClassDef := ClassDef.mk (Identifier.id "show") Term.hole Option.none in
    let c : Class :=
        Class.mk (Identifier.id "a.Show") List.empty List.empty [m] Visibility.pub_
            Option.none List.empty in
    let legacy : Inductive := dict_synthetic_inductive c in
    let checked : Checked.Inductive :=
        Checked.dict_synthetic_inductive (Checked.class_of_class c) in
    same_checked_inductive legacy checked
