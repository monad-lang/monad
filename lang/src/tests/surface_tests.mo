/// Pins on the surface->legacy embedding (`lang::surface`). Each one asserts
/// that a `Surface` form embeds to EXACTLY the core term the old lowering
/// built for it, because S3's contract is byte-identical output.

use lang::types {
    AttrArg, Attribute, ClassDef, Con, DebugName, Decl, DeclGroup, Def, FieldPattern, Identifier, Infix,
    InductConstructor, Literal, Location, MatchCase, ModulePath, NamePath, NameSet, NumSuffix,
    OpenFilter, Operator, Scope, ScopeData, ScopeDef, Similar, StructLitField, Term, UseFilter,
    UseItem, Multiplicity, SortLevel, Visibility, field_access_chain, name_map_values,
    name_set_member, sentinel, show_identifier, show_module_path, show_name_path, term_loc,
}
use lib::surface {
    ClassDefS, DeclGroupS, DeclS, DefS, InductiveS, InductConstructorS, InstanceS, ParamS, SCon, SLiteral, SMatchCase,
    SStructLitField, StructS, ClassS, Surface, s_field_access_chain,
    surface_decls_to_legacy, surface_def_to_legacy, surface_strip_ctx,
    surface_to_legacy,
}
use lib::pretty {show_decl, show_decls, show_term}
use lib::cfg {CfgEnv, CfgEnv.empty}
use std::list {List.all, List.any, List.contains_by, List.filter_map, List.intercalate}
use std::map {HashMap}
use std::path {Path}
use lib::scope {
    alias_decls_in_scope, alias_decls_in_scope_s,
    build_scope_from_decls_s, build_scope_from_groups, build_scope_from_groups_s,
    collect_dict_classes, collect_dict_classes_s,
    collect_infixes, collect_infixes_s, decl_groups_flatten, decl_groups_s_flatten,
    add_constraint_dict_params_decls, add_constraint_dict_params_decls_s,
    alias_map_empty, alias_map_insert, OpenAlias,
    collect_open_aliases, collect_open_aliases_s, decl_def_name_s,
    declared_type_names, declared_type_names_s,
    decls_have_aliasable_decls, decls_have_aliasable_decls_s,
    modpath_eq, promote_instance_decl_groups_s, promote_instance_defs, promote_instance_defs_s,
    scope_data_empty,
    resolve_infix_decl_groups, resolve_infix_decl_groups_s,
    resolve_infix_decls, resolve_infix_decls_s,
    resolve_open_alias_decls, resolve_open_alias_decls_s, resolve_open_alias_term_s,
    scope_find_class, scope_find_def_body, scope_find_def_return_type, scope_find_def_sig,
    scope_find_inductive,
}
use lang::module {
    BestEffortElab, DeclGroupTree, ModuleDecls, ModuleInfo, ModuleSource, best_effort_decls,
    best_effort_errors, best_effort_failed, decl_is_priv, decl_is_priv_s,
    drop_priv_decls, drop_priv_decls_s, elaborate_def_typs, elaborate_def_typs_checked,
    elaborate_module_decls_reporting, elaborate_module_decls_reporting_checked,
    embed_modules_and_groups, make_module_source,
    module_decl_first_mote_attr, module_decl_has_mote_attr, module_decl_names,
    module_decl_uses, module_decls_of, module_info_of_source, rewrite_lib_uses,
    surface_decls_to_checked, try_parse_decls_strict,
    checked_elab_decls, checked_elab_errors, checked_elab_failed,
}
use lang::checked {CheckedDecl, checked_decls_of_decls, checked_decls_to_decls}
use lib::elaborate {names_of_decls}
use lib::typecheck::infer {empty_locals}
use parsec::core {ParseResult.fail, ParseResult.success, Text}
use lang::parser {
    decls_parser, decls_parser_located_cfg, decls_parser_located_cfg_s,
    decls_parser_s, decls_parser_strict, decls_parser_strict_s,
}
use lib::typecheck::macro_queue {expand_decls, expand_decls_s}

def named_var (idx : I64) (name : String) : Term :=
    Term.var idx (DebugName.named (Identifier.id name))

def named_surface (idx : I64) (name : String) : Surface :=
    Surface.var idx (DebugName.named (Identifier.id name))

#[test]
def test_surface_if_embeds_as_a_literal_if : Bool :=
    let s : Surface := Surface.if_ (named_surface 0 "a") (named_surface 1 "b") (named_surface 2 "c") in
    let expected : Term :=
        Term.lit (Literal.if_ (named_var 0 "a") (named_var 1 "b") (named_var 2 "c")) in
    Similar.similar (surface_to_legacy s) expected

#[test]
def test_surface_match_embeds_as_a_literal_match : Bool :=
    let sc : SMatchCase :=
        SMatchCase.mk (Identifier.id "Option.some") [Identifier.id "x"]
            (named_surface 0 "x") Option.none Option.none in
    let expected_case : MatchCase :=
        MatchCase.mk (Identifier.id "Option.some") [Identifier.id "x"]
            (named_var 0 "x") Option.none Option.none in
    let expected : Term :=
        Term.lit (Literal.match_ (named_var 0 "v") [expected_case]) in
    Similar.similar (surface_to_legacy (Surface.match_ (named_surface 0 "v") [sc])) expected

#[test]
def test_surface_struct_lit_embeds_as_a_literal_struct_lit : Bool :=
    let s : Surface :=
        Surface.struct_lit [SStructLitField.mk (Identifier.id "x") (Surface.hole)] Option.none in
    let expected : Term :=
        Term.lit (Literal.struct_lit [StructLitField.mk (Identifier.id "x") Term.hole] Option.none) in
    Similar.similar (surface_to_legacy s) expected

#[test]
def test_surface_struct_update_embeds_as_a_literal_struct_update : Bool :=
    let s : Surface :=
        Surface.struct_update (named_surface 0 "base")
            [SStructLitField.mk (Identifier.id "x") (Surface.hole)] in
    let expected : Term :=
        Term.lit (Literal.struct_update (named_var 0 "base")
            [StructLitField.mk (Identifier.id "x") Term.hole]) in
    Similar.similar (surface_to_legacy s) expected

/// A `let ... in match` does not parse in this position and patterns are
/// flat, so the check lives in two small defs.
def loc_fields_are (l : Location) (off : I64) (line : I64) (col : I64) : Bool :=
    match l {
        Location.mk o li c => I64.beq o off && I64.beq li line && I64.beq c col,
    }

def loc_is (l : Option Location) (off : I64) (line : I64) (col : I64) : Bool :=
    match l {
        Option.some loc => loc_fields_are loc off line col,
        Option.none => false,
    }

/// `Similar Term` peels `ctx`, so this pin reads the wrapper directly.
#[test]
def test_surface_ctx_is_preserved : Bool :=
    let loc : Location := Location.mk 5 2 3 in
    loc_is (term_loc (surface_to_legacy (Surface.ctx loc Surface.hole))) 5 2 3

#[test]
def test_surface_immediates_embed_one_for_one : Bool :=
    Similar.similar (surface_to_legacy (Surface.lit (SLiteral.num 42 NumSuffix.i64)))
        (Term.lit (Literal.num 42 NumSuffix.i64)) &&
    Similar.similar (surface_to_legacy (Surface.lit (SLiteral.str "s")))
        (Term.lit (Literal.str "s")) &&
    Similar.similar (surface_to_legacy (Surface.lit (SLiteral.flt "1.5" NumSuffix.f64)))
        (Term.lit (Literal.flt "1.5" NumSuffix.f64))

#[test]
def test_s_field_access_chain_embeds_like_the_legacy_chain : Bool :=
    Similar.similar
        (surface_to_legacy (s_field_access_chain (named_surface 0 "p")
            [Identifier.id "a", Identifier.id "b"]))
        (field_access_chain (named_var 0 "p")
            [Identifier.id "a", Identifier.id "b"])

#[test]
def test_surface_def_embeds_as_the_same_decl : Bool :=
    let ds : DefS := {
        name := NamePath.mk [Identifier.id "f"],
        typ := Surface.hole,
        term := Surface.hole,
        constraints := List.empty,
        attrs := List.empty,
        vis := Visibility.package_private,
        params := List.empty
    } in
    let expected : Decl :=
        Decl.def_d (Def.mk (NamePath.mk [Identifier.id "f"]) Term.hole Term.hole
            List.empty List.empty Visibility.package_private List.empty) in
    String.beq (show_decl (Decl.def_d (surface_def_to_legacy ds))) (show_decl expected)

// ─── S4 C1: the parser's surface entry points ────────────────────────
//
// The `_s` twins must lower EXACTLY what their legacy siblings lower, with
// the embedding left to the caller -- that is the whole contract S4 moves
// into `lang/module.mo`. The sources below cover the constructs whose
// lowered form is easy to get wrong (the four surface forms, an infix, a
// `use`/`open` pair, a macro definition and a term-position call, and a
// `#[cfg]`-gated declaration).

def c1_sources : List String := [
    "def f (x : Bool) : I64 := if x then 1 else 2\ndef g : I64 := 3",
    "type T { mk (a : I64) }\ndef h (t : T) : I64 := match t { T.mk a => a }",
    "struct P { x : I64, y : I64 := 0 }\ndef q (p : P) : I64 := p.x",
    "type P2 { mkp (x : I64) }\ndef u (p : P2) : P2 := { p with x := 2 }",
    "infix (>>=) := Monad.bind\ndef r : I64 := 1 >>= 2",
    "use std::list {List.length}\nopen IO {println}\ndef s : I64 := 9",
    "defmacro double x := x + x\ndef t : I64 := double! 3",
    "defmacro make T := decls { def made : I64 := 0 }\ndef v : I64 := 0",
    "with Ns { def a : I64 := 1\ndef b : I64 := 2 }\ndef w : I64 := 3",
    "#[cfg {feature := \"x\"}] def c : I64 := 1\ndef d : I64 := 2",
]

def c1_legacy_parse (src : String) : String :=
    match decls_parser (Text.of_string src) {
        ParseResult.success _ ds => show_decls ds,
        ParseResult.fail _ => "<fail>",
    }

def c1_surface_parse (src : String) : String :=
    match decls_parser_s (Text.of_string src) {
        ParseResult.success _ ds_s => show_decls (surface_decls_to_legacy ds_s),
        ParseResult.fail _ => "<fail>",
    }

#[test]
def test_decls_parser_s_embeds_like_decls_parser : Bool :=
    List.all (fn (src : String) => String.beq (c1_surface_parse src) (c1_legacy_parse src)) c1_sources

#[test]
def test_decls_parser_located_cfg_s_embeds_like_the_legacy_cfg_entry : Bool :=
    List.all (fn (src : String) =>
        String.beq
            (match decls_parser_located_cfg_s CfgEnv.empty (Text.of_string src) {
                ParseResult.success _ ds_s => show_decls (surface_decls_to_legacy ds_s),
                ParseResult.fail _ => "<fail>",
            })
            (match decls_parser_located_cfg CfgEnv.empty (Text.of_string src) {
                ParseResult.success _ ds => show_decls ds,
                ParseResult.fail _ => "<fail>",
            })) c1_sources

#[test]
def test_decls_parser_strict_s_embeds_like_the_legacy_strict_entry : Bool :=
    List.all (fn (src : String) =>
        String.beq
            (match decls_parser_strict_s (Text.of_string src) {
                ParseResult.success _ ds_s => show_decls (surface_decls_to_legacy ds_s),
                ParseResult.fail _ => "<fail>",
            })
            (match decls_parser_strict (Text.of_string src) {
                ParseResult.success _ ds => show_decls ds,
                ParseResult.fail _ => "<fail>",
            })) c1_sources

/// The point of the twin: the four surface forms arrive as `Surface`
/// constructors, never as the `Literal` cases core `Term` spells them with
/// (that is what makes the pre-check passes able to see them). A def's own
/// `term` is its param LAMBDA chain, so the one param is peeled first.
#[test]
def test_decls_parser_s_keeps_surface_forms_out_of_literals : Bool :=
    match decls_parser_s (Text.of_string "def f (x : Bool) : I64 := if x then 1 else 2") {
        ParseResult.success _ ds_s =>
            match ds_s {
                List.cons d _ =>
                    match d {
                        DeclS.def_ds def_ =>
                            match surface_strip_ctx def_.term {
                                Surface.lam b typ body =>
                                    match surface_strip_ctx body {
                                        Surface.if_ one two three => true,
                                        _ => false,
                                    },
                                _ => false,
                            },
                        _ => false,
                    },
                List.empty => false,
            },
        ParseResult.fail _ => false,
    }

// ─── S4 C2: the expansion pass, hand built ───────────────────────────
//
// The corpus differential (`lang/src/surface_expand_tests.mo`) runs real
// macro-heavy sources; this covers the declaration kinds a source can
// spell but that list does not happen to contain (a `with` block, a
// file-level mote attribute, an `infix`), plus every pass-through arm.

def c2_plain_def (name : String) : DefS :=
    DefS.mk (NamePath.mk [Identifier.id name]) Surface.hole Surface.hole
        List.empty List.empty Visibility.package_private List.empty

def c2_forms : List DeclS := [
    DeclS.def_ds (c2_plain_def "d"),
    DeclS.scoped_open_ds (NamePath.mk [Identifier.id "Ns"]) OpenFilter.open_all
        (DeclS.def_ds (c2_plain_def "inner")),
    DeclS.infix_ds (Operator.mk "+.") (NamePath.mk [Identifier.id "Add", Identifier.id "add"])
        Visibility.package_private,
    DeclS.use_ds (ModulePath.mk [Identifier.id "std", Identifier.id "list"]) UseFilter.use_bare false,
    DeclS.open_ds (NamePath.mk [Identifier.id "IO"]) OpenFilter.open_all,
    DeclS.mote_ds (Attribute.mk (Identifier.id "mote") List.empty),
]

#[test]
def test_expand_decls_s_embeds_like_the_legacy_expansion : Bool :=
    String.beq
        (show_decls (surface_decls_to_legacy (expand_decls_s c2_forms)))
        (show_decls (expand_decls (surface_decls_to_legacy c2_forms)))

#[test]
def test_expand_decls_s_keeps_the_decl_count : Bool :=
    I64.beq (List.length (expand_decls_s c2_forms)) (List.length c2_forms)

// --- C4: the load-time metadata walks on the surface tree ----------------
//
// Each accessor's surface arm must answer exactly what its expanded arm
// (the already-trusted legacy walk) answers, over a list that spells every
// name-carrying declaration kind.

def c4_ctor (name : String) : InductConstructorS :=
    InductConstructorS.mk (NamePath.mk [Identifier.id name]) List.empty Surface.hole

def c4_forms : List DeclS := [
    DeclS.use_ds (ModulePath.mk [Identifier.id "std", Identifier.id "list"])
        (UseFilter.use_items [UseItem.use_name (Identifier.id "List.map")]) true,
    DeclS.def_ds (c2_plain_def "top"),
    DeclS.inductive_ds (InductiveS.mk (NamePath.mk [Identifier.id "Box"]) List.empty Surface.hole
        [c4_ctor "box"] List.empty Visibility.package_private),
    DeclS.struct_ds (StructS.mk (Identifier.id "Point") List.empty List.empty
        Visibility.package_private),
    DeclS.class_ds (ClassS.mk (Identifier.id "Show") List.empty List.empty List.empty
        Visibility.package_private Option.none List.empty),
    DeclS.instance_ds (InstanceS.mk (Identifier.id "showI64")
        (NamePath.mk [Identifier.id "Show"]) List.empty List.empty
        Visibility.package_private List.empty List.empty),
    DeclS.use_ds (ModulePath.mk [Identifier.id "lib", Identifier.id "io"]) UseFilter.use_bare false,
    DeclS.mote_ds (Attribute.mk (Identifier.id "mote") List.empty),
]

def c4_both (ds : List DeclS) : Pair (List ModulePath) (List ModulePath) :=
    Pair.pair (module_decl_uses (ModuleDecls.surface_d ds))
        (module_decl_uses (ModuleDecls.expanded_d (surface_decls_to_legacy ds)))

def modpaths_agree (p : Pair (List ModulePath) (List ModulePath)) : Bool :=
    match p {
        Pair.pair a b =>
            I64.beq (List.length a) (List.length b)
                && List.all (fn x => List.contains_by modpath_eq x b) a,
    }

#[test]
def test_module_decl_uses_agrees_on_both_arms : Bool :=
    modpaths_agree (c4_both c4_forms)

def names_agree (a : List String) (b : List String) : Bool :=
    I64.beq (List.length a) (List.length b)
        && List.all (fn x => List.contains_by String.beq x b) a

#[test]
def test_module_decl_names_agrees_on_both_arms : Bool :=
    names_agree
        (module_decl_names (ModuleDecls.surface_d c4_forms))
        (module_decl_names (ModuleDecls.expanded_d (surface_decls_to_legacy c4_forms)))

def attr_presence_agrees (a : Option Attribute) (b : Option Attribute) : Bool :=
    match a {
        Option.some _ => match b { Option.some _ => true, Option.none => false },
        Option.none => match b { Option.some _ => false, Option.none => true },
    }

#[test]
def test_module_decl_first_mote_attr_agrees_on_both_arms : Bool :=
    attr_presence_agrees
        (module_decl_first_mote_attr (ModuleDecls.surface_d c4_forms))
        (module_decl_first_mote_attr (ModuleDecls.expanded_d (surface_decls_to_legacy c4_forms)))
        && attr_presence_agrees
            (module_decl_first_mote_attr (ModuleDecls.surface_d c2_forms))
            (module_decl_first_mote_attr
                (ModuleDecls.expanded_d (surface_decls_to_legacy c2_forms)))

#[test]
def test_module_decl_has_mote_attr_agrees_on_both_arms : Bool :=
    let a : Bool := module_decl_has_mote_attr (ModuleDecls.surface_d c4_forms) in
    let b : Bool :=
        module_decl_has_mote_attr (ModuleDecls.expanded_d (surface_decls_to_legacy c4_forms)) in
    if a then b else Bool.not b

def c5_priv_def (name : String) (vis : Visibility) : DeclS :=
    DeclS.def_ds (DefS.mk (NamePath.mk [Identifier.id name]) Surface.hole Surface.hole
        List.empty List.empty vis List.empty)

/// Every `DeclS` that carries a visibility, priv and non-priv, on top of the
/// c2/c4 forms (which cover the constructors that carry none).
def c5_priv_forms : List DeclS :=
    List.append [
        c5_priv_def "hidden" Visibility.priv_,
        c5_priv_def "shown" Visibility.package_private,
        DeclS.inductive_ds (InductiveS.mk (NamePath.mk [Identifier.id "HidT"]) List.empty
            Surface.hole [c4_ctor "hid_t"] List.empty Visibility.priv_),
        DeclS.struct_ds (StructS.mk (Identifier.id "HidS") List.empty List.empty Visibility.priv_),
        DeclS.class_ds (ClassS.mk (Identifier.id "HidC") List.empty List.empty List.empty
            Visibility.priv_ Option.none List.empty),
        DeclS.instance_ds (InstanceS.mk (Identifier.id "hidI")
            (NamePath.mk [Identifier.id "Show"]) List.empty List.empty Visibility.priv_
            List.empty List.empty),
    ] c4_forms

#[test]
def test_drop_priv_decls_s_agrees_with_the_legacy_twin : Bool :=
    String.beq (show_decls (surface_decls_to_legacy (drop_priv_decls_s c5_priv_forms)))
        (show_decls (drop_priv_decls (surface_decls_to_legacy c5_priv_forms)))

#[test]
def test_decl_is_priv_s_agrees_with_the_legacy_twin : Bool :=
    let hidden : Decl :=
        Decl.def_d (Def.mk (NamePath.mk [Identifier.id "hidden"]) Term.hole Term.hole
            List.empty List.empty Visibility.priv_ List.empty) in
    let shown : Decl :=
        Decl.def_d (Def.mk (NamePath.mk [Identifier.id "shown"]) Term.hole Term.hole
            List.empty List.empty Visibility.package_private List.empty) in
    decl_is_priv_s (c5_priv_def "hidden" Visibility.priv_)
        && decl_is_priv hidden
        && Bool.not (decl_is_priv_s (c5_priv_def "shown" Visibility.package_private))
        && Bool.not (decl_is_priv shown)

/// One `Path` for the entry tests, so neither adds a `Path.unsafe` (the
/// style ratchet's `path_ctor_outside_std`).
def c5_test_path : Path := Path.unsafe "t.mo"

/// C6: the module's `info` is the RAW embed (codegen's and the cache's view)
/// and its group stays on the SURFACE tree until the entry resolves it. The
/// surface carrier proves the entry did not eagerly embed the group.
#[test]
def test_entry_keeps_raw_info_and_surface_group : Bool :=
    let info : ModuleInfo :=
        ModuleInfo.mk (ModulePath.mk [Identifier.id "t"]) c5_test_path
            (ModuleDecls.surface_d c4_forms) in
    match embed_modules_and_groups false List.empty [info] List.empty List.empty {
        Pair.pair mods groups =>
            let expected : String := show_decls (surface_decls_to_legacy c4_forms) in
            let own_ok : Bool :=
                match mods {
                    List.cons m rest =>
                        String.beq (show_decls (module_decls_of m)) expected
                            && List.is_empty rest,
                    List.empty => false,
                } in
            let grouped : String :=
                match groups {
                    List.cons g _rest =>
                        match g {
                            DeclGroupTree.surface_g sg =>
                                show_decls (surface_decls_to_legacy sg.decls),
                            DeclGroupTree.legacy_g _ => "",
                        },
                    List.empty => "",
                } in
            own_ok && String.beq grouped expected,
    }

/// A `priv` declaration that a non-target module loses is dropped on the
/// SURFACE tree, while the module's own list (codegen, the cache) keeps it.
#[test]
def test_entry_drops_priv_on_the_surface_tree_only : Bool :=
    let info : ModuleInfo :=
        ModuleInfo.mk (ModulePath.mk [Identifier.id "t"]) c5_test_path
            (ModuleDecls.surface_d c5_priv_forms) in
    let other : ModulePath := ModulePath.mk [Identifier.id "other"] in
    match embed_modules_and_groups false [other] [info] List.empty List.empty {
        Pair.pair mods groups =>
            let in_module : I64 :=
                match mods {
                    List.cons m _rest => List.length (module_decls_of m),
                    List.empty => 0,
                } in
            let in_group : I64 :=
                match groups {
                    List.cons g _rest =>
                        match g {
                            DeclGroupTree.surface_g sg => List.length sg.decls,
                            DeclGroupTree.legacy_g lg => List.length lg.decls,
                        },
                    List.empty => 0,
                } in
            I64.beq in_module (I64.add (List.length c4_forms) 6)
                && I64.beq in_group (I64.add (List.length c4_forms) 1),
    }

#[test]
def test_module_info_of_source_matches_the_legacy_pipeline : Bool :=
    let src : String := "use lib::io\npub def f : I64 := 1\n" in
    let ms : ModuleSource :=
        make_module_source (ModulePath.mk [Identifier.id "t"]) "tmote"
            (Path.unsafe "t.mo") src in
    match module_info_of_source ms {
        Result.err _ => false,
        Result.ok info =>
            match try_parse_decls_strict src Option.none {
                Result.err _ => false,
                Result.ok raw =>
                    String.beq (show_decls (module_decls_of info))
                        (show_decls (rewrite_lib_uses "tmote" raw)),
            }
    }

// ─── S4 C6: infix resolution on the surface tree ─────────────────────
//
// The `_s` resolver must produce the SAME embedded declarations as the
// legacy resolver. The corpus covers an unqualified operator, a plain-def
// target, comparison and arithmetic precedence, a `scoped_open` wrapper
// (the only decl arm that recurses), and a macro definition.

def c6_sources : List String := [
    "infix (>>=) := Monad.bind\ndef r : I64 := 1 >>= 2",
    "infix (++) := List.append\ndef xs : I64 := 1 ++ 2",
    "infix (==) := BEq.beq\ndef b : Bool := 1 == 2",
    "infix (+) := I64.add\ndef n : I64 := 1 + 2 * 3",
    "with Ns { def a : I64 := 1 + 2 }",
    "defmacro double x := x + x\ndef t : I64 := double! 3",
]

def c6_legacy_resolved (src : String) : String :=
    match decls_parser (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds =>
            let infixes : List Infix := collect_infixes ds in
            show_decls (resolve_infix_decls infixes ds),
    }

def c6_surface_resolved (src : String) : String :=
    match decls_parser_s (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds_s =>
            let infixes : List Infix := collect_infixes_s ds_s in
            show_decls (surface_decls_to_legacy (resolve_infix_decls_s infixes ds_s)),
    }

#[test]
def test_resolve_infix_decls_s_agrees_with_the_legacy_resolver : Bool :=
    List.all (fn (src : String) => String.beq (c6_surface_resolved src) (c6_legacy_resolved src))
        c6_sources

#[test]
def test_resolve_infix_decl_groups_s_agrees_with_the_legacy_twin : Bool :=
    let p : ModulePath := ModulePath.mk [Identifier.id "t"] in
    List.all (fn (src : String) =>
        match decls_parser_s (Text.of_string src) {
            ParseResult.fail _ => false,
            ParseResult.success _ ds_s =>
                let legacy : List Decl := surface_decls_to_legacy ds_s in
                let infixes_s : List Infix := collect_infixes_s ds_s in
                let infixes : List Infix := collect_infixes legacy in
                let gs_s : List DeclGroupS := [DeclGroupS.mk p ds_s] in
                let gs : List DeclGroup := [DeclGroup.mk p legacy] in
                String.beq
                    (show_decls
                        (surface_decls_to_legacy
                            (decl_groups_s_flatten (resolve_infix_decl_groups_s infixes_s gs_s))))
                    (show_decls (decl_groups_flatten (resolve_infix_decl_groups infixes gs))),
        }) c6_sources

#[test]
def test_resolve_infix_decls_s_is_idempotent : Bool :=
    List.all (fn (src : String) =>
        match decls_parser_s (Text.of_string src) {
            ParseResult.fail _ => false,
            ParseResult.success _ ds_s =>
                let infixes : List Infix := collect_infixes_s ds_s in
                let once : List DeclS := resolve_infix_decls_s infixes ds_s in
                String.beq
                    (show_decls (surface_decls_to_legacy (resolve_infix_decls_s infixes once)))
                    (show_decls (surface_decls_to_legacy once)),
        }) c6_sources

// ─── S4 C7: instance promotion on the surface tree ───────────────────
//
// Promotion MINTS declaration names (and a `Surface.con` dictionary value),
// so a divergence is an emitted-symbol change. The corpus covers an
// implemented method, a class default that substitutes the class param, a
// second class, and an infix inside an instance body (the C6 -> C7 chain).

def c7_sources : List String := [
    "class Foo A {\n    def foo (a : A) : A\n    def bar (a : A) : A := a\n}\n"
        ++ "instance Foo I64 {\n    def foo x := x\n}\n",
    "class Show A {\n    def show (a : A) : String\n}\ninstance Show I64 {\n    def show x := \"i\"\n}\n",
    "infix (>>=) := Monad.bind\nclass Foo A {\n    def foo (a : A) : A\n}\n"
        ++ "instance Foo I64 {\n    def foo x := x >>= x\n}\n",
]

def c7_promoted_legacy (src : String) : String :=
    match decls_parser (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds => show_decls (promote_instance_defs ds),
    }

def c7_promoted_surface (src : String) : String :=
    match decls_parser_s (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds_s =>
            show_decls (surface_decls_to_legacy (promote_instance_defs_s ds_s)),
    }

#[test]
def test_surface_con_embeds_as_term_con : Bool :=
    let targs : List (Option Term) := [Option.some (named_var (0 - 1) "a"), Option.none] in
    let sargs : List (Option Surface) := [Option.some (named_surface (0 - 1) "a"), Option.none] in
    let dn : NamePath := NamePath.mk [Identifier.id "D"] in
    let expected : Con := Con.mk (Identifier.id "mk") dn 2 targs in
    let s : Surface := Surface.con (SCon.mk (Identifier.id "mk") dn 2 sargs) in
    Similar.similar (surface_to_legacy s) (Term.con expected)

#[test]
def test_promote_instance_defs_s_agrees_with_the_legacy_twin : Bool :=
    List.all (fn (src : String) =>
        let legacy : String := c7_promoted_legacy src in
        Bool.not (String.beq legacy "<fail>")
            && String.beq (c7_promoted_surface src) legacy) c7_sources

def c7_a_param : ParamS :=
    ParamS.mk (Identifier.id "A") (Surface.sort (SortLevel.concrete 1))
        Multiplicity.many Option.none List.empty

def c7_a_ref : Surface := Surface.var (0 - 1) (DebugName.named (Identifier.id "A"))

def c7_foo_class : ClassS :=
    ClassS.mk (Identifier.id "Foo") (List.cons c7_a_param List.empty) List.empty
        (List.cons (ClassDefS.mk (Identifier.id "foo") c7_a_ref Option.none) List.empty)
        Visibility.package_private Option.none List.empty

def c7_foo_i64_def : DefS :=
    DefS.mk (NamePath.mk (List.cons (Identifier.id "foo") List.empty)) c7_a_ref c7_a_ref
        List.empty List.empty Visibility.package_private List.empty

def c7_foo_i64_instance : InstanceS :=
    InstanceS.mk (Identifier.id "_") (NamePath.mk (List.cons (Identifier.id "Foo") List.empty))
        List.empty (List.cons (Surface.var (0 - 1) (DebugName.named (Identifier.id "I64"))) List.empty)
        Visibility.package_private List.empty (List.cons c7_foo_i64_def List.empty)

def c7_foo_groups : List DeclGroupS :=
    List.cons
        (DeclGroupS.mk (ModulePath.mk (List.cons (Identifier.id "t") List.empty))
            (List.cons (DeclS.class_ds c7_foo_class) List.empty))
        (List.cons
            (DeclGroupS.mk (ModulePath.mk (List.cons (Identifier.id "t") List.empty))
                (List.cons (DeclS.instance_ds c7_foo_i64_instance) List.empty))
            List.empty)

def decls_s_have_def_named (decls : List DeclS) (name : String) : Bool :=
    List.any (fn (d : DeclS) =>
        match d {
            DeclS.def_ds df => String.beq (show_name_path df.name) name,
            _ => false,
        }) decls

/// The class lives in group 0 and the instance in group 1; promotion finds
/// it only if the table is collected over the WHOLE flattened list. One
/// appended group per input group, empty ones included.
#[test]
def test_promote_decl_groups_s_global_class_table : Bool :=
    let promoted : List DeclGroupS := promote_instance_decl_groups_s c7_foo_groups in
    I64.beq (List.length promoted) (I64.mul 2 (List.length c7_foo_groups))
        && List.any (fn (g : DeclGroupS) =>
            match g {
                DeclGroupS.mk _ decls => decls_s_have_def_named decls "Foo_I64_foo",
            }) promoted

// ─── S4 C8: dict-parameter insertion on the surface tree ─────────────

def c8_sources : List String := [
    "class Add A {\n    def add (a : A) (b : A) : A\n}\ndef twice [Add A] (x : A) : A := Add.add x x\n",
    "class Show A {\n    def show (a : A) : String\n}\ndef shout [Show A] (x : A) : String := Show.show x\n",
]

def c8_prepared_legacy (src : String) : String :=
    match decls_parser (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds => show_decls (add_constraint_dict_params_decls ds),
    }

def c8_prepared_surface (src : String) : String :=
    match decls_parser_s (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds_s =>
            show_decls (surface_decls_to_legacy (add_constraint_dict_params_decls_s ds_s)),
    }

#[test]
def test_add_constraint_dict_params_decls_s_agrees_with_the_legacy_twin : Bool :=
    List.all (fn (src : String) =>
        let legacy : String := c8_prepared_legacy src in
        Bool.not (String.beq legacy "<fail>")
            && String.beq (c8_prepared_surface src) legacy) c8_sources

def c8_chain_legacy (src : String) : String :=
    match decls_parser (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds =>
            let infixes : List Infix := collect_infixes ds in
            let resolved : List Decl := resolve_infix_decls infixes ds in
            let promoted : List Decl := promote_instance_defs resolved in
            show_decls (add_constraint_dict_params_decls promoted),
    }

def c8_chain_surface (src : String) : String :=
    match decls_parser_s (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds_s =>
            let infixes : List Infix := collect_infixes_s ds_s in
            let resolved : List DeclS := resolve_infix_decls_s infixes ds_s in
            let promoted : List DeclS := promote_instance_defs_s resolved in
            show_decls (surface_decls_to_legacy (add_constraint_dict_params_decls_s promoted)),
    }

/// The entry's whole pre-check chain, end to end, over one source that
/// exercises all three passes at once: an infix inside an instance body, the
/// instance's promoted dict value, and a constrained def gaining a dict
/// parameter.
#[test]
def test_prepare_chain_s_agrees_with_the_legacy_chain : Bool :=
    let src : String :=
        "infix (+) := I64.add\nclass Add A {\n    def add (a : A) (b : A) : A\n}\n"
            ++ "instance Add I64 {\n    def add a b := a + b\n}\n"
            ++ "def twice [Add A] (x : A) : A := Add.add x x\n" in
    let legacy : String := c8_chain_legacy src in
    Bool.not (String.beq legacy "<fail>")
        && String.beq (c8_chain_surface src) legacy

// ─── S5.1: open/use alias resolution on the surface tree ─────────────
//
// Qualification must run before the surface pre-check chain (promotion
// reads an instance's module off its QUALIFIED name), so the alias
// rewriter has a surface twin. It must agree with the legacy walker arm
// for arm -- including the two deliberate omissions (a lambda's
// annotation and `Def.typ`), and the binder shadowing that makes a bare
// import name stop applying inside a `fn`/`let`/match binder.

def s51_names : HashMap String String :=
    let m0 : HashMap String String := alias_map_empty in
    let m1 : HashMap String String := alias_map_insert "read_file" "std.io.read_file" m0 in
    let m2 : HashMap String String := alias_map_insert "println" "IO.println" m1 in
    alias_map_insert "Show" "std.show.Show" m2

def s51_sources : List String := [
    "def f : I64 := read_file 1",
    "def f (read_file : I64) : I64 := read_file",
    "def f : I64 -> I64 := fn (read_file : I64) => read_file",
    "def f (n : I64) : I64 := let println := n in println",
    "def f (n : I64) : I64 := match n { println => println }",
    "struct P { x : I64 := read_file 1 }",
    "class [Show A] C A { def show (a : A) : I64 := println 1 }",
    "instance Show I64 { def show (a : I64) : I64 := read_file a }",
    "def f (x : Show) : I64 := println x",
]

def s51_legacy_resolved (src : String) : String :=
    match decls_parser (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds => show_decls (resolve_open_alias_decls s51_names ds),
    }

def s51_surface_resolved (src : String) : String :=
    match decls_parser_s (Text.of_string src) {
        ParseResult.fail _ => "<fail>",
        ParseResult.success _ ds_s =>
            show_decls (surface_decls_to_legacy (resolve_open_alias_decls_s s51_names ds_s)),
    }

#[test]
def test_resolve_open_alias_decls_s_agrees_with_the_legacy_resolver : Bool :=
    List.all (fn (src : String) =>
        let legacy := s51_legacy_resolved src in
        Bool.not (String.beq legacy "<fail>")
            && String.beq (s51_surface_resolved src) legacy) s51_sources

/// A promoted dictionary value is the only producer of `Surface.con`; its
/// arguments must go through the same rewrite as any other term.
/// The constructor's first argument, rendered -- one match per level,
/// because a nested `List.cons (Option.some (Term.var _ dbg)) _` pattern
/// does not parse (see the C7 notes).
def con_first_arg (c : Con) : String :=
    match c {
        Con.mk { args, .. } => match args {
            List.empty => "<none>",
            List.cons first _ => match first {
                Option.none => "<none>",
                Option.some t => match t {
                    Term.var _ dbg => show_name_path_of_dbg dbg,
                    _ => "<other>",
                },
            },
        },
    }

def show_name_path_of_dbg (dbg : DebugName) : String :=
    match dbg {
        DebugName.named id => show_name_path (NamePath.mk [id]),
        DebugName.unnamed => "<unnamed>",
    }

#[test]
def test_resolve_open_alias_term_s_rewrites_con_arguments : Bool :=
    let arg : Surface := Surface.var 0 (DebugName.named (Identifier.id "read_file")) in
    let con : SCon :=
        SCon.mk (Identifier.id "mk") (NamePath.mk [Identifier.id "D"]) 1 [Option.some arg] in
    match surface_to_legacy (resolve_open_alias_term_s s51_names (Surface.con con)) {
        Term.con c => String.beq (con_first_arg c) "std.io.read_file",
        _ => false,
    }

def alias_texts (as : List OpenAlias) : List String :=
    List.map (fn (a : OpenAlias) =>
        String.concat a.bare_name (String.concat "=" a.qualified_name)) as

#[test]
def test_collect_open_aliases_s_agrees_with_the_legacy_collector : Bool :=
    let src : String :=
        "use lib::io {read_file, println}\nopen IO {println}\nuse lib::path {Path}\ndef f : I64 := 1\n" in
    match decls_parser (Text.of_string src) {
        ParseResult.fail _ => false,
        ParseResult.success _ ds =>
            match decls_parser_s (Text.of_string src) {
                ParseResult.fail _ => false,
                ParseResult.success _ ds_s =>
                    let legacy : List String := alias_texts (collect_open_aliases ds) in
                    let surface : List String := alias_texts (collect_open_aliases_s ds_s) in
                    I64.beq (List.length legacy) (List.length surface)
                        && List.all (fn (t : String) => List.contains_by String.beq t surface) legacy,
            },
    }

#[test]
def test_decl_def_name_s_names_the_same_four_kinds : Bool :=
    let src : String :=
        "def d : I64 := 1\ntype T { c }\nstruct S { x : I64 }\nclass C A { def m (a : A) : A }\n"
            ++ "use lib::io {read_file}\ninfix (+) := I64.add\n" in
    match decls_parser_s (Text.of_string src) {
        ParseResult.fail _ => false,
        ParseResult.success _ ds_s =>
            let named : List String := List.filter_map (fn (d : DeclS) =>
                match decl_def_name_s d {
                    Option.some n => Option.some (show_name_path n),
                    Option.none => Option.none,
                }) ds_s in
            I64.beq (List.length named) 4
                && List.contains_by String.beq "d" named
                && List.contains_by String.beq "T" named
                && List.contains_by String.beq "S" named
                && List.contains_by String.beq "C" named,
    }

// ─── S5.3: the scope build over the surface tree ─────────────────────
//
// `build_scope_from_groups_s` must answer exactly the `ScopeData`
// `build_scope_from_groups` answers from the embedded tree. Each pin
// compares a rendered view of the tables the checker reads -- every
// registered def (name, owner module, signature, body: pass-2 alias
// entries included), plus a probe of type/class lookups -- rather than
// asserting one hardcoded string, so a rendering change can never mask a
// table difference.

/// One source that spells every pass-1 registration kind plus both pass-2
/// forms, and a dotted def name (`IO.println`) an `open IO {println}`
/// aliases to a bare `println` (a `NamePath` key is its rendering, so
/// `[IO, println]` and `["IO.println"]` are the same key).
def s53_src : String :=
    "use std::list {List.length}\n"
        ++ "def IO.println (x : I64) : I64 := x\n"
        ++ "open IO {println}\n"
        ++ "def foo (x : I64) : I64 := x + 1\n"
        ++ "type Colour { red, green }\n"
        ++ "struct Point { x : I64, y : I64 }\n"
        ++ "class Show2 A { def show2 (a : A) : String }\n"
        ++ "instance Show2 I64 { def show2 x := \"i\" }\n"

def s53_base_src : String := "def IO.println (x : I64) : I64 := x\n"

def s53_open_src : String := "open IO {println}\n"

def s53_scope_of (sd : ScopeData) : Scope := {
    module_id := ModulePath.mk List.empty,
    scope := sd,
    parent := Option.none,
    elaboration_pass := false,
}

def s53_def_view (d : ScopeDef) : String :=
    String.concat (show_name_path d.name)
        (String.concat "@"
            (String.concat (show_module_path d.module)
                (String.concat ":"
                    (String.concat (show_term d.sig) (String.concat "/" (show_term d.body))))))

def s53_defs_view (sd : ScopeData) : String :=
    List.intercalate ";" (List.map s53_def_view (name_map_values sd.def_refs))

def s53_opt_term (t : Option Term) : String :=
    match t {
        Option.some x => show_term x,
        Option.none => "<none>",
    }

def s53_probe_names : List NamePath := [
    NamePath.mk [Identifier.id "foo"],
    NamePath.mk [Identifier.id "println"],
    NamePath.mk [Identifier.id "IO.println"],
    NamePath.mk [Identifier.id "Colour"],
    NamePath.mk [Identifier.id "red"],
    NamePath.mk [Identifier.id "Point"],
    NamePath.mk [Identifier.id "Show2"],
    NamePath.mk [Identifier.id "show2"],
]

def s53_lookup_view (name : NamePath) (sc : Scope) : String :=
    String.concat (show_name_path name)
        (String.concat "|"
            (String.concat (s53_opt_term (scope_find_def_sig name sc))
                (String.concat "|"
                    (String.concat (s53_opt_term (scope_find_def_return_type name sc))
                        (String.concat "|" (s53_opt_term (scope_find_def_body name sc)))))))

def s53_ctor_view (c : InductConstructor) : String := show_name_path c.name

def s53_ind_view (name : NamePath) (sc : Scope) : String :=
    match scope_find_inductive name sc {
        Result.ok ind =>
            String.concat (show_name_path ind.name)
                (String.concat ":" (List.intercalate "," (List.map s53_ctor_view ind.constructors))),
        Result.err _ => "<none>",
    }

def s53_method_view (m : ClassDef) : String := show_identifier m.name

def s53_class_view (name : NamePath) (sc : Scope) : String :=
    match scope_find_class name sc {
        Option.some cls =>
            String.concat (show_identifier cls.name)
                (String.concat ":" (List.intercalate "," (List.map s53_method_view cls.methods))),
        Option.none => "<none>",
    }

def s53_lookup_views (sd : ScopeData) : String :=
    let sc : Scope := s53_scope_of sd in
    List.intercalate ";"
        (List.map (fn (n : NamePath) =>
            String.concat (s53_lookup_view n sc)
                (String.concat "~" (String.concat (s53_ind_view n sc) (String.concat "~" (s53_class_view n sc)))))
            s53_probe_names)

def s53_view (sd : ScopeData) : String :=
    String.concat (s53_defs_view sd) (String.concat "#" (s53_lookup_views sd))

def s53_legacy_groups (groups : List DeclGroupS) : List DeclGroup :=
    List.map (fn (g : DeclGroupS) => DeclGroup.mk g.path (surface_decls_to_legacy g.decls)) groups

#[test]
def test_build_scope_from_groups_s_agrees_with_the_legacy_build : Bool :=
    match decls_parser_s (Text.of_string s53_src) {
        ParseResult.fail _ => false,
        ParseResult.success _ ds_s =>
            let path : ModulePath := ModulePath.mk [Identifier.id "t"] in
            let groups_s : List DeclGroupS := [DeclGroupS.mk path ds_s] in
            String.beq
                (s53_view (build_scope_from_groups_s groups_s))
                (s53_view (build_scope_from_groups (s53_legacy_groups groups_s))),
    }

/// The group fold's whole point: each group's declarations carry THAT
/// group's module path, so a cross-module qualified reference can
/// pair-match the owner. The rendered view includes the owner, so a fold
/// that stamped one path on everything would fail here.
#[test]
def test_build_scope_from_groups_s_stamps_each_group_owner : Bool :=
    let src_a : String := "def alpha : I64 := 1" in
    let src_b : String := "def beta : I64 := 2" in
    match decls_parser_s (Text.of_string src_a) {
        ParseResult.fail _ => false,
        ParseResult.success _ da =>
            match decls_parser_s (Text.of_string src_b) {
                ParseResult.fail _ => false,
                ParseResult.success _ db =>
                    let pa : ModulePath := ModulePath.mk [Identifier.id "a"] in
                    let pb : ModulePath := ModulePath.mk [Identifier.id "b"] in
                    let groups_s : List DeclGroupS := [DeclGroupS.mk pa da, DeclGroupS.mk pb db] in
                    let sd : ScopeData := build_scope_from_groups_s groups_s in
                    let view : String := s53_defs_view sd in
                    String.beq view (s53_defs_view (build_scope_from_groups (s53_legacy_groups groups_s)))
                        && String.contains view "alpha@a:"
                        && String.contains view "beta@b:"
                        && Bool.not (String.contains view "alpha@b:")
                        && Bool.not (String.contains view "beta@a:"),
            },
    }

#[test]
def test_decls_have_aliasable_decls_s_agrees_with_the_legacy_predicate : Bool :=
    match decls_parser_s (Text.of_string s53_src) {
        ParseResult.fail _ => false,
        ParseResult.success _ ds_s =>
            let ds : List Decl := surface_decls_to_legacy ds_s in
            decls_have_aliasable_decls_s ds_s && decls_have_aliasable_decls ds,
    }

#[test]
def test_collect_dict_classes_s_agrees_with_the_legacy_seed : Bool :=
    match decls_parser_s (Text.of_string s53_src) {
        ParseResult.fail _ => false,
        ParseResult.success _ ds_s =>
            let surface : NameSet := collect_dict_classes_s ds_s in
            let legacy : NameSet := collect_dict_classes (surface_decls_to_legacy ds_s) in
            let show2 : Identifier := Identifier.id "Show2" in
            let foo : Identifier := Identifier.id "foo" in
            name_set_member show2 surface
                && name_set_member show2 legacy
                && Bool.not (name_set_member foo surface)
                && Bool.not (name_set_member foo legacy),
    }

def s53_names_view (names : List Identifier) : String :=
    List.intercalate "," (List.map show_identifier names)

#[test]
def test_declared_type_names_s_agrees_with_the_legacy_walk : Bool :=
    match decls_parser_s (Text.of_string s53_src) {
        ParseResult.fail _ => false,
        ParseResult.success _ ds_s =>
            String.beq
                (s53_names_view (declared_type_names_s ds_s))
                (s53_names_view (declared_type_names (surface_decls_to_legacy ds_s))),
    }

/// Pass 2 in isolation: the base scope is built once (with the `_s`
/// builder, so both sides start from the same tables) and only the alias
/// pass differs. The alias it must register is the bare `println`.
#[test]
def test_alias_decls_in_scope_s_agrees_with_the_legacy_alias_pass : Bool :=
    match decls_parser_s (Text.of_string s53_base_src) {
        ParseResult.fail _ => false,
        ParseResult.success _ base_s =>
            match decls_parser_s (Text.of_string s53_open_src) {
                ParseResult.fail _ => false,
                ParseResult.success _ open_s =>
                    let path : ModulePath := ModulePath.mk [Identifier.id "t"] in
                    let base : ScopeData := build_scope_from_decls_s path base_s in
                    let surface : ScopeData := alias_decls_in_scope_s open_s base in
                    let legacy : ScopeData := alias_decls_in_scope (surface_decls_to_legacy open_s) base in
                    // The alias lands in `def_refs` under the BARE name (an
                    // alias is a `ScopeDef` key, not a def signature), so the
                    // rendered def table is where it shows up: equal to the
                    // legacy pass's table, and strictly larger than the
                    // pre-alias one.
                    String.beq (s53_defs_view surface) (s53_defs_view legacy)
                        && Bool.not (String.beq (s53_defs_view surface) (s53_defs_view base)),
            },
    }

// ─── S5.4: the whole-graph pass over `DeclS` ─────────────────────────
//
// Both passes get the same program; the surface one must produce exactly
// the legacy pass's prepared lists (and the same flags), and must fail a
// reflect call with the same message. The legacy side embeds the same
// declaration list the surface side is handed.

use lang::module {expand_decls_graph, expand_decls_graph_s}

def s54_param_none : List ParamS := List.empty

def s54_tmpl_def : DefS :=
    DefS.mk (NamePath.mk [Identifier.id "made"]) Surface.hole
        (Surface.sort (SortLevel.concrete 0)) List.empty List.empty
        Visibility.package_private List.empty

/// `defmacro gen T := decls { def made : I64 := 0 }`, registered as the
/// `#[derive Widget]` handler.
def s54_handler : DeclS :=
    DeclS.decl_gen_ds (NamePath.mk [Identifier.id "gen"]) s54_param_none
        [DeclS.def_ds s54_tmpl_def]
        [Attribute.mk (Identifier.id "derive_handler")
            [AttrArg.ident (Identifier.id "Widget")]]

def s54_widget_struct : DeclS :=
    DeclS.struct_ds (StructS.mk (Identifier.id "P") List.empty
        [Attribute.mk (Identifier.id "derive") [AttrArg.ident (Identifier.id "Widget")]]
        Visibility.package_private)

def s54_gen_call : DeclS := DeclS.macro_call_ds (Identifier.id "gen") List.empty

def s54_graph_src : List DeclS := [s54_handler, s54_widget_struct, s54_gen_call]

def s54_scope : Scope := {
    module_id := ModulePath.mk List.empty,
    scope := scope_data_empty,
    parent := Option.none,
    elaboration_pass := false,
}

def s54_reflect_call : DeclS :=
    DeclS.macro_call_ds (Identifier.id "reflect_type_info")
        [Surface.var sentinel (DebugName.named (Identifier.id "NoSuchType")),
            Surface.var sentinel (DebugName.named (Identifier.id "some_meta"))]

def s54_same_flag (a : Bool) (b : Bool) : Bool :=
    if a then b else Bool.not b

#[test]
def test_expand_decls_graph_s_agrees_with_the_legacy_graph_pass : Bool :=
    let legacy : List Decl := surface_decls_to_legacy s54_graph_src in
    match expand_decls_graph_s s54_scope s54_graph_src s54_graph_src s54_graph_src List.empty {
        Result.err _ => false,
        Result.ok s_exp =>
            match expand_decls_graph s54_scope legacy legacy legacy List.empty {
                Result.err _ => false,
                Result.ok l_exp =>
                    String.beq (show_decls (surface_decls_to_legacy s_exp.graph)) (show_decls l_exp.graph)
                        && String.beq (show_decls (surface_decls_to_legacy s_exp.target)) (show_decls l_exp.target)
                        && String.beq (show_decls (surface_decls_to_legacy s_exp.raw_target)) (show_decls l_exp.raw_target)
                        && s54_same_flag s_exp.changed l_exp.changed
                        && s54_same_flag s_exp.raw_changed l_exp.raw_changed,
            },
    }

#[test]
def test_expand_decls_graph_s_fails_a_reflect_call_like_the_legacy_pass : Bool :=
    let legacy : List Decl := surface_decls_to_legacy [s54_reflect_call] in
    match expand_decls_graph_s s54_scope [s54_reflect_call] [s54_reflect_call] [s54_reflect_call] List.empty {
        Result.ok _ => false,
        Result.err s_msg =>
            match expand_decls_graph s54_scope legacy legacy legacy List.empty {
                Result.ok _ => false,
                Result.err l_msg => String.beq s_msg l_msg,
            },
    }

// ─── S5.5: elaboration produces checked declarations ─────────────────
//
// The post-check family must agree byte for byte with the legacy one over
// the embedded list: same dropped forms, same elaborated signatures, same
// best-effort report. Each pin hands both sides the same parsed program.

def s55_src : String :=
    String.concat "type Maybe A { some (a : A), none }\nstruct P { x : I64, y : I64 := 0 }\n"
        (String.concat "class Show2 A { def show (a : A) : String }\n"
            (String.concat "instance Show2 I64 { def show x := \"i\" }\n"
                "def idf (x : I64) : I64 := x\n"))

def s55_body_src : String :=
    "def idf (x : I64) : I64 := x\ndef bad : I64 := \"nope\"\n"

def s55_joined (xs : List String) : String := List.intercalate "|" xs

#[test]
def test_surface_decls_to_checked_matches_the_embedded_conversion : Bool :=
    match decls_parser_s (Text.of_string s55_src) {
        ParseResult.fail _ => false,
        ParseResult.success _ ds_s =>
            let direct : List CheckedDecl := surface_decls_to_checked ds_s in
            let via_embed : List CheckedDecl :=
                checked_decls_of_decls (surface_decls_to_legacy ds_s) in
            String.beq (show_decls (checked_decls_to_decls direct))
                (show_decls (checked_decls_to_decls via_embed)),
    }

#[test]
def test_elaborate_def_typs_checked_agrees_with_the_legacy_walk : Bool :=
    match decls_parser_s (Text.of_string s55_src) {
        ParseResult.fail _ => false,
        ParseResult.success _ ds_s =>
            let legacy : List Decl := surface_decls_to_legacy ds_s in
            let checked : List CheckedDecl := surface_decls_to_checked ds_s in
            let known : List Identifier := names_of_decls legacy in
            String.beq
                (show_decls (checked_decls_to_decls (elaborate_def_typs_checked checked known)))
                (show_decls (elaborate_def_typs legacy known)),
    }

#[test]
def test_elaborate_module_decls_reporting_checked_agrees_with_the_legacy_report : Bool :=
    match decls_parser_s (Text.of_string s55_body_src) {
        ParseResult.fail _ => false,
        ParseResult.success _ ds_s =>
            let legacy_report : BestEffortElab :=
                elaborate_module_decls_reporting s54_scope (surface_decls_to_legacy ds_s) empty_locals in
            let checked_report :=
                elaborate_module_decls_reporting_checked s54_scope (surface_decls_to_checked ds_s) empty_locals in
            String.beq
                (show_decls (checked_decls_to_decls (checked_elab_decls checked_report)))
                (show_decls (best_effort_decls legacy_report))
                && String.beq (s55_joined (checked_elab_failed checked_report))
                    (s55_joined (best_effort_failed legacy_report))
                && String.beq (s55_joined (checked_elab_errors checked_report))
                    (s55_joined (best_effort_errors legacy_report)),
    }
