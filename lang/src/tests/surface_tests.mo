/// Pins on the surface->legacy embedding (`lang::surface`). Each one asserts
/// that a `Surface` form embeds to EXACTLY the core term the old lowering
/// built for it, because S3's contract is byte-identical output.

use lang::types {
    Attribute, DebugName, Def, Decl, FieldPattern, Identifier, Literal, Location,
    MatchCase, ModulePath, NamePath, NumSuffix, OpenFilter, Operator, Similar,
    StructLitField, Term, UseFilter, UseItem,
    Visibility, field_access_chain, term_loc,
}
use lib::surface {
    DeclS, DefS, InductiveS, InductConstructorS, InstanceS, SLiteral, SMatchCase,
    SStructLitField, StructS, ClassS, Surface, s_field_access_chain,
    surface_decls_to_legacy, surface_def_to_legacy, surface_strip_ctx,
    surface_to_legacy,
}
use lib::pretty {show_decl, show_decls}
use lib::cfg {CfgEnv, CfgEnv.empty}
use std::list {List.all, List.contains_by}
use std::path {Path}
use lib::scope {modpath_eq}
use lang::module {
    LoadedModules, ModuleDecls, ModuleInfo, ModuleSource, get_loaded_all, get_loaded_main,
    loaded_modules_embedded, make_loaded_modules, make_module_source,
    module_decl_first_mote_attr, module_decl_has_mote_attr, module_decl_names,
    module_decl_uses, module_decls_of, module_info_of_source, rewrite_lib_uses,
    try_parse_decls_strict,
}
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

#[test]
def test_loaded_modules_embedded_embeds_each_module_once : Bool :=
    let info : ModuleInfo :=
        ModuleInfo.mk (ModulePath.mk [Identifier.id "t"]) (Path.unsafe "t.mo")
            (ModuleDecls.surface_d c4_forms) in
    let embedded : LoadedModules := loaded_modules_embedded (make_loaded_modules info [info]) in
    String.beq (show_decls (module_decls_of (get_loaded_main embedded)))
        (show_decls (surface_decls_to_legacy c4_forms))
        && I64.beq (List.length (get_loaded_all embedded)) 1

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
