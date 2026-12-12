use lang::types {
    AttrArg, Attribute, Binder, BinderInfo, Class, ClassDef, Con, Cubical, DebugName, Decl,
    Def,
    FieldPattern, Identifier, InductConstructor, Inductive, Instance, Literal,
    MatchCase, ModulePath, Multiplicity, NamePath, Native, NumSuffix, OpenFilter,
    Operator, Param, SortLevel, Struct, StructField, StructLitField, Term, UseFilter,
    UseItem, Visibility, binder_anon, binder_explicit, binder_is_explicit, binder_name,
    binder_named, char_to_string,
    cubical_prim_name, level_const,
    package_private, priv_, pub_, show_identifier, show_module_path, show_name_path,
    show_operator,
    binder_binder,
}
use std::list {List.intercalate}

open Term {app, con, cubical, hole, lam, lit, ntv, pi, var}
open Literal {char, flt, if_, match_, num, str}
open Decl {
    class_d, def_d, inductive_d, infix_d, instance_d, mote_d, open_d, scoped_open_d,
    struct_d, use_d,
}
open Multiplicity {affine, linear, many, zero}
open DebugName {named, unnamed}
open NumSuffix {f32, f64, i16, i32, i64, i8, u16, u32, u64, u8}

def show_num_suffix (suf : NumSuffix) : String := match suf {
    i8 => "i8",
    i16 => "i16",
    i32 => "i32",
    i64 => "i64",
    u8 => "u8",
    u16 => "u16",
    u32 => "u32",
    u64 => "u64",
    f32 => "f32",
    f64 => "f64",
}

def show_debug_name (dbg : DebugName) : String := match dbg {
    named id => show_identifier id,
    unnamed => "_",
}

def show_multiplicity (mult : Multiplicity) : String := match mult {
    zero => "0",
    many => "",
    linear => "!",
    affine => "?",
}

def show_universe (level : I64) : String :=
    if level == 0 then "Prop"
    else if level == 1 then "Type"
    else String.concat "Type " (I64.to_string (level - 1))

/// Rendering for a sort whose level is not a plain literal. A level
/// that evaluates to a concrete number renders exactly as it did
/// before; one containing an unresolved variable has no concrete
/// rendering yet, so it prints the bare keyword.
def show_sort_level (l : SortLevel) : String := match level_const l {
    Option.some n => show_universe n,
    Option.none => "Sort",
}

#[partial]
def show_param (p : Param) : String := match p {
    Param.mk name type_ _mult default _attrs =>
        let name_str := show_identifier name in
        let type_str := show_term type_ in
        let colon_type := String.concat " : " type_str in
        let base := String.concat name_str colon_type in
        match default {
            Option.some def_val =>
                let def_str := show_term def_val in
                let eq_def := String.concat " := " def_str in
                String.concat base eq_def,
            Option.none => base,
        },
}

#[partial]
pub def show_term (t : Term) : String := match t {
    var idx dbg => show_debug_name dbg,
    // `proj i t` prints in an applied, unambiguous form so a printed term
    // re-parses the way `bind_match_fields` reads it positionally.
    proj ctor idx inner =>
        ".proj[" ++ show_proj_ctor ctor ++ "](" ++ I64.to_string idx
            ++ ", " ++ show_term inner ++ ")",
    lam dbg typ body =>
        // The parens around the annotated parameter are what makes the
        // printed lambda re-parse; both grammars reject the bare form.
        let name_str := show_debug_name (binder_name dbg) in
        let type_str := show_term typ in
        let body_str := show_term body in
        let fn_name := String.concat "(fn (" name_str in
        let fn_type := String.concat " : " type_str in
        let lhs := String.concat fn_name fn_type in
        let rhs := String.concat ") => " body_str in
        let inner := String.concat lhs rhs in
        String.concat inner ")",
    pi b arg ret =>
        // R2b: `pi` carries all three binder flavours now. The two that
        // used to arrive as their own `Term.forall` constructor keep the
        // `{A : Type} -> Body` spelling this arm has always printed for
        // them -- only which constructor they arrive on changed, so no
        // printed output moves. The EXPLICIT flavour is the ordinary arrow.
        if binder_is_explicit b
        then
            let arg_str := show_term arg in
            let ret_str := show_term ret in
            let lhs := String.concat "(" arg_str in
            let arrow := String.concat " -> " ret_str in
            let inner := String.concat lhs arrow in
            String.concat inner ")"
        else
            let name_str := show_debug_name (binder_name b) in
            let kind_str := show_term arg in
            let body_str := show_term ret in
            let lhs := String.concat "{" name_str in
            let lt := String.concat " : " kind_str in
            let mid := String.concat lhs lt in
            let rt := String.concat "} -> " body_str in
            String.concat mid rt,
    app fun arg =>
        // Flattened: `((f a) b)` prints as `(f a b)`, which reads back
        // identically because `app` associates left in both grammars.
        let spine := show_app_spine (Term.app fun arg) in
        String.concat "(" (String.concat spine ")"),
    lit value => show_literal value,
    // Not type-checked terms: `resolve_quote` (lang/typecheck/macro_expand.mo)
    // leaves the `quote_` wrapper itself in place while resolving its
    // inner references, and an unexpanded macro-template variable is a
    // genuine, persisting shape until expansion runs -- both can reach a
    // printer that runs before or outside `type_check` (diagnostics,
    // hover). Printed as their own surface syntax, round-tripping.
    quote_ term => String.concat "quote { " (String.concat (show_term term) " }"),
    var_macro idx dbg => String.concat (show_debug_name dbg) "!",
    // `Elim` has no decided surface spelling of its own -- `match`/`if`
    // elaborate INTO it, nothing prints one back into either -- so this is
    // a synthetic, debug-only rendering naming the scrutinee, not a
    // round-trip. The minors' own constructor names are not part of this
    // representation (lost to a lambda chain by the time elaboration
    // builds one), so printing them meaningfully needs more than `Elim`
    // alone carries.
    elim e => String.concat "elim { " (String.concat (show_term e.scrutinee) " }"),
    ntv native => show_native native,
    con c => show_con c,
    sort level => show_sort_level level,
    hole => "_",
    // Transparent: a position is not part of what a term IS, and printing
    // one would break every `show_term` assertion in the test suite.
    ctx _loc inner => show_term inner,
    // Printed as an ordinary prefix application of the primitive's own name --
    // `I`, `i0`, `(ineg i)`, `(imeet i j)` -- which is the surface spelling
    // too, so a printed term parses back once those names are bound in scope.
    // Written inline like the `app`/`pi` arms rather than as a helper: a
    // helper taking the `Cubical` would sit INSIDE this function's cycle and
    // need its own `#[partial]`, and `#[partial]` on a def whose termination
    // is provable is the noise the style ratchet screens for.
    cubical c => match c.args {
        List.empty => cubical_prim_name c.prim,
        List.cons _ _ =>
            let lhs := String.concat "(" (cubical_prim_name c.prim) in
            let inner := String.concat lhs (show_cubical_args c.args) in
            String.concat inner ")",
    },
}

/// Each argument prefixed with a space, so `head` needs no separator logic.
#[partial]
def show_cubical_args (ts : List Term) : String := match ts {
    List.empty => "",
    List.cons x rest =>
        let one : String := String.concat " " (show_term x) in
        String.concat one (show_cubical_args rest),
}

/// The whole argument spine of an application, innermost function first:
/// `f a b` for `app (app f a) b`. A nested argument is printed by
/// `show_term`, which parenthesises an application of its own, so only the
/// head call of a spine is flattened.
#[partial]
def show_app_spine (t : Term) : String := match t {
    Term.app fun arg =>
        let head := show_app_spine fun in
        String.concat head (String.concat " " (show_term arg)),
    _ => show_term t,
}

/// Escape a string's content for a `"..."` literal, so that what
/// `show_literal` prints reads back as the same value. Escapes `\` and `"`
/// (required by the lexer), names the five common control bytes, and
/// spells the rest `\u{..}`. Bytes from 0x20 up are copied in RUNS rather
/// than one at a time: a lone byte of a multi-byte UTF-8 sequence is not a
/// valid `String`, so an astral character must stay whole.
#[partial]
pub def escape_string (s : String) : String :=
    String.concat_list (escape_bytes (String.to_list s) List.empty List.empty)

/// `run` is the pending unescaped byte run, newest byte first; `acc` is
/// the emitted pieces, newest first. One self-call, so the tail-call
/// rewrite keeps this a loop.
#[partial]
def escape_bytes (bs : List U8) (run : List U8) (acc : List String) : List String :=
    match bs {
        List.empty => List.reverse (push_escaped_run run acc),
        List.cons b rest =>
            let escaped : Bool := is_escapable_byte b in
            let next_run : List U8 :=
                if escaped then List.empty else List.cons b run in
            let next_acc : List String :=
                if escaped
                then List.cons (escape_byte b) (push_escaped_run run acc)
                else acc in
            escape_bytes rest next_run next_acc,
    }

/// Close the pending run into `acc`, unless it is empty.
#[partial]
def push_escaped_run (run : List U8) (acc : List String) : List String :=
    match run {
        List.empty => acc,
        List.cons _ _ => List.cons (String.from_list (List.reverse run)) acc,
    }

def is_escapable_byte (b : U8) : Bool :=
    U8.lt b 0x20u8 || U8.beq b 0x22u8 || U8.beq b 0x5Cu8

#[partial]
def escape_byte (b : U8) : String :=
    if U8.beq b 0x5Cu8 then "\\\\"
    else if U8.beq b 0x22u8 then "\\\""
    else if U8.beq b 0x0Au8 then "\\n"
    else if U8.beq b 0x0Du8 then "\\r"
    else if U8.beq b 0x09u8 then "\\t"
    else if U8.beq b 0x08u8 then "\\b"
    else if U8.beq b 0x0Cu8 then "\\f"
    else unicode_control_escape b

/// The `\u{..}` spelling of a control byte below 0x20: one or two
/// lowercase hex digits, which is what `unicode_escape` reads.
def unicode_control_escape (b : U8) : String :=
    let n : U32 := U8.to_u32 b in
    if U32.lt n 16u32
    then String.concat "\\u{" (String.concat (hex_digit n) "}")
    else
        let hi : String := hex_digit (U32.shr n 4u32) in
        let lo : String := hex_digit (U32.and n 15u32) in
        String.concat "\\u{" (String.concat hi (String.concat lo "}"))

/// One lowercase hex digit as its character, not its decimal value.
def hex_digit (n : U32) : String :=
    if U32.lt n 10u32
    then String.from_list [U32.to_u8 (U32.add n 48u32)]
    else String.from_list [U32.to_u8 (U32.add n 87u32)]

#[partial]
def show_literal (lit : Literal) : String := match lit {
    str value =>
        String.concat "\"" (String.concat (escape_string value) "\""),
    char value =>
        let lhs := String.concat "'" (char_to_string value) in
        String.concat lhs "'",
    num value suffix =>
        let num_str := I64.to_string value in
        let suf_str := show_num_suffix suffix in
        String.concat num_str suf_str,
    flt text suffix =>
        let suf_str := show_num_suffix suffix in
        String.concat text suf_str,
    if_ cond then_ else_ =>
        let cond_str := show_term cond in
        let then_str := show_term then_ in
        let else_str := show_term else_ in
        let lhs := String.concat "if " cond_str in
        let mt := String.concat " then " then_str in
        let mid := String.concat lhs mt in
        let rt := String.concat " else " else_str in
        String.concat mid rt,
    match_ scrutinee cases =>
        let scr_str := show_term scrutinee in
        let cases_str := show_match_cases cases in
        let lhs := String.concat "match " scr_str in
        let br := String.concat " {\n " cases_str in
        let inner := String.concat lhs br in
        String.concat inner "\n}",
    // `{ x := 1, y := 2 }` -- a struct literal that never reached the
    // desugaring (`desugar_struct_lits_decls`, codegen/emit.mo) or
    // the checker's rewrite, which is the only state this printer can
    // still see one in: every surviving struct literal is rejected
    // fail-fast by `validate_no_surface_forms` on the compile
    // path and by `le_surface_form_survived` on the eval path. Missing
    // until now, which the self-hosted checker's own exhaustiveness
    // analysis flagged the moment this printer became reachable from
    // `lang/module.mo` ("Literal.struct_lit was constructed but not
    // covered by this match") -- `monad pretty` reaching a literal in
    // that state would have had no arm at all.
    struct_lit fields type_name =>
        let tn := match type_name { Option.some t => String.concat (show_term t) " ", Option.none => "" } in
        String.concat tn (String.concat "{ " (String.concat (show_struct_lit_fields fields) " }")),
    // Same survivor state as `struct_lit` just above -- its own doc
    // comment explains why this printer must cover it.
    struct_update base fields =>
        let mid := String.concat (show_term base) (String.concat " with " (show_struct_lit_fields fields)) in
        String.concat "{ " (String.concat mid " }"),
}

/// One `name := value` pair of a literal's field list, comma-separated.
/// Takes the list recursively rather than `List.intercalate`/`List.map`
/// so this stays a plain structural walk like its `show_match_cases`
/// neighbour.
#[partial]
def show_struct_lit_fields (fields : List StructLitField) : String := match fields {
    List.empty => "",
    List.cons f rest =>
        let pair := String.concat (show_identifier f.name) (String.concat " := " (show_term f.value)) in
        match rest {
            List.empty => pair,
            _ => String.concat pair (String.concat ", " (show_struct_lit_fields rest)),
        },
}

def show_match_cases (cases : List MatchCase) : String :=
    List.intercalate ",\n " (List.map show_match_case cases)

#[partial]
def show_match_case (c : MatchCase) : String := match c {
    MatchCase.mk name args body _fp _typ_name =>
        let name_str := show_identifier name in
        let body_str := show_term body in
        match args {
            List.empty =>
                let lhs := String.concat name_str " => " in
                String.concat lhs body_str,
            List.cons hd tl =>
                let args_str := show_id_list args in
                let lhs := String.concat name_str " " in
                let mid := String.concat lhs args_str in
                let rt := String.concat " => " body_str in
                String.concat mid rt,
        },
}

def show_id_list (ids : List Identifier) : String :=
    List.intercalate " " (List.map show_identifier ids)

#[partial]
def show_native (n : Native) : String := match n {
    Native.mk name num_args args => "native",
}

#[partial]
def show_con (c : Con) : String := match c {
    Con.mk name typ_name num_args args =>
        let typ_str := show_name_path typ_name in
        let name_str := show_identifier name in
        let dot := String.concat typ_str "." in
        let qualified := String.concat dot name_str in
        match args {
            List.empty => qualified,
            List.cons x y =>
                let args_str := show_opt_term_list args in
                let lp := String.concat "(" qualified in
                let sp := String.concat " " args_str in
                let inner := String.concat lp sp in
                String.concat inner ")",
        },
}

/// A `Con`/`Native` argument slot: an unapplied slot renders as `_`.
#[partial]
def show_opt_term (arg : Option Term) : String := match arg {
    Option.some t => show_term t,
    Option.none => "_",
}

#[partial]
def show_opt_term_list (args : List (Option Term)) : String :=
    List.intercalate " " (List.map show_opt_term args)

/// `pub `/`priv `, or "" for the default `package_private` (never written
/// back out explicitly — round-trips as the same absence of a prefix).
#[partial]
def show_vis_prefix (vis : Visibility) : String := match vis {
    Visibility.pub_ => "pub ",
    Visibility.priv_ => "priv ",
    Visibility.package_private => "",
}

#[partial]
def show_def (d : Def) : String := match d {
    Def.mk {name, typ, term, constraints, attrs, vis, ..} =>
        let name_str := show_name_path name in
        let type_str := show_term typ in
        let term_str := show_term term in
        let prefix := String.concat (show_vis_prefix vis) (String.concat "def " name_str) in
        let colon_type := String.concat " : " type_str in
        let with_type := String.concat prefix colon_type in
        let eq_body := String.concat " := " term_str in
        String.concat with_type eq_body,
}

#[partial]
pub def show_inductive (ind : Inductive) : String := match ind {
    Inductive.mk name params typ constructors attrs vis =>
        let name_str := show_name_path name in
        let header := String.concat (show_vis_prefix vis) (String.concat "type " name_str) in
        let with_params := if list_param_is_empty params then header
            else String.concat header (String.concat " " (show_params params)) in
        let ctors_str := show_induct_constructors constructors in
        let ob := String.concat with_params " {\n  " in
        let inner := String.concat ob ctors_str in
        String.concat inner "\n}",
}

def list_param_is_empty (ps : List Param) : Bool := match ps {
    List.empty => true,
    List.cons x y => false,
}

#[partial]
def show_params (ps : List Param) : String :=
    List.intercalate " " (List.map show_param ps)

def show_induct_constructors (ctors : List InductConstructor) : String :=
    List.intercalate ",\n  " (List.map show_induct_constructor ctors)

#[partial]
def show_induct_constructor (c : InductConstructor) : String := match c {
    InductConstructor.mk name params typ =>
        let name_str := show_name_path name in
        let with_params := match params {
            List.empty => name_str,
            List.cons x y =>
                let params_str := show_induct_ctor_params params in
                let lp := String.concat " (" params_str in
                let rp := String.concat lp ")" in
                String.concat name_str rp,
        } in
        with_params,
}

/// One `name : Type` pair inside an inductive constructor's parameter list.
def show_induct_ctor_param (p : Param) : String :=
    let name_str := show_identifier (param_name p) in
    let type_str := show_term (param_type p) in
    let colon_type := String.concat " : " type_str in
    String.concat name_str colon_type

def show_induct_ctor_params (ps : List Param) : String :=
    List.intercalate ", " (List.map show_induct_ctor_param ps)

def param_name (p : Param) : Identifier := match p {
    Param.mk name type_ mult default _attrs => name,
}

def param_type (p : Param) : Term := match p {
    Param.mk name type_ mult default _attrs => type_,
}

/// A struct declaration as source: `struct Name {`, one field per line, `}`.
#[partial]
pub def show_struct (s : Struct) : String := match s {
    Struct.mk name fields _attrs vis =>
        let name_str := show_identifier name in
        let header := String.concat (show_vis_prefix vis) (String.concat "struct " name_str) in
        let fields_str := show_struct_fields fields in
        let ob := String.concat header " {\n  " in
        let inner := String.concat ob fields_str in
        String.concat inner "\n}",
}

def show_struct_fields (fs : List StructField) : String :=
    List.intercalate ",\n  " (List.map show_struct_field fs)

#[partial]
def show_struct_field (f : StructField) : String := match f {
    StructField.mk name typ default _mult =>
        let name_str := show_identifier name in
        let type_str := show_term typ in
        let colon_type := String.concat " : " type_str in
        let base := String.concat name_str colon_type in
        match default {
            Option.some def_val =>
                let def_str := show_term def_val in
                let eq_def := String.concat " := " def_str in
                String.concat base eq_def,
            Option.none => base,
        },
}

#[partial]
pub def show_class (cls : Class) : String := match cls {
    Class.mk name params constraints methods vis sort determined =>
        let name_str := show_identifier name in
        let bare_header := String.concat (show_vis_prefix vis) (String.concat "class " name_str) in
        let header := match determined {
            List.empty => bare_header,
            List.cons _ _ => String.concat bare_header (String.concat " " (show_class_determined determined)),
        } in
        let with_params := match params {
            List.empty => header,
            List.cons x y =>
                let params_str := show_class_params params in
                let sp := String.concat " " params_str in
                String.concat header sp,
        } in
        let with_sort := match sort {
            Option.none => with_params,
            Option.some s => String.concat with_params (String.concat " : " (show_term s)),
        } in
        let methods_str := show_class_defs methods in
        let ob := String.concat with_sort " {\n  " in
        let inner := String.concat ob methods_str in
        String.concat inner "\n}",
}

/// A class parameter, parenthesised: `(name : Type)`.
#[partial]
def show_class_param (p : Param) : String :=
    String.concat (String.concat "(" (show_param p)) ")"

def show_class_params (ps : List Param) : String :=
    List.intercalate " " (List.map show_class_param ps)

/// The head's instance-determined binders, braced: `{S : Type}`.
def show_class_determined (ps : List Param) : String :=
    List.intercalate " " (List.map (fn (p : Param) => String.concat (String.concat "{" (show_param p)) "}") ps)

def show_class_defs (ms : List ClassDef) : String :=
    List.intercalate ",\n  " (List.map show_class_def ms)

#[partial]
def show_class_def (m : ClassDef) : String := match m {
    ClassDef.mk name typ default =>
        let name_str := show_identifier name in
        let type_str := show_term typ in
        let def_name := String.concat "def " name_str in
        let colon_type := String.concat " : " type_str in
        let base := String.concat def_name colon_type in
        match default {
            Option.some def_val =>
                let def_str := show_term def_val in
                let eq_def := String.concat " := " def_str in
                String.concat base eq_def,
            Option.none => base,
        },
}

def show_instance (ins : Instance) : String := match ins {
    Instance.mk name cls constraints args vis implicit_params defs =>
        let cls_str := show_name_path cls in
        String.concat (show_vis_prefix vis) (String.concat "instance " cls_str),
}

#[partial]
def show_infix_decl (op : Operator) (path : NamePath) (vis : Visibility) : String :=
    let op_str := show_operator op in
    let path_str := show_name_path path in
    let op_part := String.concat (show_vis_prefix vis) (String.concat "infix (" (String.concat op_str ")")) in
    let eq_part := String.concat " := " path_str in
    String.concat op_part eq_part

#[partial]
def show_use_pub_prefix (public : Bool) : String :=
    if public then "pub " else ""

/// A `use` path renders with `::`. Only `use`: `open` operates on names
/// and keeps `.`, as do dotted def names and member access -- the
/// separator is what distinguishes a module path from a name path on
/// sight. See plans/implementations/qualified-names.md.
///
/// Deliberately NOT a change to `show_module_path`: that rendering is
/// also what `codegen.qualify` builds symbol names out of
/// (`lang.types::show_term`, dot-joined module then `::` then name), and
/// flipping it would rename every compiled symbol.
def show_use_path (path : ModulePath) : String :=
    match path {
        ModulePath.mk ids => List.intercalate "::" (List.map show_identifier ids)
    }

#[partial]
/// One `AttrArg`, at the same readable-source level as the rest of this
/// module — no exact round-trip guarantee. `Attribute` had no printer
/// anywhere before the `mote_d` arm below needed one (`show_decl`'s own
/// other arms only ever render `Term`s inside a decl's body, and no
/// attribute reaches those).
///
/// A string is QUOTED, deliberately: unquoted, `#![mote { name := "x" }]`
/// printed as `name := x`, which is an `AttrArg.ident` — so the output of
/// `monad pretty` turned a string attribute into a different attribute.
///
/// One documented spelling still does not round-trip, and it is an AST
/// limitation rather than a printer one: `AttrArg.group` is what BOTH the
/// `[…]` list and the `{…}` named block parse into (`attr_arg_group_close`
/// and `attr_arg_named_close` are two spellings of one variant), so
/// `deps := [init, std]` prints as `deps := {init std}` and re-parsing it
/// yields a group where a list was meant. Separating them needs a distinct
/// `AttrArg` variant in both compilers, not a brace here.
def show_attr_arg (a : AttrArg) : String := match a {
    AttrArg.ident i => show_identifier i,
    AttrArg.str s => String.concat "\"" (String.concat s "\""),
    AttrArg.num n => I64.to_string n,
    AttrArg.named name value =>
        String.concat (String.concat (show_identifier name) " := ") (show_attr_arg value),
    AttrArg.group items =>
        String.concat "{" (String.concat (show_attr_args items "") "}"),
}

def show_attr_args (args : List AttrArg) (acc : String) : String := match args {
    List.empty => acc,
    List.cons a rest => show_attr_args rest (String.concat acc (String.concat " " (show_attr_arg a))),
}

def show_attribute (a : Attribute) : String := match a {
    Attribute.mk name args =>
        String.concat (show_identifier name) (String.concat (show_attr_args args "") " "),
}

/// `show_term` for each of `args`, space-separated — the argument list of a
/// declaration-position macro call (`derive_beq! Point`). A local helper in
/// the `show_attr_args` shape rather than a new member of the `show_*`
/// family: `List Term` as a printed sequence appears in exactly that one
/// arm below.
#[partial]
def show_term_args (args : List Term) (acc : String) : String := match args {
    List.empty => acc,
    List.cons t rest => show_term_args rest (String.concat acc (String.concat " " (show_term t))),
}

def show_decl (d : Decl) : String := match d {
    def_d def_ => show_def def_,
    inductive_d ind => show_inductive ind,
    struct_d s => show_struct s,
    class_d cls => show_class cls,
    instance_d ins => show_instance ins,
    infix_d op path vis => show_infix_decl op path vis,
    // `#![mote { ... }]` — the `#![]` spelling is the parser's own, so it
    // is re-added here rather than being carried in `Attribute`.
    mote_d attr => String.concat "#![" (String.concat (show_attribute attr) "]"),
    use_d path filter public =>
        let path_str := show_use_path path in
        String.concat (String.concat (show_use_pub_prefix public) (String.concat "use " path_str)) (show_use_filter filter),
    open_d path filter =>
        let path_str := show_name_path path in
        String.concat (String.concat "open " path_str) (show_open_filter filter),
    scoped_open_d path filter inner =>
        let path_str := show_name_path path in
        let header := String.concat (String.concat "open " path_str) (show_open_filter filter) in
        String.concat (String.concat header " in ") (show_decl inner),
    /// The macro family — the three `Decl` variants this match had no arm
    /// for, which is a hard failure rather than a blank line, because the
    /// match is exhaustive over an inductive: `monad pretty
    /// std/src/derive_tests.mo` (whose first declaration is
    /// `derive_beq! Point`) core-dumped on exactly this hole, and that file
    /// is in the corpus.
    ///
    /// The rendering is deliberately shallow. `decl_gen_d` carries the
    /// declarations it generates, and printing them would mean calling
    /// `show_decls`, which makes these two functions mutually recursive —
    /// for no gain in a dump that already promises no exact round trip. The
    /// generated count is not rendered either: `List.length` would be a new
    /// dependency for a cosmetic field.
    def_macro_d def_ => String.concat "defmacro " (show_def def_),
    decl_gen_d name params _decls _attrs =>
        String.concat "declmacro " (String.concat (show_name_path name) (String.concat " " (show_params params))),
    macro_call_d name args =>
        String.concat (String.concat (show_identifier name) "!") (show_term_args args ""),
}

/// Pretty-print a whole decl_list, one `show_decl` per declaration
/// separated by a blank line — the shape `monad pretty`'s CLI command
/// wants (a readable source-text dump of a file's own declarations, not
/// a `Show.show`-derived debug dump of the internal `LoadedModules`
/// structure).
#[partial]
pub def show_decls (decl_list : List Decl) : String :=
    match decl_list {
        List.empty => "",
        List.cons d rest =>
            match rest {
                List.empty => show_decl d,
                List.cons _ _ => String.concat (show_decl d) (String.concat "\n\n" (show_decls rest)),
            }
    }

/// A single item inside a `use Module { ... }` brace filter. Mirrors
/// Rust's `Display for UseItem` (rust/core/src/term.rs).
#[partial]
def show_use_item (item : UseItem) : String := match item {
    UseItem.use_name name => show_identifier name,
    UseItem.use_rename name alias =>
        String.concat (String.concat (show_identifier name) " as ") (show_identifier alias),
    UseItem.use_glob => "*",
    UseItem.use_sub name items =>
        String.concat (String.concat (show_identifier name) " ") (show_use_items_braced items),
    UseItem.use_sub_rename name alias items =>
        let header := String.concat (String.concat (show_identifier name) " as ") (show_identifier alias) in
        String.concat (String.concat header " ") (show_use_items_braced items),
}

#[partial]
def show_use_items_joined (items : List UseItem) : String :=
    List.intercalate ", " (List.map show_use_item items)

#[partial]
def show_use_items_braced (items : List UseItem) : String :=
    String.concat (String.concat "{" (show_use_items_joined items)) "}"

/// What a `use` declaration imports. Bare `use Module` (deprecated)
/// renders as no suffix at all.
def show_use_filter (filter : UseFilter) : String := match filter {
    UseFilter.use_bare => "",
    UseFilter.use_items items => String.concat " " (show_use_items_braced items),
}

#[partial]
def show_identifier_list_joined (names : List Identifier) : String :=
    List.intercalate ", " (List.map show_identifier names)

/// What an `open` declaration makes unqualified. `open_all` (no braces)
/// renders as no suffix at all.
def show_open_filter (filter : OpenFilter) : String := match filter {
    OpenFilter.open_all => "",
    OpenFilter.open_only names =>
        String.concat (String.concat " {" (show_identifier_list_joined names)) "}",
}

/// Tests

#[test]
def test_show_var_named : Bool :=
    let id := Identifier.id "x" in
    let dbg := DebugName.named id in
    let t := Term.var 0 dbg in
    show_term t == "x"

#[test]
def test_show_var_unnamed : Bool :=
    let dbg := DebugName.unnamed in
    let t := Term.var 1 dbg in
    show_term t == "_"

#[test]
def test_show_lam_unnamed : Bool :=
    let dbg := DebugName.unnamed in
    let body := Term.var 0 DebugName.unnamed in
    let t := Term.lam (binder_explicit dbg) Term.hole body in
    show_term t == "(fn (_ : _) => _)"

#[test]
def test_show_lam_named : Bool :=
    let id := Identifier.id "x" in
    let dbg := DebugName.named id in
    let body := Term.var 0 dbg in
    let t := Term.lam (binder_explicit dbg) (Term.sort (SortLevel.concrete 1)) body in
    show_term t == "(fn (x : Type) => x)"

#[test]
def test_show_forall_named : Bool :=
    let b : Binder := binder_binder (Identifier.id "A") in
    let body := Term.sort (SortLevel.concrete 1) in
    let t := Term.pi b (Term.sort (SortLevel.concrete 1)) body in
    show_term t == "{A : Type} -> Type"

#[test]
def test_show_forall_unnamed : Bool :=
    // Built as a literal rather than through `binder_binder`: every binder
    // helper takes an `Identifier` and wraps it in `DebugName.named`, and
    // what this test is about is the UNNAMED spelling. Annotated local
    // first -- the bare-struct-literal-in-argument-position miscompile.
    let b : Binder := { name := DebugName.unnamed, info := BinderInfo.binder, mult := Multiplicity.many } in
    let body := Term.sort (SortLevel.concrete 1) in
    let t := Term.pi b (Term.sort (SortLevel.concrete 1)) body in
    show_term t == "{_ : Type} -> Type"

#[test]
def test_show_pi : Bool :=
    let arg := Term.sort (SortLevel.concrete 1) in
    let ret := Term.sort (SortLevel.concrete 1) in
    let t := Term.pi binder_anon arg ret in
    show_term t == "(Type -> Type)"

#[test]
def test_show_app : Bool :=
    let fun_id := Identifier.id "f" in
    let arg_id := Identifier.id "x" in
    let fun_ := Term.var 0 (DebugName.named fun_id) in
    let arg := Term.var 1 (DebugName.named arg_id) in
    let t := Term.app fun_ arg in
    show_term t == "(f x)"

#[test]
def test_show_lit_str : Bool :=
    let t := Term.lit (Literal.str "hello") in
    show_term t == "\"hello\""

#[test]
def test_show_lit_num : Bool :=
    let t := Term.lit (Literal.num 42 NumSuffix.i64) in
    show_term t == "42i64"

#[test]
def test_show_ntv : Bool :=
    let ntv := Native.mk (Identifier.id "add") (0i64) List.empty in
    let t := Term.ntv ntv in
    show_term t == "native"

#[test]
def test_show_con_named_args : Bool :=
    let args := List.cons (Option.some (Term.var 0 DebugName.unnamed))
        List.empty in
    let con := Con.mk (Identifier.id "some")
        (NamePath.mk (List.cons (Identifier.id "Option") List.empty))
        (1i64)
        args in
    let t := Term.con con in
    show_term t == "(Option.some _)"

#[test]
def test_show_con_no_args : Bool :=
    let con := Con.mk (Identifier.id "true_")
        (NamePath.mk (List.cons (Identifier.id "Bool") List.empty))
        (0i64)
        List.empty in
    let t := Term.con con in
    show_term t == "Bool.true_"

#[test]
def test_show_type_prop : Bool :=
    show_term (Term.sort (SortLevel.concrete 0)) == "Prop"

#[test]
def test_show_type_type : Bool :=
    show_term (Term.sort (SortLevel.concrete 1)) == "Type"

#[test]
def test_show_type_type1 : Bool :=
    show_term (Term.sort (SortLevel.concrete 2)) == "Type 1"

#[test]
def test_show_type_type2 : Bool :=
    show_term (Term.sort (SortLevel.concrete 3)) == "Type 2"

#[test]
def test_show_hole : Bool :=
    show_term Term.hole == "_"

#[test]
def test_show_literal_if : Bool :=
    let cond := Term.var 0 (DebugName.named (Identifier.id "x")) in
    let then_ := Term.lit (Literal.num 1 NumSuffix.i64) in
    let else_ := Term.lit (Literal.num 0 NumSuffix.i64) in
    let t := Term.lit (Literal.if_ cond then_ else_) in
    show_term t == "if x then 1i64 else 0i64"

#[test]
def test_show_literal_match : Bool :=
    let scrutinee := Term.var 0 (DebugName.named (Identifier.id "x")) in
    let case_name := Identifier.id "some" in
    let case_arg := Identifier.id "v" in
    let case_args := List.cons case_arg List.empty in
    let case_body := Term.var 0 (DebugName.named (Identifier.id "v")) in
    let no_fp : Option FieldPattern := Option.none in
    let mc := MatchCase.mk case_name case_args case_body no_fp Option.none in
    let cases := List.cons mc List.empty in
    let t := Term.lit (Literal.match_ scrutinee cases) in
    show_term t == "match x {\n some v => v\n}"

#[test]
def test_show_identifier : Bool :=
    show_identifier (Identifier.id "foo") == "foo"

#[test]
def test_show_operator : Bool :=
    show_operator (Operator.mk ">>=") == ">>="

#[test]
def test_show_module_path_single : Bool :=
    show_module_path (ModulePath.mk (List.cons (Identifier.id "List") List.empty)) == "List"

#[test]
def test_show_module_path_multi : Bool :=
    let ids := List.cons (Identifier.id "List") (List.cons (Identifier.id "append") List.empty) in
    show_module_path (ModulePath.mk ids) == "List.append"

#[test]
def test_show_num_suffix_i8 : Bool :=
    show_num_suffix NumSuffix.i8 == "i8"

#[test]
def test_show_num_suffix_i64 : Bool :=
    show_num_suffix NumSuffix.i64 == "i64"

#[test]
def test_show_num_suffix_f64 : Bool :=
    show_num_suffix NumSuffix.f64 == "f64"

#[test]
def test_show_multiplicity_zero : Bool :=
    show_multiplicity Multiplicity.zero == "0"

#[test]
def test_show_multiplicity_many : Bool :=
    show_multiplicity Multiplicity.many == ""

#[test]
def test_show_multiplicity_linear : Bool :=
    show_multiplicity Multiplicity.linear == "!"

#[test]
def test_show_multiplicity_affine : Bool :=
    show_multiplicity Multiplicity.affine == "?"

#[test]
def test_show_param_simple : Bool :=
    let id := Identifier.id "x" in
    let typ := Term.sort (SortLevel.concrete 1) in
    let p := Param.mk id typ Multiplicity.many Option.none List.empty in
    show_param p == "x : Type"

#[test]
def test_show_param_with_default : Bool :=
    let id := Identifier.id "x" in
    let typ := Term.sort (SortLevel.concrete 1) in
    let dflt := Term.sort (SortLevel.concrete 1) in
    let p := Param.mk id typ Multiplicity.many (Option.some dflt) List.empty in
    show_param p == "x : Type := Type"

/// A param's `mult` field no longer reaches the rendering: the `!`
/// prefix is gone from the grammar, so a pretty-printed param must not
/// print one even if a synthetic term carries a non-`many` value.
#[test]
def test_show_param_linear : Bool :=
    let id := Identifier.id "x" in
    let typ := Term.sort (SortLevel.concrete 1) in
    let p := Param.mk id typ Multiplicity.linear Option.none List.empty in
    show_param p == "x : Type"

#[test]
def test_show_universe_prop : Bool :=
    show_universe 0 == "Prop"

#[test]
def test_show_universe_type : Bool :=
    show_universe 1 == "Type"

#[test]
def test_show_universe_type1 : Bool :=
    show_universe 2 == "Type 1"

#[test]
def test_show_debug_name_named : Bool :=
    show_debug_name (DebugName.named (Identifier.id "x")) == "x"

#[test]
def test_show_debug_name_unnamed : Bool :=
    show_debug_name DebugName.unnamed == "_"

#[test]
def test_show_decl_use : Bool :=
    let d := Decl.use_d (ModulePath.mk (List.cons (Identifier.id "prelude") List.empty)) UseFilter.use_bare false in
    show_decl d == "use prelude"

#[test]
def test_show_decl_use_pub : Bool :=
    let d := Decl.use_d (ModulePath.mk (List.cons (Identifier.id "init") List.empty)) UseFilter.use_bare true in
    show_decl d == "pub use init"

#[test]
def test_show_decl_open : Bool :=
    let d := Decl.open_d (NamePath.mk (List.cons (Identifier.id "IO") List.empty)) OpenFilter.open_all in
    show_decl d == "open IO"

#[test]
def test_show_decl_use_glob : Bool :=
    let items := List.cons UseItem.use_glob List.empty in
    let d := Decl.use_d (ModulePath.mk (List.cons (Identifier.id "init") (List.cons (Identifier.id "io") List.empty))) (UseFilter.use_items items) false in
    show_decl d == "use init::io {*}"

#[test]
def test_show_decl_open_filtered : Bool :=
    let names := List.cons (Identifier.id "println") List.empty in
    let d := Decl.open_d (NamePath.mk (List.cons (Identifier.id "IO") List.empty)) (OpenFilter.open_only names) in
    show_decl d == "open IO {println}"

#[test]
def test_show_decl_scoped_open : Bool :=
    let inner := Decl.def_d (Def.mk (NamePath.mk (List.cons (Identifier.id "z") List.empty)) Term.hole Term.hole List.empty List.empty Visibility.package_private List.empty) in
    let d := Decl.scoped_open_d (NamePath.mk (List.cons (Identifier.id "Nat") List.empty)) OpenFilter.open_all inner in
    show_decl d == "open Nat in def z : _ := _"

#[test]
def test_show_decl_infix : Bool :=
    let d := Decl.infix_d (Operator.mk ">>=") (NamePath.mk (List.cons (Identifier.id "Monad") (List.cons (Identifier.id "bind") List.empty))) Visibility.package_private in
    show_decl d == "infix (>>=) := Monad.bind"

#[test]
def test_show_decl_def : Bool :=
    let name := NamePath.mk (List.cons (Identifier.id "id") List.empty) in
    let path := Identifier.id "x" in
    let var_t := Term.var 0 (DebugName.named path) in
    let lam := Term.lam (binder_named path) (Term.sort (SortLevel.concrete 1)) var_t in
    let d := Def.mk name (Term.sort (SortLevel.concrete 1)) lam List.empty List.empty Visibility.package_private List.empty in
    let decl := Decl.def_d d in
    show_decl decl == "def id : Type := (fn (x : Type) => x)"

#[test]
def test_show_decl_class : Bool :=
    let name := Identifier.id "Show" in
    let show_name := Identifier.id "show" in
    let cd := ClassDef.mk show_name (Term.sort (SortLevel.concrete 1)) Option.none in
    let methods := List.cons cd List.empty in
    let cls := Class.mk name List.empty List.empty methods Visibility.package_private Option.none List.empty in
    let decl := Decl.class_d cls in
    show_decl decl == "class Show {\n  def show : Type\n}"

#[test]
def test_show_decl_struct : Bool :=
    let name := Identifier.id "Point" in
    let field := StructField.mk (Identifier.id "x") (Term.lit (Literal.num 0 NumSuffix.i64)) Option.none Multiplicity.many in
    let decl := Decl.struct_d (Struct.mk name (List.cons field List.empty) List.empty Visibility.package_private) in
    show_decl decl == "struct Point {\n  x : 0i64\n}"

#[test]
def test_show_decl_inductive : Bool :=
    let name := NamePath.mk (List.cons (Identifier.id "Bool") List.empty) in
    let ct1 := InductConstructor.mk (NamePath.mk [Identifier.id "true"]) List.empty (Term.sort (SortLevel.concrete 1)) in
    let ct2 := InductConstructor.mk (NamePath.mk [Identifier.id "false"]) List.empty (Term.sort (SortLevel.concrete 1)) in
    let decl := Decl.inductive_d (Inductive.mk name List.empty (Term.sort (SortLevel.concrete 1)) [ct1, ct2] List.empty Visibility.package_private) in
    show_decl decl == "type Bool {\n  true,\n  false\n}"

/// Simple fixture decl reused by the `show_decls` tests below (a single
/// self-contained `def`, same shape `test_show_decl_def` above uses).
#[partial]
def simple_def_decl (name_str : String) : Decl :=
    let name := NamePath.mk (List.cons (Identifier.id name_str) List.empty) in
    let d := Def.mk name (Term.sort (SortLevel.concrete 1)) (Term.sort (SortLevel.concrete 1)) List.empty List.empty Visibility.package_private List.empty in
    Decl.def_d d

#[test]
def test_show_decls_empty : Bool :=
    show_decls List.empty == ""

#[test]
def test_show_decls_single : Bool :=
    show_decls (List.cons (simple_def_decl "a") List.empty) == show_decl (simple_def_decl "a")

/// Multiple decls are separated by a blank line (`\n\n`), matching
/// ordinary `.mo` source-file style — not run together, and not just a
/// single `\n` (which would read as one continuation line).
#[test]
def test_show_decls_multiple_separated_by_blank_line : Bool :=
    let decls := List.cons (simple_def_decl "a") (List.cons (simple_def_decl "b") List.empty) in
    show_decls decls == String.concat (show_decl (simple_def_decl "a")) (String.concat "\n\n" (show_decl (simple_def_decl "b")))

/// `show_term`'s `proj` arm: `-` for the single-constructor form, else the
/// constructor's own name.
def show_proj_ctor (c : Option Identifier) : String :=
    match c {
        Option.some id => show_identifier id,
        Option.none => "-",
    }
