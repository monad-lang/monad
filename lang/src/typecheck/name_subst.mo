/// NAME-based `Term`/`Decl` substitution — the primitive DECL-generating
/// macro templates (`defmacro name params := decls { ... }`) need,
/// sibling to [[lang/typecheck/subst.mo]]'s de-Bruijn `term_shift`/
/// `term_subst` (which cover the OTHER macro form, `defmacro name
/// params := <term>`, and explicitly don't apply here — see that
/// file's own doc comment for why the two forms need genuinely
/// different substitution mechanisms).
///
/// A decl-gen template's own top-level decl_list have no enclosing lambda
/// binder — a macro param referenced inside one (typically inside a
/// nested `Decl.macro_call_d`'s own `args`, e.g. `std/derive.mo`'s
/// `reflect_type_info! T derive_lens_meta`) is an ordinary FREE
/// `Term.var sentinel (DebugName.named X)` reference (`sentinel = -1`,
/// see `lang/typecheck/infer.mo`), not a bound de Bruijn index. This
/// module walks a `Term`/`Decl` tree looking for exactly that shape —
/// a `Term.var` whose `DebugName` is `named` and matches the target
/// identifier by string equality (`id_eq`) — and replaces it wholesale
/// with a given replacement `Term`, leaving every bound index alone
/// untouched (nothing here is de-Bruijn-sensitive, so unlike
/// `subst.mo` there is no depth/cutoff bookkeeping at all).
///
/// Mirrors the Rust reference's own `subst_macro`/`subst_decl_var`
/// (`rust/core/src/eval/macro_expand.rs`), minus `subst_decl_var`'s
/// `subst_path_component` handling of a macro param appearing inside a
/// generated DECL'S OWN NAME (e.g. templated `def get_$field := ...`)
/// — self-hosted's grammar has no string-interpolated-decl-name syntax
/// to parse that from in the first place (`ModulePath`/`Identifier`
/// are plain, non-templated strings throughout), so there is nothing
/// for that case to substitute into here.
///
/// Deliberate simplification, matching the reference's own equally
/// simple walk-and-replace (no shadow-tracking there either): if a
/// template itself locally re-binds the same name the macro param
/// uses (e.g. a nested `def`/`defmacro`'s own param shares the outer
/// macro's param name), this walk does NOT stop substituting inside
/// that shadowed scope. Not exercised by any real corpus template
/// today (`std/derive.mo`'s own templates only ever reference their
/// macro param from a nested `macro_call_d`'s `args`, no nested
/// binders of the same name) — flagged here rather than silently
/// assumed correct.
use lang::types {
    Attribute, Binder, Class, ClassDef, Con, Decl, DebugName, Def, Identifier, InductConstructor,
    Inductive, Instance, Literal, MatchCase, ModulePath, Native, Param, Struct,
    SortLevel, StructField, StructLitField, Term, TypeConstraint, concrete, id_eq, level_const,
    named, package_private, sentinel, unnamed, use_bare, binder_name, list_reverse, binder_named,
}
use lib::typecheck::traverse {
    con_map_children, native_map_children, opt_term_map_children, opt_terms_map_children,
    surface_map_children, surface_opt_map_children, term_map_children,
}
use lib::surface {
    ClassDefS, ClassS, DeclS, DefS, InductConstructorS, InductiveS, InstanceS, ParamS,
    StructFieldS, StructS, Surface,
}

// ─── Term-level walk ─────────────────────────────────────────────────

#[terminating]
pub def name_subst_term (target : Identifier) (replacement : Term) (t : Term) : Term :=
    match t {
        // The ONLY node this walk treats specially: a free, named
        // reference matching `target` becomes `replacement`.
        //
        // FREE means `sentinel`. A de Bruijn-BOUND variable (index >= 0) can
        // also carry a `named` debug name -- it is the binder's own name,
        // recorded as an annotation -- and rewriting it was ISSUE-20: the
        // checker instantiates a callee's return type through this walk with
        // the callee's implicit parameters as targets, so `ap`'s `{b : A}`
        // solved to the caller's `n` rewrote the caller's CAPTURED `b` inside
        // the argument lambda (a bound occurrence, one binder in), and every
        // proof needing a congruence under a capturing function came back
        // with the wrong endpoint. Measured both ways: renaming the capture
        // or the callee's binder made the program check, which is what
        // identified the walk rather than the boundary rule.
        //
        // So: a bound occurrence is never a substitution target, whatever its
        // debug name. That is also what this module's own doc always claimed
        // ("leaving every bound index alone untouched"); the code did not.
        Term.var idx dbg =>
            if not (I64.beq idx sentinel) then Term.var idx dbg
            else
                match dbg {
                    DebugName.named id => if id_eq id target then replacement else Term.var idx dbg,
                    DebugName.unnamed => Term.var idx dbg,
                },
        // `name!` macro-call references are a different reference kind
        // entirely (see `lang/types.mo`'s own `Term.var_macro` doc
        // comment) -- never a plain param reference, so never a
        // substitution target here, and (being a leaf) nothing to
        // recurse into either. `term_map_children` rebuilds it as-is.
        //
        // Everything else is ordinary structural recursion, including
        // walking INTO `Term.quote_` (matching the reference's own
        // `subst_macro`, which substitutes before `resolve_quote` ever
        // runs -- a quoted `unquote(param)` needs the same treatment as
        // a bare reference, and this module has no `resolve_quote`
        // equivalent of its own to defer to).
        _ => term_map_children (name_subst_term target replacement) t,
    }

/// Closes the checker's by-name free references (`Term.var sentinel (named X)`,
/// as `build_dict_field_projection_checked` emits for D5 dict forwarding) over
/// their enclosing binders, so index-driven consumers (`lower_core_ir`) can
/// read the elaborated term. `stack` holds the binder names above `t`,
/// innermost first; a name with no enclosing binder is a global and is left alone.
#[partial]
pub def close_named_vars (stack : List Identifier) (t : Term) : Term :=
    match t {
        Term.var idx dbg =>
            if I64.beq idx sentinel then
                match dbg {
                    DebugName.named id =>
                        match stack_index_of id stack 0 {
                            Option.some i => Term.var i dbg,
                            Option.none => t,
                        },
                    DebugName.unnamed => t,
                }
            else t,
        Term.lam b typ body =>
            Term.lam b (close_named_vars stack typ) (close_named_vars (List.cons (binder_stack_name b) stack) body),
        Term.pi b arg ret =>
            Term.pi b (close_named_vars stack arg) (close_named_vars (List.cons (binder_stack_name b) stack) ret),
        Term.lit lit =>
            match lit {
                Literal.match_ scrut cases =>
                    Term.lit (Literal.match_ (close_named_vars stack scrut) (close_named_cases stack cases)),
                _ => term_map_children (close_named_vars stack) t,
            },
        _ => term_map_children (close_named_vars stack) t,
    }

#[partial]
def close_named_cases (stack : List Identifier) (cases : List MatchCase) : List MatchCase :=
    match cases {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                MatchCase.mk name args body fp typ_name =>
                    List.cons (MatchCase.mk name args (close_named_vars (List.append (list_reverse args) stack) body) fp typ_name)
                        (close_named_cases stack rest),
            },
    }

def binder_stack_name (b : Binder) : Identifier :=
    match binder_name b {
        DebugName.named id => id,
        DebugName.unnamed => Identifier.id "",
    }

#[partial]
def stack_index_of (target : Identifier) (stack : List Identifier) (i : I64) : Option I64 :=
    match stack {
        List.empty => Option.none,
        List.cons id rest =>
            if id_eq id target then Option.some i else stack_index_of target rest (i + 1),
    }

// The `Literal`/`MatchCase`/`StructLitField` walks this module used to
// spell out by hand are now `term_map_children`'s own siblings in
// [[lang/typecheck/traverse.mo]]; only the wrappers the Decl-level walk
// below actually calls are kept.

#[partial]
def opt_term_name_subst (target : Identifier) (replacement : Term) (t : Option Term) : Option Term :=
    opt_term_map_children (name_subst_term target replacement) t

#[partial]
def opt_terms_name_subst (target : Identifier) (replacement : Term) (ts : List (Option Term)) : List (Option Term) :=
    opt_terms_map_children (name_subst_term target replacement) ts

#[partial]
def terms_name_subst (target : Identifier) (replacement : Term) (ts : List Term) : List Term :=
    List.map (name_subst_term target replacement) ts

#[partial]
def con_name_subst (target : Identifier) (replacement : Term) (c : Con) : Con :=
    con_map_children (name_subst_term target replacement) c

#[partial]
def native_name_subst (target : Identifier) (replacement : Term) (n : Native) : Native :=
    native_map_children (name_subst_term target replacement) n

// ─── Param / signature-level walk ───────────────────────────────────

#[partial]
def param_name_subst (target : Identifier) (replacement : Term) (p : Param) : Param :=
    match p {
        Param.mk name typ mult default attrs =>
            Param.mk name (name_subst_term target replacement typ) mult (opt_term_name_subst target replacement default) attrs,
    }

#[partial]
def params_name_subst (target : Identifier) (replacement : Term) (params : List Param) : List Param :=
    match params {
        List.empty => List.empty,
        List.cons p rest => List.cons (param_name_subst target replacement p) (params_name_subst target replacement rest),
    }

#[partial]
def induct_constructor_name_subst (target : Identifier) (replacement : Term) (ctor : InductConstructor) : InductConstructor :=
    match ctor {
        InductConstructor.mk name params typ =>
            InductConstructor.mk name (params_name_subst target replacement params) (name_subst_term target replacement typ),
    }

#[partial]
def induct_constructors_name_subst (target : Identifier) (replacement : Term) (ctors : List InductConstructor) : List InductConstructor :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest => List.cons (induct_constructor_name_subst target replacement c) (induct_constructors_name_subst target replacement rest),
    }

#[partial]
def struct_field_sig_name_subst (target : Identifier) (replacement : Term) (f : StructField) : StructField :=
    match f {
        StructField.mk name typ default mult =>
            StructField.mk name (name_subst_term target replacement typ) (opt_term_name_subst target replacement default) mult,
    }

#[partial]
def struct_fields_sig_name_subst (target : Identifier) (replacement : Term) (fields : List StructField) : List StructField :=
    match fields {
        List.empty => List.empty,
        List.cons f rest => List.cons (struct_field_sig_name_subst target replacement f) (struct_fields_sig_name_subst target replacement rest),
    }

#[partial]
def class_def_name_subst (target : Identifier) (replacement : Term) (cd : ClassDef) : ClassDef :=
    match cd {
        ClassDef.mk name typ default =>
            ClassDef.mk name (name_subst_term target replacement typ) (opt_term_name_subst target replacement default),
    }

#[partial]
def class_defs_name_subst (target : Identifier) (replacement : Term) (cds : List ClassDef) : List ClassDef :=
    match cds {
        List.empty => List.empty,
        List.cons cd rest => List.cons (class_def_name_subst target replacement cd) (class_defs_name_subst target replacement rest),
    }

// ─── Decl-level walk ─────────────────────────────────────────────────

#[partial]
def def_name_subst (target : Identifier) (replacement : Term) (d : Def) : Def :=
    match d {
        Def.mk {name, typ, term, constraints, attrs, vis, params, ..} =>
            Def.mk name (name_subst_term target replacement typ) (name_subst_term target replacement term) constraints attrs vis params,
    }

#[partial]
def inductive_name_subst (target : Identifier) (replacement : Term) (ind : Inductive) : Inductive :=
    match ind {
        Inductive.mk name params typ constructors attrs vis =>
            Inductive.mk name (params_name_subst target replacement params) (name_subst_term target replacement typ)
                (induct_constructors_name_subst target replacement constructors) attrs vis,
    }

#[partial]
def struct_name_subst (target : Identifier) (replacement : Term) (s : Struct) : Struct :=
    match s { Struct.mk name fields attrs vis => Struct.mk name (struct_fields_sig_name_subst target replacement fields) attrs vis }

#[partial]
def class_name_subst (target : Identifier) (replacement : Term) (cls : Class) : Class :=
    match cls {
        Class.mk name params constraints methods vis sort determined =>
            Class.mk name (params_name_subst target replacement params) constraints (class_defs_name_subst target replacement methods) vis sort determined,
    }

#[partial]
def instance_name_subst (target : Identifier) (replacement : Term) (ins : Instance) : Instance :=
    match ins {
        Instance.mk name cls constraints args vis implicit_params defs =>
            Instance.mk name cls constraints (terms_name_subst target replacement args) vis (params_name_subst target replacement implicit_params) (defs_name_subst target replacement defs),
    }

/// Substitutes through every method Def in an instance's own body
/// (`Instance.defs`) -- mirrors `class_defs_name_subst`'s identical role
/// for `Class.methods`, reusing the already-existing per-Def
/// `def_name_subst`.
#[partial]
def defs_name_subst (target : Identifier) (replacement : Term) (defs : List Def) : List Def :=
    match defs {
        List.empty => List.empty,
        List.cons d rest => List.cons (def_name_subst target replacement d) (defs_name_subst target replacement rest),
    }

/// Substitute `target` for `replacement` throughout one `Decl` — the
/// per-template-decl step `expand_macro_call`'s own loop (Step 4, not
/// yet written) folds over every `(param, arg)` pair for every decl in
/// a `Decl.decl_gen_d`'s own `decl_list` list. This function handles ONE
/// `(target, replacement)` pair for ONE decl, mirroring the reference's
/// own `subst_decl_var`'s equally single-substitution shape.
#[partial]
def name_subst_decl (target : Identifier) (replacement : Term) (d : Decl) : Decl :=
    match d {
        Decl.def_d d_val => Decl.def_d (def_name_subst target replacement d_val),
        Decl.inductive_d ind => Decl.inductive_d (inductive_name_subst target replacement ind),
        Decl.struct_d s => Decl.struct_d (struct_name_subst target replacement s),
        Decl.class_d cls => Decl.class_d (class_name_subst target replacement cls),
        Decl.instance_d ins => Decl.instance_d (instance_name_subst target replacement ins),
        Decl.infix_d op path vis => Decl.infix_d op path vis,
        Decl.use_d path filter public => Decl.use_d path filter public,
        Decl.open_d path filter => Decl.open_d path filter,
        Decl.scoped_open_d path filter inner => Decl.scoped_open_d path filter (name_subst_decl target replacement inner),
        Decl.def_macro_d d_val => Decl.def_macro_d (def_name_subst target replacement d_val),
        Decl.decl_gen_d name params decl_list attrs =>
            Decl.decl_gen_d name (params_name_subst target replacement params) (name_subst_decls target replacement decl_list) attrs,
        Decl.macro_call_d name args => Decl.macro_call_d name (terms_name_subst target replacement args),
        // An `Attribute` carries no `Term`, so there is nothing here to
        // substitute. The arm is still REQUIRED: this match has no
        // wildcard (see `elaborate.mo`'s note on the missing static
        // exhaustiveness check), so leaving it off is a latent runtime
        // `NonExhaustiveMatch` for any macro template that carries the
        // file-level attribute.
        Decl.mote_d attr => Decl.mote_d attr,
    }

#[partial]
def name_subst_decls (target : Identifier) (replacement : Term) (decl_list : List Decl) : List Decl :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest => List.cons (name_subst_decl target replacement d) (name_subst_decls target replacement rest),
    }

// ─── The `Surface` walk (S4) ─────────────────────────────────────────
//
// The decl-gen substitution runs BEFORE the embed, so the template and the
// replacement are `DeclS`/`Surface`. Same rule as the walk above -- a free
// `Surface.var _ (named X)` matching the target becomes the replacement,
// bound indices are untouched, and `quote_` IS walked into (a quoted
// `unquote(param)` must substitute exactly like a bare reference). No de
// Bruijn bookkeeping belongs here, for the same reason the legacy walk has
// none.
//
// `DefS.params` and `ClassS.sort`/`determined` are passed through
// unchanged, exactly as `def_name_subst`/`class_name_subst` do.

#[terminating]
pub def surface_name_subst_term (target : Identifier) (replacement : Surface) (s : Surface) : Surface :=
    match s {
        Surface.var idx dbg =>
            match dbg {
                DebugName.named id => if id_eq id target then replacement else Surface.var idx dbg,
                DebugName.unnamed => Surface.var idx dbg,
            },
        _ => surface_map_children (surface_name_subst_term target replacement) s,
    }

def surface_opt_term_name_subst (target : Identifier) (replacement : Surface) (t : Option Surface) : Option Surface :=
    surface_opt_map_children (surface_name_subst_term target replacement) t

def surface_terms_name_subst (target : Identifier) (replacement : Surface) (ts : List Surface) : List Surface :=
    List.map (surface_name_subst_term target replacement) ts

def surface_param_name_subst (target : Identifier) (replacement : Surface) (p : ParamS) : ParamS :=
    ParamS.mk p.name (surface_name_subst_term target replacement p.type_) p.mult
        (surface_opt_term_name_subst target replacement p.default) p.attrs

#[partial]
def surface_params_name_subst (target : Identifier) (replacement : Surface) (params : List ParamS) : List ParamS :=
    match params {
        List.empty => List.empty,
        List.cons p rest =>
            List.cons (surface_param_name_subst target replacement p)
                (surface_params_name_subst target replacement rest),
    }

def surface_induct_constructor_name_subst (target : Identifier) (replacement : Surface)
    (ctor : InductConstructorS) : InductConstructorS :=
    InductConstructorS.mk ctor.name (surface_params_name_subst target replacement ctor.params)
        (surface_name_subst_term target replacement ctor.typ)

#[partial]
def surface_induct_constructors_name_subst (target : Identifier) (replacement : Surface)
    (ctors : List InductConstructorS) : List InductConstructorS :=
    match ctors {
        List.empty => List.empty,
        List.cons c rest =>
            List.cons (surface_induct_constructor_name_subst target replacement c)
                (surface_induct_constructors_name_subst target replacement rest),
    }

def surface_struct_field_sig_name_subst (target : Identifier) (replacement : Surface)
    (f : StructFieldS) : StructFieldS :=
    StructFieldS.mk f.name (surface_name_subst_term target replacement f.typ)
        (surface_opt_term_name_subst target replacement f.default) f.mult

#[partial]
def surface_struct_fields_sig_name_subst (target : Identifier) (replacement : Surface)
    (fields : List StructFieldS) : List StructFieldS :=
    match fields {
        List.empty => List.empty,
        List.cons f rest =>
            List.cons (surface_struct_field_sig_name_subst target replacement f)
                (surface_struct_fields_sig_name_subst target replacement rest),
    }

def surface_class_def_name_subst (target : Identifier) (replacement : Surface) (cd : ClassDefS) : ClassDefS :=
    ClassDefS.mk cd.name (surface_name_subst_term target replacement cd.typ)
        (surface_opt_term_name_subst target replacement cd.default)

#[partial]
def surface_class_defs_name_subst (target : Identifier) (replacement : Surface)
    (cds : List ClassDefS) : List ClassDefS :=
    match cds {
        List.empty => List.empty,
        List.cons cd rest =>
            List.cons (surface_class_def_name_subst target replacement cd)
                (surface_class_defs_name_subst target replacement rest),
    }

def surface_def_name_subst (target : Identifier) (replacement : Surface) (d : DefS) : DefS :=
    DefS.mk d.name (surface_name_subst_term target replacement d.typ)
        (surface_name_subst_term target replacement d.term) d.constraints d.attrs d.vis d.params

def surface_inductive_name_subst (target : Identifier) (replacement : Surface) (ind : InductiveS) : InductiveS :=
    InductiveS.mk ind.name (surface_params_name_subst target replacement ind.params)
        (surface_name_subst_term target replacement ind.typ)
        (surface_induct_constructors_name_subst target replacement ind.constructors)
        ind.attrs ind.vis

def surface_struct_name_subst (target : Identifier) (replacement : Surface) (s : StructS) : StructS :=
    StructS.mk s.name (surface_struct_fields_sig_name_subst target replacement s.fields) s.attrs s.vis

def surface_class_name_subst (target : Identifier) (replacement : Surface) (cls : ClassS) : ClassS :=
    ClassS.mk cls.name (surface_params_name_subst target replacement cls.params) cls.constraints
        (surface_class_defs_name_subst target replacement cls.methods) cls.vis cls.sort cls.determined

def surface_instance_name_subst (target : Identifier) (replacement : Surface) (ins : InstanceS) : InstanceS :=
    InstanceS.mk ins.name ins.cls ins.constraints (surface_terms_name_subst target replacement ins.args) ins.vis
        (surface_params_name_subst target replacement ins.implicit_params)
        (surface_defs_name_subst target replacement ins.defs)

#[partial]
def surface_defs_name_subst (target : Identifier) (replacement : Surface) (defs : List DefS) : List DefS :=
    match defs {
        List.empty => List.empty,
        List.cons d rest =>
            List.cons (surface_def_name_subst target replacement d) (surface_defs_name_subst target replacement rest),
    }

#[partial]
pub def surface_name_subst_decl (target : Identifier) (replacement : Surface) (d : DeclS) : DeclS :=
    match d {
        DeclS.def_ds d_val => DeclS.def_ds (surface_def_name_subst target replacement d_val),
        DeclS.inductive_ds ind => DeclS.inductive_ds (surface_inductive_name_subst target replacement ind),
        DeclS.struct_ds s => DeclS.struct_ds (surface_struct_name_subst target replacement s),
        DeclS.class_ds cls => DeclS.class_ds (surface_class_name_subst target replacement cls),
        DeclS.instance_ds ins => DeclS.instance_ds (surface_instance_name_subst target replacement ins),
        DeclS.scoped_open_ds path filter inner =>
            DeclS.scoped_open_ds path filter (surface_name_subst_decl target replacement inner),
        DeclS.infix_ds op path vis => DeclS.infix_ds op path vis,
        DeclS.use_ds path filter public => DeclS.use_ds path filter public,
        DeclS.open_ds path filter => DeclS.open_ds path filter,
        DeclS.def_macro_ds d_val => DeclS.def_macro_ds (surface_def_name_subst target replacement d_val),
        DeclS.decl_gen_ds name params decl_list attrs =>
            DeclS.decl_gen_ds name (surface_params_name_subst target replacement params)
                (surface_name_subst_decls target replacement decl_list) attrs,
        DeclS.macro_call_ds name args => DeclS.macro_call_ds name (surface_terms_name_subst target replacement args),
        DeclS.mote_ds attr => DeclS.mote_ds attr,
    }

#[partial]
pub def surface_name_subst_decls (target : Identifier) (replacement : Surface) (decl_list : List DeclS) : List DeclS :=
    match decl_list {
        List.empty => List.empty,
        List.cons d rest =>
            List.cons (surface_name_subst_decl target replacement d) (surface_name_subst_decls target replacement rest),
    }

// ─── Tests ───────────────────────────────────────────────────────────
//
// Hand-built `Term`/`Decl` fixtures, asserted directly against the
// returned shape (same convention as `lang/typecheck/subst.mo`'s own
// tests) -- no pipeline wiring yet, purely exercising this primitive
// in isolation.

def t_ident : Identifier := Identifier.id "T"
def other_ident : Identifier := Identifier.id "U"
def named_ref (id : Identifier) : Term := Term.var (0 - 1) (DebugName.named id)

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

#[test]
def test_name_subst_term_replaces_matching_named_var : Bool :=
    let replacement : Term := Term.sort (SortLevel.concrete 7) in
    I64.beq (term_type_level (name_subst_term t_ident replacement (named_ref t_ident))) 7

#[test]
def test_name_subst_term_leaves_other_named_var_untouched : Bool :=
    // `U` is a different identifier than the substitution target `T`
    // -- must come back completely unchanged.
    let replacement : Term := Term.sort (SortLevel.concrete 7) in
    match name_subst_term t_ident replacement (named_ref other_ident) {
        Term.var _ dbg => match dbg { DebugName.named id => id_eq id other_ident, DebugName.unnamed => false },
        _ => false,
    }

#[test]
def test_name_subst_term_leaves_bound_var_untouched : Bool :=
    // A real (non-`sentinel`, `DebugName.unnamed`) de Bruijn-bound
    // occurrence has no name to match against at all -- never a
    // substitution target, regardless of `target`/`replacement`.
    let replacement : Term := Term.sort (SortLevel.concrete 7) in
    let bound : Term := Term.var 0 DebugName.unnamed in
    match name_subst_term t_ident replacement bound {
        Term.var idx _ => I64.beq idx 0,
        _ => false,
    }

#[test]
def test_name_subst_term_leaves_a_NAMED_bound_var_untouched : Bool :=
    // ISSUE-20's pin. A de Bruijn-BOUND occurrence carries the BINDER's name
    // as its debug name, so it looks exactly like a free reference to a
    // name-keyed walk -- and the walk used to rewrite it. The pin above
    // passes either way (its binder is `unnamed`), which is why the hole
    // survived it; this one names the binder and fails on the old code.
    let replacement : Term := Term.sort (SortLevel.concrete 7) in
    let bound : Term := Term.var 0 (DebugName.named t_ident) in
    match name_subst_term t_ident replacement bound {
        Term.var idx _ => I64.beq idx 0,
        _ => false,
    }

#[test]
def test_name_subst_term_does_not_rewrite_under_a_matching_binder : Bool :=
    // `fn T => <bound T>`: the BODY's occurrence is bound, so the walk must
    // leave it. On the broken code it became the replacement, which is the
    // shape that turned `ap`'s caller-captured variable into the callee's
    // solved endpoint.
    let replacement : Term := Term.sort (SortLevel.concrete 7) in
    let bound : Term := Term.var 0 (DebugName.named t_ident) in
    let t : Term := Term.lam (binder_named t_ident) (Term.sort (SortLevel.concrete 0)) bound in
    match name_subst_term t_ident replacement t {
        Term.lam _ _ body => match body {
            Term.var idx _ => I64.beq idx 0,
            _ => false,
        },
        _ => false,
    }

#[test]
def test_name_subst_term_still_rewrites_a_free_reference_under_a_binder : Bool :=
    // The other side of the pin: a FREE occurrence (`sentinel`) inside a
    // binder of a DIFFERENT name is still substituted. Without this, a fix
    // that simply stopped descending would pass the pin above.
    let replacement : Term := Term.sort (SortLevel.concrete 7) in
    let t : Term := Term.lam (binder_named other_ident) (Term.sort (SortLevel.concrete 0)) (named_ref t_ident) in
    match name_subst_term t_ident replacement t {
        Term.lam _ _ body => I64.beq (term_type_level body) 7,
        _ => false,
    }

#[test]
def test_close_named_vars_closes_over_enclosing_lam : Bool :=
    // `fn T => <T>` : the by-name reference becomes the innermost bound index
    let t : Term := Term.lam (binder_named t_ident) (Term.sort (SortLevel.concrete 0)) (named_ref t_ident) in
    match close_named_vars List.empty t {
        Term.lam _ _ body => match body { Term.var idx _ => I64.beq idx 0, _ => false },
        _ => false,
    }

#[test]
def test_close_named_vars_skips_the_nearer_binder_of_another_name : Bool :=
    // `fn T => fn U => <T>`: `T` is one binder further out than `U`
    let inner : Term := Term.lam (binder_named other_ident) (Term.sort (SortLevel.concrete 0)) (named_ref t_ident) in
    let t : Term := Term.lam (binder_named t_ident) (Term.sort (SortLevel.concrete 0)) inner in
    match close_named_vars List.empty t {
        Term.lam _ _ o => match o {
            Term.lam _ _ body => match body { Term.var idx _ => I64.beq idx 1, _ => false },
            _ => false,
        },
        _ => false,
    }

#[test]
def test_close_named_vars_leaves_unbound_name_alone : Bool :=
    match close_named_vars List.empty (named_ref t_ident) {
        Term.var idx _ => I64.beq idx sentinel,
        _ => false,
    }

#[test]
def test_name_subst_term_recurses_into_quote : Bool :=
    // Matches the reference's own `subst_macro`, which substitutes
    // INTO a `Quote` body before `resolve_quote` ever runs.
    let replacement : Term := Term.sort (SortLevel.concrete 9) in
    let quoted : Term := Term.quote_ (named_ref t_ident) in
    match name_subst_term t_ident replacement quoted {
        Term.quote_ inner => I64.beq (term_type_level inner) 9,
        _ => false,
    }

#[test]
def test_name_subst_decl_macro_call_d_substitutes_args : Bool :=
    // Mirrors `std/derive.mo`'s real decl-gen template shape:
    // `reflect_type_info! T derive_lens_meta` inside a `decls { ... }`
    // body, with `T` the macro's own param.
    let replacement : Term := Term.sort (SortLevel.concrete 3) in
    let call : Decl :=
        Decl.macro_call_d (Identifier.id "reflect_type_info")
            (List.cons (named_ref t_ident) (List.cons (named_ref other_ident) List.empty)) in
    match name_subst_decl t_ident replacement call {
        Decl.macro_call_d _ args =>
            match args {
                List.cons first rest =>
                    I64.beq (term_type_level first) 3 &&
                    match rest {
                        List.cons second _ =>
                            match second { Term.var _ dbg => match dbg { DebugName.named id => id_eq id other_ident, DebugName.unnamed => false }, _ => false },
                        List.empty => false,
                    },
                List.empty => false,
            },
        _ => false,
    }

#[test]
def test_name_subst_decl_def_d_substitutes_typ_and_term : Bool :=
    let replacement : Term := Term.sort (SortLevel.concrete 5) in
    let empty_constraints : List TypeConstraint := List.empty in
    let empty_attrs : List Attribute := List.empty in
    let d : Decl :=
        Decl.def_d (Def.mk (NamePath.mk (List.cons (Identifier.id "make") List.empty)) (named_ref t_ident) (named_ref t_ident) empty_constraints empty_attrs Visibility.package_private List.empty) in
    match name_subst_decl t_ident replacement d {
        Decl.def_d d_val =>
            match d_val {
                Def.mk {typ, term, ..} => I64.beq (term_type_level typ) 5 && I64.beq (term_type_level term) 5,
            },
        _ => false,
    }

#[test]
def test_name_subst_decl_decl_gen_d_recurses_into_nested_decls : Bool :=
    // The real `std/derive.mo` shape one level up: a `Decl.decl_gen_d`
    // template whose own `decl_list` list holds exactly one
    // `Decl.macro_call_d` referencing the template's own param.
    let replacement : Term := Term.sort (SortLevel.concrete 11) in
    let nested_call : Decl := Decl.macro_call_d (Identifier.id "reflect_type_info") (List.cons (named_ref t_ident) List.empty) in
    let template : Decl :=
        Decl.decl_gen_d (NamePath.mk (List.cons (Identifier.id "derive_lens") List.empty)) List.empty (List.cons nested_call List.empty) List.empty in
    match name_subst_decl t_ident replacement template {
        Decl.decl_gen_d _ _ decl_list _ =>
            match decl_list {
                List.cons inner_decl _ =>
                    match inner_decl {
                        Decl.macro_call_d _ args =>
                            match args { List.cons a _ => I64.beq (term_type_level a) 11, List.empty => false },
                        _ => false,
                    },
                List.empty => false,
            },
        _ => false,
    }

#[test]
def test_name_subst_decl_use_d_passthrough_unchanged : Bool :=
    // `use`/`open`/`infix` decl_list carry no `Term` fields at all --
    // must pass through completely unchanged (mirrors the reference's
    // own `subst_decl_var` no-op arms for these same decl kinds).
    let replacement : Term := Term.sort (SortLevel.concrete 1) in
    let path : ModulePath := ModulePath.mk (List.cons (Identifier.id "std") List.empty) in
    let d : Decl := Decl.use_d path UseFilter.use_bare true in
    match name_subst_decl t_ident replacement d {
        Decl.use_d _ _ public => public,
        _ => false,
    }

#[test]
def test_name_subst_decls_maps_over_list : Bool :=
    let replacement : Term := Term.sort (SortLevel.concrete 2) in
    let call1 : Decl := Decl.macro_call_d (Identifier.id "a") (List.cons (named_ref t_ident) List.empty) in
    let call2 : Decl := Decl.macro_call_d (Identifier.id "b") (List.cons (named_ref t_ident) List.empty) in
    let results : List Decl := name_subst_decls t_ident replacement (List.cons call1 (List.cons call2 List.empty)) in
    match results {
        List.cons r1 rest =>
            match rest {
                List.cons r2 _ =>
                    match r1 {
                        Decl.macro_call_d _ args1 =>
                            match args1 {
                                List.cons a1 _ =>
                                    match r2 {
                                        Decl.macro_call_d _ args2 =>
                                            match args2 {
                                                List.cons a2 _ => I64.beq (term_type_level a1) 2 && I64.beq (term_type_level a2) 2,
                                                List.empty => false,
                                            },
                                        _ => false,
                                    },
                                List.empty => false,
                            },
                        _ => false,
                    },
                List.empty => false,
            },
        List.empty => false,
    }

// ─── Tests: the `Surface` walk ───────────────────────────────────────

#[partial]
def surface_level_of_ns (s : Surface) : I64 :=
    match s {
        Surface.sort l => match level_const l { Option.some n => n, Option.none => sentinel },
        _ => sentinel,
    }

#[test]
def test_surface_name_subst_replaces_a_named_free_var : Bool :=
    let t : Surface := Surface.var (0 - 1) (DebugName.named (Identifier.id "T")) in
    I64.beq (surface_level_of_ns
        (surface_name_subst_term (Identifier.id "T") (Surface.sort (SortLevel.concrete 7)) t)) 7

#[test]
def test_surface_name_subst_leaves_a_bound_index_alone : Bool :=
    let t : Surface := Surface.var 0 DebugName.unnamed in
    match (surface_name_subst_term (Identifier.id "T") Surface.hole t) {
        Surface.var idx _ => I64.beq idx 0,
        _ => false,
    }

#[test]
def test_surface_name_subst_walks_into_a_quote : Bool :=
    let t : Surface := Surface.quote_ (Surface.var (0 - 1) (DebugName.named (Identifier.id "T"))) in
    match (surface_name_subst_term (Identifier.id "T") (Surface.sort (SortLevel.concrete 4)) t) {
        Surface.quote_ inner => I64.beq (surface_level_of_ns inner) 4,
        _ => false,
    }
