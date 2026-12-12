/// Generic one-level structural recursion over the canonical `Term` tree.
///
/// `term_map_children f t` applies `f` to every immediate child `Term` of
/// `t` and rebuilds it; `f` itself decides whether and how to recurse
/// further, so this file only ever looks one level down. Each sibling
/// helper does the same for a node kind that carries `Term`s but isn't
/// one (`Literal`, `MatchCase`, `StructLitField`, `Con`, `Native`, and
/// the `Option`/`List` shapes those use).
///
/// Extracted from [[lang/typecheck/macro_expand.mo]], which originally
/// defined this family for `expand_term`/`resolve_quote`'s own fallback
/// cases. It was already being imported across module boundaries by
/// `lang/scope.mo`'s `resolve_infix_term`, so it was shared
/// infrastructure in practice before it was one by name -- this module
/// makes that explicit and gives the substitution walkers
/// ([[lang/typecheck/name_subst.mo]], [[lang/typecheck/subst.mo]]) a
/// home to build on rather than re-deriving the same ~10 helpers each.
use lib::types {
    Minor, map_minors, minor_bodies, Con, Cubical, DebugName, Elim, Identifier, Literal,
    MatchCase, Native, SortLevel, StructLitField, Term, level_const, sentinel,
}
use lib::surface {SCon, SMatchCase, SStructLitField, Surface}
use std::list {}

// ─── Generic structural recursion ──────────────────────────────────
//
// Applies `f` to every immediate child `Term` of `t` and rebuilds it —
// shared by `expand_term`/`resolve_quote`'s own fallback cases (an
// `App`/`Quote` shape that ISN'T a macro call/`unquote`, or any other
// node kind entirely). `f` itself decides whether/how to recurse
// further; this function only ever looks one level down.

#[partial]
pub def term_map_children (f : Term -> Term) (t : Term) : Term :=
    match t {
        Term.var idx dbg => Term.var idx dbg,
        Term.var_macro idx dbg => Term.var_macro idx dbg,
        Term.lam dbg typ body => Term.lam dbg (f typ) (f body),
        // One arm for all three binder flavours: `forall` folded into
        // `pi` in R2b, and the walk is the same either way -- a former
        // `forall`'s kind is its `arg` here, unchanged.
        Term.pi b arg ret => Term.pi b (f arg) (f ret),
        Term.app callee arg => Term.app (f callee) (f arg),
        Term.lit value => Term.lit (literal_map_children f value),
        Term.ntv n => Term.ntv (native_map_children f n),
        Term.con c => Term.con (con_map_children f c),
        // A leaf: a level is data, not a child, so `f` is not applied to it.
        Term.sort level => Term.sort level,
        Term.hole => Term.hole,
        Term.quote_ inner => Term.quote_ (f inner),
        // PRESERVING, not transparent. This is the generic rebuild every
        // pass-through pass routes through, so dropping the wrapper here
        // would erase every source position the moment any pass walked a
        // term -- which is most of them. `loc` is data, not a child, so
        // `f` is not applied to it.
        Term.ctx loc inner => Term.ctx loc (f inner),
        // No cubical form is a binder, so every argument is an ordinary
        // child at this node's own depth -- which is why the depth-aware
        // sibling below can pass 0 for all of them.
        Term.cubical c => Term.cubical (cubical_map_children f c),
        // `elim` binds nothing at its own node (unlike `MatchCase`'s
        // simultaneous multi-binder, which is exactly what this
        // representation retires): `params`/`motive`/`scrutinee` are
        // ordinary children, and so are `minors` -- each one is its own
        // `Term.lam` chain, so the binder it introduces is crossed only
        // when `f` recurses INTO that chain, not here. Unlike the affine
        // analyses in usage.mo (which skip `motive`/`params` because they
        // are erased before run time), this walker is substitution's own
        // plumbing and must reach every subterm, type positions included,
        // or a substituted variable's occurrence inside a motive would be
        // silently missed.
        Term.elim e => Term.elim (elim_map_children f e),
        // A projection's only child is its target; `ctor`/`idx` are data.
        Term.proj ctor idx target => Term.proj ctor idx (f target),
    }

def elim_map_children (f : Term -> Term) (e : Elim) : Elim :=
    { e with
        params := terms_map_children f e.params,
        indices := terms_map_children f e.indices,
        motive := f e.motive,
        minors := map_minors f e.minors,
        scrutinee := f e.scrutinee }

/// `args` is positional and its length is the primitive's arity, so this
/// maps in place and never reshapes the list.
def cubical_map_children (f : Term -> Term) (c : Cubical) : Cubical :=
    let mapped : List Term := terms_map_children f c.args in
    { c with args := mapped }

#[partial]
def terms_map_children (f : Term -> Term) (ts : List Term) : List Term :=
    match ts {
        List.empty => List.empty,
        List.cons x rest => List.cons (f x) (terms_map_children f rest),
    }

#[partial]
def literal_map_children (f : Term -> Term) (l : Literal) : Literal :=
    match l {
        Literal.str v => Literal.str v,
        Literal.char v => Literal.char v,
        Literal.num n suf => Literal.num n suf,
        Literal.flt t suf => Literal.flt t suf,
        Literal.if_ a b c => Literal.if_ (f a) (f b) (f c),
        Literal.match_ scrut cases => Literal.match_ (f scrut) (match_cases_map_children f cases),
        Literal.struct_lit fields type_name => Literal.struct_lit (struct_fields_map_children f fields) (opt_term_map_children f type_name),
        Literal.struct_update base fields => Literal.struct_update (f base) (struct_fields_map_children f fields),
    }

#[partial]
def match_cases_map_children (f : Term -> Term) (cases : List MatchCase) : List MatchCase :=
    match cases {
        List.empty => List.empty,
        List.cons c rest => List.cons (match_case_map_children f c) (match_cases_map_children f rest),
    }

#[partial]
def match_case_map_children (f : Term -> Term) (c : MatchCase) : MatchCase :=
    match c { MatchCase.mk name args body fp typ_name => MatchCase.mk name args (f body) fp typ_name }

#[partial]
def struct_fields_map_children (f : Term -> Term) (fields : List StructLitField) : List StructLitField :=
    match fields {
        List.empty => List.empty,
        List.cons fld rest => List.cons (struct_field_map_children f fld) (struct_fields_map_children f rest),
    }

#[partial]
def struct_field_map_children (f : Term -> Term) (fld : StructLitField) : StructLitField :=
    match fld { StructLitField.mk name value => StructLitField.mk name (f value) }

#[partial]
def opt_term_map_children (f : Term -> Term) (t : Option Term) : Option Term :=
    match t {
        Option.some x => Option.some (f x),
        Option.none => Option.none,
    }

#[partial]
def opt_terms_map_children (f : Term -> Term) (ts : List (Option Term)) : List (Option Term) :=
    match ts {
        List.empty => List.empty,
        List.cons x rest => List.cons (opt_term_map_children f x) (opt_terms_map_children f rest),
    }

#[partial]
def con_map_children (f : Term -> Term) (c : Con) : Con :=
    match c { Con.mk name typ_name num_args args => Con.mk name typ_name num_args (opt_terms_map_children f args) }

#[partial]
def native_map_children (f : Term -> Term) (n : Native) : Native :=
    match n { Native.mk name num_args args => Native.mk name num_args (opt_terms_map_children f args) }

// ─── Result-aware structural recursion ─────────────────────────────
//
// `term_map_children` maps with a pure function. A pass that can FAIL
// while walking — macro expansion, whose intrinsic evaluation and
// malformed-template checks return `Result` — needs the same traversal
// with short-circuiting: the first `Result.err` wins and the remaining
// siblings are not visited. Same child order and same rebuilds as the
// pure twins above.

/// Short-circuiting bind for `Result String` (there is no `Monad
/// (Result E)` instance in the prelude, and this walk should not need
/// one).
pub def result_bind {A B : Type} (r : Result String A) (k : A -> Result String B) : Result String B :=
    match r {
        Result.ok a => k a,
        Result.err e => Result.err e,
    }

#[partial]
pub def term_map_children_result (f : Term -> Result String Term) (t : Term) : Result String Term :=
    match t {
        Term.var idx dbg => Result.ok (Term.var idx dbg),
        Term.var_macro idx dbg => Result.ok (Term.var_macro idx dbg),
        Term.lam dbg typ body =>
            result_bind (f typ) (fn (typ2 : Term) =>
                result_bind (f body) (fn (body2 : Term) =>
                    Result.ok (Term.lam dbg typ2 body2))),
        Term.pi b arg ret =>
            result_bind (f arg) (fn (arg2 : Term) =>
                result_bind (f ret) (fn (ret2 : Term) =>
                    Result.ok (Term.pi b arg2 ret2))),
        Term.app callee arg =>
            result_bind (f callee) (fn (callee2 : Term) =>
                result_bind (f arg) (fn (arg2 : Term) =>
                    Result.ok (Term.app callee2 arg2))),
        Term.lit value =>
            result_bind (literal_map_children_result f value) (fn (value2 : Literal) =>
                Result.ok (Term.lit value2)),
        Term.ntv n =>
            result_bind (native_map_children_result f n) (fn (n2 : Native) =>
                Result.ok (Term.ntv n2)),
        Term.con c =>
            result_bind (con_map_children_result f c) (fn (c2 : Con) =>
                Result.ok (Term.con c2)),
        Term.sort level => Result.ok (Term.sort level),
        Term.hole => Result.ok Term.hole,
        Term.quote_ inner =>
            result_bind (f inner) (fn (inner2 : Term) =>
                Result.ok (Term.quote_ inner2)),
        Term.ctx loc inner =>
            result_bind (f inner) (fn (inner2 : Term) =>
                Result.ok (Term.ctx loc inner2)),
        Term.cubical c =>
            result_bind (cubical_map_children_result f c) (fn (c2 : Cubical) =>
                Result.ok (Term.cubical c2)),
        Term.elim e =>
            result_bind (elim_map_children_result f e) (fn (e2 : Elim) =>
                Result.ok (Term.elim e2)),
        // A projection's only child is its target; `ctor`/`idx` are data.
        Term.proj ctor idx target =>
            result_bind (f target) (fn (target2 : Term) =>
                Result.ok (Term.proj ctor idx target2)),
    }

#[partial]
def elim_map_children_result (f : Term -> Result String Term) (e : Elim) : Result String Elim :=
    result_bind (terms_map_children_result f e.params) (fn (params2 : List Term) =>
        result_bind (terms_map_children_result f e.indices) (fn (indices2 : List Term) =>
            result_bind (f e.motive) (fn (motive2 : Term) =>
                result_bind (minors_map_children_result f e.minors) (fn (minors2 : List Minor) =>
                    result_bind (f e.scrutinee) (fn (scrutinee2 : Term) =>
                        // Annotated local, NOT `Result.ok { e with ... }`:
                        // a struct literal in argument position is the
                        // recorded self-hosted codegen hazard (it can
                        // compile to a void placeholder).
                        let updated : Elim := { e with
                            params := params2,
                            indices := indices2,
                            motive := motive2,
                            minors := minors2,
                            scrutinee := scrutinee2 } in
                        Result.ok updated)))))

/// `terms_map_children_result` over the `case` minors; `impossible` is kept.
#[partial]
def minors_map_children_result (f : Term -> Result String Term) (ms : List Minor) : Result String (List Minor) :=
    match ms {
        List.empty => Result.ok List.empty,
        List.cons m rest =>
            match m {
                Minor.case body =>
                    result_bind (f body) (fn (body2 : Term) =>
                        result_bind (minors_map_children_result f rest) (fn (rest2 : List Minor) =>
                            Result.ok (List.cons (Minor.case body2) rest2))),
                Minor.impossible =>
                    result_bind (minors_map_children_result f rest) (fn (rest2 : List Minor) =>
                        Result.ok (List.cons Minor.impossible rest2)),
            },
    }

#[partial]
def cubical_map_children_result (f : Term -> Result String Term) (c : Cubical) : Result String Cubical :=
    result_bind (terms_map_children_result f c.args) (fn (args2 : List Term) =>
        // Annotated local — see `elim_map_children_result`'s note on the
        // struct-literal-in-argument-position hazard.
        let updated : Cubical := { c with args := args2 } in
        Result.ok updated)

#[partial]
def terms_map_children_result (f : Term -> Result String Term) (ts : List Term) : Result String (List Term) :=
    match ts {
        List.empty => Result.ok List.empty,
        List.cons x rest =>
            result_bind (f x) (fn (x2 : Term) =>
                result_bind (terms_map_children_result f rest) (fn (rest2 : List Term) =>
                    Result.ok (List.cons x2 rest2))),
    }

#[partial]
def literal_map_children_result (f : Term -> Result String Term) (l : Literal) : Result String Literal :=
    match l {
        Literal.str v => Result.ok (Literal.str v),
        Literal.char v => Result.ok (Literal.char v),
        Literal.num n suf => Result.ok (Literal.num n suf),
        Literal.flt t suf => Result.ok (Literal.flt t suf),
        Literal.if_ a b c =>
            result_bind (f a) (fn (a2 : Term) =>
                result_bind (f b) (fn (b2 : Term) =>
                    result_bind (f c) (fn (c2 : Term) =>
                        Result.ok (Literal.if_ a2 b2 c2)))),
        Literal.match_ scrut cases =>
            result_bind (f scrut) (fn (scrut2 : Term) =>
                result_bind (match_cases_map_children_result f cases) (fn (cases2 : List MatchCase) =>
                    Result.ok (Literal.match_ scrut2 cases2))),
        Literal.struct_lit fields type_name =>
            result_bind (struct_fields_map_children_result f fields) (fn (fields2 : List StructLitField) =>
                result_bind (opt_term_map_children_result f type_name) (fn (type_name2 : Option Term) =>
                    Result.ok (Literal.struct_lit fields2 type_name2))),
        Literal.struct_update base fields =>
            result_bind (f base) (fn (base2 : Term) =>
                result_bind (struct_fields_map_children_result f fields) (fn (fields2 : List StructLitField) =>
                    Result.ok (Literal.struct_update base2 fields2))),
    }

#[partial]
def match_cases_map_children_result (f : Term -> Result String Term) (cases : List MatchCase) : Result String (List MatchCase) :=
    match cases {
        List.empty => Result.ok List.empty,
        List.cons c rest =>
            result_bind (match_case_map_children_result f c) (fn (c2 : MatchCase) =>
                result_bind (match_cases_map_children_result f rest) (fn (rest2 : List MatchCase) =>
                    Result.ok (List.cons c2 rest2))),
    }

#[partial]
def match_case_map_children_result (f : Term -> Result String Term) (c : MatchCase) : Result String MatchCase :=
    match c {
        MatchCase.mk name args body fp typ_name =>
            result_bind (f body) (fn (body2 : Term) =>
                Result.ok (MatchCase.mk name args body2 fp typ_name)),
    }

#[partial]
def struct_fields_map_children_result (f : Term -> Result String Term) (fields : List StructLitField) : Result String (List StructLitField) :=
    match fields {
        List.empty => Result.ok List.empty,
        List.cons fld rest =>
            result_bind (struct_field_map_children_result f fld) (fn (fld2 : StructLitField) =>
                result_bind (struct_fields_map_children_result f rest) (fn (rest2 : List StructLitField) =>
                    Result.ok (List.cons fld2 rest2))),
    }

#[partial]
def struct_field_map_children_result (f : Term -> Result String Term) (fld : StructLitField) : Result String StructLitField :=
    match fld {
        StructLitField.mk name value =>
            result_bind (f value) (fn (value2 : Term) =>
                Result.ok (StructLitField.mk name value2)),
    }

#[partial]
def opt_term_map_children_result (f : Term -> Result String Term) (t : Option Term) : Result String (Option Term) :=
    match t {
        Option.some x =>
            result_bind (f x) (fn (x2 : Term) =>
                Result.ok (Option.some x2)),
        Option.none => Result.ok Option.none,
    }

#[partial]
def opt_terms_map_children_result (f : Term -> Result String Term) (ts : List (Option Term)) : Result String (List (Option Term)) :=
    match ts {
        List.empty => Result.ok List.empty,
        List.cons x rest =>
            result_bind (opt_term_map_children_result f x) (fn (x2 : Option Term) =>
                result_bind (opt_terms_map_children_result f rest) (fn (rest2 : List (Option Term)) =>
                    Result.ok (List.cons x2 rest2))),
    }

#[partial]
def con_map_children_result (f : Term -> Result String Term) (c : Con) : Result String Con :=
    match c {
        Con.mk name typ_name num_args args =>
            result_bind (opt_terms_map_children_result f args) (fn (args2 : List (Option Term)) =>
                Result.ok (Con.mk name typ_name num_args args2)),
    }

#[partial]
def native_map_children_result (f : Term -> Result String Term) (n : Native) : Result String Native :=
    match n {
        Native.mk name num_args args =>
            result_bind (opt_terms_map_children_result f args) (fn (args2 : List (Option Term)) =>
                Result.ok (Native.mk name num_args args2)),
    }

// ─── Depth-aware structural recursion ──────────────────────────────
//
// `term_map_children_at_depth f t` is `term_map_children` for walks that
// need to know how many binders they are under -- de Bruijn shifting and
// substitution ([[lang/typecheck/subst.mo]]). `f` receives the binder
// depth of each child relative to `t`: 0 for every child except the BODY
// of a `lam`/`pi`, which is 1 (those two are the only binding
// forms in `Term`, and each binds only over its body, not over its
// type/argument).
//
// Callers thread their own absolute depth through the closure they pass,
// adding the relative depth they are handed. A depth-agnostic caller
// should use plain `term_map_children` instead.
//
// IMPORTANT: `lam`/`pi` are not the only binding forms a walk
// crosses. A `MatchCase`'s own pattern bindings (`args`) bind over its
// BODY too, so a `Literal.match_`'s arms are walked by the depth-aware
// `match_cases_map_children_at_depth` below, which adds
// `List.length args` -- NOT by the depth-agnostic sibling, which would
// silently walk arm bodies at the wrong depth. This exact mistake is
// what `lang/typecheck/subst.mo`'s own
// `test_match_case_binder_depth_shift` guards against.
#[partial]
def term_map_children_at_depth (f : I64 -> Term -> Term) (t : Term) : Term :=
    match t {
        Term.var idx dbg => Term.var idx dbg,
        Term.var_macro idx dbg => Term.var_macro idx dbg,
        Term.lam dbg typ body => Term.lam dbg (f 0 typ) (f 1 body),
        // As above: one arm, all three flavours. The DEPTH is what made
        // the old two arms look different, and it is the same either way
        // -- `forall`'s kind sat at depth 0 exactly as `pi`'s arg does.
        Term.pi b arg ret => Term.pi b (f 0 arg) (f 1 ret),
        Term.app callee arg => Term.app (f 0 callee) (f 0 arg),
        Term.lit value => Term.lit (literal_map_children_at_depth f value),
        Term.ntv n => Term.ntv (native_map_children (f 0) n),
        Term.con c => Term.con (con_map_children (f 0) c),
        // A leaf: a level is data, not a child, so `f` is not applied to it.
        Term.sort level => Term.sort level,
        Term.hole => Term.hole,
        Term.quote_ inner => Term.quote_ (f 0 inner),
        // Depth 0: a wrapper introduces no binder, so the term inside it
        // sits at exactly the depth the wrapper does. Passing 1 here would
        // shift every free index under a located term by one.
        Term.ctx loc inner => Term.ctx loc (f 0 inner),
        // Depth 0 for every argument: no cubical form binds. A path
        // abstraction is an ordinary `Term.lam` with an `I`-typed binder, so
        // dimension variables are counted by the `lam` arm above like any
        // other de Bruijn binder.
        Term.cubical c => Term.cubical (cubical_map_children (f 0) c),
        // Depth 0 for every field, same reasoning as `cubical` just
        // above: `elim` itself binds nothing, so nothing here sits deeper
        // than the node's own depth. A minor's OWN `Term.lam` chain bumps
        // the depth when `f` recurses into it, exactly like a cubical
        // argument that happens to contain a `lam`.
        Term.elim e => Term.elim (elim_map_children_at_depth f e),
        // A projection binds nothing, so its target sits at the node's own
        // depth -- the same reasoning as `cubical` above.
        Term.proj ctor idx target => Term.proj ctor idx (f 0 target),
    }

def elim_map_children_at_depth (f : I64 -> Term -> Term) (e : Elim) : Elim :=
    { e with
        params := terms_map_children (f 0) e.params,
        indices := terms_map_children (f 0) e.indices,
        motive := f 0 e.motive,
        minors := map_minors (f 0) e.minors,
        scrutinee := f 0 e.scrutinee }

#[partial]
def literal_map_children_at_depth (f : I64 -> Term -> Term) (l : Literal) : Literal :=
    match l {
        Literal.str v => Literal.str v,
        Literal.char v => Literal.char v,
        Literal.num n suf => Literal.num n suf,
        Literal.flt t suf => Literal.flt t suf,
        Literal.if_ a b c => Literal.if_ (f 0 a) (f 0 b) (f 0 c),
        Literal.match_ scrut cases => Literal.match_ (f 0 scrut) (match_cases_map_children_at_depth f cases),
        Literal.struct_lit fields type_name => Literal.struct_lit (struct_fields_map_children (f 0) fields) (opt_term_map_children (f 0) type_name),
        Literal.struct_update base fields => Literal.struct_update (f 0 base) (struct_fields_map_children (f 0) fields),
    }

#[partial]
def match_cases_map_children_at_depth (f : I64 -> Term -> Term) (cases : List MatchCase) : List MatchCase :=
    match cases {
        List.empty => List.empty,
        List.cons c rest => List.cons (match_case_map_children_at_depth f c) (match_cases_map_children_at_depth f rest),
    }

/// A match arm's own pattern bindings bind over its body: the body sits
/// `List.length args` binders deeper than the `Literal.match_` node.
#[partial]
def match_case_map_children_at_depth (f : I64 -> Term -> Term) (c : MatchCase) : MatchCase :=
    match c { MatchCase.mk name args body fp typ_name => MatchCase.mk name args (f (List.length args) body) fp typ_name }

// ─── The same recursion over `Surface` ────────────────────────────────
//
// S4's pre-check passes run on `Surface`/`DeclS` BEFORE the embed, so each
// of them needs this family in its own tree. Kept beside the `Term`
// version so the two depth rules can be read side by side: they must
// agree, or a de Bruijn walk on one side of the boundary would disagree
// with the other. `f` still decides whether and how to recurse; these look
// one level down only.
//
// No `#[partial]` on the one-level rebuilds: none of them names itself,
// and the style ratchet counts a `#[partial]` that never does.

pub def surface_map_children (f : Surface -> Surface) (s : Surface) : Surface :=
    match s {
        Surface.var idx dbg => Surface.var idx dbg,
        Surface.var_macro idx dbg => Surface.var_macro idx dbg,
        Surface.lam b typ body => Surface.lam b (f typ) (f body),
        Surface.pi b arg ret => Surface.pi b (f arg) (f ret),
        Surface.app callee arg => Surface.app (f callee) (f arg),
        // A leaf: the four surface forms are `Surface` constructors, so an
        // `SLiteral` holds an immediate and no child at all.
        Surface.lit value => Surface.lit value,
        Surface.sort level => Surface.sort level,
        Surface.quote_ inner => Surface.quote_ (f inner),
        // Preserving, for the same reason as `Term.ctx` above: dropping the
        // wrapper would erase every source position on the first pass.
        Surface.ctx loc inner => Surface.ctx loc (f inner),
        Surface.hole => Surface.hole,
        Surface.match_ scrut cases => Surface.match_ (f scrut) (surface_match_cases_map_children f cases),
        Surface.if_ one two three => Surface.if_ (f one) (f two) (f three),
        Surface.struct_lit fields type_name =>
            Surface.struct_lit (surface_struct_fields_map_children f fields) (surface_opt_map_children f type_name),
        Surface.struct_update base fields =>
            Surface.struct_update (f base) (surface_struct_fields_map_children f fields),
        Surface.con c => Surface.con (scon_map_children f c),
    }

/// `surface_map_children` for a constructor's `Option` arguments, at the
/// node's own depth (a `con` binds nothing).
#[partial]
def surface_opts_map_children (f : Surface -> Surface) (ts : List (Option Surface)) : List (Option Surface) :=
    match ts {
        List.empty => List.empty,
        List.cons t rest =>
            List.cons (surface_opt_map_children f t) (surface_opts_map_children f rest),
    }

def scon_map_children (f : Surface -> Surface) (c : SCon) : SCon :=
    match c {
        SCon.mk { name, typ_name, num_args, args } =>
            SCon.mk name typ_name num_args (surface_opts_map_children f args),
    }

#[partial]
def surface_terms_map_children (f : Surface -> Surface) (ts : List Surface) : List Surface :=
    match ts {
        List.empty => List.empty,
        List.cons x rest => List.cons (f x) (surface_terms_map_children f rest),
    }

def surface_opt_map_children (f : Surface -> Surface) (t : Option Surface) : Option Surface :=
    match t {
        Option.some x => Option.some (f x),
        Option.none => Option.none,
    }

#[partial]
def surface_match_cases_map_children (f : Surface -> Surface) (cases : List SMatchCase) : List SMatchCase :=
    match cases {
        List.empty => List.empty,
        List.cons c rest => List.cons (surface_match_case_map_children f c) (surface_match_cases_map_children f rest),
    }

def surface_match_case_map_children (f : Surface -> Surface) (c : SMatchCase) : SMatchCase :=
    match c {
        SMatchCase.mk name args body fp typ_name => SMatchCase.mk name args (f body) fp typ_name,
    }

#[partial]
def surface_struct_fields_map_children (f : Surface -> Surface) (fields : List SStructLitField)
    : List SStructLitField :=
    match fields {
        List.empty => List.empty,
        List.cons fld rest =>
            List.cons (surface_struct_field_map_children f fld)
                (surface_struct_fields_map_children f rest),
    }

def surface_struct_field_map_children (f : Surface -> Surface) (fld : SStructLitField) : SStructLitField :=
    match fld { SStructLitField.mk name value => SStructLitField.mk name (f value) }

/// `surface_map_children` for de Bruijn walks: 1 for a `lam`/`pi` body,
/// `List.length args` for a `Surface.match_` arm body, 0 everywhere else --
/// the rule `term_map_children_at_depth` states, and `Surface.ctx`
/// introduces no binder, so it stays at 0.
def surface_map_children_at_depth (f : I64 -> Surface -> Surface) (s : Surface) : Surface :=
    match s {
        Surface.var idx dbg => Surface.var idx dbg,
        Surface.var_macro idx dbg => Surface.var_macro idx dbg,
        Surface.lam b typ body => Surface.lam b (f 0 typ) (f 1 body),
        Surface.pi b arg ret => Surface.pi b (f 0 arg) (f 1 ret),
        Surface.app callee arg => Surface.app (f 0 callee) (f 0 arg),
        Surface.lit value => Surface.lit value,
        Surface.sort level => Surface.sort level,
        Surface.quote_ inner => Surface.quote_ (f 0 inner),
        Surface.ctx loc inner => Surface.ctx loc (f 0 inner),
        Surface.hole => Surface.hole,
        Surface.match_ scrut cases => Surface.match_ (f 0 scrut) (surface_match_cases_map_children_at_depth f cases),
        Surface.if_ one two three => Surface.if_ (f 0 one) (f 0 two) (f 0 three),
        Surface.struct_lit fields type_name =>
            Surface.struct_lit (surface_struct_fields_map_children (f 0) fields)
                (surface_opt_map_children (f 0) type_name),
        Surface.struct_update base fields =>
            Surface.struct_update (f 0 base) (surface_struct_fields_map_children (f 0) fields),
        Surface.con c => Surface.con (scon_map_children_at_depth f c),
    }

#[partial]
def surface_opts_map_children_at_depth (f : I64 -> Surface -> Surface)
    (ts : List (Option Surface)) : List (Option Surface) :=
    match ts {
        List.empty => List.empty,
        List.cons t rest =>
            List.cons (surface_opt_map_children (f 0) t) (surface_opts_map_children_at_depth f rest),
    }

def scon_map_children_at_depth (f : I64 -> Surface -> Surface) (c : SCon) : SCon :=
    match c {
        SCon.mk { name, typ_name, num_args, args } =>
            SCon.mk name typ_name num_args (surface_opts_map_children_at_depth f args),
    }

#[partial]
def surface_match_cases_map_children_at_depth (f : I64 -> Surface -> Surface)
    (cases : List SMatchCase) : List SMatchCase :=
    match cases {
        List.empty => List.empty,
        List.cons c rest =>
            List.cons (surface_match_case_map_children_at_depth f c)
                (surface_match_cases_map_children_at_depth f rest),
    }

/// An arm's own pattern bindings bind over its body, exactly as
/// `match_case_map_children_at_depth` above states for `MatchCase`.
def surface_match_case_map_children_at_depth (f : I64 -> Surface -> Surface) (c : SMatchCase) : SMatchCase :=
    match c {
        SMatchCase.mk name args body fp typ_name => SMatchCase.mk name args (f (List.length args) body) fp typ_name,
    }

// ─── Read-only one-level children ──────────────────────────────────
//
// The observing sibling of `term_map_children`: the same walk, but it
// RETURNS the child terms instead of rebuilding the node around them.
// A pass that folds over a term without producing one -- a collector of
// diagnostics -- cannot express itself through `Term -> Term` without
// rebuilding a tree nobody reads. Kept beside the map family so a new
// `Term` variant updates both walks in this one file, and every
// collector built on the children view inherits the arm.

pub def term_children (t : Term) : List Term :=
    match t {
        Term.var _idx _dbg => List.empty,
        Term.var_macro _idx _dbg => List.empty,
        Term.lam _dbg typ body => [typ, body],
        Term.pi _b arg ret => [arg, ret],
        Term.app callee arg => [callee, arg],
        Term.lit value => literal_children value,
        Term.ntv n => native_children n,
        Term.con c => con_children c,
        Term.sort _level => List.empty,
        Term.hole => List.empty,
        Term.quote_ inner => [inner],
        Term.ctx _loc inner => [inner],
        Term.cubical c => cubical_children c,
        Term.elim e => elim_children e,
        // A projection's only child is its target.
        Term.proj _ctor _idx target => [target],
    }

def cubical_children (c : Cubical) : List Term := c.args

/// Same order as `literal_children`'s `match_` arm: scrutinee first, then
/// the arm/minor bodies -- plus `params`/`motive`, which `MatchCase` had
/// no counterpart for (an un-elaborated `match` carries no explicit
/// motive or inductive parameters yet; `Elim` does).
def elim_children (e : Elim) : List Term :=
    List.append e.params
        (List.append e.indices (List.cons e.motive (List.append (minor_bodies e.minors) (List.singleton e.scrutinee))))

pub def literal_children (l : Literal) : List Term :=
    match l {
        Literal.str _v => List.empty,
        Literal.char _v => List.empty,
        Literal.num _n _suf => List.empty,
        Literal.flt _t _suf => List.empty,
        Literal.if_ a b c => [a, b, c],
        Literal.match_ scrut cases => List.cons scrut (match_cases_children cases),
        Literal.struct_lit fields type_name => List.append (struct_fields_children fields) (opt_term_children type_name),
        Literal.struct_update base fields => List.cons base (struct_fields_children fields),
    }

def match_cases_children (cases : List MatchCase) : List Term :=
    match cases {
        List.empty => List.empty,
        List.cons c rest =>
            match c {
                MatchCase.mk _name _args body _fp _typ_name => List.cons body (match_cases_children rest),
            },
    }

def struct_fields_children (fields : List StructLitField) : List Term :=
    match fields {
        List.empty => List.empty,
        List.cons fld rest =>
            match fld {
                StructLitField.mk _name value => List.cons value (struct_fields_children rest),
            },
    }

def opt_term_children (t : Option Term) : List Term :=
    match t {
        Option.none => List.empty,
        Option.some x => [x],
    }

def con_children (c : Con) : List Term :=
    match c { Con.mk _name _typ_name _num_args args => opt_terms_children args }

def native_children (n : Native) : List Term :=
    match n { Native.mk _name _num_args args => opt_terms_children args }

def opt_terms_children (ts : List (Option Term)) : List Term :=
    match ts {
        List.empty => List.empty,
        List.cons x rest => List.append (opt_term_children x) (opt_terms_children rest),
    }

// ─── Tests: the `Surface` twins ──────────────────────────────────────
//
// Only the rule a reader could get wrong is pinned here: a match arm's
// body sits `List.length args` binders deeper than the arm's node.

def surface_level_of (s : Surface) : I64 :=
    match s {
        Surface.sort l => match level_const l { Option.some n => n, Option.none => sentinel },
        _ => sentinel,
    }

#[test]
def test_surface_map_children_at_depth_counts_a_match_arms_binders : Bool :=
    let arm : SMatchCase :=
        SMatchCase.mk (Identifier.id "some") [Identifier.id "a", Identifier.id "b"]
            (Surface.var 1 DebugName.unnamed) Option.none Option.none in
    let matched : Surface := Surface.match_ Surface.hole [arm] in
    match (surface_map_children_at_depth
        (fn (under : I64) => fn (child : Surface) => Surface.sort (SortLevel.concrete under)) matched) {
        Surface.match_ scrut cases =>
            match cases {
                List.cons first _ => I64.beq (surface_level_of first.body) 2,
                List.empty => false,
            },
        _ => false,
    }
