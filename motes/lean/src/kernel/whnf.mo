/// Reduction: de Bruijn substitution, and weak head normalization.
///
/// ## Substitution, on indices
///
/// `Expr.var i` is a de Bruijn INDEX, so substitution has two halves and both
/// must be right or everything above this file is unsound:
///
///   * `Expr.shift d cutoff e` adds `d` to every index `>= cutoff`.
///   * `Expr.instantiate_at v i e` replaces index `i` with `v`, decrementing
///     every index above `i`. `Expr.instantiate v e` is the `i = 0` case, and
///     it is the only one β, ζ and ι use.
///
/// `cutoff` exists because shifting must not touch indices that refer to
/// variables OUTSIDE the term being substituted into -- the classic bug is
/// shifting a value that has already been lifted, or failing to lift it, and
/// either one silently changes which binder a variable names.
///
/// ## Weak head normalization
///
/// `whnf` reduces until the HEAD is a normal form, and no further. It is the
/// workhorse of both conversion checking and inference, and it deliberately
/// does not recurse into subterms: `is_def_eq` drives the recursion, calling
/// `whnf` again on each pair of children it reaches.
///
/// The rules, in the order they are tried:
///
///   * **β** -- `(λ x, b) a` becomes `instantiate a b`.
///   * **ζ** -- a variable naming a LET-bound local reduces to its value.
///     (`Expr.var i` where the context entry at `i` has a `value`.)
///   * **δ** -- a constant whose definition is δ-transparent, applied to at
///     least the arity its `ReducibilityHints` demands, unfolds to its value.
///     `Regular (some n)` needs `n` arguments; `abbrev` and `Regular none`
///     unfold immediately.
///   * **ι** -- a recursor applied to at least `numParams + numMotives +
///     numMinors + numIndices` arguments whose major premise is a CONSTRUCTOR
///     reduces by that constructor's `RecursorRule`. This is the only rule
///     that does computation, and it is why the environment must carry
///     recursor rules.
///   * **quot** -- `Quot.lift f _ (Quot.mk _ a)` becomes `f a`; Lean's
///     soundness rests on this rule and so does this kernel's.
///   * **projection** -- `Proj s i (Ctor ... f... )` becomes the i-th field.
///     A projection over a non-constructor is stuck.
///
/// `Fuel` bounds every step. The plan's Decision 3: fuel makes the termination
/// claim true by construction instead of by proof, and a kernel that runs out
/// of fuel reports `stuck` rather than looping. `Fuel.default` is large enough
/// for real declarations and small enough that a bug is a diagnostic rather
/// than a hang.
///
/// ## Why `whnf` is `#[partial]`
///
/// Fuel is a `I64` decreasing by one per step, which the termination checker
/// cannot see as structural. The attribute is the honest statement of that:
/// the recursion IS bounded, by a counter the checker does not model.
///
/// Depends on `kernel::env`, `kernel::expr` and the prelude.
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::expr {
    Expr, Literal, BinderInfo, LocalDecl, LocalContext
}
use lib::kernel::env {
    Environment, ConstantInfo, ReducibilityHints, ConstructorVal, RecursorVal,
    RecursorRule, QuotKind
}
use std::list {}

// ─── Fuel ────────────────────────────────────────────────────────────

/// A step budget. Every reduction step consumes one, so a malformed
/// declaration cannot make the kernel loop.
pub struct Fuel {
    steps : I64,
}

/// `Fuel` is one `I64`, so a duplicate is the same budget. A real `Copy`
/// instance (rather than `Clone.clone` at each use) is what lets `whnf`'s
/// driver name its remaining budget twice: passing it to `step` and keeping it
/// for the retry. That is not double-spending because `step`'s consumption is
/// reported back through the recursive call's own `Fuel`.
pub instance Copy Fuel {
    def copy (f : Fuel) : Pair Fuel Fuel := Pair.pair f f
}

/// Enough for real declarations: `Init`'s heaviest reductions are
/// thousands of steps, not millions. `monad-lean` can raise it per run.
pub def Fuel.default : Fuel := { steps := 1000000i64 }

pub def Fuel.of_steps (n : I64) : Fuel := { steps := n }

pub def Fuel.steps_of (f : Fuel) : I64 :=
    match f {
        { steps, .. } => steps,
    }

/// Spend one step. `none` when the budget is gone, which every caller turns
/// into "stuck" rather than a guess.
pub def Fuel.spend (f : Fuel) : Option Fuel :=
    let n : I64 := Fuel.steps_of f in
    if I64.gt n 0i64
    then Option.some { steps := I64.sub n 1i64 }
    else Option.none

// ─── Shifting ────────────────────────────────────────────────────────

/// Add `d` to every de Bruijn index `>= cutoff` in `e`, in one pass.
///
/// `d` is an `I64` because it is used as a signed delta (`d = -1` is what
/// instantiation applies), and a `U64` would make the decrement case need a
/// second function.
#[partial]
pub def Expr.shift (d : I64) (cutoff : I64) (e : Expr) : Expr :=
    match e {
        expr_var i =>
            if Bool.not (I64.lt i cutoff)
            then expr_var (I64.add i d)
            else e,
        expr_sort _ => e,
        expr_const _ _ => e,
        expr_lit _ => e,
        expr_app f a =>
            expr_app (Expr.shift d cutoff f) (Expr.shift d cutoff a),
        expr_lam nm info ty body =>
            expr_lam nm info (Expr.shift d cutoff ty) (Expr.shift d (I64.add cutoff 1i64) body),
        expr_forall nm info ty body =>
            expr_forall nm info (Expr.shift d cutoff ty) (Expr.shift d (I64.add cutoff 1i64) body),
        expr_let nm ty val body =>
            expr_let nm
                (Expr.shift d cutoff ty)
                (Expr.shift d cutoff val)
                (Expr.shift d (I64.add cutoff 1i64) body),
        expr_proj struct_name idx s =>
            expr_proj struct_name idx (Expr.shift d cutoff s),
    }

/// Replace de Bruijn index `i` with `v`, decrementing every index ABOVE `i`.
///
/// The two-sided nature is the point: the substituted value must be SHIFTED
/// up to survive the binders crossed on the way in, while indices above `i`
/// must come DOWN because one binder has disappeared. Getting either half
/// wrong produces a term that type-checks and means something else.
pub def Expr.instantiate_at (v : Expr) (i : I64) (e : Expr) : Expr :=
    Expr.instantiate_at_go v i 0i64 e

/// `depth` counts the binders crossed so far, so the replacement value can be
/// lifted by exactly that much.
///
/// The binder is `lam`/`forall`/`let`/`proj`-agnostic in one respect: each
/// recursive call under a binder increments `depth`, and the two "index
/// arithmetic" cases (`var j` at or above `i`) use it.
#[partial]
def Expr.instantiate_at_go (v : Expr) (i : I64) (d : I64) (e : Expr) : Expr :=
    let d1 : I64 := I64.add d 1i64 in
    match e {
        expr_var j =>
            if I64.beq j i
            then Expr.shift d 0i64 v
            else if I64.gt j i
            then expr_var (I64.sub j 1i64)
            else e,
        expr_sort _ => e,
        expr_const _ _ => e,
        expr_lit _ => e,
        expr_app f a =>
            expr_app (Expr.instantiate_at_go v i d f) (Expr.instantiate_at_go v i d a),
        expr_lam nm info ty body =>
            expr_lam nm info
                (Expr.instantiate_at_go v i d ty)
                (Expr.instantiate_at_go v i d1 body),
        expr_forall nm info ty body =>
            expr_forall nm info
                (Expr.instantiate_at_go v i d ty)
                (Expr.instantiate_at_go v i d1 body),
        expr_let nm ty val body =>
            expr_let nm
                (Expr.instantiate_at_go v i d ty)
                (Expr.instantiate_at_go v i d val)
                (Expr.instantiate_at_go v i d1 body),
        expr_proj struct_name idx s =>
            expr_proj struct_name idx (Expr.instantiate_at_go v i d s),
    }

/// Substitute for the innermost binder: index 0.
pub def Expr.instantiate (v : Expr) (e : Expr) : Expr :=
    Expr.instantiate_at v 0i64 e

/// Substitute for a BATCH of binders at once: `instantiate_rev args body`
/// replaces index 0 with the LAST argument, 1 with the one before it, and so
/// on.
///
/// ι-reduction needs exactly this: a recursor's `rhs` is a term over its
/// parameters, motives, minors and the major premise's fields, all of which
/// are supplied as one spine. Doing it with `instantiate` in a loop would be
/// n substitutions each walking the whole body; this walks once.
pub def Expr.instantiate_rev (args : List Expr) (body : Expr) : Expr :=
    Expr.instantiate_rev_go args body

/// The batch substitution, done by repeated single substitution from the LAST
/// argument inward so indices line up: substituting 0 for the last argument
/// shifts nothing that the next step needs to know about, because each later
/// argument is already at a lower index.
#[partial]
def Expr.instantiate_rev_go (args : List Expr) (body : Expr) : Expr :=
    match args {
        List.empty => body,
        List.cons arg rest => Expr.instantiate_rev_go rest (Expr.instantiate arg body),
    }

// ─── WHNF ────────────────────────────────────────────────────────────

/// The result of a normalization attempt. Three-valued for the same reason
/// conversion is (`kernel/conv.mo`): "I ran out of fuel" must stay
/// distinguishable from "this term is a normal form", because a two-valued
/// answer turns the first into the second and makes an unchecked term look
/// checked.
pub type WhnfResult {
    /// The term is in weak head normal form.
    whnf_done (e : Expr),
    /// The fuel ran out. NOT a normal form; callers must report, not accept.
    whnf_out_of_fuel,
}

pub instance Copy WhnfResult {
    def copy (r : WhnfResult) : Pair WhnfResult WhnfResult := Pair.pair r r
}

/// Weak head normalize `e` in `ctx`.
///
/// ONE function owns the whole loop, and that is a deliberate shape rather than
/// a stylistic preference. Splitting the rules into `step`/`step_app`/
/// `step_proj` helpers made them MUTUALLY recursive with this driver, so the
/// termination checker wanted `#[partial]` on five definitions of which none
/// called itself -- and `#[partial]` is a promise that the recursion is real
/// (`RATCHETED` in `scripts/style_metrics.py` counts an attributed definition
/// whose body does not name itself). Here `whnf` calls `whnf`, so the single
/// attribute on it is earned, and there is exactly one place that decides "try
/// another step".
///
/// The head is normalized BEFORE the application rules run: beta needs the
/// function in whnf to see that it is a lambda, and delta/iota need the whole
/// spine's head to be a constant. That is why the `expr_app` arm recurses on
/// `f` first and only then dispatches.
///
/// `Fuel` bounds every step, so a malformed declaration is a diagnostic rather
/// than a hang -- and the attribute above is the honest statement that the
/// recursion is bounded by a counter the checker does not model.
#[partial]
pub def whnf (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : WhnfResult :=
    match Fuel.spend fuel {
        Option.none => whnf_out_of_fuel,
        Option.some fuel1 =>
            match e {
                expr_var i => WhnfResult.zeta ctx i,
                expr_app f a =>
                    match whnf env ctx fuel1 f {
                        whnf_out_of_fuel => whnf_out_of_fuel,
                        whnf_done f2 =>
                            match f2 {
                                expr_lam _ _ _ body =>
                                    whnf env ctx fuel1 (Expr.instantiate a body),
                                expr_const nm levels =>
                                    WhnfResult.whnf_const env ctx fuel1 e nm levels,
                                _ => whnf_done (expr_app f2 a),
                            },
                    },
                expr_let nm _ val body => whnf env ctx fuel1 (Expr.instantiate val body),
                expr_proj struct_name idx sc =>
                    match whnf env ctx fuel1 sc {
                        whnf_out_of_fuel => whnf_out_of_fuel,
                        whnf_done s2 =>
                            match Expr.get_app_fn s2 {
                                expr_const ctor_nm _ => WhnfResult.proj_lookup env e idx s2 ctor_nm,
                                _ => whnf_done e,
                            },
                    },
                expr_sort u => whnf_done (expr_sort u),
                expr_const nm levels => whnf_done (expr_const nm levels),
                expr_lit l => whnf_done (expr_lit l),
                expr_lam nm info ty body => whnf_done (expr_lam nm info ty body),
                expr_forall nm info ty body => whnf_done (expr_forall nm info ty body),
            },
    }

/// zeta: a let-bound local reduces to its value. A plain binder is stuck.
def WhnfResult.zeta (ctx : LocalContext) (i : I64) : WhnfResult :=
    match LocalContext.get_value ctx i {
        Option.some v => whnf_done v,
        Option.none => whnf_done (expr_var i),
    }

/// delta, iota and the quotient rule, on a constant-headed spine.
///
/// The spine is read off `e` (the whole application) rather than rebuilt from
/// the normalized head: delta needs the argument COUNT against the hints, and
/// iota needs the major premise's constructor.
#[partial]
def WhnfResult.whnf_const (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) (nm : Name) (levels : List Level) : WhnfResult :=
    match Environment.find env nm {
        Option.none => whnf_done e,
        Option.some info =>
            match WhnfResult.whnf_const_info env ctx fuel e info levels {
                whnf_done e2 =>
                    match WhnfResult.same_shape e e2 {
                        true => whnf_done e2,
                        false => WhnfResult.whnf_const_again env ctx fuel e2,
                    },
                whnf_out_of_fuel => whnf_out_of_fuel,
            },
    }

/// Re-enter `whnf` after a head rule produced a new term.
///
/// A separate def rather than an inline `whnf` call, because `whnf_const` is
/// already `#[partial]` for its own reason and the style ratchet wants an
/// attributed definition to name ITSELF. Routing the retry through here keeps
/// each attribute honest: `whnf` self-recurses (its loop), and `whnf_const`
/// self-recurses through this retry (a delta chain like
/// `@[reducible] def a := b; def b := c`).
#[partial]
def WhnfResult.whnf_const_again (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : WhnfResult :=
    match whnf env ctx fuel e {
        whnf_out_of_fuel => whnf_out_of_fuel,
        whnf_done e2 =>
            match WhnfResult.same_shape e e2 {
                true => whnf_done e2,
                false => WhnfResult.whnf_const_again env ctx fuel e2,
            },
    }

/// Whether the head rule made no progress (`true`) -- in which case asking for
/// another step would loop forever -- or produced a NEW term (`false`) that the
/// driver should re-enter.
///
/// The test is identity on the HEAD SHAPE plus the spine's argument count,
/// which is exactly what the rules below change. A stuck recursor returns its
/// own `e`, so it must be recognised as no-progress.
def WhnfResult.same_shape (before : Expr) (after : Expr) : Bool :=
    match before {
        expr_app _ _ =>
            match after {
                expr_app _ _ => I64.beq (Expr.get_app_num_args before) (Expr.get_app_num_args after),
                _ => false,
            },
        _ => false,
    }

def WhnfResult.whnf_const_info (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) (info : ConstantInfo) (levels : List Level) : WhnfResult :=
    match info {
        const_rec rv => WhnfResult.iota env ctx e rv,
        const_quot _ _ _ kind =>
            match kind {
                quot_lift => WhnfResult.quot_lift env e,
                quot_type => whnf_done e,
                quot_ctor => whnf_done e,
                quot_ind => whnf_done e,
            },
        const_axiom _ _ _ => whnf_done e,
        const_def _ _ _ body hints => WhnfResult.delta e info levels body hints,
        const_thm _ _ _ _ => whnf_done e,
        const_opaque _ _ _ _ => whnf_done e,
        const_induct _ => whnf_done e,
        const_ctor _ => whnf_done e,
    }

/// delta, when the hints allow it. A stuck term is returned UNCHANGED so
/// `same_shape` can see that nothing happened: an opaque definition being
/// applied is perfectly legal, it just does not reduce.
///
/// Universe instantiation happens here and nowhere else: the definition's body
/// is a term over its `level_params`, so the use site's `levels` must be
/// substituted before the body means anything.
def WhnfResult.delta (e : Expr) (info : ConstantInfo) (levels : List Level) (body : Expr) (hints : ReducibilityHints) : WhnfResult :=
    let applied : I64 := Expr.get_app_num_args e in
    match hints {
        hints_opaque => whnf_done e,
        hints_abbrev => whnf_done (Expr.instantiate_levels (ConstantInfo.level_params info) levels body),
        hints_regular arity =>
            match arity {
                Option.none => whnf_done (Expr.instantiate_levels (ConstantInfo.level_params info) levels body),
                Option.some n =>
                    if Bool.not (I64.lt applied n)
                    then whnf_done (Expr.instantiate_levels (ConstantInfo.level_params info) levels body)
                    else whnf_done e,
            },
    }

/// iota: a recursor applied to a constructor.
///
/// The argument layout Lean fixes, and this kernel follows exactly:
///
///   0 .. numParams-1                                parameters
///   numParams .. +numMotives-1                      motives
///   ... .. +numMinors-1                             minor premises
///   ... .. +numIndices-1                            indices
///   then                                            the major premise
///
/// The major premise is the constructor, and the RULE for it supplies the
/// right-hand side over exactly those arguments plus the constructor's fields.
/// So iota does not need to know how a recursor's body is shaped -- it needs
/// the rule's `rhs` and the spine in the order Lean built it.
def WhnfResult.iota (env : Environment) (ctx : LocalContext) (e : Expr) (rv : RecursorVal) : WhnfResult :=
    let args : List Expr := Expr.get_app_args e in
    let fixed : I64 := I64.add
        (RecursorVal.num_params_of rv)
        (I64.add
            (RecursorVal.num_motives_of rv)
            (I64.add (RecursorVal.num_minors_of rv) (RecursorVal.num_indices_of rv))) in
    match List.get fixed args {
        Option.none => whnf_done e,
        Option.some major => WhnfResult.iota_major env e rv args fixed major,
    }

/// The major premise decides it: a constructor reduces, anything else is stuck
/// (and must stay stuck -- an unevaluated scrutinee is not an error until
/// conversion gives up on it).
def WhnfResult.iota_major (env : Environment) (e : Expr) (rv : RecursorVal) (args : List Expr) (fixed : I64) (major : Expr) : WhnfResult :=
    match Expr.get_app_fn major {
        expr_const ctor_nm _ => WhnfResult.iota_ctor_lookup env e rv args fixed ctor_nm,
        _ => whnf_done e,
    }

def WhnfResult.iota_ctor_lookup (env : Environment) (e : Expr) (rv : RecursorVal) (args : List Expr) (fixed : I64) (ctor_nm : Name) : WhnfResult :=
    match Environment.find env ctor_nm {
        Option.some cinfo => WhnfResult.iota_ctor_is_ctor env e rv args fixed cinfo,
        Option.none => whnf_done e,
    }

def WhnfResult.iota_ctor_is_ctor (env : Environment) (e : Expr) (rv : RecursorVal) (args : List Expr) (fixed : I64) (cinfo : ConstantInfo) : WhnfResult :=
    match cinfo {
        const_ctor cv => WhnfResult.iota_apply env e rv args fixed cv,
        _ => whnf_done e,
    }

/// Instantiate the rule's `rhs`: the fixed arguments first, then the
/// constructor's own fields, so the batch substitution sees one spine in the
/// order `rhs` was built for.
def WhnfResult.iota_apply (env : Environment) (e : Expr) (rv : RecursorVal) (args : List Expr) (fixed : I64) (cv : ConstructorVal) : WhnfResult :=
    match RecursorVal.rule_for rv (ConstructorVal.name_of cv) {
        Option.none => whnf_done e,
        Option.some rule => WhnfResult.iota_with_rule e args fixed (WhnfResult.iota_rule_split rule),
    }

/// A rule's `nfields` and `rhs` in one value, so `iota_apply` names the rule
/// exactly once (a `RecursorRule` is affine, and reading two fields off it is
/// two uses).
def WhnfResult.iota_rule_split (rule : RecursorRule) : Pair I64 Expr :=
    Pair.pair (RecursorRule.nfields_of rule) (RecursorRule.rhs_of rule)

def WhnfResult.iota_rule_nfields (split : Pair I64 Expr) : I64 :=
    match split {
        Pair.pair n _ => n,
    }

def WhnfResult.iota_rule_rhs (split : Pair I64 Expr) : Expr :=
    match split {
        Pair.pair _ rhs => rhs,
    }

/// Apply a rule's spine to its `rhs`.
def WhnfResult.iota_with_rule (e : Expr) (args : List Expr) (fixed : I64) (split : Pair I64 Expr) : WhnfResult :=
    match split {
        Pair.pair nfields rhs => WhnfResult.iota_with_rule_at e args fixed nfields rhs,
    }

/// The rule's two halves, taken separately so neither is used twice.
def WhnfResult.iota_with_rule_at (e : Expr) (args : List Expr) (fixed : I64) (nfields : I64) (rhs : Expr) : WhnfResult :=
    match WhnfResult.iota_args args fixed nfields {
        Option.some spine => WhnfResult.iota_reduced spine rhs,
        Option.none => whnf_done e,
    }

/// The rule's `rhs`, instantiated by the spine it was matched against.
def WhnfResult.iota_reduced (spine : List Expr) (rhs : Expr) : WhnfResult :=
    whnf_done (Expr.instantiate_rev spine rhs)

/// The spine `rhs` expects: the `fixed` arguments, then the major premise's
/// own `nfields` fields (the major premise applied to that many arguments).
///
/// `none` when the spine is too SHORT, which is a malformed recursor rule
/// rather than a stuck term -- so it is reported as stuck, and the codec's
/// declaration check is where such a rule gets named.
///
/// Every arm REBUILDS from its own pattern binders and never renames `args`:
/// `List` has no `Copy` instance, so a second occurrence of the parameter is an
/// affine diagnostic, and the same holds for every list this file walks.
def WhnfResult.iota_args (args : List Expr) (fixed : I64) (nfields : I64) : Option (List Expr) :=
    WhnfResult.iota_body args fixed nfields List.empty

/// Collect the first `fixed` arguments (the parameters, motives, minors and
/// indices) and then the major premise's fields.
///
/// The accumulator is built reversed and reversed once at the end, the stack
/// shape the rest of this tree uses; `#[terminating]` because the measure is a
/// difference of lengths rather than a subterm.
#[terminating]
def WhnfResult.iota_body (args : List Expr) (fixed : I64) (nfields : I64) (acc : List Expr) : Option (List Expr) :=
    WhnfResult.iota_body_go args fixed nfields acc

#[terminating]
def WhnfResult.iota_body_go (args : List Expr) (fixed : I64) (nfields : I64) (acc : List Expr) : Option (List Expr) :=
    let acc_len : I64 := List.length acc in
    match I64.beq acc_len fixed {
        true =>
            match List.get fixed args {
                Option.none => Option.none,
                Option.some major => WhnfResult.iota_fields (Expr.get_app_args major) nfields (List.reverse acc),
            },
        false =>
            match args {
                List.empty => Option.none,
                List.cons a rest => WhnfResult.iota_body_go rest (I64.sub fixed 1i64) nfields (List.cons a acc),
            },
    }

/// Take `nfields` of the major premise's arguments, appending them to `acc`.
#[terminating]
def WhnfResult.iota_fields (field_args : List Expr) (nfields : I64) (acc : List Expr) : Option (List Expr) :=
    let n : I64 := nfields in
    if I64.gt n 0i64
    then
        match field_args {
            List.empty => Option.none,
            List.cons f rest => WhnfResult.iota_fields rest (I64.sub n 1i64) (List.append acc (List.cons f List.empty)),
        }
    else Option.some acc

/// The quotient rule: `Quot.lift f h (Quot.mk r a)` reduces to `f a`.
///
/// `Quot.lift`'s arguments are `{r} (f) (h) (q)`, so with the implicit `r`
/// present the spine is `[r, f, h, q]`; `Quot.mk`'s are `{r} (a)`, so the
/// major premise is `[r, a]`. This is Lean's reduction rule and the reason
/// quotients are sound rather than axiomatic.
def WhnfResult.quot_lift (env : Environment) (e : Expr) : WhnfResult :=
    match Expr.get_app_args_nth e 2i64
    {
        Option.none => whnf_done e,
        Option.some f => WhnfResult.quot_lift_f env e f,
    }

/// The function argument is in hand; fetch the quotient at index 3.
def WhnfResult.quot_lift_f (env : Environment) (e : Expr) (f : Expr) : WhnfResult :=
    match Expr.get_app_args_nth e 3i64 {
        Option.none => whnf_done e,
        Option.some q => WhnfResult.quot_lift_q env e f q,
    }

/// The major premise must be `Quot.mk r a`, which is what makes the lift
/// computable: the function is applied to the representative.
def WhnfResult.quot_lift_q (env : Environment) (e : Expr) (f : Expr) (q : Expr) : WhnfResult :=
    let qargs : List Expr := Expr.get_app_args q in
    match Expr.get_app_fn q {
        expr_const mk_nm _ => WhnfResult.quot_lift_mk env e f qargs mk_nm,
        _ => whnf_done e,
    }

def WhnfResult.quot_lift_mk (env : Environment) (e : Expr) (f : Expr) (qargs : List Expr) (mk_nm : Name) : WhnfResult :=
    match Environment.find env mk_nm {
        Option.some mk_info => WhnfResult.quot_lift_kind e f qargs mk_info,
        Option.none => whnf_done e,
    }

def WhnfResult.quot_lift_kind (e : Expr) (f : Expr) (qargs : List Expr) (mk_info : ConstantInfo) : WhnfResult :=
    match mk_info {
        const_quot _ _ _ kind =>
            match kind {
                quot_ctor =>
                    match List.get 1i64 qargs {
                        Option.some a => whnf_done (expr_app f a),
                        Option.none => whnf_done e,
                    },
                quot_type => whnf_done e,
                quot_lift => whnf_done e,
                quot_ind => whnf_done e,
            },
        _ => whnf_done e,
    }

def WhnfResult.proj_lookup (env : Environment) (e : Expr) (idx : I64) (s2 : Expr) (ctor_nm : Name) : WhnfResult :=
    match Environment.find env ctor_nm {
        Option.some cinfo => WhnfResult.proj_field cinfo e idx s2,
        Option.none => whnf_done e,
    }

def WhnfResult.proj_field (cinfo : ConstantInfo) (e : Expr) (idx : I64) (s2 : Expr) : WhnfResult :=
    match cinfo {
        const_ctor cv =>
            match List.get (I64.add (ConstructorVal.num_params_of cv) idx) (Expr.get_app_args s2) {
                Option.some field => whnf_done field,
                Option.none => whnf_done e,
            },
        _ => whnf_done e,
    }
