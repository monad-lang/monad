/// Type inference and checking: the kernel's entry point for a declaration.
///
/// ## Bidirectional, because a checker has to be
///
/// `infer` computes a type from a term; `check` verifies a term against an
/// expected type. They are not each other's inverse, and the plan's single
/// `infer : ... -> Option Expr` cannot express `check` at all: a bare lambda
/// has no inferable type (a `λ x, x` could be `Nat -> Nat` or `String ->
/// String`), so `check (λ x, b) (Π (x : A), B)` is the rule that makes lambdas
/// typable, and it needs the EXPECTED type to do it.
///
/// ## Why not `Option Expr`
///
/// `Option` collapses every failure into `none`, so a caller cannot say WHAT
/// went wrong. A verifying kernel's whole output is the reason a declaration
/// was rejected, so `CheckResult` carries a `KernelError` (`api/error.mo`).
/// It also keeps "I could not decide" (conversion was stuck) distinct from
/// "this is ill-typed", which `check` must not confuse.
///
/// ## The rules
///
/// Each one is Lean's kernel rule, and the comments name the paper rule where
/// it is subtle. Two are worth stating up front:
///
///   * **`Sort` lives in `Sort (succ u)`** -- a universe is not its own type.
///     `Prop` (`Sort 0`) is a `Type` (`Sort 1`), and a `Π`'s sort is
///     `imax u v`, which is what makes `Π` over a `Prop` a `Prop`
///     (impredicativity).
///   * **`check` uses cumulativity at its top level only.** `check e T` is
///     `infer e` then `is_cumul type T`; a subterm is always checked with
///     `is_def_eq`, never cumulativity, or the hierarchy would collapse.
///
/// ## Definitional unfolding
///
/// `infer (const c)` reads the declaration's TYPE from the environment and
/// instantiates its universe parameters at the use site. That is the only place
/// a definition's body is not looked at -- δ-reduction is `whnf`'s job, and
/// conversion drives it.
///
/// Depends on `kernel::conv`, `kernel::whnf`, `kernel::env` and the prelude.
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::expr {
    Expr, Literal, BinderInfo, LocalDecl, LocalContext, Expr.instantiate_levels
}
use lib::kernel::env {
    Environment, ConstantInfo, ReducibilityHints, ConstructorVal, RecursorVal,
    InductiveVal, QuotKind
}
use lib::kernel::whnf {Fuel, WhnfResult, whnf, Expr.instantiate, Expr.instantiate_rev}
use lib::kernel::conv {ConvResult, is_def_eq, is_cumul}
use api::error {KernelError}
use std::list {}

/// The outcome of an inference or a check.
///
/// Three cases for the same reason conversion has three: `infer_stuck` means
/// the kernel ran out of fuel, which is NOT the same as a type error and must
/// never be reported as one (a fuel exhaustion reported as "ill-typed" would
/// make the kernel's verdict depend on the size of its budget).
pub type CheckResult {
    /// The term type-checks; carries its type (for `infer`) or the expected
    /// type (for `check`).
    check_ok (ty : Expr),
    /// The term is ill-typed, with the reason.
    check_err (err : KernelError),
    /// The kernel ran out of fuel. Not a verdict.
    check_stuck,
}

pub instance Copy CheckResult {
    def copy (r : CheckResult) : Pair CheckResult CheckResult := Pair.pair r r
}

pub def CheckResult.is_ok (r : CheckResult) : Bool :=
    match r {
        check_ok _ => true,
        check_err _ => false,
        check_stuck => false,
    }

// ─── Inference ───────────────────────────────────────────────────────

/// Compute the type of `e` in `ctx`.
///
/// ONE function, for the reason `kernel/conv.mo`'s `is_def_eq` is one: the
/// rules below call back into `infer` for every subterm (an application's head,
/// a `Π`'s codomain), so splitting them into `infer_app`/`infer_lam`/...
/// helpers made five mutually recursive definitions of which NONE named itself
/// -- and `#[partial]` is a promise that the recursion is real (`RATCHETED` in
/// `scripts/style_metrics.py` counts an attributed definition whose body does
/// not call itself). Inlined, `infer` calls `infer`, the attribute is earned,
/// and the rules sit in one place where they can be read as a whole.
///
/// The two rules whose work cannot be inlined are the ones that only need a
/// well-scoped recursion over `Π` spines (`nth_domain`) or a `Level` operation
/// (`imax`), and those are ordinary structural recursion with no attribute.
#[partial]
pub def infer (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : CheckResult :=
    match e {
        expr_var i =>
            match LocalContext.get_type ctx i {
                Option.some ty => check_ok ty,
                Option.none => check_err (KernelError.err_unbound_variable i (LocalContext.length ctx)),
            },
        expr_sort u => check_ok (expr_sort (level_succ u)),
        expr_lit l => CheckResult.infer_lit l,
        expr_const nm levels => CheckResult.infer_const env nm levels,
        expr_app f a =>
            match infer env ctx fuel f {
                check_err err => check_err err,
                check_stuck => check_stuck,
                check_ok fty =>
                    match whnf env ctx fuel fty {
                        WhnfResult.whnf_out_of_fuel => check_stuck,
                        WhnfResult.whnf_done fty1 =>
                            match fty1 {
                                expr_forall _ _ dom body =>
                                    match check env ctx fuel a dom {
                                        check_err err => check_err (KernelError.err_bad_argument f a err),
                                        check_stuck => check_stuck,
                                        check_ok _ => check_ok (Expr.instantiate a body),
                                    },
                                _ => check_err (KernelError.err_not_a_function fty1),
                            },
                    },
            },
        expr_lam nm info ty body =>
            match infer_sort_of env ctx fuel ty {
                check_err err => check_err err,
                check_stuck => check_stuck,
                check_ok _ =>
                    let ctx2 : LocalContext := LocalContext.extend ctx nm ty Option.none in
                    match infer env ctx2 fuel body {
                        check_ok body_ty => check_ok (expr_forall nm info ty body_ty),
                        check_err err => check_err err,
                        check_stuck => check_stuck,
                    },
            },
        expr_forall nm info ty body =>
            match infer_sort_of env ctx fuel ty {
                check_err err => check_err err,
                check_stuck => check_stuck,
                check_ok dom_sort =>
                    let ctx2 : LocalContext := LocalContext.extend ctx nm ty Option.none in
                    match infer_sort_of env ctx2 fuel body {
                        check_err err => check_err err,
                        check_stuck => check_stuck,
                        check_ok cod_sort => CheckResult.imax_sorts dom_sort cod_sort,
                    },
            },
        expr_let nm ty val body =>
            match check env ctx fuel val ty {
                check_err err => check_err err,
                check_stuck => check_stuck,
                check_ok _ =>
                    let ctx2 : LocalContext := LocalContext.extend ctx nm ty (Option.some val) in
                    match infer env ctx2 fuel body {
                        check_ok inner_ty =>
                            // The let binder is NOT in scope after the expression, so
                            // the inferred type must be zeta-reduced: substitute `val`
                            // for the binder and drop one level of index. Returning
                            // `inner_ty` unchanged leaves every outer variable one index
                            // too high -- exactly `expected (x6 x7) = (x7 x8)`.
                            check_ok (Expr.instantiate val inner_ty),
                        check_err err => check_err err,
                        check_stuck => check_stuck,
                    },
            },
        expr_proj struct_name idx sc =>
            match infer env ctx fuel sc {
                check_err err => check_err err,
                check_stuck => check_stuck,
                check_ok sc_ty =>
                    match whnf env ctx fuel sc_ty {
                        WhnfResult.whnf_out_of_fuel => check_stuck,
                        WhnfResult.whnf_done sc_ty1 =>
                            match Expr.get_app_fn sc_ty1 {
                                expr_const _ _ =>
                                    CheckResult.proj_field env struct_name idx sc_ty1,
                                _ => check_err (KernelError.err_bad_projection struct_name idx sc_ty1),
                            },
                    },
            },
    }

/// A literal's type: `Nat` for a numeral and `String` for a string. Rendering
/// the constant NAMES is intentional -- the prelude's `Nat`/`String` are the
/// only literals Lean's kernel has, and a `const` referring to them is checked
/// like any other.
def CheckResult.infer_lit (l : Literal) : CheckResult :=
    match l {
        literal_nat _ => check_ok (expr_const (Name.str "Nat") List.empty),
        literal_str _ => check_ok (expr_const (Name.str "String") List.empty),
    }

/// A constant's type is its declaration's type, with the declaration's
/// universe PARAMETERS instantiated at the use site.
///
/// A level-count mismatch is reported: it means the exporter and the
/// declaration disagree about the constant's universe arity, and silently
/// accepting it would type at the wrong universe.
def CheckResult.infer_const (env : Environment) (nm : Name) (levels : List Level) : CheckResult :=
    match Environment.find env nm {
        Option.none => check_err (KernelError.err_unknown_constant nm),
        Option.some info => CheckResult.infer_const_info info nm levels,
    }

def CheckResult.infer_const_info (info : ConstantInfo) (nm : Name) (levels : List Level) : CheckResult :=
    let params : List Name := ConstantInfo.level_params info in
    let ty : Expr := ConstantInfo.type_of info in
    let nparams : I64 := List.length params in
    let nlevels : I64 := List.length levels in
    match I64.beq nparams nlevels {
        true => check_ok (Expr.instantiate_levels params levels ty),
        false => check_err (KernelError.err_universe_count nm nparams nlevels),
    }

/// `Sort (imax u v)` from two `Sort` terms. Both are `expr_sort _` by
/// construction (`infer_sort_of` produced them); a non-`Sort` is an internal
/// inconsistency, reported rather than defaulted.
def CheckResult.imax_sorts (dom_sort : Expr) (cod_sort : Expr) : CheckResult :=
    match dom_sort {
        expr_sort u =>
            match cod_sort {
                expr_sort v => check_ok (expr_sort (Level.norm_imax_pub u v)),
                _ => check_err (KernelError.err_not_a_type cod_sort),
            },
        _ => check_err (KernelError.err_not_a_type dom_sort),
    }

/// `infer` the type of a TERM, then require that result to be a `Sort`. This is
/// the "is this a type?" test every binder domain needs.
#[partial]
def infer_sort_of (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : CheckResult :=
    match infer env ctx fuel e {
        check_err err => check_err err,
        check_stuck => check_stuck,
        check_ok ty =>
            match whnf env ctx fuel ty {
                WhnfResult.whnf_out_of_fuel => check_stuck,
                WhnfResult.whnf_done ty1 =>
                    match ty1 {
                        expr_sort _ => check_ok ty1,
                        _ => check_err (KernelError.err_not_a_type ty1),
                    },
            },
    }

/// A projection's field type.
///
/// `Proj s i e` is `Expr.proj s i e` on a value of the STRUCTURE `s`, so the
/// type comes from `s`'s (single) constructor and nothing else. The result is
/// the constructor's `(numParams + i)`-th `Π`-domain, with
///
///   * the constructor's UNIVERSE parameters instantiated at the use site -- the
///     use site's universes come from the scrutinee's type's head
///     (`Membership.mem`'s own body projects out of `{u, v}`, and dropping the
///     instantiation leaves `Sort u` unbound), and
///   * its first `numParams` binders instantiated with the scrutinee type's
///     arguments (`α` and `γ` for `Membership`).
///
/// An earlier version looked `s` up as if it were a CONSTRUCTOR, so every
/// projection was rejected with `bad projection .0 on Membership` -- the
/// scrutinee's type head is the structure, never its constructor.
def CheckResult.proj_field (env : Environment) (struct_name : Name) (idx : I64) (sc_ty : Expr) : CheckResult :=
    match Environment.find env struct_name {
        Option.none => check_err (KernelError.err_unknown_constant struct_name),
        Option.some info =>
            match info {
                const_induct iv => CheckResult.proj_induct env struct_name idx sc_ty iv,
                _ => check_err (KernelError.err_bad_projection struct_name idx sc_ty),
            },
    }

/// The structure is an inductive, and **a projection exists only when there is
/// exactly one constructor** -- a structure IS a single-constructor inductive.
///
/// Taking the FIRST constructor and ignoring the rest is unsound, and
/// `bugs/proj-non-structure` is the exploit: `Bad : Prop` has `mk1 : False → Bad`
/// and `mk2 : True → Bad`, so `Expr.proj Bad 0 (Bad.mk2 True.intro)` reads the
/// `False` field of `mk1` out of a scrutinee built with `mk2`. Both constructors
/// have a field 0, so the field TYPE resolves and the forgery type-checks as
/// `False` -- a proof of `False` with no axioms.
///
/// Two constructors means the tag is observable, so no projection is meaningful:
/// which field a `.proj` denotes depends on knowing the constructor, which is
/// exactly what a multi-constructor inductive does not determine.
def CheckResult.proj_induct (env : Environment) (struct_name : Name) (idx : I64)
    (sc_ty : Expr) (iv : InductiveVal) : CheckResult :=
    match InductiveVal.ctors_of iv {
        List.empty => check_err (KernelError.err_bad_projection struct_name idx sc_ty),
        List.cons ctor_nm rest =>
            match rest {
                List.empty => CheckResult.proj_ctor env struct_name idx sc_ty ctor_nm,
                List.cons _ _ =>
                    check_err (KernelError.err_bad_projection struct_name idx sc_ty),
            },
    }

/// Look the constructor up and take its field type.
def CheckResult.proj_ctor (env : Environment) (struct_name : Name) (idx : I64)
    (sc_ty : Expr) (ctor_nm : Name) : CheckResult :=
    match Environment.find env ctor_nm {
        Option.none => check_err (KernelError.err_unknown_constant ctor_nm),
        Option.some cinfo =>
            match cinfo {
                const_ctor cv => CheckResult.proj_ctor_field cv struct_name idx sc_ty,
                _ => check_err (KernelError.err_bad_projection struct_name idx sc_ty),
            },
    }

/// Instantiate the constructor's universes, take the `(numParams + idx)`-th
/// domain, then instantiate its parameters with the scrutinee's arguments.
def CheckResult.proj_ctor_field (cv : ConstructorVal) (struct_name : Name) (idx : I64) (sc_ty : Expr) : CheckResult :=
    let ctor_ty : Expr :=
        Expr.instantiate_levels (ConstructorVal.levels_of cv)
            (Expr.head_levels sc_ty) (ConstructorVal.ty_of cv) in
    let params : List Expr := Expr.get_app_args sc_ty in
    let peeled : Expr := CheckResult.subst_ctor_params ctor_ty params in
    match CheckResult.nth_field peeled struct_name idx sc_ty 0i64 {
        Option.some dom => check_ok dom,
        Option.none => check_err (KernelError.err_bad_projection struct_name idx sc_ty),
    }

/// Substitute a constructor's PARAMETERS one at a time from the FRONT of its type.
///
/// The parameters are the OUTERMOST binders, so `instantiate_rev` is the wrong
/// tool: it replaces the innermost `n` binders and lowers everything above them,
/// leaving a reference to a parameter looking like a reference to a field.
/// Repeated `instantiate` on the body is exactly beta for a `Pi` -- it consumes
/// the front binder and lowers the rest correctly.
#[terminating]
def CheckResult.subst_ctor_params (ty : Expr) (args : List Expr) : Expr :=
    match args {
        List.empty => ty,
        List.cons a rest =>
            match ty {
                expr_forall _ _ _ body => CheckResult.subst_ctor_params (Expr.instantiate a body) rest,
                _ => ty,
            },
    }

/// The type of field `idx`, walking past the earlier fields by replacing each with
/// its own PROJECTION of the scrutinee.
///
/// `nth_domain` alone is not enough once a field's type is a `Pi`: the type of
/// `ofNat` is `Pi (n), OfNat alpha n`, whose `alpha` sits ABOVE the earlier
/// fields, so the indices are only right once those binders are gone. Replacing
/// field `k` with `proj struct k sc` removes exactly one binder and lowers every
/// outer reference by one -- the telescope analogue of `instantiate` on a lambda
/// body.
///
/// This is what a projection MEANS: the field's type read at this scrutinee, whose
/// earlier fields are not independent values.
#[terminating]
def CheckResult.nth_field (ty : Expr) (struct_name : Name) (idx : I64) (sc_ty : Expr)
    (i : I64) : Option Expr :=
    match ty {
        expr_forall _ _ dom body =>
            match I64.beq i idx {
                true => Option.some dom,
                false =>
                    CheckResult.nth_field
                        (Expr.instantiate (expr_proj struct_name i sc_ty) body)
                        struct_name idx sc_ty (I64.add i 1i64),
            },
        _ => Option.none,
    }

/// The domain of the `n`-th `Π` binder of `ty`, 0-based. Recursion is on the
/// `Π` body, an immediate subterm, so no annotation is needed.
def CheckResult.nth_domain (ty : Expr) (n : I64) : Option Expr :=
    match ty {
        expr_forall _ _ dom body =>
            match I64.beq n 0i64 {
                true => Option.some dom,
                false => CheckResult.nth_domain body (I64.sub n 1i64),
            },
        _ => Option.none,
    }

// ─── Checking ────────────────────────────────────────────────────────

/// Verify `e` against `expected`.
///
/// ONE function, inlined for the same reason `infer` is: every check of a
/// subterm calls back in here, and the two paths -- a lambda against a `Π`, and
/// infer-then-cumulatively-compare -- are the whole judgement.
///
/// The lambda path is what makes `check` more than `is_def_eq (infer e) T`: a
/// bare lambda has no inferable domain, so the EXPECTED type supplies it and
/// the body is checked against the codomain with the binder pushed into the
/// context. Everything else infers and compares with `is_cumul`, which is the
/// one place a `Sort` may rise.
#[partial]
pub def check (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) (expected : Expr) : CheckResult :=
    match e {
        expr_lam nm _ ty body => CheckResult.check_lam env ctx fuel nm ty body expected,
        _ =>
            match infer env ctx fuel e {
                check_err err => check_err err,
                check_stuck => check_stuck,
                check_ok actual =>
                    match is_cumul env ctx fuel actual expected {
                        conv_yes => check_ok expected,
                        conv_no => check_err (KernelError.err_type_mismatch
                            (CheckResult.normal_form env ctx fuel actual)
                            (CheckResult.normal_form env ctx fuel expected)),
                        conv_stuck => check_stuck,
                    },
            },
    }

/// `e` after one `whnf`, or `e` unchanged when it is out of fuel.
///
/// A mismatch is reported in terms of the WHNF'D pair, not the pair handed to
/// `is_cumul`: conversion compares normal forms, so the inputs are not what
/// disagreed. Reporting them left a rejection that said `expected (Nat.below
/// 2 args) = ((lam : Nat . ...) 1 args)` -- a beta-redex, which by definition is
/// not a normal form, and so could not have been either side of the comparison.
/// That sent a day of investigation at `whnf` for a bug in `infer`.
def CheckResult.normal_form (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : Expr :=
    match whnf env ctx fuel e {
        WhnfResult.whnf_done e1 => e1,
        WhnfResult.whnf_out_of_fuel => e,
    }

/// The lambda-against-`Π` rule: whnf the expected type, compare the declared
/// domain with the expected one, then check the body against the codomain.
#[partial]
def CheckResult.check_lam (env : Environment) (ctx : LocalContext) (fuel : Fuel) (nm : Name) (ty : Expr) (body : Expr)
    (expected : Expr) : CheckResult :=
    match whnf env ctx fuel expected {
        WhnfResult.whnf_out_of_fuel => check_stuck,
        WhnfResult.whnf_done expected1 =>
            match expected1 {
                expr_forall _ _ dom cod =>
                    match is_def_eq env ctx fuel ty dom {
                        conv_yes =>
                            let ctx2 : LocalContext := LocalContext.extend ctx nm dom Option.none in
                            match check env ctx2 fuel body cod {
                                check_ok _ => check_ok expected1,
                                check_err err => check_err err,
                                check_stuck => check_stuck,
                            },
                        conv_no => check_err (KernelError.err_domain_mismatch ty dom),
                        conv_stuck => check_stuck,
                    },
                _ => check_err (KernelError.err_not_a_function expected1),
            },
    }

// ─── Declaration checking ────────────────────────────────────────────

/// Check a definition's body against its declared type, then (optionally)
/// confirm the declaration says the same thing. This is the entry point the
/// replay driver uses for `def`/`theorem`/`opaque`.
pub def check_decl_body (env : Environment) (fuel : Fuel) (ty : Expr) (body : Expr) : CheckResult :=
    check env LocalContext.empty fuel body ty

/// Check that a declared TYPE is itself a type (its sort is a `Sort`). Lean's
/// kernel does this for every declaration, and skipping it is how a
/// declaration can "type-check" with a non-type as its type.
pub def check_decl_type (env : Environment) (fuel : Fuel) (ty : Expr) : CheckResult :=
    infer_sort_of env LocalContext.empty fuel ty
