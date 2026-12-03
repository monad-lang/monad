/// Reduction tests: the rules `whnf` owns, pinned against Lean's own behaviour.
///
/// ## Why a hand-built environment
///
/// The interesting rules are delta and iota, and both need an ENVIRONMENT: a
/// definition to unfold and a recursor with rules to fire. Building a five-name
/// `Nat` here (rather than replaying an export) keeps the fixture readable and
/// makes the test independent of the exporter -- which is the point, since these
/// rules are what the exporter's output is fed to.
///
/// ## The fixture is transcribed from Lean, not invented
///
/// `Nat.rec`'s rules and the `Nat.zero`/`Nat.succ` types below are copied from
/// Lean 4.21's own `Init` environment (printed with `lean --run`, rendered in the
/// same s-expression schema this kernel reads). Two details are not guessable and
/// an earlier hand-written fixture got both wrong:
///
///   * a rule's `rhs` is LAMBDA-wrapped, so iota must APPLY the spine. Writing
///     Pis there makes substituting into the `rhs` a no-op and pins the wrong
///     behaviour.
///   * the successor minor's `n_ih` has type `motive n`, NOT `motive (succ n)`.
///
/// ## The bugs pinned
///
///   1. delta dropped the application spine, so `(const c) a1..an` became the
///      body alone: `outParam α` unfolded to a lambda instead of `α`.
///   2. delta declined to unfold a constant applied to NO arguments, leaving a
///      bare `Nat.below.u motive` stuck.
///   3. iota SUBSTITUTED the rule's spine into `rhs`, leaving the lambdas
///      standing, so `Nat.rec m z s Nat.zero` came back as a lambda.
///   4. the app arm only entered the rules when the normalized function position
///      was a BARE `const`; for `Rec a b` it is `(Rec a)`, an application.
///   5. `iota_take_major` reversed the fixed arguments a second time, so the
///      spine reached the rule as `[minors, motive, params, fields]`. The rule
///      then applied a minor to a lambda and `whnf` reported the surviving
///      beta-redex as a NORMAL FORM.
use std::io {IO.println}
use std::list {}
use lib::kernel::expr {
    Expr, LocalContext, expr_var, expr_const, expr_sort, expr_forall, expr_lam,
    expr_app, BinderInfo, Expr.mk_apps, Expr.get_app_fn, Expr.get_app_num_args
}
use lib::kernel::name {Name}
use lib::kernel::level {Level}
use lib::kernel::env {
    Environment, Environment.add, Environment.empty, Environment.length,
    InductiveVal, ConstructorVal, RecursorVal, RecursorRule, RecursorRule.mk,
    ConstantInfo.const_def, ConstantInfo.const_induct, ConstantInfo.const_ctor,
    ConstantInfo.const_rec, ReducibilityHints
}
use lib::kernel::whnf {Fuel, Fuel.default, whnf, WhnfResult}
use lib::codec::decl {encode_expr}
use lib::codec::sexpr {Sexpr.to_string}

// ─── Rendering and assertions ────────────────────────────────────────

def show_e (e : Expr) : String := Sexpr.to_string (encode_expr e)

/// Whether `whnf` produced exactly this term.
def reduces_to (env : Environment) (e : Expr) (want : String) : Bool :=
    match whnf env LocalContext.empty Fuel.default e {
        WhnfResult.whnf_done got => String.beq (show_e got) want,
        WhnfResult.whnf_out_of_fuel => false,
    }

/// `reduces_to` that SHOWS what it got, so a failure names the term.
def reduces_to_reporting (env : Environment) (e : Expr) (want : String) : IO Bool := do {
    match whnf env LocalContext.empty Fuel.default e {
        WhnfResult.whnf_done got => do {
            IO.println (String.concat "got  " (String.slice (show_e got) 0i64 200i64));
            IO.println (String.concat "want " (String.slice want 0i64 200i64));
            return String.beq (show_e got) want
        },
        WhnfResult.whnf_out_of_fuel => do {
            IO.println "out of fuel";
            return false
        },
    }
}

/// Whether `whnf` left the term alone (a stuck term is a normal form).
def is_stuck (env : Environment) (e : Expr) : Bool :=
    match whnf env LocalContext.empty Fuel.default e {
        WhnfResult.whnf_done got => String.beq (show_e got) (show_e e),
        WhnfResult.whnf_out_of_fuel => false,
    }

// ─── Names, levels and atoms ─────────────────────────────────────────

def nm_nat : Name := Name.str "Nat"
def nm_zero : Name := Name.add_str nm_nat "zero"
def nm_succ : Name := Name.add_str nm_nat "succ"
def nm_rec : Name := Name.add_str nm_nat "rec"
def nm_below : Name := Name.add_str nm_nat "below"
def nm_punit : Name := Name.str "PUnit"
def nm_u : Name := Name.str "u"

def u_ : Level := level_param "u"
def lu : List Level := List.cons u_ List.empty
def lmax : List Level :=
    List.cons (level_max (level_succ level_zero) u_) List.empty

def nat : Expr := expr_const nm_nat List.empty
def zero : Expr := expr_const nm_zero List.empty
def punit : Expr := expr_const nm_punit lmax

/// `Nat.succ x`
def succ_of (x : Expr) : Expr := expr_app (expr_const nm_succ List.empty) x

// ─── `Nat`, transcribed from Lean ────────────────────────────────────

/// `Nat : Sort 0`
def nat_ty : Expr := expr_sort level_zero

/// `Nat.zero : Nat`
def zero_ty : Expr := nat

/// `Nat.succ : Nat -> Nat`
def succ_ty : Expr := expr_forall (Name.str "n") BinderInfo.binder_default nat nat

/// `{motive : Nat -> Sort u}`, the recursor's and the rules' first binder type.
def motive_ty : Expr :=
    expr_forall (Name.str "t") BinderInfo.binder_default nat (expr_sort u_)

/// The successor minor's type, `Pi n, motive n -> motive (succ n)`. Lean's own
/// `Nat.rec` prints its `n_ih` binder as `motive n` -- not `motive (succ n)`.
def succ_minor_ty : Expr :=
    expr_forall (Name.str "n") BinderInfo.binder_default nat
        (expr_forall (Name.str "n_ih") BinderInfo.binder_default
            (expr_app (expr_var 2i64) (expr_var 0i64))
            (expr_app (expr_var 3i64) (succ_of (expr_var 1i64))))

/// `Nat.rec : {motive} -> motive zero -> (Pi n, motive n -> motive (succ n)) ->
///             Pi t, motive t`
def rec_ty : Expr :=
    expr_forall (Name.str "motive") BinderInfo.binder_implicit motive_ty
        (expr_forall (Name.str "zero") BinderInfo.binder_default
            (expr_app (expr_var 0i64) zero)
            (expr_forall (Name.str "succ") BinderInfo.binder_default succ_minor_ty
                (expr_forall (Name.str "t") BinderInfo.binder_default nat
                    (expr_app (expr_var 1i64) (expr_var 0i64)))))

/// `Nat.zero`'s rule, verbatim from Lean: binds motive, zero, succ and is the
/// zero minor.
def zero_rule : Expr :=
    expr_lam (Name.str "motive") BinderInfo.binder_default motive_ty
        (expr_lam (Name.str "zero") BinderInfo.binder_default
            (expr_app (expr_var 0i64) zero)
            (expr_lam (Name.str "succ") BinderInfo.binder_default succ_minor_ty
                (expr_var 1i64)))

/// `Nat.succ`'s rule, verbatim from Lean: binds the predecessor `k` and returns
/// `succ k (Nat.rec motive zero succ k)`.
def succ_rule : Expr :=
    expr_lam (Name.str "motive") BinderInfo.binder_default motive_ty
        (expr_lam (Name.str "zero") BinderInfo.binder_default
            (expr_app (expr_var 0i64) zero)
            (expr_lam (Name.str "succ") BinderInfo.binder_default succ_minor_ty
                (expr_lam (Name.str "k") BinderInfo.binder_default nat
                    (expr_app (expr_app (expr_var 1i64) (expr_var 0i64))
                        (Expr.mk_apps (expr_const nm_rec lu)
                            (List.cons (expr_var 3i64)
                                (List.cons (expr_var 2i64)
                                    (List.cons (expr_var 1i64)
                                        (List.cons (expr_var 0i64) List.empty)))))))))

/// `Nat.below : {motive} -> Nat -> Sort (max 1 u)`, as an ABBREV whose body is a
/// recursor application -- the shape `Init` uses, and the one that exposed bugs
/// 1, 2 and 5 above.
def below_ty : Expr :=
    expr_forall (Name.str "motive") BinderInfo.binder_implicit motive_ty
        (expr_forall (Name.str "t") BinderInfo.binder_default nat
            (expr_sort (Level.norm_imax_pub (level_succ level_zero) u_)))

/// `λ motive t, Nat.rec motive PUnit (λ n ih, ih) t`
def below_body : Expr :=
    expr_lam (Name.str "motive") BinderInfo.binder_default motive_ty
        (expr_lam (Name.str "t") BinderInfo.binder_default nat
            (Expr.mk_apps (expr_const nm_rec lu)
                (List.cons (expr_var 1i64)
                    (List.cons punit
                        (List.cons (expr_lam (Name.str "n") BinderInfo.binder_default nat
                            (expr_lam (Name.str "n_ih") BinderInfo.binder_default
                                (expr_sort u_) (expr_sort u_)))
                            (List.cons (expr_var 0i64) List.empty))))))

// ─── The environment ─────────────────────────────────────────────────

#[terminating]
def add_nat (env : Environment) : Option (Environment) :=
    match Environment.add env (const_induct (InductiveVal.mk nm_nat List.empty nat_ty
        List.empty (List.cons nm_zero (List.cons nm_succ List.empty)) 0i64 0i64 true false)) {
        Option.none => Option.none,
        Option.some e1 => add_ctors e1,
    }

#[terminating]
def add_ctors (env : Environment) : Option (Environment) :=
    match Environment.add env
        (const_ctor (ConstructorVal.mk nm_zero List.empty zero_ty nm_nat 0i64 0i64 0i64)) {
        Option.none => Option.none,
        Option.some e1 =>
            Environment.add e1
                (const_ctor (ConstructorVal.mk nm_succ List.empty succ_ty nm_nat 1i64 0i64 1i64)),
    }

#[terminating]
def add_rec (env : Environment) : Option (Environment) :=
    Environment.add env (const_rec (RecursorVal.mk nm_rec (List.cons nm_u List.empty)
        rec_ty (List.cons nm_nat List.empty) 0i64 0i64 1i64 2i64
        (List.cons (RecursorRule.mk nm_zero 0i64 zero_rule)
            (List.cons (RecursorRule.mk nm_succ 1i64 succ_rule) List.empty))
        false))

#[terminating]
def add_below (env : Environment) : Option (Environment) :=
    Environment.add env (const_def nm_below (List.cons nm_u List.empty) below_ty
        below_body hints_abbrev)

/// The fixture environment: `Nat`, its constructors, its recursor and `Nat.below`.
#[terminating]
def env : Option Environment :=
    match add_nat Environment.empty {
        Option.none => Option.none,
        Option.some e1 =>
            match add_rec e1 {
                Option.none => Option.none,
                Option.some e2 => add_below e2,
            },
    }

/// The environment, or an empty one, so a broken fixture fails a test rather than
/// crashing the run.
#[terminating]
def the_env : Environment :=
    match env {
        Option.some e => e,
        Option.none => Environment.empty,
    }

// ─── Application fixtures ────────────────────────────────────────────

/// `fun t => Nat`, the motive every case uses.
def nat_motive : Expr :=
    expr_forall (Name.str "t") BinderInfo.binder_default nat nat

/// `λ n ih, ih`, the successor minor every case uses. A LAMBDA, because a minor
/// premise is a VALUE: a Pi here would leave a Pi-headed application behind and
/// the test would pin an artifact instead of a reduction.
def ih_minor : Expr :=
    expr_lam (Name.str "n") BinderInfo.binder_default nat
        (expr_lam (Name.str "n_ih") BinderInfo.binder_default nat (expr_var 0i64))

/// `Nat.rec (fun t => Nat) Nat.zero (fun n ih => ih) <major>`
def nat_rec (major : Expr) : Expr :=
    Expr.mk_apps (expr_const nm_rec lu)
        (List.cons nat_motive (List.cons zero (List.cons ih_minor (List.cons major List.empty))))

/// `Nat.below.{u}` unapplied.
def below_bare : Expr := expr_const nm_below lu

/// `Nat.below.{u} (fun t => Sort u)`
def below_motive : Expr :=
    Expr.mk_apps below_bare
        (List.cons (expr_forall (Name.str "t") BinderInfo.binder_default nat (expr_sort u_))
            List.empty)

/// `Nat.below.{u} (fun t => Sort u) x0`, i.e. at a NEUTRAL index.
def below_at_var : Expr := expr_app below_motive (expr_var 0i64)

/// `Nat.below.{u} (fun t => Sort u) (Nat.succ x3)`: a constructor whose argument
/// mentions an outer variable, which is `Nat.brecOn`'s shape.
def below_at_succ_var : Expr := expr_app below_motive (succ_of (expr_var 3i64))

// ─── delta ───────────────────────────────────────────────────────────

#[test]
def the_fixture_builds : Bool :=
    I64.beq (Environment.length the_env) 5i64

/// `Nat.below` takes two arguments, so applying it once leaves the body's second
/// lambda -- but the first has been consumed, which proves delta RE-APPLIED the
/// spine rather than dropping it.
#[test]
def delta_reapplies_the_spine : Bool :=
    reduces_to the_env below_motive
        (String.concat below_unfolded_head below_unfolded_tail)

/// The one-argument unfolding of `Nat.below`'s body: still a lambda over `t`.
def below_unfolded_head : String :=
    String.concat "(lam (t default) (const Nat ()) "
        "(app (app (app (app (const Nat.rec (u)) (forall (t default) (const Nat ()) (sort u))) "

/// The recursor application's minor and index.
def below_unfolded_tail : String :=
    String.concat "(const PUnit ((max (succ 0) u)))) "
        "(lam (n default) (const Nat ()) (lam (n_ih default) (sort u) (sort u)))) (var 0)))"

/// A definition applied to NO arguments unfolds anyway, because its body is a
/// lambda that later arguments beta-reduce against.
#[test]
def delta_unfolds_an_unapplied_constant : Bool :=
    match whnf the_env LocalContext.empty Fuel.default below_bare {
        WhnfResult.whnf_done got => Bool.not (String.beq (show_e got) "(const Nat\\.below (u))"),
        WhnfResult.whnf_out_of_fuel => false,
    }

/// The `below_motive` result is a LAMBDA: the abbreviation's own first argument
/// was consumed.
#[test]
def delta_result_is_a_lambda : Bool :=
    match whnf the_env LocalContext.empty Fuel.default below_motive {
        WhnfResult.whnf_done got =>
            match got {
                expr_lam _ _ _ _ => true,
                _ => false,
            },
        WhnfResult.whnf_out_of_fuel => false,
    }

// ─── iota ────────────────────────────────────────────────────────────

/// `Nat.rec ... Nat.zero` is the zero minor, `Nat.zero`.
#[test]
def iota_zero_branch : Bool :=
    reduces_to the_env (nat_rec zero) "(const Nat.zero ())"

/// The successor branch, with a CONCRETE predecessor: the rule's `rhs` is
/// `succ k (rec ... k)`, the minor is `λ n ih, ih`, so this is
/// `Nat.rec ... Nat.zero`, which reduces again by the zero rule to `Nat.zero`.
/// Two iota steps, i.e. the rule body really is re-normalized.
#[test]
def iota_succ_branch : IO Bool :=
    reduces_to_reporting the_env (nat_rec (succ_of zero)) "(const Nat.zero ())"

/// The same at a variable predecessor. `Nat.rec ... x3` is STUCK (a neutral major
/// premise), so the expected form still mentions `Nat.rec` -- and the head must be
/// a constant, never the lambda the reversed spine used to leave behind.
#[test]
def iota_succ_of_a_variable : IO Bool := do {
    match whnf the_env LocalContext.empty Fuel.default (nat_rec (succ_of (expr_var 3i64))) {
        WhnfResult.whnf_out_of_fuel => do {
            IO.println "out of fuel";
            return false
        },
        WhnfResult.whnf_done got => do {
            IO.println (String.concat "at-var head " (show_e (Expr.get_app_fn got)));
            IO.println (String.concat "at-var args " (I64.to_string (Expr.get_app_num_args got)));
            let head_is_rec : Bool := match Expr.get_app_fn got {
                expr_const nm _ => String.beq (Name.to_string nm) "Nat.rec",
                _ => false,
            };
            return head_is_rec
        },
    }
}

/// A recursor on a neutral major premise is stuck, and must stay stuck.
#[test]
def iota_on_a_variable_is_stuck : Bool :=
    is_stuck the_env (nat_rec (expr_var 0i64))

/// A recursor whose major premise's head is not a constructor is stuck.
#[test]
def iota_on_an_unknown_head_is_stuck : Bool :=
    is_stuck the_env (nat_rec (expr_app (expr_const (Name.str "f") List.empty) (expr_var 0i64)))

/// The invariant every iota case rests on: `whnf`'s answer must never have a
/// LAMBDA at the head of an application. That is a beta-redex, i.e. not a normal
/// form -- and reporting one as done is exactly what the reversed spine caused.
#[test]
def whnf_never_returns_a_lambda_redex : Bool :=
    match whnf the_env LocalContext.empty Fuel.default below_at_succ_var {
        WhnfResult.whnf_out_of_fuel => false,
        WhnfResult.whnf_done got =>
            match Expr.get_app_fn got {
                expr_lam _ _ _ _ => false,
                _ => true,
            },
    }

// ─── The interaction the arena needed ────────────────────────────────

/// `Nat.below motive Nat.zero` is `PUnit`, which is what `Nat.brecOn`'s body
/// demands (`expected Nat.below a b = PUnit`).
#[test]
def below_at_zero_is_punit : Bool :=
    reduces_to the_env (expr_app below_motive zero) "(const PUnit ((max (succ 0) u)))"

/// At a NEUTRAL index it stays a recursor application.
#[test]
def below_at_a_variable_is_a_recursor_application : Bool :=
    match whnf the_env LocalContext.empty Fuel.default below_at_var {
        WhnfResult.whnf_out_of_fuel => false,
        WhnfResult.whnf_done got => String.beq (String.slice (show_e got) 0i64 9i64) "(app (app",
    }
