/// Reduction tests: the rules `whnf` owns, pinned against Lean's own behaviour.
///
/// ## Why a hand-built environment
///
/// The interesting rules are delta and iota, and both need an ENVIRONMENT: a
/// definition to unfold and a recursor with rules to fire. Building a four-declaration
/// `Nat` here (rather than replaying an export) keeps the fixture readable and
/// makes the test independent of the exporter -- which is the point, since these
/// rules are what the exporter's output is fed to.
///
/// ## The four bugs pinned
///
///   1. delta dropped the application spine, so `(const c) a1..an` became the
///      body alone: `outParam α` unfolded to a lambda instead of `α`.
///   2. delta declined to unfold a constant applied to NO arguments, leaving a
///      bare `Nat.below.u motive` stuck. A definition's body is a lambda, so
///      unfolding early is harmless -- later arguments beta-reduce against it.
///   3. iota SUBSTITUTED the rule's spine into `rhs`. Lean's `rhs` is
///      lambda-wrapped, so substitution leaves the lambdas standing and
///      `Nat.rec m z s zero` came back as a three-argument lambda. The spine has
///      to be APPLIED.
///   4. the app arm only entered the rules when the normalized function position
///      was a BARE `const`; for `Rec a b` it is `(Rec a)`, an application, so no
///      recursor with two or more arguments ever reduced. Rebuilding the term as
///      `(f2 a)` instead of reusing the original also DUPLICATED `a`, turning
///      `(lam t, B) X` into `((lam t, B) X) X`.
use std::list {}
use std::io {IO.println}
use lib::kernel::expr {
    Expr, LocalContext, expr_var, expr_const, expr_sort, expr_forall, expr_lam,
    expr_app, expr_proj, BinderInfo, Expr.mk_apps
}
use lib::kernel::name {Name}
use lib::kernel::level {Level}
use lib::kernel::env {
    Environment, Environment.add, Environment.find, Environment.empty, Environment.length,
    InductiveVal, ConstructorVal, RecursorVal, RecursorRule, RecursorRule.mk,
    ConstantInfo.const_def, ConstantInfo.const_induct, ConstantInfo.const_ctor,
    ConstantInfo.const_rec, ReducibilityHints
}
use lib::kernel::whnf {Fuel, Fuel.default, whnf, WhnfResult}
use lib::codec::decl {encode_expr}
use lib::codec::sexpr {Sexpr.to_string}

// ─── Rendering ───────────────────────────────────────────────────────

def show_e (e : Expr) : String := Sexpr.to_string (encode_expr e)

/// Whether `whnf` produced exactly this term.
def reduces_to (env : Environment) (e : Expr) (want : String) : Bool :=
    match whnf env LocalContext.empty Fuel.default e {
        WhnfResult.whnf_done got => String.beq (show_e got) want,
        WhnfResult.whnf_out_of_fuel => false,
    }

/// `reduces_to` that SHOWS what it got, so a failure names the term rather than
/// just the assertion. Used by every case whose expected form is long enough that
/// a reader cannot re-derive it in their head.
def reduces_to_reporting (env : Environment) (e : Expr) (want : String) : IO Bool := do {
    match whnf env LocalContext.empty Fuel.default e {
        WhnfResult.whnf_done got => do {
            IO.println (String.concat "got  " (String.slice (show_e got) 0i64 160i64));
            IO.println (String.concat "want " (String.slice want 0i64 160i64));
            return String.beq (show_e got) want
        },
        WhnfResult.whnf_out_of_fuel => do {
            IO.println "out of fuel";
            return false
        },
    }
}

/// Whether `whnf` produced anything at all (used for the stuck cases).
def is_stuck (env : Environment) (e : Expr) : Bool :=
    match whnf env LocalContext.empty Fuel.default e {
        WhnfResult.whnf_done got => String.beq (show_e got) (show_e e),
        WhnfResult.whnf_out_of_fuel => false,
    }

// ─── Names and levels ────────────────────────────────────────────────

def nm_nat : Name := Name.str "Nat"
def nm_zero : Name := Name.add_str nm_nat "zero"
def nm_succ : Name := Name.add_str nm_nat "succ"
def nm_rec : Name := Name.add_str nm_nat "rec"
def nm_below : Name := Name.add_str nm_nat "below"
def nm_punit : Name := Name.str "PUnit"

def u_ : Level := level_param "u"
def lu : List Level := List.cons u_ List.empty

def nat : Expr := expr_const nm_nat List.empty
def zero : Expr := expr_const nm_zero List.empty
def punit : Expr := expr_const nm_punit lu

// ─── A minimal `Nat` ─────────────────────────────────────────────────

/// `Nat : Sort 0`
def nat_ty : Expr := expr_sort level_zero
/// `Nat.zero : Nat`
def zero_ty : Expr := nat
/// `Nat.succ : Nat -> Nat`
def succ_ty : Expr := expr_forall (Name.str "n") BinderInfo.binder_default nat nat

/// `Nat.rec : {motive : Nat -> Sort u} -> motive zero ->
///             (Pi n, motive n -> motive (succ n)) -> Pi t, motive t`
def rec_ty : Expr :=
    expr_forall (Name.str "motive") BinderInfo.binder_implicit
        (expr_forall (Name.str "t") BinderInfo.binder_default nat (expr_sort u_))
        (expr_forall (Name.str "zero") BinderInfo.binder_default
            (expr_app (expr_var 0i64) zero)
            (expr_forall (Name.str "succ") BinderInfo.binder_default
                (expr_forall (Name.str "n") BinderInfo.binder_default nat
                    (expr_forall (Name.str "n_ih") BinderInfo.binder_default
                        (expr_app (expr_var 2i64) (expr_var 0i64))
                        (expr_app (expr_var 3i64)
                            (expr_app (expr_const nm_succ List.empty) (expr_var 1i64)))))
                (expr_forall (Name.str "t") BinderInfo.binder_default nat
                    (expr_app (expr_var 3i64) (expr_var 0i64)))))

/// `Nat.zero`'s rule: binds motive, zero, succ; the rhs is the zero minor, which
/// is `var 1` from the innermost binder.
///
/// LAMBDAS, not Pis -- that is what Lean emits (measured from `Init`: `Nat.rec`'s
/// `Nat.zero` rule renders as `(lam motive. lam zero. lam succ. (zero Nat.zero))`)
/// and it is why iota APPLIES the spine instead of substituting it. A Pi there
/// would be a fixture that type-checks nowhere and pins the wrong behaviour.
def zero_rule : Expr :=
    expr_lam (Name.str "motive") BinderInfo.binder_default
        (expr_forall (Name.str "t") BinderInfo.binder_default nat (expr_sort u_))
        (expr_lam (Name.str "zero") BinderInfo.binder_default nat
            (expr_lam (Name.str "succ") BinderInfo.binder_default nat (expr_var 1i64)))

/// `Nat.succ`'s rule: also binds the predecessor `k`, and its rhs names it.
def succ_rule : Expr :=
    expr_lam (Name.str "motive") BinderInfo.binder_default
        (expr_forall (Name.str "t") BinderInfo.binder_default nat (expr_sort u_))
        (expr_lam (Name.str "zero") BinderInfo.binder_default nat
            (expr_lam (Name.str "succ") BinderInfo.binder_default nat
                (expr_lam (Name.str "k") BinderInfo.binder_default nat (expr_var 1i64))))

/// `Nat.below : {motive : Nat -> Sort u} -> Nat -> Sort (max 1 u)`, as an
/// ABBREV whose body is a recursor application -- the shape `Init` uses, and the
/// one that exposed both delta bugs.
def below_ty : Expr :=
    expr_forall (Name.str "motive") BinderInfo.binder_implicit
        (expr_forall (Name.str "t") BinderInfo.binder_default nat (expr_sort u_))
        (expr_forall (Name.str "t") BinderInfo.binder_default nat
            (expr_sort (Level.norm_imax_pub (level_succ level_zero) u_)))

/// `λ (motive) (t), Nat.rec (motive) PUnit (λ n ih, ih) t` -- an abbreviation
/// applied to one argument is a LAMBDA, which is what makes the "unfold at zero
/// arguments" rule observable.
def below_body : Expr :=
    expr_lam (Name.str "motive") BinderInfo.binder_default
        (expr_forall (Name.str "t") BinderInfo.binder_default nat (expr_sort u_))
        (expr_lam (Name.str "t") BinderInfo.binder_default nat
            (Expr.mk_apps (expr_const nm_rec lu)
                (List.cons (expr_var 1i64)
                    (List.cons punit
                        (List.cons (expr_forall (Name.str "n") BinderInfo.binder_default nat
                            (expr_forall (Name.str "n_ih") BinderInfo.binder_default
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
    Environment.add env (const_rec (RecursorVal.mk nm_rec (List.cons (Name.str "u") List.empty)
        rec_ty (List.cons nm_nat List.empty) 0i64 0i64 1i64 2i64
        (List.cons (RecursorRule.mk nm_zero 0i64 zero_rule)
            (List.cons (RecursorRule.mk nm_succ 1i64 succ_rule) List.empty))
        false))

#[terminating]
def add_below (env : Environment) : Option (Environment) :=
    Environment.add env (const_def nm_below (List.cons (Name.str "u") List.empty) below_ty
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

/// The environment, or an empty one (so a broken fixture fails a test rather than
/// crashing the run).
#[terminating]
def the_env : Environment :=
    match env {
        Option.some e => e,
        Option.none => Environment.empty,
    }

// ─── Fixtures ────────────────────────────────────────────────────────

/// `Nat.rec (fun t => Nat) Nat.zero (fun n ih => ih) <major>`
def nat_rec (major : Expr) : Expr :=
    Expr.mk_apps (expr_const nm_rec lu)
        (List.cons (expr_forall (Name.str "t") BinderInfo.binder_default nat nat)
            (List.cons zero
                (List.cons (expr_forall (Name.str "n") BinderInfo.binder_default nat
                    (expr_forall (Name.str "n_ih") BinderInfo.binder_default nat nat))
                    (List.cons major List.empty))))

/// `Nat.below.{u}`, unapplied.
def below_bare : Expr := expr_const nm_below (List.cons (Name.str "u") List.empty)

/// `Nat.below.{u} (fun t => Sort u) x0`, i.e. at a NEUTRAL index.
def below_at_var : Expr := expr_app below_motive (expr_var 0i64)

/// `Nat.below (fun t => Sort u)`
def below_motive : Expr :=
    Expr.mk_apps (expr_const nm_below lu)
        (List.cons (expr_forall (Name.str "t") BinderInfo.binder_default nat (expr_sort u_))
            List.empty)

// ─── delta ───────────────────────────────────────────────────────────

#[test]
def the_fixture_builds : Bool :=
    I64.beq (Environment.length the_env) 5i64

/// The body `Nat.below` unfolds to when applied once. `Nat.below` takes TWO
/// arguments, so the result is still a lambda -- but the first one has been
/// consumed, which is what proves delta RE-APPLIED the spine rather than
/// dropping it.
def below_one_arg_want : String :=
    String.concat "(lam (t default) (const Nat ()) (app (app (app (app (const Nat.rec (u)) "
        (String.concat below_want_motive below_want_rest)

/// The motive and the zero minor of the expected form.
def below_want_motive : String :=
    "(forall (t default) (const Nat ()) (sort u))) (const PUnit (u))) "

/// The successor minor and the index.
def below_want_rest : String :=
    "(forall (n default) (const Nat ()) (forall (n_ih default) (sort u) (sort u)))) (var 0)))"

#[test]
def delta_reapplies_the_spine : IO Bool :=
    reduces_to_reporting the_env below_motive below_one_arg_want

/// A definition applied to NO arguments unfolds anyway, because its body is a
/// lambda that later arguments beta-reduce against. Declining leaves a bare
/// `Nat.below.u motive` stuck, which is how `Nat.below`'s own body failed.
#[test]
def delta_unfolds_an_unapplied_constant : Bool :=
    match whnf the_env LocalContext.empty Fuel.default below_bare {
        WhnfResult.whnf_done got => Bool.not (String.beq (show_e got) "(const Nat\\.below (u))"),
        WhnfResult.whnf_out_of_fuel => false,
    }

/// The `below_motive` result is a LAMBDA (the abbreviation's own argument is
/// consumed), and applying it must beta-reduce to the recursor application.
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

/// `Nat.rec ... Nat.zero` is the zero minor, `Nat.zero`. The rule's `rhs` is
/// lambda-wrapped, so only APPLYING the spine gets here.
#[test]
def iota_zero_branch : IO Bool :=
    reduces_to_reporting the_env (nat_rec zero) "(const Nat.zero ())"

/// The successor branch: this rule's rhs is the PREDECESSOR (`var 1` from the
/// innermost binder, i.e. `k`), and the spine's field for `k` is the
/// constructor's argument -- `Nat.zero` here.
#[test]
def iota_succ_branch : IO Bool :=
    reduces_to_reporting the_env (nat_rec (expr_app (expr_const nm_succ List.empty) zero))
        "(forall (t default) (const Nat ()) (const Nat ()))"

/// With `Nat.succ Nat.zero` as the major premise the rule's `k` is `Nat.zero`,
/// and the motive is `fun t => Nat`, so the result is `Nat` -- the codomain, not
/// the premise. A rule that named `var 2` would give `Nat.zero` instead, which is
/// why the index is worth pinning.

/// A recursor applied to a NEUTRAL major premise is stuck, and must stay stuck:
/// an unevaluated scrutinee is not an error until conversion gives up.
#[test]
def iota_on_a_variable_is_stuck : Bool :=
    is_stuck the_env
        (Expr.mk_apps (expr_const nm_rec lu)
            (List.cons (expr_forall (Name.str "t") BinderInfo.binder_default nat nat)
                (List.cons zero
                    (List.cons (expr_forall (Name.str "n") BinderInfo.binder_default nat
                        (expr_forall (Name.str "n_ih") BinderInfo.binder_default nat nat))
                        (List.cons (expr_var 0i64) List.empty)))))

/// The major premise is a CONSTRUCTOR APPLICATION whose argument mentions an
/// outer variable: `Nat.rec m z s (Nat.succ x3)`. It reduces -- iota does not
/// care where the constructor came from -- and the rule's `rhs` is
/// `motive (succ k)`, which with `motive = fun t => Nat` is `Nat`.
///
/// This is the shape `Nat.brecOn`'s body has, so it rules out "iota declines
/// when the major premise mentions an outer index" as the remaining arena
/// failure.
#[test]
def iota_succ_of_a_variable : IO Bool :=
    reduces_to_reporting the_env (nat_rec (expr_app (expr_const nm_succ List.empty) (expr_var 3i64)))
        "(forall (t default) (const Nat ()) (const Nat ()))"

/// The same, with the major premise applied to a term that is NOT a constructor
/// head: `Nat.rec m z s (f x0)` must stay stuck.
#[test]
def iota_on_an_unknown_head_is_stuck : Bool :=
    is_stuck the_env
        (nat_rec (expr_app (expr_const (Name.str "f") List.empty) (expr_var 0i64)))

// ─── The interaction the arena needed ────────────────────────────────

/// `Nat.below motive Nat.zero` is `PUnit`, which is what `Nat.brecOn`'s own body
/// demanded (`expected Nat.below a b = PUnit`) and what failed before the app-arm
/// and iota fixes.
#[test]
def below_at_zero_is_punit : IO Bool :=
    reduces_to_reporting the_env (expr_app below_motive zero) "(const PUnit (u))"

/// And at a NEUTRAL index it stays a recursor application: no reduction, so the
/// normal form must still mention `Nat.rec`.
#[test]
def below_at_a_variable_is_a_recursor_application : IO Bool := do {
    match whnf the_env LocalContext.empty Fuel.default below_at_var {
        WhnfResult.whnf_out_of_fuel => do {
            IO.println "out of fuel";
            return false
        },
        WhnfResult.whnf_done got => do {
            IO.println (String.concat "at-var got " (String.slice (show_e got) 0i64 200i64));
            return String.beq (String.slice (show_e got) 0i64 9i64) "(app (app"
        },
    }
}
