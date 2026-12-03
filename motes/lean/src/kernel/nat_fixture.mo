/// A minimal `Nat`, for tests that need an environment to reduce in.
///
/// Delta and iota both need one -- a definition to unfold and a recursor with
/// rules to fire -- so both `whnf_tests.mo` and `conv_tests.mo` would otherwise
/// carry their own copy, and two copies drift. Building five names here rather
/// than replaying an export keeps the tests independent of the exporter, which is
/// what they are FOR: these are the rules the exporter's output is fed to.
///
/// Every term below is transcribed from Lean 4.21's own `Init` environment
/// (printed with `lean --run` and rendered in the same s-expression schema this
/// kernel reads), not invented. Two details are not guessable, and an earlier
/// hand-written fixture got both wrong:
///
///   * a rule's `rhs` is LAMBDA-wrapped, so iota must APPLY the spine. Pis there
///     make substituting into the `rhs` a no-op and pin behaviour Lean does not
///     have.
///   * the successor minor's `n_ih` has type `motive n`, NOT `motive (succ n)`.
use lib::kernel::expr {
    Expr, expr_var, expr_const, expr_sort, expr_forall, expr_lam, expr_app,
    BinderInfo, Expr.mk_apps
}
use lib::kernel::name {Name}
use lib::kernel::level {Level, level_param, level_zero, level_succ}
use lib::kernel::env {
    Environment, Environment.add, Environment.empty, Environment.length,
    InductiveVal, ConstructorVal, RecursorVal, RecursorRule, RecursorRule.mk,
    ConstantInfo.const_def, ConstantInfo.const_induct, ConstantInfo.const_ctor,
    ConstantInfo.const_rec, ReducibilityHints
}
use std::list {}

// ─── Names, levels and atoms ─────────────────────────────────────────

pub def nm_nat : Name := Name.str "Nat"
pub def nm_zero : Name := Name.add_str nm_nat "zero"
pub def nm_succ : Name := Name.add_str nm_nat "succ"
pub def nm_rec : Name := Name.add_str nm_nat "rec"
pub def nm_below : Name := Name.add_str nm_nat "below"
pub def nm_punit : Name := Name.str "PUnit"
pub def nm_u : Name := Name.str "u"

pub def u_ : Level := level_param "u"
pub def lu : List Level := List.cons u_ List.empty
pub def lmax : List Level :=
    List.cons (level_max (level_succ level_zero) u_) List.empty

pub def nat : Expr := expr_const nm_nat List.empty
pub def zero : Expr := expr_const nm_zero List.empty
pub def punit : Expr := expr_const nm_punit lmax

/// `PProd.{u, max 1 u}`'s level list.
pub def below_lvl : List Level := List.cons u_ lmax

/// `Nat.succ x`
pub def succ_of (x : Expr) : Expr := expr_app (expr_const nm_succ List.empty) x

// ─── `Nat`, transcribed from Lean ────────────────────────────────────

/// `Nat : Sort 0`
pub def nat_ty : Expr := expr_sort level_zero

/// `Nat.zero : Nat`
pub def zero_ty : Expr := nat

/// `Nat.succ : Nat -> Nat`
pub def succ_ty : Expr := expr_forall (Name.str "n") BinderInfo.binder_default nat nat

/// `{motive : Nat -> Sort u}`, the recursor's and the rules' first binder type.
pub def motive_ty : Expr :=
    expr_forall (Name.str "t") BinderInfo.binder_default nat (expr_sort u_)

/// The successor minor's type, `Pi n, motive n -> motive (succ n)`. Lean's own
/// `Nat.rec` prints its `n_ih` binder as `motive n` -- not `motive (succ n)`.
pub def succ_minor_ty : Expr :=
    expr_forall (Name.str "n") BinderInfo.binder_default nat
        (expr_forall (Name.str "n_ih") BinderInfo.binder_default
            (expr_app (expr_var 2i64) (expr_var 0i64))
            (expr_app (expr_var 3i64) (succ_of (expr_var 1i64))))

/// `Nat.rec : {motive} -> motive zero -> (Pi n, motive n -> motive (succ n)) ->
///             Pi t, motive t`
pub def rec_ty : Expr :=
    expr_forall (Name.str "motive") BinderInfo.binder_implicit motive_ty
        (expr_forall (Name.str "zero") BinderInfo.binder_default
            (expr_app (expr_var 0i64) zero)
            (expr_forall (Name.str "succ") BinderInfo.binder_default succ_minor_ty
                (expr_forall (Name.str "t") BinderInfo.binder_default nat
                    (expr_app (expr_var 1i64) (expr_var 0i64)))))

/// `Nat.zero`'s rule, verbatim from Lean: binds motive, zero, succ and is the
/// zero minor.
pub def zero_rule : Expr :=
    expr_lam (Name.str "motive") BinderInfo.binder_default motive_ty
        (expr_lam (Name.str "zero") BinderInfo.binder_default
            (expr_app (expr_var 0i64) zero)
            (expr_lam (Name.str "succ") BinderInfo.binder_default succ_minor_ty
                (expr_var 1i64)))

/// `Nat.succ`'s rule, verbatim from Lean: binds the predecessor `k` and returns
/// `succ k (Nat.rec motive zero succ k)`.
pub def succ_rule : Expr :=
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
pub def below_ty : Expr :=
    expr_forall (Name.str "motive") BinderInfo.binder_implicit motive_ty
        (expr_forall (Name.str "t") BinderInfo.binder_default nat
            (expr_sort (Level.norm_imax_pub (level_succ level_zero) u_)))

/// The level `Nat.rec` is used at inside `Nat.below`'s body: `succ (max 1 u)`.
///
/// NOT `u`. The recursor's motive has type `Nat -> Sort v`, and here the motive is
/// `fun _ => Sort (max 1 u)`, so `v` must be at least `max 1 u` -- and Lean uses
/// `succ (max 1 u)`. An earlier version of this fixture wrote `u` here, which is a
/// level the recursor cannot be instantiated at; every test that compares
/// `Nat.below` with its unfolding then agreed with itself and disagreed with Lean,
/// which is the worst kind of fixture.
pub def below_rec_levels : List Level :=
    List.cons (level_succ (level_max (level_succ level_zero) u_)) List.empty

/// `λ motive t, Nat.rec.{succ (max 1 u)} motive PUnit (λ n ih, PProd (motive n) ih) t`
///
/// The minor USES `ih`, which `Init`'s real body does. An earlier version of this
/// fixture discarded it (`λ n ih, Sort u`), and that simplification is exactly what
/// let the arena's blocker pass the conversion tests: with the minor ignoring `ih`
/// the inner `Nat.below` never appears in the result, so the fold-vs-unfold
/// comparison under an outer binder was never exercised.
pub def below_body : Expr :=
    expr_lam (Name.str "motive") BinderInfo.binder_default motive_ty
        (expr_lam (Name.str "t") BinderInfo.binder_default nat
            (Expr.mk_apps (expr_const nm_rec below_rec_levels)
                (List.cons (expr_var 1i64)
                    (List.cons punit
                        (List.cons (expr_lam (Name.str "n") BinderInfo.binder_default nat
                            (expr_lam (Name.str "n_ih") BinderInfo.binder_default
                                (expr_sort u_)
                                (Expr.mk_apps (expr_const (Name.str "PProd") below_lvl)
                                    (List.cons (expr_app (expr_var 3i64) (expr_var 1i64))
                                        (List.cons (expr_var 0i64) List.empty)))))
                            (List.cons (expr_var 0i64) List.empty))))))

// ─── The environment ─────────────────────────────────────────────────

#[terminating]
pub def add_nat (env : Environment) : Option (Environment) :=
    match Environment.add env (const_induct (InductiveVal.mk nm_nat List.empty nat_ty
        List.empty (List.cons nm_zero (List.cons nm_succ List.empty)) 0i64 0i64 true false)) {
        Option.none => Option.none,
        Option.some e1 => add_ctors e1,
    }

#[terminating]
pub def add_ctors (env : Environment) : Option (Environment) :=
    match Environment.add env
        (const_ctor (ConstructorVal.mk nm_zero List.empty zero_ty nm_nat 0i64 0i64 0i64)) {
        Option.none => Option.none,
        Option.some e1 =>
            Environment.add e1
                (const_ctor (ConstructorVal.mk nm_succ List.empty succ_ty nm_nat 1i64 0i64 1i64)),
    }

#[terminating]
pub def add_rec (env : Environment) : Option (Environment) :=
    Environment.add env (const_rec (RecursorVal.mk nm_rec (List.cons nm_u List.empty)
        rec_ty (List.cons nm_nat List.empty) 0i64 0i64 1i64 2i64
        (List.cons (RecursorRule.mk nm_zero 0i64 zero_rule)
            (List.cons (RecursorRule.mk nm_succ 1i64 succ_rule) List.empty))
        false))

#[terminating]
pub def add_below (env : Environment) : Option (Environment) :=
    Environment.add env (const_def nm_below (List.cons nm_u List.empty) below_ty
        below_body hints_abbrev)

/// The fixture environment: `Nat`, its constructors, its recursor and `Nat.below`.
#[terminating]
pub def env : Option Environment :=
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
pub def the_env : Environment :=
    match env {
        Option.some e => e,
        Option.none => Environment.empty,
    }
