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
    expr_app, BinderInfo, Expr.mk_apps, Expr.get_app_fn, Expr.get_app_num_args,
    expr_lit, expr_proj, Literal.literal_nat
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
use lib::kernel::nat_fixture {
    nat, zero, succ_of, nat_ty, zero_ty, succ_ty, motive_ty, succ_minor_ty,
    rec_ty, zero_rule, succ_rule, below_ty, below_body, punit,
    nm_nat, nm_succ, nm_rec, nm_below, nm_punit, nm_zero, u_, lu, the_env,
    nm_pprod, nm_pprod_mk, below_lvl
}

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
    I64.beq (Environment.length the_env) 7i64

/// `Nat.below` takes two arguments, so applying it once leaves the body's second
/// lambda -- but the first has been consumed, which proves delta RE-APPLIED the
/// spine rather than dropping it.
///
/// Checked STRUCTURALLY rather than by string equality: the expected form is long
/// enough that `String.beq` overflows the stack on it, and comparing shapes states
/// the claim more directly anyway ("the result is a lambda whose body is the
/// recursor applied to four arguments").
#[test]
def delta_reapplies_the_spine : Bool :=
    match whnf the_env LocalContext.empty Fuel.default below_motive {
        WhnfResult.whnf_out_of_fuel => false,
        WhnfResult.whnf_done got =>
            match got {
                expr_lam _ _ _ body =>
                    match Expr.get_app_fn body {
                        expr_const nm _ =>
                            String.beq (Name.to_string nm) "Nat.rec"
                            && I64.beq (Expr.get_app_num_args body) 4i64,
                        _ => false,
                    },
                _ => false,
            },
    }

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

// ─── A projection-headed major premise ───────────────────────────────

/// `Nat.rec` over a major premise that is a PROJECTION over a value.
///
/// `proj PProd 0 (PProd.mk a b 3 PUnit.unit)` reduces to `3`, so the recursor has a
/// constructor to fire on -- but only if the major is reduced first. `iota_major`
/// dispatches on the major's head, and an `expr_proj` head reached `iota_numeral`,
/// whose non-numeral branch answered `whnf_done e` without reducing anything. The
/// major was returned untouched.
///
/// This is the shape `Init`'s `Nat.pow` hits at its first successor step: the rule
/// body applies the minor to `Nat.rec motive zero succ n` as `n_ih`, and the minor
/// projects that with `proj PProd 0`.
#[test]
def iota_reduces_a_projection_headed_major : Bool :=
    reduces_to the_env proj_major_term "(lit nat \"7\")"

/// `Nat.rec (lam _ => Nat) Nat.zero (lam n ih => 7)
///      (proj PProd 0 (PProd.mk u v 3 PUnit.unit))`.
def proj_major_term : Expr :=
    let mk : Expr :=
        Expr.mk_apps (expr_const nm_pprod_mk below_lvl)
            (List.cons nat (List.cons nat
                (List.cons (expr_lit (Literal.literal_nat "3"))
                    (List.cons punit List.empty)))) in
    let major : Expr := expr_proj (nm_pprod) 0i64 mk in
    let minor : Expr :=
        expr_lam (Name.str "n") BinderInfo.binder_default nat
            (expr_lam (Name.str "ih") BinderInfo.binder_default nat
                (expr_lit (Literal.literal_nat "7"))) in
    Expr.mk_apps (expr_const nm_rec lu)
        (List.cons plain_nat_motive
            (List.cons zero (List.cons minor (List.cons major List.empty))))

/// `lam _ => Nat`, the motive every case here uses.
def plain_nat_motive : Expr :=
    expr_lam (Name.str "t") BinderInfo.binder_default nat nat

/// `Nat` operations on concrete literals are computed directly.
///
/// The kernel's `Nat` is unary, so `Nat.pow 2 32` by expansion is 4,294,967,296
/// nodes -- `Init`'s `UInt32.ofNatLT` needs exactly that, since `UInt32.size` is
/// 4294967296 and it must meet `2 ^ 32`. Lean does not pay this because its kernel
/// evaluates numerals with arbitrary-precision arithmetic (it proves
/// `Nat.pow 2 200 = <61 digits>` by `rfl` instantly, which no `succ` chain could).
/// This is the small rung of that: recognise the operation, compute it, answer with
/// a literal. A symbolic argument or an overflow takes the ordinary path, so the
/// change can only be faster, never different.
#[test]
def nat_op_fast_computes_pow : Bool :=
    match WhnfResult.nat_op_fast nat_pow_2_10 nat_pow_name {
        Option.none => false,
        Option.some v => String.beq (show_e v) "(lit nat \"1024\")",
    }

/// A numeral past `I64` is refused rather than wrapped -- a wrapped literal would
/// be a WRONG TERM, not a slow one.
#[test]
def nat_op_fast_refuses_an_overflow : Bool :=
    match WhnfResult.nat_pow 2i64 200i64 {
        Option.none => true,
        Option.some _ => false,
    }

def nat_pow_name : Name := Name.add_str (Name.str "Nat") "pow"

def nat_pow_2_10 : Expr :=
    Expr.mk_apps (expr_const nat_pow_name List.empty)
        (List.cons (expr_lit (Literal.literal_nat "2"))
            (List.cons (expr_lit (Literal.literal_nat "10")) List.empty))
