/// Type-inference tests: the bug classes a wrong TERM makes invisible.
///
/// ## The bug that motivated them
///
/// `infer`'s `expr_let` case returned the body's type computed under the EXTENDED
/// context, leaving the let binder in scope. A type is a claim about the context it
/// was written in, and a `let`'s binder is gone afterwards, so every outer variable
/// in the answer read one de Bruijn index too high. `Init`'s `Array.foldlM`
/// (declaration 716) has exactly one `let` around a body naming the enclosing `lam`
/// binders, and it was rejected with
///
///     type mismatch: expected (x6 x7) = (x7 x8)
///
/// -- a uniform +1 on both sides, which is what one extra binder in scope looks
/// like. The remedy is zeta: substitute the let's VALUE for the binder and let
/// `instantiate` drop the level.
use std::io {IO.println}
use std::list {}
use lib::kernel::expr {
    Expr, LocalContext, LocalContext.extend, expr_var, expr_sort,
    expr_forall, expr_lam, expr_let, BinderInfo
}
use lib::kernel::name {Name}
use lib::kernel::level {Level, level_zero, level_succ}
use lib::kernel::env {Environment}
use lib::kernel::whnf {Fuel}
use lib::kernel::infer {CheckResult, infer, check}
use lib::codec::decl {encode_expr}
use lib::codec::sexpr {Sexpr.to_string}
use lib::kernel::nat_fixture {the_env}

// ─── Rendering ───────────────────────────────────────────────────────

pub def show_e (e : Expr) : String := Sexpr.to_string (encode_expr e)

/// The inferred type as text, or a marker for the non-answer.
def inferred (r : CheckResult) : String :=
    match r {
        check_ok e => show_e e,
        check_err _ => "ERROR",
        check_stuck => "STUCK",
    }

/// `body`'s inferred type must print `want`.
def expect_inferred (label : String) (body : Expr) (want : String) : IO Bool := do {
    let got : String := inferred (infer the_env LocalContext.empty Fuel.default body);
    match String.beq got want {
        true => return true,
        false => do {
            IO.println (String.concat label (String.concat ": got " got));
            IO.println (String.concat "  want: " want);
            return false
        },
    }
}

def sort1 : Expr := expr_sort (level_succ level_zero)

def lam_A (body : Expr) : Expr := expr_lam (Name.str "A") BinderInfo.default sort1 body

/// `λ (A : Sort 1) (a : A), <body>` -- context `[A, a]`.
def lam_A_a (body : Expr) : Expr :=
    expr_lam (Name.str "A") BinderInfo.default sort1
        (expr_lam (Name.str "a") BinderInfo.default (expr_var 0i64) body)

/// The value `let` uses: `a`, i.e. `x0` outside the let.
def a_var : Expr := expr_var 0i64

/// `λ (A) (a), let g := a; a`.
def let_under_one : Expr :=
    lam_A_a (expr_let (Name.str "g") (expr_var 1i64) a_var (expr_var 1i64))

/// `λ (A) (a) (b : A), let g := b; b` -- one binder MORE, so an off-by-one fix shows.
def let_under_three : Expr :=
    expr_lam (Name.str "A") BinderInfo.default sort1
        (expr_lam (Name.str "a") BinderInfo.default (expr_var 0i64)
            (expr_lam (Name.str "b") BinderInfo.default (expr_var 1i64)
                (expr_let (Name.str "g") (expr_var 2i64) (expr_var 0i64) (expr_var 2i64))))

// ─── The zeta cases ──────────────────────────────────────────────────

/// `λ (A : Sort 1) (a : A), let g := a; a`.
///
/// The answer is a `forall` whose codomain must be `x1` -- `A`, since `a` is `x0`
/// there. Reading `a`'s TYPE under the let-extended context gives `x2` (the let
/// binder pushes `A` one further out) and the old code returned exactly that, so the
/// codomain came back as `x2`: an index that names nothing in the outer context.
/// Zeta substitutes and drops the level, giving `x1`.
#[test]
def infer_let_drops_the_let_binder : IO Bool :=
    expect_inferred "let zeta" let_under_one
        "(forall (A instImplicit) (sort (succ 0)) (forall (a instImplicit) (var 0) (var 1)))"

/// The same under one MORE binder (`b : A`), so a fix that hardcoded `-1` would
/// still be visible: the codomain must be `x2` (`A` with `b` and `a` inside).
#[test]
def infer_let_drops_the_let_binder_under_two : IO Bool :=
    expect_inferred "let zeta under three" let_under_three
        "(forall (A instImplicit) (sort (succ 0)) (forall (a instImplicit) (var 0) (forall (b instImplicit) (var 1) (var 2))))"

/// A `let` whose body IS the value: nothing to substitute, and the answer is the
/// value's own type. Guards against an over-eager substitution.
#[test]
def infer_let_of_a_value : IO Bool :=
    expect_inferred "let value"
        (lam_A (expr_lam (Name.str "a") BinderInfo.default (expr_var 0i64)
            (expr_let (Name.str "g") (expr_var 1i64) (expr_var 0i64) (expr_var 1i64))))
        "(forall (A instImplicit) (sort (succ 0)) (forall (a instImplicit) (var 0) (var 1)))"

/// The declaration-shaped entry point: a `let` body checked against the declared
/// result type. This is the path declaration 716 takes, so it must agree with
/// `infer` rather than merely compile.
#[test]
def check_let_against_declared_type : IO Bool := do {
    let ty : Expr := expr_forall (Name.str "A") BinderInfo.default sort1
        (expr_forall (Name.str "a") BinderInfo.default (expr_var 0i64) (expr_var 1i64));
    match check the_env LocalContext.empty Fuel.default let_under_one ty {
        check_ok _ => return true,
        check_err _ => do {
            IO.println "check_let_against_declared_type: rejected";
            return false
        },
        check_stuck => do {
            IO.println "check_let_against_declared_type: stuck";
            return false
        },
    }
}

def main : IO Unit := IO.println "infer tests"
