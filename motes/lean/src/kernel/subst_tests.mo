/// Substitution and application-spine tests, with answers taken from Lean.
///
/// ## Why the answers are Lean's, not ours
///
/// Every `expected` below was produced by Lean 4.21's own
/// `Expr.instantiateRev` / `Expr.getAppArgs` on the same input. That matters more
/// here than anywhere else in this tree: substitution is the operation every
/// other judgement rests on, and a self-consistent substitution bug is invisible
/// -- it makes the kernel disagree with Lean about which variable a term names,
/// which surfaces as a type mismatch deep inside some unrelated declaration.
/// `Init`'s `Membership.mem`, `Nat.below` and every `*rec` rule were rejected
/// that way.
///
/// Four bugs are pinned here, each found by a differential run against Lean over
/// ~4000 generated terms (`lean/GenDiff.lean`):
///
///   1. `instantiate_at` kept the target index fixed under binders, so it
///      substituted the LAMBDA'S OWN variable instead of the one at the top.
///   2. `instantiate_rev` folded single-index substitution over the spine, so
///      each step replaced the value the previous one had inserted, and it read
///      the spine from the wrong end.
///   3. `get_app_args` reversed twice, so the spine came out innermost-first.
///   4. `LocalContext.get_type`/`get_value` returned a stored type un-lifted, so
///      a type written under fewer binders named the wrong variable.
///
/// The cases are small on purpose: a failure names the rule that broke, not a
/// 300-node term.
use lib::kernel::expr {
    Expr, LocalContext, expr_var, expr_const, expr_sort, expr_lam, expr_app,
    BinderInfo, Expr.get_app_args, Expr.get_app_num_args, Expr.mk_apps, Expr.shift,
    LocalContext.get_type, LocalContext.get_value
}
use lib::kernel::name {Name}
use lib::kernel::level {Level}
use lib::kernel::whnf {
    Expr.instantiate, Expr.instantiate_rev, Expr.instantiate_at
}
use lib::codec::decl {encode_expr}
use lib::codec::sexpr {Sexpr.to_string}
use std::list {}

// ─── Rendering ───────────────────────────────────────────────────────

/// The term in the codec's s-expression schema, which is how Lean's own answers
/// below are written.
def show_e (e : Expr) : String := Sexpr.to_string (encode_expr e)

def expect (got : Expr) (want : String) : Bool :=
    String.beq (show_e got) want

// ─── Fixtures ────────────────────────────────────────────────────────

def a_ : Expr := expr_const (Name.str "A") List.empty
def b_ : Expr := expr_const (Name.str "B") List.empty
def c_ : Expr := expr_const (Name.str "C") List.empty
def u_ : Level := level_param "u"
def sort_u : Expr := expr_sort (level_succ u_)

/// `x0`
def v0 : Expr := expr_var 0i64
/// `x1`
def v1 : Expr := expr_var 1i64
/// `x2`
def v2 : Expr := expr_var 2i64

/// `lam (y : Sort u) (x0)` -- a binder whose body is the bound variable.
def lam_v0 : Expr := expr_lam (Name.str "y") BinderInfo.binder_default sort_u v0
/// `lam (y : Sort u) (x1)` -- a binder whose body is the OUTER variable.
def lam_v1 : Expr := expr_lam (Name.str "y") BinderInfo.binder_default sort_u v1
/// `lam (y : Sort u) (x1 x0)` -- both, with the outer one in head position.
def lam_app : Expr := expr_lam (Name.str "y") BinderInfo.binder_default sort_u
    (expr_app v1 v0)
/// `lam (y : Sort u) (lam (y : Sort u) (x1 x0))`
def lam_lam_app : Expr := expr_lam (Name.str "y") BinderInfo.binder_default sort_u
    (expr_lam (Name.str "y") BinderInfo.binder_default sort_u (expr_app v1 v0))

// ─── Single-index substitution ───────────────────────────────────────

/// Lean: `#(x1).instantiateRev #[B]` is `x0`. `instantiate` replaces index 0
/// and LOWERS everything above it, because the term it is given is assumed to
/// sit under exactly one binder -- so `x1` there is the free `x0` afterwards.
#[test]
def substitutes_the_top_index : Bool :=
    expect (Expr.instantiate b_ v1) "(var 0)"

#[test]
def decrements_indices_above_the_target : Bool :=
    expect (Expr.instantiate b_ v2) "(var 1)"

#[test]
def leaves_indices_below_the_target : Bool :=
    expect (Expr.instantiate b_ v0) "(const B ())"

/// The head-position half: `(x1 x0)` under a binder is `x2 x0`, so substituting
/// index 1 must hit the HEAD and leave `x0` alone.
#[test]
def substitutes_under_a_binder_at_the_lifted_index : Bool :=
    expect (Expr.instantiate b_ lam_app) "(lam (y default) (sort (succ u)) (app (const B ()) (var 0)))"

/// The same with a value that itself mentions a variable: it must be LIFTED past
/// the binder it lands under, or it captures.
#[test]
def lifts_the_value_past_the_binder_it_crosses : Bool :=
    expect (Expr.instantiate v0 lam_app) "(lam (y default) (sort (succ u)) (app (var 1) (var 0)))"

/// Two binders: the same variable is `x3` at the top, so index 1 is untouched.
#[test]
def does_not_reach_through_two_binders : Bool :=
    expect (Expr.instantiate b_ lam_lam_app)
        "(lam (y default) (sort (succ u)) (lam (y default) (sort (succ u)) (app (var 1) (var 0))))"

/// `instantiate_at v 1` targets index 1 AT EVERY DEPTH, so under the lambda it
/// hits `x2` -- which `(x1 x0)` does not contain -- and the term is unchanged.
/// (Lean's `instantiate` is `instantiate_at _ 0`; this is the `i /= 0` case,
/// which the recursor rules use to reach the minor premises.)
#[test]
def instantiate_at_targets_the_same_index_everywhere : Bool :=
    expect (Expr.instantiate_at b_ 1i64 lam_app) "(lam (y default) (sort (succ u)) (app (var 1) (var 0)))"

/// The `i = 0` case, where the target DOES move under the binder: index 0 at the
/// top is `x1` under one binder, so `(x1 x0)` becomes `(B x0)`.
#[test]
def instantiate_targets_the_index_at_this_depth : Bool :=
    expect (Expr.instantiate_at b_ 0i64 lam_app) "(lam (y default) (sort (succ u)) (app (const B ()) (var 0)))"

// ─── Batch substitution ──────────────────────────────────────────────

/// Lean: `#(x1 x0).instantiateRev #[A, B]` is `(app A B)`.
#[test]
def rev_binds_the_last_argument_to_index_zero : Bool :=
    expect (Expr.instantiate_rev (List.cons a_ (List.cons b_ List.empty)) (expr_app v1 v0))
        "(app (const A ()) (const B ()))"

/// Lean: `#(x0).instantiateRev #[A, B]` is `B` -- index 0 takes the LAST
/// argument, not the first.
#[test]
def rev_index_zero_is_the_last_argument : Bool :=
    expect (Expr.instantiate_rev (List.cons a_ (List.cons b_ List.empty)) v0) "(const B ())"

/// ONE pass, not a fold: both arguments land, and neither overwrites the other.
/// A fold of `instantiate` over the reversed spine replaces `B` with `A` here.
#[test]
def rev_inserts_every_argument : Bool :=
    expect (Expr.instantiate_rev (List.cons a_ (List.cons b_ List.empty)) (expr_app v0 v1))
        "(app (const B ()) (const A ()))"

/// An index above the whole range comes down by the argument count.
#[test]
def rev_decrements_above_the_range : Bool :=
    expect (Expr.instantiate_rev (List.cons a_ (List.cons b_ List.empty)) v2) "(var 0)"

/// Under a binder the local variable survives and the range moves up. The
/// spine `[A, B]` binds index 0 at the top, so unter the lambda the range is
/// `{1, 2}` -- `x1` and `x0` are both local, and the term is unchanged.
#[test]
def rev_keeps_the_local_binder : Bool :=
    expect (Expr.instantiate_rev (List.cons a_ (List.cons b_ List.empty)) lam_app)
        "(lam (y default) (sort (succ u)) (app (const B ()) (var 0)))"

/// One binder crossed: index 0 at the top is `x1` under it, so `lam (y) (x1)`
/// takes the argument.
#[test]
def rev_reaches_one_binder_down : Bool :=
    expect (Expr.instantiate_rev (List.cons c_ (List.cons b_ List.empty)) lam_v1)
        "(lam (y default) (sort (succ u)) (const B ()))"

/// The body `x0` IS the local binder, so nothing is substituted.
#[test]
def rev_leaves_the_bound_variable_alone : Bool :=
    expect (Expr.instantiate_rev (List.cons c_ (List.cons b_ List.empty)) lam_v0)
        "(lam (y default) (sort (succ u)) (var 0))"

// ─── Shifting ────────────────────────────────────────────────────────

#[test]
def shifts_free_variables : Bool :=
    expect (Expr.shift 2i64 0i64 v0) "(var 2)"

#[test]
def shifts_at_a_cutoff_above_the_variable : Bool :=
    expect (Expr.shift 1i64 0i64 v1) "(var 2)"

#[test]
def shift_stops_at_the_cutoff : Bool :=
    expect (Expr.shift 1i64 1i64 v0) "(var 0)"

#[test]
def shift_crosses_binders : Bool :=
    expect (Expr.shift 1i64 0i64 lam_v0) "(lam (y default) (sort (succ u)) (var 0))"

// ─── Application spines ──────────────────────────────────────────────

/// `(f a b)`'s arguments are `[a, b]`, OUTERMOST first. Returning them reversed
/// made the projection take the wrong constructor argument and ι put the minor
/// premises where the parameters were.
/// `f a b`, i.e. the fixture both spine tests read.
def f_ab : Expr :=
    Expr.mk_apps (expr_const (Name.str "f") List.empty)
        (List.cons a_ (List.cons b_ List.empty))

/// The `n`-th argument of `f a b`, or `C` when the position is absent.
def arg_at (n : I64) : Expr :=
    match List.get n (Expr.get_app_args f_ab) {
        Option.some x => x,
        Option.none => c_,
    }

#[test]
def app_args_are_outermost_first : Bool :=
    String.beq (show_e (arg_at 0i64)) "(const A ())"

#[test]
def app_args_second_position : Bool :=
    String.beq (show_e (arg_at 1i64)) "(const B ())"

#[test]
def a_bare_term_has_no_arguments : Bool :=
    I64.beq (Expr.get_app_num_args (expr_const (Name.str "f") List.empty)) 0i64

// ─── The local context ───────────────────────────────────────────────

/// A context holding `γ` (whose type is the outer `x0`), and above it `β`, a
/// LET-bound entry whose value is `x1`, and finally `α` whose type is `x1`.
def ctx_beta_outer : LocalContext :=
    LocalContext.extend LocalContext.empty (Name.str "g") v0 Option.none

def ctx_beta : LocalContext :=
    LocalContext.extend ctx_beta_outer (Name.str "b") sort_u (Option.some v0)

def ctx : LocalContext :=
    LocalContext.extend ctx_beta (Name.str "a") v1 Option.none

/// The type of the entry at `idx`, or `Sort 0` when it is absent.
def ctx_type_at (idx : I64) : Expr :=
    match LocalContext.get_type ctx idx {
        Option.some t => t,
        Option.none => expr_sort level_zero,
    }

/// A context entry's type must be lifted to the current context. `γ`'s type was
/// written as `x0` when nothing was in scope; two binders sit above it now, so
/// that variable reads as `x3`. Returning the stored term unchanged is how
/// `Eq.refl`'s second argument was rejected with `expected var 1, got var 0`.
#[test]
def context_types_are_lifted : Bool :=
    String.beq (show_e (ctx_type_at 2i64)) "(var 3)"

/// The innermost entry's type is lifted by one for the binder it was written
/// before, and by two more for the binder pushed after it: `α`'s type was `x1`
/// (γ) when `[β, γ]` was the context, and γ is `x2` now.
#[test]
def context_types_lift_by_one_for_their_own_binder : Bool :=
    String.beq (show_e (ctx_type_at 0i64)) "(var 2)"

/// `get_value` lifts the same way, so ζ-reduction cannot substitute a value that
/// names the wrong variable.
#[test]
def context_values_are_lifted : Bool :=
    String.beq (show_e (match LocalContext.get_value ctx 1i64 {
        Option.some v => v,
        Option.none => expr_sort level_zero,
    })) "(var 2)"
