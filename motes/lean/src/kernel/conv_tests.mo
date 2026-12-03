/// Conversion tests: `is_def_eq`, pinned against the cases the arena depends on.
///
/// ## Why these and not more
///
/// The reduction tests in `whnf_tests.mo` pin what `whnf` produces. They cannot
/// see this module's bug class, because it is a WRONG ANSWER rather than a wrong
/// term: `whnf` reaches the right normal form on both sides and `is_def_eq` still
/// says no. So every case here is a pair that reduces to the same term and must
/// compare equal -- plus the cases that must NOT, because a converter that
/// answers yes to everything passes the first group.
///
/// ## The bug that motivated them
///
/// `is_cumul` treated `conv_stuck` and `conv_no` alike and `cumul_sort_pair`
/// answered `conv_no` for any non-sort pair, so a comparison blocked by a
/// neutral was reported as a definite mismatch. Then `err_type_mismatch` printed
/// the terms conversion had been HANDED rather than their normal forms, so the
/// report showed a pair that could not have been compared -- which is why this
/// took a day to localize instead of five minutes.
use std::io {IO.println}
use std::list {}
use lib::kernel::expr {
    Expr, LocalContext, LocalContext.extend, expr_var, expr_const, expr_sort,
    expr_forall, expr_lam, expr_app, expr_proj, BinderInfo
}
use lib::kernel::name {Name}
use lib::kernel::level {Level, Level.subst_params, level_param, level_zero, level_succ, level_max, level_imax}
use lib::kernel::conv {ConvResult, is_def_eq, is_cumul, Level.is_equiv_list}
use lib::kernel::whnf {Fuel, Fuel.default, whnf, WhnfResult, Expr.instantiate_rev}
use lib::kernel::env {ConstantInfo, Environment, Environment.add}
use lib::codec::decl {encode_expr}
use lib::codec::sexpr {Sexpr.to_string}

use lib::kernel::nat_fixture {
    motive_ty,
    nat, zero, nm_rec, nm_below, nm_nat, nm_succ, nm_punit, u_, lu, the_env, below_body
}

// ─── Rendering and assertions ────────────────────────────────────────

def show_e (e : Expr) : String := Sexpr.to_string (encode_expr e)

def verdict (c : ConvResult) : String :=
    match c {
        ConvResult.conv_yes => "YES",
        ConvResult.conv_no => "NO",
        ConvResult.conv_stuck => "STUCK",
    }

/// `a` and `b` must be definitionally equal.
def equal (env : Environment) (ctx : LocalContext) (a : Expr) (b : Expr) : IO Bool := do {
    let got : String := verdict (is_def_eq env ctx Fuel.default a b);
    match String.beq got "YES" {
        true => return true,
        false => do {
            IO.println (String.concat "expected YES, got " got);
            IO.println (String.concat "  a: " (String.slice (show_e a) 0i64 200i64));
            IO.println (String.concat "  b: " (String.slice (show_e b) 0i64 200i64));
            return false
        },
    }
}

/// `a` and `b` must NOT be definitionally equal -- and the answer must be a
/// definite `NO`, not `STUCK`, or the test would pass on a blocked comparison.
def not_equal (env : Environment) (ctx : LocalContext) (a : Expr) (b : Expr) : IO Bool := do {
    let got : String := verdict (is_def_eq env ctx Fuel.default a b);
    match String.beq got "NO" {
        true => return true,
        false => do {
            IO.println (String.concat "expected NO, got " got);
            IO.println (String.concat "  a: " (String.slice (show_e a) 0i64 200i64));
            IO.println (String.concat "  b: " (String.slice (show_e b) 0i64 200i64));
            return false
        },
    }
}

// ─── The terms the arena compares ────────────────────────────────────

/// `Nat.below.{u} motive x0`, an abbreviation application whose reduction is
/// STUCK on the neutral `x0` -- exactly the shape `Nat.brecOn`'s inner recursor
/// motive mentions. `motive` is `x1`, `n` is `x0`.
pub def below_of_motive : Expr :=
    expr_app (expr_app (expr_const nm_below lu) (expr_var 1i64)) (expr_var 0i64)

/// The same term with the abbreviation's body substituted in, built by BETA.
///
/// This is deliberately derived rather than hand-written: spelling the body out
/// means writing four de Bruijn levels by hand, and getting one wrong produces a
/// test that pins the wrong behaviour while looking authoritative. Applying the
/// fixture's own transcribed body to one argument cannot be wrong about indices.
pub def below_unfolded : Expr :=
    expr_app (expr_app below_body (expr_var 1i64)) (expr_var 0i64)

/// `Nat.below.{u}`, unapplied.
pub def below_bare : Expr := expr_const nm_below lu

/// The universe `Nat.below`'s body is applied at, `max 1 u`, as a level LIST.
pub def below_lmax : List Level :=
    List.cons (level_max (level_succ level_zero) u_) List.empty

/// `x1`: the motive, in the context `[motive, n]`.
pub def motive_var : Expr := expr_var 1i64

/// `[n : Nat]`.
pub def ctx_n : LocalContext :=
    LocalContext.extend LocalContext.empty (Name.str "n") nat Option.none

/// `[motive : Type, n : Nat]`.
pub def ctx_motive_n : LocalContext :=
    LocalContext.extend ctx_n (Name.str "motive")
        (expr_const (Name.str "Type") List.empty) Option.none

// ─── delta and the abbreviation rule ─────────────────────────────────

/// `Nat.below motive x0` is its own body, applied to `x0`. The purest statement
/// of the delta rule, and the one an abbreviation must satisfy for any term
/// mentioning it to check.
#[test]
def an_abbrev_is_its_body : IO Bool :=
    equal the_env ctx_motive_n below_of_motive below_unfolded

/// The arena's exact shape: a DEEPER context. `Nat.rec`'s successor minor in
/// `Nat.brecOn` sits five binders in, so the motive arrives as `x4` and the index
/// as `x1` -- not the `x1`/`x0` every case above uses.
///
/// Worth its own case because a lifting bug in `Expr.shift` or in
/// `LocalContext.get_type` passes the shallow tests and fails here, and that is
/// the shape of every substitution bug this kernel has had.
///
/// Note the body needs NO lifting: a body's de Bruijn indices are relative to its
/// own binders, so `Nat.below`'s body is the same term wherever it is unfolded.
/// Only the ARGUMENTS get shifted, which is the asymmetry that makes this worth
/// testing rather than assuming.
#[test]
def an_abbrev_is_its_body_five_binders_deep : IO Bool :=
    equal the_env ctx_deep
        (expr_app (expr_app (expr_const nm_below lu) (expr_var 4i64)) (expr_var 1i64))
        (expr_app (expr_app below_body (expr_var 4i64)) (expr_var 1i64))

/// `[a, b, c, d, motive, n]`: the motive at 4, the index at 1.
pub def ctx_deep : LocalContext :=
    LocalContext.extend
        (LocalContext.extend
            (LocalContext.extend
                (LocalContext.extend
                    (LocalContext.extend
                        (LocalContext.extend LocalContext.empty (Name.str "n") nat Option.none)
                        (Name.str "motive") (expr_const (Name.str "Type") List.empty) Option.none)
                    (Name.str "d") nat Option.none)
                (Name.str "c") nat Option.none)
            (Name.str "b") nat Option.none)
        (Name.str "a") nat Option.none

/// A term is equal to itself even when it is an abbreviation application whose
/// reduction is stuck on a neutral. Reflexivity must not depend on reducing.
#[test]
def an_abbrev_is_equal_to_itself : IO Bool :=
    equal the_env ctx_n below_of_motive below_of_motive

/// The arena's second comparison: `Nat.below motive (Nat.succ n)` against
/// `PProd (motive n) (Nat.below motive n)`.
///
/// These are the SAME term: unfolding the first by its recursor gives the second,
/// since `Nat.below`'s successor rule discards its own `ih` and returns
/// `PProd (motive n) ih` with `ih : Nat.below motive n`. This is the exact pair
/// `Init`'s `Nat.brecOn` compares at its successor minor, and the one the kernel
/// currently answers NO to.
///
/// Both sides mention the abbreviation, one folded and one via a recursor whose
/// motive and minor mention it -- so passing this requires delta, iota and
/// conversion to agree about an abbreviation under binders, which is the whole
/// difficulty.
/// The arena's second comparison, and it PASSES. It was recorded as a known
/// failure while the fixture's minor was wrong: `below_body` had the motive at
/// `var 1` where `Init` has `(app (var 3) (var 1))`, so the unfolded side named
/// the wrong variable and the comparison failed for a reason that had nothing to
/// do with the kernel. Worth keeping precisely because a fixture bug is
/// indistinguishable from a kernel bug at this distance.
/// KNOWN FAILURE. The fixture's `Nat.below` now uses the level `Init` uses for the
/// inner `Nat.rec` (`succ (max 1 u)`), and with that it fails exactly as `Init`'s
/// declaration 52 does -- which is the point. A fixture that passes where the
/// arena fails is testing something else, and this one did for several commits.
///
/// Promote to `#[test]` when declaration 52 is accepted; that is the acceptance
/// criterion.
def below_at_a_successor_is_the_product : Bool :=
    ConvResult.is_yes (is_def_eq the_env ctx_motive_n Fuel.default
        (expr_app (expr_app (expr_const nm_below lu) motive_var)
            (expr_app (expr_const nm_succ lu) (expr_var 0i64)))
        below_prod_at_var)

/// `PProd (motive x0) (Nat.below motive x0)`, the unfolded form of the above.
pub def below_prod_at_var : Expr :=
    Expr.mk_apps (expr_const (Name.str "PProd") (List.cons u_ below_lmax))
        (List.cons (expr_app motive_var (expr_var 0i64))
            (List.cons (expr_app (expr_app (expr_const nm_below lu) motive_var) (expr_var 0i64))
                List.empty))

/// `Level.is_equiv_list` on a list against ITSELF, and against a rebuilt copy.
///
/// Pinned separately because `decide_const` uses it to decide whether two
/// references to the same constant agree: a level list that does not compare
/// equal to an identical one makes every application at a nontrivial universe
/// unequal, and the failure looks like a term problem rather than a level one.
#[test]
def a_level_list_equals_itself : Bool :=
    Level.is_equiv_list below_punit_levels below_punit_levels

/// The same list rebuilt from the same pieces, as `decode` would produce it.
#[test]
def a_level_list_equals_its_rebuild : Bool :=
    Level.is_equiv_list below_punit_levels
        (List.cons (level_max (level_succ level_zero) u_) List.empty)

/// And a different list does NOT, or the two tests above would pass on a
/// comparison that always says yes.
#[test]
def different_level_lists_differ : Bool :=
    Bool.not (Level.is_equiv_list below_punit_levels (List.cons u_ List.empty))

/// `[max 1 u]`, the universe `PUnit` is instantiated at throughout `Nat.below`.
pub def below_punit_levels : List Level :=
    List.cons (level_max (level_succ level_zero) u_) List.empty

/// A universe parameter that is NOT first in its declaration still gets
/// substituted. This is the bug `Level.lookup_subst` carried: it threaded a
/// duplicate `levels` list and passed that to the recursion, so the walk found
/// parameter 0 and silently failed on every later one, leaving the parameter
/// NAME in place. A term mentioning `{u v}` at `v` therefore kept `v` after
/// instantiation, which made two occurrences of the same constant disagree on
/// their level list and turned definitionally-equal terms into a mismatch.
#[test]
def a_second_universe_parameter_is_substituted : Bool :=
    Level.is_equiv
        (Level.subst_params (List.cons (Name.str "u") (List.cons (Name.str "v") List.empty))
            (List.cons level_zero (List.cons (level_succ level_zero) List.empty))
            (level_param "v"))
        (level_succ level_zero)

/// The same substitution, with the FIRST parameter -- which always worked, so the
/// case above is what distinguishes a fixed walk from a broken one.
#[test]
def a_first_universe_parameter_is_substituted : Bool :=
    Level.is_equiv
        (Level.subst_params (List.cons (Name.str "u") (List.cons (Name.str "v") List.empty))
            (List.cons level_zero (List.cons (level_succ level_zero) List.empty))
            (level_param "u"))
        level_zero

// ─── Level normalization: the identities the differential found ──────
//
// Each case below is a pair Lean's own `Level.isEquiv` says is EQUAL and our
// `Level.is_equiv` used to say was not. They came out of the generated corpus in
// `lean/GenDiff.lean` (`(level a b yes|no ...)` lines), checked by
// `src/kernel/level_diff.mo`; that run went from 20 disagreements to 2 when these
// identities were added, so each one below is load-bearing rather than decorative.

// Every case below is MEASURED from Lean's `Level.normalize` (see
// `imax_by_rank`), not derived from a formula. Two of them refute the textbook
// identities, and each of those was wrong in this kernel first -- in the direction
// that makes unequal levels compare EQUAL, i.e. accepts a false proof.

/// `max a 0` is `a`.
#[test]
def max_with_zero : Bool :=
    Level.is_equiv (level_max u_ level_zero) u_

/// `max (succ a) (succ b)` is `succ (max a b)`, which collapses `max (n+1) n`.
#[test]
def max_of_two_successors : Bool :=
    Level.is_equiv
        (level_max (level_succ level_zero) (level_succ (level_succ level_zero)))
        (level_succ (level_succ level_zero))

/// `imax 1 b` is `b`.
#[test]
def imax_one_is_the_other_argument : Bool :=
    Level.is_equiv (level_imax (level_succ level_zero) u_) u_

/// `imax a (succ b)` is `max a (succ b)` -- a plain `max`, with NO `succ` pushed
/// outside. The textbook `succ (max a b)` is one `succ` too low, and this test
/// fails if it comes back.
#[test]
def imax_of_a_successor_on_the_right : Bool :=
    Level.is_equiv
        (level_imax u_ (level_succ (level_param "v")))
        (level_max u_ (level_succ (level_param "v")))

/// `imax 2 (succ 0)` is `2`: the `max` rule applies because `b` is a successor.
#[test]
def imax_two_of_a_successor : Bool :=
    Level.is_equiv
        (level_imax (level_succ (level_succ level_zero)) (level_succ level_zero))
        (level_succ (level_succ level_zero))

/// `imax 3 (succ (succ 0))` is `3`.
#[test]
def imax_three_of_two_successors : Bool :=
    Level.is_equiv
        (level_imax (level_succ (level_succ (level_succ level_zero)))
            (level_succ (level_succ level_zero)))
        (level_succ (level_succ (level_succ level_zero)))

/// `imax (succ a) b = max a b` holds only for `a = 0`. For `a > 1` with a
/// non-`succ` `b`, Lean leaves the `imax` alone -- so `imax 2 v` and `succ 0` are
/// NOT equal, and a normalizer that lowers them by one `succ` says they are.
#[test]
def imax_two_of_a_parameter_is_not_one : Bool :=
    Bool.not (Level.is_equiv
        (level_imax (level_succ (level_succ level_zero)) u_)
        (level_succ level_zero))

/// `imax` must not collapse to `max`: `imax u 0` is `0`, so `max u (imax u 0)` and
/// `u` differ.
#[test]
def imax_with_zero_is_zero_not_the_other_argument : Bool :=
    Bool.not (Level.is_equiv (level_imax u_ level_zero) u_)

/// ...and it really is `0`.
#[test]
def imax_with_zero_is_zero : Bool :=
    Level.is_equiv (level_imax u_ level_zero) level_zero

// ─── The stuck-versus-no distinction ─────────────────────────────────

/// A comparison whose reduction runs out of budget must be `STUCK`, never `NO`.
/// This is the bug that made the arena reject: `conv_stuck` was funnelled through
/// a `Sort <= Sort` check that answered `conv_no` for everything that was not a
/// pair of sorts, so "unknown" was reported as "wrong".
///
/// The budget is the lever: one step cannot unfold an abbreviation, so `whnf`
/// gives up and conversion must say so rather than invent a verdict.
#[test]
def out_of_fuel_is_not_a_mismatch : Bool :=
    match is_def_eq the_env ctx_motive_n (Fuel.of_steps 1i64) below_of_motive below_unfolded {
        ConvResult.conv_stuck => true,
        _ => false,
    }

/// Cumulativity must not turn that `stuck` into a `no` either. `is_cumul` is the
/// entry point `check` uses, so it is the one the arena exercised.
#[test]
def cumulativity_keeps_a_stuck_answer : Bool :=
    match is_cumul the_env ctx_motive_n (Fuel.of_steps 1i64) below_of_motive below_unfolded {
        ConvResult.conv_stuck => true,
        _ => false,
    }

/// `x0` and `Nat.zero` are NOT definitionally equal, and that must be a definite
/// `NO` at a full budget -- the distinction above must not make everything
/// `stuck`.
#[test]
def a_variable_differs_from_a_constructor : Bool :=
    ConvResult.is_no (is_def_eq the_env ctx_n Fuel.default (expr_var 0i64) zero)

/// `Sort 0 <= Sort 1` holds; `Sort 1 <= Sort 0` does not. Pinning both because
/// the ladder is consulted for every `conv_stuck`, so it has to be right in both
/// directions.
#[test]
def the_sort_ladder_goes_one_way : Bool :=
    ConvResult.is_yes (is_cumul the_env LocalContext.empty Fuel.default
        (expr_sort level_zero) (expr_sort (level_succ level_zero)))
    && ConvResult.is_no (is_cumul the_env LocalContext.empty Fuel.default
        (expr_sort (level_succ level_zero)) (expr_sort level_zero))

// ─── Genuine mismatches ──────────────────────────────────────────────

/// `x0` is not `Nat.zero`, and that must be a definite `NO` once both are
/// normal forms -- the case the `stuck`/`no` distinction must not swallow.
#[test]
def a_variable_is_not_a_constructor : Bool :=
    ConvResult.is_no (is_def_eq the_env ctx_n Fuel.default (expr_var 0i64) zero)

/// Two distinct variables are not equal.
#[test]
def distinct_variables_differ : Bool :=
    ConvResult.is_no (is_def_eq the_env
        (LocalContext.extend ctx_n (Name.str "m") nat Option.none) Fuel.default
        (expr_var 0i64) (expr_var 1i64))

// ─── beta, under binders ─────────────────────────────────────────────

/// `(fun _ : Nat => Sort u) x0` is `Sort u`. Beta under a neutral argument is
/// what every rule body in a recursor relies on.
#[test]
def beta_through_a_neutral : IO Bool :=
    equal the_env ctx_n
        (expr_app (expr_lam (Name.str "t") BinderInfo.binder_default nat (expr_sort u_))
            (expr_var 0i64))
        (expr_sort u_)

/// Beta must not unfold anything: applying a lambda whose body mentions the
/// abbreviation FOLDED yields the same term with the abbreviation still folded.
///
/// Both sides are CLOSED. An earlier version of this test wrote the expected side
/// with hand-picked indices, which meant the two sides were read in different
/// scopes and disagreed for a reason that had nothing to do with the kernel --
/// the same de Bruijn hazard this whole exercise is about, so it is not repeated.
#[test]
def beta_keeps_the_abbreviation_folded : IO Bool :=
    equal the_env LocalContext.empty
        (expr_app
            (expr_lam (Name.str "t") BinderInfo.binder_default nat closed_folded)
            (expr_const (Name.add_str nm_nat "zero") List.empty))
        closed_folded_at_zero

/// `PProd (Sort 0) (Nat.below (fun _ => Sort 0) x0)`, closed apart from `x0`.
pub def closed_folded : Expr :=
    Expr.mk_apps (expr_const (Name.str "PProd") (List.cons level_zero below_lmax))
        (List.cons (expr_sort level_zero)
            (List.cons (expr_app (expr_app below_bare closed_motive) (expr_var 0i64))
                List.empty))

/// The same at `Nat.zero`.
pub def closed_folded_at_zero : Expr :=
    Expr.mk_apps (expr_const (Name.str "PProd") (List.cons level_zero below_lmax))
        (List.cons (expr_sort level_zero)
            (List.cons (expr_app (expr_app below_bare closed_motive)
                (expr_const (Name.add_str nm_nat "zero") List.empty))
                List.empty))

/// `fun _ : Nat => Sort 0`.
pub def closed_motive : Expr :=
    expr_lam (Name.str "t") BinderInfo.binder_default nat (expr_sort level_zero)
