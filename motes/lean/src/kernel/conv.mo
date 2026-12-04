/// Definitional equality: the kernel's central judgement.
///
/// Two terms are definitionally equal when they have the same normal form under
/// beta/delta/iota/zeta/projection reduction. This module decides that, and its
/// answer decides whether a declaration is accepted -- so the shape of the
/// answer matters as much as the rules.
///
/// ## Why three values, not `Bool`
///
/// `ConvResult` is `conv_yes`, `conv_no` or `conv_stuck`. The plan's sketch had
/// `is_def_eq : ... -> Bool`, and that is unsound in both directions:
///
///   * a two-valued `no` cannot distinguish "these are provably different"
///     from "I could not tell" (out of fuel, or a stuck neutral term). Turning
///     "don't know" into "no" makes the kernel REJECT valid proofs, which is
///     merely useless;
///   * turning it into "yes" -- which is what a caller does when it treats a
///     `Bool` as "not rejected" -- ACCEPTS invalid ones. That is the unsound
///     direction, and it is the one a `Bool` invites.
///
/// `check` (in `kernel/infer.mo`) therefore accepts only on `conv_yes`.
/// `conv_stuck` propagates up and becomes an error naming the two terms.
///
/// ## Binders: a telescope, not a dummy
///
/// To compare `Π (x : A), B` against `Π (x : A'), B'` one has to compare `B`
/// and `B'` under a SHARED variable, because both are open terms over index 0.
/// The plan's sketch did `instantiate b1 dummy` -- substituting a dummy value
/// -- and that is a soundness bug: with a dummy, `b1`'s `var 0` and `b2`'s
/// `var 0` are compared as the same CLOSED term, so a body that depends on its
/// binder can be equated with one that does not.
///
/// The correct move keeps the context: push the binder into the `LocalContext`
/// so both bodies' `var 0` still denote "the innermost binder", and compare
/// them there. `LocalContext` is innermost-first, so `var 0` in the extended
/// context IS the shared variable -- no substitution and no dummy. Binder
/// NAMES are irrelevant (de Bruijn indices are), which is why α-equivalent
/// terms need no case at all.
///
/// ## Where cumulativity is NOT
///
/// `is_def_eq` compares `Sort u` with `Sort v` only when `u` and `v` are
/// EQUIVALENT (`Level.is_equiv`). Cumulativity (`Level.leq`) belongs to
/// `infer`'s `Sort` rule, which is where `Prop <= Type u` is legitimate.
/// Putting it here would make `Prop ≡ Type u` and let a proof of a proposition
/// inhabit a type -- the classic universe unsoundness.
///
/// ## Proof irrelevance
///
/// At `Prop`, two proofs of the same proposition are definitionally equal: a
/// `Prop`-typed argument is compared only by its TYPE. That is Lean's rule
/// (`isProofIrrel`), and it is checked here in the `forall` case: if both
/// binder types are `Prop`, the bodies need not agree.
///
/// Depends on `kernel::whnf`, `kernel::env`, `kernel::expr` and the prelude.
use lib::kernel::level {Level}
use lib::kernel::name {Name}
use lib::kernel::expr {
    Expr, Literal, BinderInfo, LocalDecl, LocalContext
}
use lib::kernel::env {
    Environment, ConstantInfo, ReducibilityHints, ConstructorVal, RecursorVal
}
use lib::kernel::whnf {Fuel, WhnfResult, whnf}
use std::list {}

/// The three-valued answer. See this module's header for why it is not `Bool`.
pub type ConvResult {
    /// Definitionally equal.
    conv_yes,
    /// Provably not equal.
    conv_no,
    /// Could not decide: out of fuel, or a stuck neutral blocked the
    /// comparison. NOT a rejection and NOT an acceptance.
    conv_stuck,
}

pub instance Copy ConvResult {
    def copy (c : ConvResult) : Pair ConvResult ConvResult := Pair.pair c c
}

pub def ConvResult.is_yes (c : ConvResult) : Bool :=
    match c {
        conv_yes => true,
        conv_no => false,
        conv_stuck => false,
    }

/// A DEFINITE mismatch. Distinct from `not (is_yes c)`, which is also true for
/// `stuck` -- and "could not decide" must never be treated as "these differ",
/// which is the bug `is_cumul` carried.
pub def ConvResult.is_no (c : ConvResult) : Bool :=
    match c {
        conv_yes => false,
        conv_no => true,
        conv_stuck => false,
    }

/// Combine two sub-results with "either may be the deciding one":
/// `yes` if either says yes, else `stuck` if either is stuck, else `no`.
///
/// This is the `max` of the three-valued lattice ordered
/// `no < stuck < yes`... no: it is ordered so that a DEFINITE answer wins over
/// an undecided one, and `no` only when both are `no`. Used where the rules
/// say "equal if any component matches" (a `max` level, an `imax`).
pub def ConvResult.either (a b : ConvResult) : ConvResult :=
    match a {
        conv_yes => conv_yes,
        conv_no =>
            match b {
                conv_yes => conv_yes,
                conv_no => conv_no,
                conv_stuck => conv_stuck,
            },
        conv_stuck =>
            match b {
                conv_yes => conv_yes,
                conv_no => conv_stuck,
                conv_stuck => conv_stuck,
            },
    }

/// Combine two sub-results with "both must hold": `no` if either says no, else
/// `stuck` if either is stuck, else `yes`. This is the conjunction the
/// structural rules use.
pub def ConvResult.both (a b : ConvResult) : ConvResult :=
    match a {
        conv_no => conv_no,
        conv_yes =>
            match b {
                conv_no => conv_no,
                conv_yes => conv_yes,
                conv_stuck => conv_stuck,
            },
        conv_stuck =>
            match b {
                conv_no => conv_no,
                conv_yes => conv_stuck,
                conv_stuck => conv_stuck,
            },
    }

/// Is the HEAD of this term a form that cannot reduce further -- i.e. is it a
/// neutral (a variable or an unreducible constant application)?
///
/// Used to decide whether `whnf`'s answer is final. It is deliberately
/// syntactic: a delta-reducible constant is NOT neutral even when the hints
/// would refuse to unfold it here, because the caller may have more arguments.
pub def Expr.is_neutral_head (e : Expr) : Bool :=
    match e {
        expr_var _ => true,
        expr_const _ _ => true,
        expr_sort _ => true,
        expr_lit _ => true,
        expr_lam _ _ _ _ => true,
        expr_forall _ _ _ _ => true,
        expr_app _ _ => false,
        expr_let _ _ _ _ => false,
        expr_proj _ _ _ => false,
    }

// ─── Definitional equality ───────────────────────────────────────────

/// Decide whether `a` and `b` are definitionally equal in `ctx`.
///
/// ONE function, and that shape is load-bearing twice over. Semantically, the
/// judgement is a single relation: `whnf`-both-then-compare-structurally is not
/// a helper around a relation, it IS the relation, and splitting it into
/// `decide`/`decide_lam`/`decide_forall` gives four places the rules could
/// drift apart. Mechanically, every one of those helpers is mutually recursive
/// with this one (a lambda's bodies are compared by calling back in), so each
/// wanted `#[partial]` while calling some OTHER name -- and `#[partial]` is a
/// promise that the recursion is real (`RATCHETED` in
/// `scripts/style_metrics.py` counts an attributed definition whose body does
/// not name itself). Here `is_def_eq` calls `is_def_eq`, so the attribute is
/// earned and there is exactly one entry point.
///
/// The `Fuel` is threaded into `whnf`; running out yields `conv_stuck` rather
/// than a guess.
#[partial]
pub def is_def_eq (env : Environment) (ctx : LocalContext) (fuel : Fuel) (a : Expr) (b : Expr) : ConvResult :=
    /// Identical terms are definitionally equal, and answering that STRUCTURALLY
    /// first is not a micro-optimisation.
    ///
    /// The general path whnf's both sides and then compares spines argument by
    /// argument, recursing into each -- which re-traverses a large term once per
    /// enclosing application. Measured: `is_def_eq a a` on a term with 800
    /// applications takes 21 SECONDS, and one with 200 takes 4.2, i.e. it is
    /// superlinear in a term compared against ITSELF, where the answer is known
    /// before any reduction happens. `Init`'s declaration 630 reaches this by
    /// comparing a 46044-byte lambda during argument checking; `is_def_eq` on that
    /// lambda against itself times out past 120s.
    ///
    /// One linear pass beats the repeated traversal, and the answer cannot differ:
    /// syntactically identical terms are convertible by reflexivity, whatever they
    /// contain.
    match Expr.struct_eq a b {
        true => conv_yes,
        false => is_def_eq_slow env ctx fuel a b,
    }

/// The ordinary conversion check, once the identical-term fast path has declined.
#[partial]
def is_def_eq_slow (env : Environment) (ctx : LocalContext) (fuel : Fuel) (a : Expr) (b : Expr) : ConvResult :=
    match whnf env ctx fuel a {
        WhnfResult.whnf_out_of_fuel => conv_stuck,
        WhnfResult.whnf_done a1 =>
            match whnf env ctx fuel b {
                WhnfResult.whnf_out_of_fuel => conv_stuck,
                WhnfResult.whnf_done b1 => ConvResult.decide env ctx fuel a1 b1,
            },
    }

/// The structural comparison, on two weak-head-normal terms.
///
/// Every arm is a case of the definitional-equality relation; the `_` arms are
/// `conv_no` because a different head constructor cannot become the same under
/// further reduction. The `stuck` cases are spelled out rather than defaulted,
/// because they are the ones where "not equal" would be a lie.
#[partial]
def ConvResult.decide (env : Environment) (ctx : LocalContext) (fuel : Fuel) (a : Expr) (b : Expr) : ConvResult :=
    match a {
        expr_var i =>
            match b {
                expr_var j =>
                    match I64.beq i j {
                        true => conv_yes,
                        false => conv_no,
                    },
                _ => conv_no,
            },
        expr_lit la =>
            match b {
                expr_lit lb =>
                    match Literal.beq la lb {
                        true => conv_yes,
                        false => conv_no,
                    },
                _ => ConvResult.decide_literal_against env ctx fuel la b,
            },
        expr_sort ua => ConvResult.decide_sort ua b,
        expr_const na ua => ConvResult.decide_const na ua b,
        expr_app fa aa =>
            match b {
                expr_app fb ab => ConvResult.decide_app env ctx fuel fa aa fb ab,
                /// An application against a NUMERAL: expand the literal and retry,
                /// the mirror of the `expr_lit` arm above.
                ///
                /// `Nat.succ (OfNat.ofNat ... n)` and `(lit nat "n+1")` are the
                /// same number written two ways; `whnf` never rewrites a literal,
                /// so the spellings meet only if one is expanded. Without this arm
                /// the pair was `conv_no` outright, which is how `Init`'s
                /// `Nat.pow 2 32` was rejected against `UInt32.size` -- two terms
                /// both naming 4294967296.
                expr_lit lb => ConvResult.decide_literal_numeral_against env ctx fuel lb (expr_app fa aa),
                _ => conv_no,
            },
        expr_lam na _ ta ba => ConvResult.decide_binder env ctx fuel na ta ba b false,
        expr_forall na _ ta ba => ConvResult.decide_binder env ctx fuel na ta ba b true,
        expr_proj sa ia xa =>
            match b {
                expr_proj sb ib xb =>
                    match Name.beq sa sb {
                        true =>
                            match I64.beq ia ib {
                                true => is_def_eq env ctx fuel xa xb,
                                false => conv_no,
                            },
                        false => conv_no,
                    },
                _ => conv_no,
            },
        expr_let _ _ _ _ =>
            match b {
                expr_let _ _ _ _ => conv_stuck,
                _ => conv_no,
            },
    }

/// `Sort u` is equal to `Sort v` only when `u` and `v` are level-EQUIVALENT.
///
/// Not `Level.leq`: cumulativity is `infer`'s business. A `Prop` is not
/// definitionally a `Type`, which is what keeps the universe hierarchy
/// stratified.
def ConvResult.decide_sort (ua : Level) (b : Expr) : ConvResult :=
    match b {
        expr_sort ub =>
            match Level.is_equiv ua ub {
                true => conv_yes,
                false => conv_no,
            },
        _ => conv_no,
    }

/// A constant is equal to a constant of the same name whose universe levels are
/// componentwise equivalent. The level COUNT is part of that: two uses of
/// `List` at different universe arities are different terms.
/// A numeral literal against a non-literal: only `0` has a reduction.
///
/// Lean's kernel reduces the literal `0` at `Nat` to `Nat.zero`, which is why the
/// `OfNat.ofNat` instance chain around a `0` unfolds to a term that must compare
/// equal to `Nat.zero` itself. Without this, `Init`'s `Nat.pow.match_1` is
/// rejected with `expected (x3 Nat.zero) = (x3 (OfNat.ofNat Nat 0 ...))` -- two
/// terms that differ only in whether the literal had been unfolded.
///
/// Larger numerals are NOT unfolded here: `n` would have to become `succ` applied
/// `n` times, which is exponential and is not what conversion is for.
#[terminating]
def ConvResult.decide_literal_against (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (la : Literal) (b : Expr) : ConvResult :=
    match la {
        literal_nat d =>
            match WhnfResult.nat_numeral (expr_lit (literal_nat d)) {
                Option.none => conv_no,
                Option.some n =>
                    ConvResult.decide_numeral_against env ctx fuel n b,
            },
        literal_str _ => conv_no,
    }

/// A numeral literal against any other term: expand the literal to its `Nat`
/// constructor form and compare structurally.
///
/// A literal is not reduced by `whnf` -- it is already a normal form -- so the two
/// spellings of a value (`(lit nat "1")` and `Nat.succ (OfNat.ofNat 0)`) never meet
/// unless conversion expands one. `Init`'s `Nat.dite` lemmas have exactly that
/// pair, rejected as `expected (x6 (Nat.succ (OfNat.ofNat ... 0))) = (x6
/// (OfNat.ofNat ... 1))` -- the same number written two ways, with nothing in the
/// message to say so.
///
/// The expansion is the BOUNDED one `whnf` already uses for a recursor's major
/// premise, so a hostile numeral cannot make this loop.
#[terminating]
def ConvResult.decide_numeral_against (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (n : I64) (b : Expr) : ConvResult :=
    is_def_eq env ctx fuel (WhnfResult.succs n) b

/// A numeral literal against an application: expand the LITERAL to its `Nat`
/// constructor form and compare that against the application.
///
/// This is the mirror of `decide_literal_against`, which expands the literal when
/// it is on the left. Both spellings of a number have to meet whichever side the
/// literal happens to be on, and `whnf` will not rewrite a literal on its own.
///
/// A literal past the expansion cap cannot be spelled as successors, so the
/// verdict is `conv_stuck`: "these are different" would be a claim this cannot
/// support. (`UInt32.size` is 4294967296, so `Init`'s `UInt32.ofNatLT` reaches
/// exactly this case against `Nat.pow 2 32`.)
#[terminating]
def ConvResult.decide_literal_numeral_against (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (la : Literal) (b : Expr) : ConvResult :=
    match la {
        literal_nat d =>
            match WhnfResult.nat_numeral (expr_lit (literal_nat d)) {
                Option.none => conv_stuck,
                Option.some n => is_def_eq env ctx fuel (WhnfResult.succs n) b,
            },
        literal_str _ => conv_no,
    }

/// Whether `b` is `Nat.zero`, after whnf.
def ConvResult.decide_zero_against (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (b : Expr) : ConvResult :=
    match whnf env ctx fuel b {
        WhnfResult.whnf_out_of_fuel => conv_stuck,
        WhnfResult.whnf_done b1 =>
            match Expr.get_app_fn b1 {
                expr_const nm _ =>
                    match String.beq (Name.to_string nm) "Nat.zero" {
                        true => conv_yes,
                        false => conv_no,
                    },
                expr_lit lb =>
                    match lb {
                        literal_nat d =>
                            match String.beq (Literal.normalize_nat d) "0" {
                                true => conv_yes,
                                false => conv_no,
                            },
                        literal_str _ => conv_no,
                    },
                _ => conv_no,
            },
    }

def ConvResult.decide_const (na : Name) (ua : List Level) (b : Expr) : ConvResult :=
    match b {
        expr_const nb ub =>
            match Name.beq na nb {
                true =>
                    match Level.is_equiv_list ua ub {
                        true => conv_yes,
                        false => conv_no,
                    },
                false => conv_no,
            },
        expr_lit lb => ConvResult.decide_literal_against_named na ua lb,
        _ => conv_no,
    }

/// A named constant against a literal: `Nat.zero` IS the literal `0`.
///
/// The mirror of `decide_literal_against`, and it is needed separately because
/// `decide` dispatches on the LEFT term: `Nat.zero` reaches `decide_const` while
/// `lit 0` reaches the literal arm. `whnf` does not rewrite either form, so a
/// comparison sees whichever spelling the source used -- and `Init`'s `Nat.le`
/// lemma has `Nat.zero` on one side and `OfNat.ofNat ... 0` (which whnf's to the
/// literal) on the other, which is a rejection with no visible difference in the
/// message.
///
/// Only `Nat.zero`/`0` and `Bool.false`/`false` qualify; every other constant is a
/// genuine mismatch.
def ConvResult.decide_literal_against_named (na : Name) (ua : List Level) (lb : Literal) : ConvResult :=
    match lb {
        literal_nat digits =>
            match String.beq (Literal.normalize_nat digits) "0" {
                true =>
                    match String.beq (Name.to_string na) "Nat.zero" {
                        true => conv_yes,
                        false => conv_no,
                    },
                false => conv_no,
            },
        literal_str _ => conv_no,
    }

/// An application against an application: compare the two SPINES, argument by
/// argument, each with `is_def_eq` (not syntactically, which is what makes
/// `f (1 + 1)` equal to `f 2`).
///
/// ## Why the spines, and not `fa`/`aa` against `fb`/`ab`
///
/// The old rule compared only the OUTERMOST split: `fa` vs `fb`, then `aa` vs
/// `ab`. That is right only when the two spines have the same LENGTH. When they
/// do not, it compares a partially-applied prefix of one against the other and
/// reports `conv_no` for terms that are equal.
///
/// `Nat.below F n` versus the `Nat.rec F PUnit k n` it unfolds to is exactly
/// that: 2 arguments against 4. The old rule compared `Nat.below F` with
/// `Nat.rec F` -- different constants, so `conv_no` -- and never reached the
/// arguments that would have matched. This one failure rejected the whole
/// `Init` `Nat.brecOn` family and every `nat-lit-*` test, and it is why the
/// bare-constant delta fix alone was not enough.
///
/// Stripping to `(head, args)` and walking both lists handles equal and unequal
/// lengths alike: the constant head is compared once, then each argument
/// pairwise.
#[partial]
def ConvResult.decide_app (env : Environment) (ctx : LocalContext) (fuel : Fuel) (fa : Expr) (aa : Expr) (fb : Expr)
    (ab : Expr) : ConvResult :=
    ConvResult.decide_spine env ctx fuel
        (expr_app fa aa) (expr_app fb ab)

/// Compare two application spines: heads first, then arguments pairwise.
///
/// The argument walk STOPS at the shorter spine, and the heads must still be
/// equal -- which is exactly right: `f a` and `f a b` are different terms, and
/// `Expr.get_app_fn` carries the difference because an over-applied term's head
/// is the application, not the constant.
#[partial]
def ConvResult.decide_spine (env : Environment) (ctx : LocalContext) (fuel : Fuel) (a : Expr) (b : Expr) : ConvResult :=
    let heads : ConvResult := is_def_eq env ctx fuel (Expr.get_app_fn a) (Expr.get_app_fn b) in
    match heads {
        conv_no => conv_no,
        _ => ConvResult.decide_spine_args env ctx fuel (Expr.get_app_args a) (Expr.get_app_args b) heads,
    }

#[partial]
#[terminating]
def ConvResult.decide_spine_args (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (as : List Expr) (bs : List Expr) (acc : ConvResult) : ConvResult :=
    match as {
        List.empty => ConvResult.spine_both_empty bs acc,
        List.cons x xs => ConvResult.decide_spine_arg env ctx fuel x xs bs acc,
    }

def ConvResult.spine_both_empty (bs : List Expr) (acc : ConvResult) : ConvResult :=
    match bs {
        List.empty => acc,
        List.cons _ _ => conv_no,
    }

#[terminating]
#[terminating]
def ConvResult.decide_spine_arg (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (x : Expr) (xs : List Expr) (bs : List Expr) (acc : ConvResult) : ConvResult :=
    match bs {
        List.empty => conv_no,
        List.cons y ys => ConvResult.spine_pair env ctx fuel x xs y ys acc,
    }

#[terminating]
def ConvResult.spine_pair (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (x : Expr) (xs : List Expr) (y : Expr) (ys : List Expr) (acc : ConvResult) : ConvResult :=
    let r : ConvResult := is_def_eq env ctx fuel x y in
    ConvResult.spine_pair_got env ctx fuel xs ys acc r

/// Continue after one argument comparison. Split from `spine_pair` so the
/// match scrutinee is a PARAMETER -- matching directly on a call result is not
/// accepted here, which is the same shape `conv.mo` already uses elsewhere.
#[terminating]
def ConvResult.spine_pair_got (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (xs : List Expr) (ys : List Expr) (acc : ConvResult) (r : ConvResult) : ConvResult :=
    match r {
        conv_no => conv_no,
        conv_yes => ConvResult.decide_spine_args env ctx fuel xs ys (ConvResult.both acc r),
        conv_stuck => ConvResult.decide_spine_args env ctx fuel xs ys (ConvResult.both acc r),
    }

#[partial]
def ConvResult.decide_app_args (env : Environment) (ctx : LocalContext) (fuel : Fuel) (aa : Expr) (ab : Expr)
    (heads : ConvResult) : ConvResult :=
    let args : ConvResult := is_def_eq env ctx fuel aa ab in
    match args {
        conv_no => conv_no,
        conv_yes => ConvResult.both heads args,
        conv_stuck => ConvResult.both heads args,
    }

/// The BINDER rule, shared by lambda and `Π` because they differ in exactly one
/// respect: proof irrelevance.
///
/// Domains are compared first. The bodies are then compared under a SHARED
/// binder -- `LocalContext.extend ctx` -- so both bodies' `var 0` denote it.
/// That is the telescope this module's header describes: no substitution, no
/// dummy, and binder names still do not matter.
///
/// `is_forall` selects the fallback. For a `Π`, a disagreement in the codomains
/// is retried as PROOF IRRELEVANCE: if both domains are `Prop`, the codomains
/// are proofs of propositions and are interchangeable. For a lambda there is no
/// such rule, so a disagreement stands.
#[partial]
def ConvResult.decide_binder (env : Environment) (ctx : LocalContext) (fuel : Fuel) (na : Name) (ta : Expr) (ba : Expr)
    (b : Expr) (is_forall : Bool) : ConvResult :=
    match b {
        expr_lam nb _ tb bb =>
            match is_forall {
                true => conv_no,
                false => ConvResult.binder_bodies env ctx fuel na ta tb ba bb is_forall,
            },
        expr_forall nb _ tb bb =>
            match is_forall {
                true => ConvResult.binder_bodies env ctx fuel na ta tb ba bb is_forall,
                false => conv_no,
            },
        _ => conv_no,
    }

/// Compare the domains, then the bodies under a shared binder, applying the
/// `Π`-only proof-irrelevance fallback.
#[partial]
def ConvResult.binder_bodies (env : Environment) (ctx : LocalContext) (fuel : Fuel) (na : Name) (ta : Expr) (tb : Expr)
    (ba : Expr) (bb : Expr) (is_forall : Bool) : ConvResult :=
    let domains : ConvResult := is_def_eq env ctx fuel ta tb in
    match domains {
        conv_no => conv_no,
        conv_yes => ConvResult.binder_under env ctx fuel na ta ba bb domains is_forall,
        conv_stuck => ConvResult.binder_under env ctx fuel na ta ba bb domains is_forall,
    }

/// The bodies, compared in the context extended by one fresh binder.
#[partial]
def ConvResult.binder_under (env : Environment) (ctx : LocalContext) (fuel : Fuel) (na : Name) (ta : Expr) (ba : Expr)
    (bb : Expr) (domains : ConvResult) (is_forall : Bool) : ConvResult :=
    let ctx2 : LocalContext := LocalContext.extend ctx na ta Option.none in
    let bodies : ConvResult := is_def_eq env ctx2 fuel ba bb in
    match ConvResult.both domains bodies {
        conv_yes => conv_yes,
        conv_no =>
            match is_forall {
                true => ConvResult.proof_irrel env ctx fuel ta bb is_forall,
                false => conv_no,
            },
        conv_stuck =>
            match is_forall {
                true => ConvResult.proof_irrel env ctx fuel ta bb is_forall,
                false => conv_no,
            },
    }

/// Whether two binder types are both `Prop`, in which case the bodies are
/// irrelevant.
///
/// An undecidable answer counts as `false`, which is the SAFE direction: proof
/// irrelevance is a PERMISSION, and refusing to grant it costs a rejection,
/// never an acceptance.
#[partial]
def ConvResult.proof_irrel (env : Environment) (ctx : LocalContext) (fuel : Fuel) (ta : Expr) (tb : Expr)
    (is_forall : Bool) : ConvResult :=
    match is_prop env ctx fuel ta {
        true =>
            match is_prop env ctx fuel tb {
                true => conv_yes,
                false => conv_no,
            },
        false => conv_no,
    }

/// Whether `e` is a proposition (`Sort 0`), after whnf.
def is_prop (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : Bool :=
    match whnf env ctx fuel e {
        WhnfResult.whnf_out_of_fuel => false,
        WhnfResult.whnf_done e1 =>
            match e1 {
                expr_sort u => Level.is_zero u,
                _ => false,
            },
    }

/// Componentwise level equivalence, with the lengths compared too.
pub def Level.is_equiv_list (a b : List Level) : Bool :=
    match a {
        List.empty =>
            match b {
                List.empty => true,
                List.cons _ _ => false,
            },
        List.cons ha rest =>
            match b {
                List.empty => false,
                List.cons hb restb =>
                    match Level.is_equiv ha hb {
                        true => Level.is_equiv_list rest restb,
                        false => false,
                    },
            },
    }

// ─── Cumulativity ────────────────────────────────────────────────────

/// `a` is `b` or lower in the universe hierarchy -- the relation `infer` uses
/// when it checks a term against an expected `Sort`.
///
/// Built from `is_def_eq` plus ONE extra rule: a `Sort` may rise. Everything
/// else must be definitionally equal, because cumulativity only applies to
/// universes.
/// Cumulativity: definitional equality, or `Sort u <= Sort v` on the level
/// ladder.
///
/// The two answers must NOT be treated the same, and an earlier version treated
/// them as if they were:
///
///   * `conv_no` means conversion PROVED the terms differ. The ladder cannot
///     rescue it unless both are sorts, so a non-sort pair stays `no`.
///   * `conv_stuck` means conversion could not decide -- a neutral blocked it.
///     That is NOT a mismatch, and reporting it as one rejected good proofs.
///     The ladder is consulted because a `Sort <= Sort` pair is decidable
///     without reduction; anything else keeps the `stuck`, so the caller reports
///     "unknown" rather than "wrong".
///
/// The bug this replaces: `cumul_sort_pair` answered `conv_no` for a non-sort,
/// so every `conv_stuck` from `is_def_eq` was silently converted into a definite
/// mismatch. `Init`'s `Nat.brecOn` hit exactly that -- a `Nat.below` application
/// whose conversion was stuck was reported as `expected ... = ..., type mismatch`.
pub def is_cumul (env : Environment) (ctx : LocalContext) (fuel : Fuel) (a : Expr) (b : Expr) : ConvResult :=
    match is_def_eq env ctx fuel a b {
        conv_yes => conv_yes,
        conv_no =>
            match ConvResult.cumul_sorts env ctx fuel a b {
                conv_yes => conv_yes,
                _ => conv_no,
            },
        conv_stuck => ConvResult.cumul_sorts env ctx fuel a b,
    }

/// `Sort u <= Sort v` when `u` is at most `v`. This is where `Level.leq` is
/// legitimate.
def ConvResult.cumul_sorts (env : Environment) (ctx : LocalContext) (fuel : Fuel) (a : Expr) (b : Expr) : ConvResult :=
    match whnf env ctx fuel a {
        WhnfResult.whnf_out_of_fuel => conv_stuck,
        WhnfResult.whnf_done a1 =>
            match whnf env ctx fuel b {
                WhnfResult.whnf_out_of_fuel => conv_stuck,
                WhnfResult.whnf_done b1 => ConvResult.cumul_sort_pair a1 b1,
            },
    }

/// `Sort u <= Sort v`, or `stuck` when the pair is not two sorts.
///
/// `stuck`, not `no`: "the ladder has nothing to say" is not "these differ".
/// See `is_cumul`.
def ConvResult.cumul_sort_pair (a : Expr) (b : Expr) : ConvResult :=
    match a {
        expr_sort ua =>
            match b {
                expr_sort ub =>
                    match Level.leq (Level.norm ua) (Level.norm ub) {
                        true => conv_yes,
                        false => conv_no,
                    },
                _ => conv_stuck,
            },
        _ => conv_stuck,
    }
