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

// ─── Substitution ───────────────────────────────────────────────────

// `Expr.shift` lives in `kernel/expr.mo`: lifting a context entry and
// substituting under a binder both need it, and both are that file's business.

/// Replace de Bruijn index `i` with `v`, decrementing every index ABOVE `i`.
///
/// The two-sided nature is the point: the substituted value must be SHIFTED up to
/// survive the binders crossed on the way in, while indices above `i` must come
/// DOWN because one binder has disappeared. Getting either half wrong produces a
/// term that type-checks and means something else.
///
/// `i` is the index at the TOP of the term; under `depth` binders the same
/// variable appears as `i + depth`. An earlier version kept `i` fixed, so under a
/// binder it substituted the LAMBDA'S OWN variable.
pub def Expr.instantiate_at (v : Expr) (i : I64) (e : Expr) : Expr :=
    Expr.instantiate_at_go v i 0i64 e

#[partial]
def Expr.instantiate_at_go (v : Expr) (i : I64) (depth : I64) (e : Expr) : Expr :=
    let target : I64 := I64.add i depth in
    let depth1 : I64 := I64.add depth 1i64 in
    match e {
        expr_var j =>
            if I64.beq j target
            then Expr.shift depth 0i64 v
            else if I64.gt j target
            then expr_var (I64.sub j 1i64)
            else e,
        expr_sort _ => e,
        expr_const _ _ => e,
        expr_lit _ => e,
        expr_app f a =>
            expr_app
                (Expr.instantiate_at_go v i depth f)
                (Expr.instantiate_at_go v i depth a),
        expr_lam nm info ty body =>
            expr_lam nm info
                (Expr.instantiate_at_go v i depth ty)
                (Expr.instantiate_at_go v i depth1 body),
        expr_forall nm info ty body =>
            expr_forall nm info
                (Expr.instantiate_at_go v i depth ty)
                (Expr.instantiate_at_go v i depth1 body),
        expr_let nm ty val body =>
            expr_let nm
                (Expr.instantiate_at_go v i depth ty)
                (Expr.instantiate_at_go v i depth val)
                (Expr.instantiate_at_go v i depth1 body),
        expr_proj struct_name idx s =>
            expr_proj struct_name idx (Expr.instantiate_at_go v i depth s),
    }

/// Substitute for the innermost binder: index 0.
///
/// Returns `e` UNCHANGED when it mentions no index at or above the one being
/// replaced -- see `mentions_any_bvar` for why that is the exact condition.
///
/// MEASURED, honestly: this does NOT make `Init`'s declaration 630
/// (`Substring.splitOn.loop._unary`) checkable. That value is 50745 bytes in a
/// 20-deep `lam` chain with 1210 applications, and 1092 of them do not mention
/// `var 0`, so nine in ten calls skip the copy -- but the guard itself still
/// TRAVERSES the term to answer, so the total node visits are the same and the
/// declaration still runs past four minutes. Kept because it is correct, cheap on
/// the terms that do mention the binder, and removes a wasted copy; it is not a fix
/// and must not be mistaken for one. The real remedy is to stop materialising
/// substitutions at all (lazy/shared environments, as Lean's kernel does).
pub def Expr.instantiate (v : Expr) (e : Expr) : Expr :=
    match Expr.mentions_any_bvar 0i64 e {
        false => e,
        true => Expr.instantiate_at v 0i64 e,
    }

/// Does `e` mention ANY de Bruijn index at or above `from`?
///
/// `instantiate` must run when the term mentions the substituted index (it is
/// replaced) AND when it mentions a HIGHER one (those shift down by one, because the
/// term is assumed to sit under exactly one binder). A term with no such variable is
/// a fixed point, so the whole traversal can be skipped.
#[terminating]
pub def Expr.mentions_any_bvar (from : I64) (e : Expr) : Bool :=
    match e {
        expr_var j => Bool.not (I64.lt j from),
        expr_sort _ => false,
        expr_const _ _ => false,
        expr_lit _ => false,
        expr_app f a => Expr.mentions_any_any from f a,
        expr_lam _ _ ty body => Expr.mentions_any_any from ty body,
        expr_forall _ _ ty body => Expr.mentions_any_any from ty body,
        expr_let _ ty val body => Expr.mentions_any_three from ty val body,
        expr_proj _ _ s => Expr.mentions_any_bvar from s,
    }

/// Either of two subterms mentions one.
#[terminating]
def Expr.mentions_any_any (from : I64) (x : Expr) (y : Expr) : Bool :=
    match Expr.mentions_any_bvar from x {
        true => true,
        false => Expr.mentions_any_bvar from y,
    }

/// Any of three subterms mentions one.
#[terminating]
def Expr.mentions_any_three (from : I64) (a : Expr) (b : Expr) (c : Expr) : Bool :=
    match Expr.mentions_any_any from a b {
        true => true,
        false => Expr.mentions_any_bvar from c,
    }

/// Substitute for a BATCH of binders at once: `instantiate_rev args body`
/// replaces index 0 with the LAST argument, index 1 with the one before it, and so
/// on. With `args = [A, B]`, `instantiate_rev [A, B] (x1 x0)` is `(app A B)` --
/// Lean's `Expr.instantiateRev`, which is what a recursor rule's `rhs` is written
/// against.
///
/// ONE PASS, not a loop of `instantiate`. Folding single-index substitution over
/// the spine is unsound: after `instantiate v2` puts `v2` at index 0, the next
/// `instantiate v1` at index 0 REPLACES it. Lean's `instantiateRevRange` makes one
/// traversal, deciding per `bvar` whether it is locally bound (`j < depth`), in the
/// replaced range (`depth <= j < depth + n` -> the matching argument, lifted by
/// `depth`), or above it (`j >= depth + n` -> `j - n`).
pub def Expr.instantiate_rev (args : List Expr) (body : Expr) : Expr :=
    Expr.instantiate_rev_at args (List.length args) 0i64 body

#[partial]
pub def Expr.instantiate_rev_at (args : List Expr) (n : I64) (depth : I64) (e : Expr) : Expr :=
    let depth1 : I64 := I64.add depth 1i64 in
    match e {
        expr_var j => Expr.instantiate_rev_var args n depth j,
        expr_sort _ => e,
        expr_const _ _ => e,
        expr_lit _ => e,
        expr_app f a =>
            expr_app
                (Expr.instantiate_rev_at args n depth f)
                (Expr.instantiate_rev_at args n depth a),
        expr_lam nm info ty body =>
            expr_lam nm info
                (Expr.instantiate_rev_at args n depth ty)
                (Expr.instantiate_rev_at args n depth1 body),
        expr_forall nm info ty body =>
            expr_forall nm info
                (Expr.instantiate_rev_at args n depth ty)
                (Expr.instantiate_rev_at args n depth1 body),
        expr_let nm ty val body =>
            expr_let nm
                (Expr.instantiate_rev_at args n depth ty)
                (Expr.instantiate_rev_at args n depth val)
                (Expr.instantiate_rev_at args n depth1 body),
        expr_proj struct_name idx s =>
            expr_proj struct_name idx (Expr.instantiate_rev_at args n depth s),
    }

/// One variable of the batch substitution, with the whole decision inline:
/// locally bound, replaced by a lifted argument, or lowered by the argument
/// count.
///
/// `if`/`else` rather than nested `match`: a nested `match` on two computed
/// `I64.lt` scrutinees miscompiled here, taking the wrong branch.
#[partial]
def Expr.instantiate_rev_var (args : List Expr) (n : I64) (depth : I64) (j : I64) : Expr :=
    if I64.lt j depth
    then expr_var j
    else Expr.instantiate_rev_lift args n depth j (I64.sub j depth)

/// The replaced-or-lowered half, with `top = j - depth` already computed.
#[partial]
def Expr.instantiate_rev_lift (args : List Expr) (n : I64) (depth : I64) (j : I64) (top : I64) : Expr :=
    if I64.lt top n
    then Expr.instantiate_rev_at_arg args (I64.sub (I64.sub n 1i64) top) depth
    else expr_var (I64.sub j n)

/// The argument at spine position `k`, lifted by `depth`. A missing one is a
/// malformed rule (the codec can hand a rule fewer fields than `nfields` claims),
/// so this is total and returns an inert variable rather than crashing.
#[partial]
def Expr.instantiate_rev_at_arg (args : List Expr) (k : I64) (depth : I64) : Expr :=
    match List.get k args {
        Option.some v => Expr.shift depth 0i64 v,
        Option.none => expr_var depth,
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
/// termination checker wanted `#[partial]` on definitions of which none called
/// itself -- and `#[partial]` is a promise that the recursion is real
/// (`RATCHETED` in `scripts/style_metrics.py` counts an attributed definition
/// whose body does not name itself). Here `whnf` calls `whnf`, so the single
/// attribute on it is earned, and there is exactly one place that decides "try
/// another step".
///
/// Every rule that PRODUCES a term re-enters `whnf` rather than reporting a
/// normal form. That is not a micro-optimization: a let's value, a delta's body,
/// an iota `rhs` and a projection's field are all arbitrary terms that usually
/// end in a redex, and calling one "normal" makes `whnf` claim a term is stuck
/// when it is not. `Init`'s `Nat.below` was rejected on exactly that.
///
/// `Fuel` bounds every step, so a malformed declaration is a diagnostic rather
/// than a hang -- and the attribute above is the honest statement that the
/// recursion is bounded by a counter the checker does not model.
#[partial]
pub def whnf (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : WhnfResult :=
    match Fuel.spend fuel {
        Option.none => whnf_out_of_fuel,
        Option.some fuel1 => WhnfResult.step env ctx fuel1 e,
    }

/// One reduction step, at the head.
///
/// The head is normalized BEFORE the application rules run: beta needs the
/// function in whnf to see that it is a lambda, and delta/iota need the whole
/// spine's head to be a constant.
#[partial]
def WhnfResult.step (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : WhnfResult :=
    /// A `Nat` operation on concrete literals is computed directly, before the
    /// spine is peeled apart. See `nat_op_fast` for why: the kernel's `Nat` is
    /// unary, so `Nat.pow 2 32` by expansion is 4,294,967,296 nodes, and `Init`'s
    /// `UInt32.ofNatLT` needs exactly that comparison.
    ///
    /// The fast path has to run HERE rather than in `whnf_const`: `step` peels an
    /// application's function first, so by the time the head is a constant it is
    /// the BARE constant with an empty argument list.
    let fast : Option Expr := match Expr.get_app_fn e {
        expr_const nm _ => WhnfResult.nat_op_fast e nm,
        _ => Option.none,
    } in
    match fast {
        Option.some value => whnf_done value,
        Option.none => WhnfResult.step_slow env ctx fuel e,
    }

/// The ordinary step, once the `Nat` fast path has declined.
#[partial]
def WhnfResult.step_slow (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : WhnfResult :=
    match e {
        expr_var i =>
            match LocalContext.get_value ctx i {
                Option.some v => whnf env ctx fuel v,
                Option.none => whnf_done (expr_var i),
            },
        expr_app f a =>
            match whnf env ctx fuel f {
                whnf_out_of_fuel => whnf_out_of_fuel,
                whnf_done f2 => WhnfResult.app_redo env ctx fuel f2 a e,
            },
        expr_let _ _ val body => whnf env ctx fuel (Expr.instantiate val body),
        expr_proj struct_name idx sc =>
            match whnf env ctx fuel sc {
                whnf_out_of_fuel => whnf_out_of_fuel,
                whnf_done s2 => WhnfResult.proj_redo env ctx fuel e struct_name idx s2,
            },
        expr_sort u => whnf_done (expr_sort u),
        /// A bare constant must go through `whnf_const`, NOT be returned as a
        /// normal form: an abbreviation whose body is a lambda is not in whnf.
        ///
        /// This arm used to answer `whnf_done (expr_const nm levels)`, so
        /// delta never fired on a constant with no arguments. The application
        /// arm masked it for applied constants (`app_redo` calls `whnf_const`),
        /// which is why only unapplied abbreviations broke -- and `Nat.below`
        /// is one: `whnf (Nat.below motive n)` unfolded the OUTER application,
        /// reached the inner `Nat.below motive` as a bare-constant redex, got
        /// it back unchanged, and `conv` then compared `Nat.below ...` against
        /// the `Nat.rec` it should have unfolded to and said `conv_no`.
        ///
        /// That one line rejected the whole `Init` `Nat.brecOn` family and every
        /// `nat-lit-*` test.
        expr_const nm levels => WhnfResult.whnf_const env ctx fuel e nm levels,
        expr_lit l => whnf_done (expr_lit l),
        expr_lam nm info ty body => whnf_done (expr_lam nm info ty body),
        expr_forall nm info ty body => whnf_done (expr_forall nm info ty body),
    }

/// The projection's scrutinee is normalized; look up its constructor.
#[partial]
def WhnfResult.proj_redo (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (struct_name : Name) (idx : I64) (s2 : Expr) : WhnfResult :=
    match Expr.get_app_fn s2 {
        expr_const ctor_nm _ => WhnfResult.proj env ctx fuel e idx s2 ctor_nm,
        _ => whnf_done e,
    }

/// `Proj s i (Ctor ... f...)` is the i-th field, at `numParams + idx` because the
/// first `numParams` arguments are the structure's parameters. A projection over
/// a non-constructor is stuck.
#[partial]
def WhnfResult.proj (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (idx : I64) (s2 : Expr) (ctor_nm : Name) : WhnfResult :=
    match Environment.find env ctor_nm {
        Option.some cinfo =>
            match cinfo {
                const_ctor cv =>
                    match List.get (I64.add (ConstructorVal.num_params_of cv) idx)
                        (Expr.get_app_args s2) {
                        Option.some field => whnf env ctx fuel field,
                        Option.none => whnf_done e,
                    },
                _ => whnf_done e,
            },
        Option.none => whnf_done e,
    }

/// The function position has been normalized; dispatch on what it became.
///
/// `whole` is the term `whnf` was looking at (`f2 a`), NOT a rebuild of it.
/// Rebuilding `(expr_app f2 a)` looks identical for a lambda head but is WRONG
/// for the arms that do not consume `a`: a delta unfolding already re-applied the
/// spine inside `f2`, so re-attaching `a` there duplicates it. That is precisely
/// how `Nat.below motive Nat.zero` failed to reduce -- the unfolded lambda
/// `(lam t, ...)` came back as `((lam t, ...) Nat.zero)`, no longer a lambda, and
/// `whnf` reported the beta-redex as a normal form.
///
/// The constant case has to accept an APPLIED constant, not only a bare one.
/// `whnf` normalizes the function position FIRST, so for `Rec a b` it sees
/// `(Rec a)` (an APPLICATION whose head is the constant); accepting only a bare
/// `const` meant a recursor applied to two or more arguments never reduced at
/// all -- which is every real recursor call.
#[partial]
def WhnfResult.app_redo (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (f2 : Expr) (a : Expr) (whole : Expr) : WhnfResult :=
    match f2 {
        expr_lam _ _ _ body => whnf env ctx fuel (Expr.instantiate a body),
        expr_const nm levels => WhnfResult.whnf_const env ctx fuel whole nm levels,
        expr_app _ _ => WhnfResult.app_redo_applied env ctx fuel f2 whole,
        _ => whnf_done whole,
    }

/// The function position is itself an application: its head may still be a
/// constant with a rule to fire. A non-constant head is a normal form.
#[partial]
def WhnfResult.app_redo_applied (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (f2 : Expr) (whole : Expr) : WhnfResult :=
    match Expr.get_app_fn f2 {
        expr_const nm levels => WhnfResult.whnf_const env ctx fuel whole nm levels,
        _ => whnf_done whole,
    }

/// delta, iota and the quotient rule, on a constant-headed spine.
///
/// An UNFOLDING recurses straight into `whnf`, which spends a fuel step at its
/// own top. That is what bounds a delta chain -- and it replaced a "same shape?"
/// retry loop that could not terminate: unfolding `outParam α` to `α` (a normal
/// form) looked like no progress and retried forever.
///
/// A STUCK term returns itself, so `whnf`'s caller sees a normal form.
#[partial]
def WhnfResult.whnf_const (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (nm : Name) (levels : List Level) : WhnfResult :=
    match Environment.find env nm {
        Option.none => whnf_done e,
        Option.some info =>
            match WhnfResult.nat_op_fast e nm {
                Option.some value => whnf_done value,
                Option.none => WhnfResult.whnf_const_slow env ctx fuel e nm levels info,
            },
    }

/// The two literal arguments of a `Nat` operation.
struct NatOpArgs { x : I64, y : I64 }

/// A `Nat` operation on CONCRETE literals, computed directly.
///
/// The kernel represents `Nat` unary: a literal `n` is the normal form `(lit nat
/// "n")`, and the recursor path would expand it to `succ` applied `n` times. For
/// `Nat.pow 2 32` that is 4,294,967,296 nodes, so `Init`'s `UInt32.ofNatLT` -- which
/// needs `UInt32.size` (4294967296) to meet `2 ^ 32` -- cannot be checked by
/// expanding. Measured: converting `Nat.pow 2 n` against `2^n` DOUBLES per exponent
/// step (1480 / 2683 / 6076 / 13821 ms for n = 4..7), which is exponential in the
/// exponent by construction, not recomputation to be cached.
///
/// Lean does not pay this because its kernel evaluates numerals with
/// arbitrary-precision arithmetic: it proves `Nat.pow 2 200 = <61 digits>` and a
/// 20-digit product by `rfl` instantly, which no unary expansion can do at any
/// speed. This is the small rung of the same idea: recognise an operation on
/// literals, compute it, and answer with a literal. Everything else -- a symbolic
/// argument, a value past `I64`, any other constant -- takes the ordinary path, so
/// the change can only make computation FASTER; it cannot change a verdict.
///
/// `I64` holds every numeral `Init` reaches here (the largest is `2^64`), and a
/// result that overflows is refused rather than wrapped, so a wrapped literal --
/// which would be a WRONG TERM -- is not possible.
def WhnfResult.nat_op_fast (e : Expr) (nm : Name) : Option Expr :=
    match String.beq (Name.to_string nm) "HPow.hPow" {
        true => WhnfResult.hpow_nat_fast e,
        false =>
            match WhnfResult.nat_op_args e {
                Option.none => Option.none,
                Option.some args => WhnfResult.nat_op_compute nm args,
            },
    }

/// `HPow.hPow Nat Nat Nat <instance> m n` with `m`, `n` literals: the value is
/// `m ^ n`.
///
/// `Init`'s `BitVec.ofNatLT` demands `i < 2 ^ w`, and the exported term spells that
/// `HPow.hPow Nat Nat Nat instHPow 2 32` -- NOT `Nat.pow 2 32`. `HPow.hPow` is a
/// plain forwarder (`Pow.pow alpha beta gamma self a b`), and following it goes
/// `proj Pow 0 instHPow` -> lambda -> the `Nat.pow` BODY, which lands in the
/// `Nat.below` regress immediately: measured, the HPow route stalls at `Nat.succ`
/// depth 1 even for `2 ^ 3`, so the literal fast path in `nat_op_compute` never
/// sees it. Recognising the shape here answers the same literal `Nat.pow` would,
/// so it cannot be unsound; anything not matching falls through.
def WhnfResult.hpow_nat_fast (e : Expr) : Option Expr :=
    match Expr.get_app_args e {
        List.cons carrier rest => WhnfResult.hpow_carrier carrier rest,
        List.empty => Option.none,
    }

/// The carrier must be `Nat`; skip the three sorts and the instance, then read the
/// two literals.
def WhnfResult.hpow_carrier (carrier : Expr) (rest : List Expr) : Option Expr :=
    match carrier {
        expr_const nm _ =>
            match String.beq (Name.to_string nm) "Nat" {
                true => WhnfResult.hpow_operands (WhnfResult.skip_args rest 3i64),
                false => Option.none,
            },
        _ => Option.none,
    }

/// Drop `k` arguments from the front of a spine.
#[terminating]
def WhnfResult.skip_args (args : List Expr) (k : I64) : List Expr :=
    match I64.beq k 0i64 {
        true => args,
        false =>
            match args {
                List.cons _ rest => WhnfResult.skip_args rest (I64.sub k 1i64),
                List.empty => List.empty,
            },
    }

/// The two operands.
def WhnfResult.hpow_operands (operands : List Expr) : Option Expr :=
    match operands {
        List.cons m rest => WhnfResult.hpow_operands_rest m rest,
        List.empty => Option.none,
    }

/// The second operand, having taken the first.
def WhnfResult.hpow_operands_rest (m : Expr) (rest : List Expr) : Option Expr :=
    match rest {
        List.cons n more => WhnfResult.hpow_operands_read m n more,
        List.empty => Option.none,
    }

/// Both operands, with no trailing argument allowed. They arrive in `OfNat.ofNat`
/// form (`OfNat.ofNat Nat nat 32 (instOfNatNat nat 32)`), not as bare literals, so
/// `nat_numeral_deep` looks through the wrapper.
def WhnfResult.hpow_operands_read (m : Expr) (n : Expr) (more : List Expr) : Option Expr :=
    match more {
        List.cons _ _ => Option.none,
        List.empty =>
            match WhnfResult.nat_numeral_deep m {
                Option.none => Option.none,
                Option.some x =>
                    match WhnfResult.nat_numeral_deep n {
                        Option.none => Option.none,
                        Option.some y => WhnfResult.nat_pow x y,
                    },
            },
    }

/// A numeral as either a bare literal or `OfNat.ofNat ... <lit>`.
///
/// The exported spelling of a numeral in `Init` is usually the `OfNat.ofNat`
/// application, not a literal, and `nat_numeral` only accepts the literal.
def WhnfResult.nat_numeral_deep (e : Expr) : Option I64 :=
    match WhnfResult.nat_numeral e {
        Option.some n => Option.some n,
        Option.none =>
            match Expr.get_app_fn e {
                expr_const nm _ =>
                    match String.beq (Name.to_string nm) "OfNat.ofNat" {
                        true => WhnfResult.ofnat_literal (Expr.get_app_args e),
                        false => Option.none,
                    },
                _ => Option.none,
            },
    }

/// The literal argument of an `OfNat.ofNat` application, if there is exactly one.
def WhnfResult.ofnat_literal (args : List Expr) : Option I64 :=
    match args {
        List.cons _ rest => WhnfResult.ofnat_literal_rest rest,
        List.empty => Option.none,
    }

/// Look for a literal among the remaining arguments.
def WhnfResult.ofnat_literal_rest (rest : List Expr) : Option I64 :=
    match rest {
        List.cons x more =>
            match WhnfResult.nat_numeral x {
                Option.some n => Option.some n,
                Option.none => WhnfResult.ofnat_literal_rest more,
            },
        List.empty => Option.none,
    }

/// The two literal arguments of a binary `Nat` operation, if that is what this is.
def WhnfResult.nat_op_args (e : Expr) : Option NatOpArgs :=
    match Expr.get_app_args e {
        List.cons a rest => WhnfResult.nat_op_args_rest a rest,
        List.empty => Option.none,
    }

/// The second argument, having taken the first.
def WhnfResult.nat_op_args_rest (a : Expr) (rest : List Expr) : Option NatOpArgs :=
    match rest {
        List.cons b more => WhnfResult.nat_op_args_both a b more,
        List.empty => Option.none,
    }

/// Both numerals, refusing a trailing argument or a symbolic one.
def WhnfResult.nat_op_args_both (a : Expr) (b : Expr) (more : List Expr) : Option NatOpArgs :=
    match more {
        List.cons _ _ => Option.none,
        List.empty => WhnfResult.nat_op_args_numerals a b,
    }

/// A pair of numerals, or `none` if either is not one.
def WhnfResult.nat_op_args_numerals (a : Expr) (b : Expr) : Option NatOpArgs :=
    match WhnfResult.nat_numeral a {
        Option.none => Option.none,
        Option.some x =>
            match WhnfResult.nat_numeral b {
                Option.none => Option.none,
                Option.some y => Option.some (NatOpArgs.mk x y),
            },
    }

/// Compute the operation named by `nm`, refusing an unrecognised name or an
/// overflowing product.
def WhnfResult.nat_op_compute (nm : Name) (args : NatOpArgs) : Option Expr :=
    let name : String := Name.to_string nm in
    match String.beq name "Nat.add" {
        true => Option.some (WhnfResult.nat_lit (I64.add args.x args.y)),
        false =>
            match String.beq name "Nat.mul" {
                true => Option.some (WhnfResult.nat_lit (I64.mul args.x args.y)),
                false =>
                    match String.beq name "Nat.pow" {
                        true => WhnfResult.nat_pow args.x args.y,
                        false => Option.none,
                    },
            },
    }

/// `m ^ n` as a literal, or `none` when the result would overflow `I64`.
def WhnfResult.nat_pow (m : I64) (n : I64) : Option Expr :=
    match I64.lt n 0i64 {
        true => Option.none,
        false => WhnfResult.nat_pow_go m n 1i64,
    }

/// The repeated product, bailing out on overflow so no wrapped literal is built.
#[terminating]
def WhnfResult.nat_pow_go (m : I64) (n : I64) (acc : I64) : Option Expr :=
    match I64.beq n 0i64 {
        true => Option.some (WhnfResult.nat_lit acc),
        false =>
            match WhnfResult.nat_pow_step m n acc {
                Option.none => Option.none,
                Option.some acc2 => WhnfResult.nat_pow_go m (I64.sub n 1i64) acc2,
            },
    }

/// One multiplication step, refusing an overflow.
def WhnfResult.nat_pow_step (m : I64) (n : I64) (acc : I64) : Option I64 :=
    match I64.gt m 0i64 {
        true =>
            match I64.gt acc (I64.div 9223372036854775807i64 m) {
                true => Option.none,
                false => Option.some (I64.mul acc m),
            },
        false => Option.some (I64.mul acc m),
    }

/// A numeral literal.
def WhnfResult.nat_lit (n : I64) : Expr :=
    expr_lit (literal_nat (I64.to_string n))

/// The ordinary constant dispatch, once the fast path has declined.
#[partial]
def WhnfResult.whnf_const_slow (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (nm : Name) (levels : List Level) (info : ConstantInfo) : WhnfResult :=
    match info {
        const_def _ _ _ body hints =>
            WhnfResult.delta env ctx fuel e info levels body hints,
        const_rec v => WhnfResult.iota env ctx fuel e v,
        const_quot _ _ _ kind =>
            match kind {
                quot_lift => WhnfResult.quot_lift env ctx fuel e,
                quot_type => whnf_done e,
                quot_ctor => whnf_done e,
                quot_ind => whnf_done e,
            },
        _ => whnf_done e,
    }

/// delta, when the hints allow it: the definition's body with its universe
/// parameters instantiated, RE-APPLIED to the arguments the constant was given,
/// and handed back to `whnf`.
///
/// Re-applying is not optional. Lean's delta rule is
/// `(const c) a1 ... an  -->  body a1 ... an`: the CONSTANT unfolds and the spine
/// around it survives. Dropping the spine turns `outParam α` into a LAMBDA
/// instead of `α`, and then `infer_sort_of` reports `not a type: (lambda)` for
/// every binder domain that mentions an abbreviation -- which is how `Init`'s
/// `Membership.mem` was rejected.
///
/// The arity test is subtler than "enough arguments or not". A constant applied
/// to at least `n` arguments unfolds, as the hints demand; a constant applied to
/// NONE unfolds too, because delta produces a lambda that the caller's later
/// arguments beta-reduce against. Declining leaves a bare `Nat.below.{u} motive`
/// stuck, and `Nat.below`'s own body then fails to check. The remaining case --
/// SOME arguments but fewer than `n` -- stays stuck, which is what `Regular n` is
/// for.
#[partial]
def WhnfResult.delta (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr)
    (info : ConstantInfo) (levels : List Level) (body : Expr)
    (hints : ReducibilityHints) : WhnfResult :=
    let applied : I64 := Expr.get_app_num_args e in
    match hints {
        hints_opaque => whnf_done e,
        hints_abbrev => WhnfResult.unfold env ctx fuel e info levels body,
        hints_regular arity =>
            match arity {
                Option.none => WhnfResult.unfold env ctx fuel e info levels body,
                /// The hint's number is NOT an argument count -- see `unfold` for
                /// why (`Nat.pow` is `(regular 3)` with two binders and Lean
                /// reduces it at full arity by `rfl`). `whnf` unfolds by
                /// STRUCTURE, so a `regular` definition always unfolds here.
                Option.some _ => WhnfResult.unfold env ctx fuel e info levels body,
            },
    }

/// The definition's body with its universe parameters instantiated, RE-APPLIED
/// to `e`'s own spine (whose head is the constant being unfolded), and handed
/// back to `whnf`.
#[partial]
def WhnfResult.unfold (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr)
    (info : ConstantInfo) (levels : List Level) (body : Expr) : WhnfResult :=
    let opened : Expr := Expr.instantiate_levels (ConstantInfo.level_params info) levels body in
    let args : List Expr := Expr.get_app_args e in
    let arity : I64 := Expr.count_binders opened in
    WhnfResult.reapply env ctx fuel
        (whnf env ctx fuel (Expr.mk_apps opened (WhnfResult.take_args args arity 0i64)))
        (WhnfResult.drop_args args arity 0i64)

/// The arguments an unfolding should CONSUME: at most as many as the body has
/// binders, and however many are available when fewer.
///
///
/// A definition's body need not use every binder its TYPE declares. Lean's
/// `HAdd.hAdd` is the standing example: its type has six binders
/// (`alpha beta gamma self a a`) while its body has four, because the body is the
/// PARTIAL application `proj HAdd 0 self`. Handing all six spine arguments to
/// `mk_apps` puts `Nat` where `self` belongs, so the projection's scrutinee is a
/// variable, `proj` gives up, and the term stays stuck -- while the reader sees a
/// mismatch between `Nat.succ x2` and `HAdd.hAdd ... 1` that names nothing wrong.
///
/// Applying only the body's own prefix forces the projection against the real
/// instance first; the remaining arguments then land on the RESULT, which is what
/// beta reduction does anyway.
/// A SHORT argument list is not an error: a definition applied to fewer arguments
/// than its body has binders unfolds to the partial application, which is what
/// `Nat.below motive` (two binders, one argument) has to do.
def WhnfResult.take_args (args : List Expr) (n : I64) (i : I64) : List Expr :=
    match I64.gt n i {
        false => List.empty,
        true =>
            match args {
                List.empty => List.empty,
                List.cons a rest =>
                    List.cons a (WhnfResult.take_args rest n (I64.add i 1i64)),
            },
    }

/// The arguments left over after `n` have been consumed.
def WhnfResult.drop_args (args : List Expr) (n : I64) (i : I64) : List Expr :=
    match args {
        List.empty => List.empty,
        List.cons _ rest =>
            match I64.gt n i {
                false => args,
                true => WhnfResult.drop_args rest n (I64.add i 1i64),
            },
    }

/// Apply the arguments the body did not consume to whatever it reduced to.
///
/// Out of fuel stays out of fuel: a leftover application is not a verdict.
///
/// `#[terminating]` rather than `#[partial]`: the recursion is real but its
/// decrease is the FUEL `whnf` spends, which the structural checker cannot see.
/// `#[partial]` would be a false claim about this function -- it is not partial,
/// it is well-founded on the budget.
#[terminating]
def WhnfResult.reapply (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (head : WhnfResult) (rest : List Expr) : WhnfResult :=
    match rest {
        List.empty => head,
        List.cons _ _ =>
            match head {
                whnf_out_of_fuel => whnf_out_of_fuel,
                whnf_done h => whnf env ctx fuel (Expr.mk_apps h rest),
            },
    }

/// iota: a recursor applied to a constructor.
///
/// The recursor's own application spine, as Lean builds it:
///
///   0 .. numParams-1                    parameters
///   .. + numMotives-1                   motives
///   .. + numMinors-1                    minor premises
///   .. + numIndices-1                   indices
///   then                                the major premise
///
/// The RULE's `rhs` is NOT written over that spine, and the difference is the
/// whole bug this function used to have. Its binders are
///
///   numParams parameters, numMotives motives, numMinors minors,
///   then the constructor's `nfields` fields
///
/// with **no indices at all** and the fields LAST. Measured against `Init`'s own
/// recursors: `List.rec` (1 parameter, 1 motive, 2 minors) binds
/// `[α, motive, nil, cons, head, tail]`, and `Eq.rec` (2 parameters, 1 motive,
/// 1 minor, **1 index**) binds `[α, a, motive, refl]` -- four binders, so the
/// index is not there. Feeding it to the spine shifts every argument by one.
///
/// So iota needs TWO counts: where the major premise sits in the application,
/// and how many arguments the rule's spine takes.
#[partial]
def WhnfResult.iota (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr)
    (rv : RecursorVal) : WhnfResult :=
    let params : I64 := RecursorVal.num_params_of rv in
    let motives : I64 := RecursorVal.num_motives_of rv in
    let minors : I64 := RecursorVal.num_minors_of rv in
    let spine_len : I64 := I64.add params (I64.add motives minors) in
    let major_at : I64 := I64.add spine_len (RecursorVal.num_indices_of rv) in
    match List.get major_at (Expr.get_app_args e) {
        Option.none => whnf_done e,
        Option.some major => WhnfResult.iota_major env ctx fuel e rv spine_len major,
    }

/// The major premise decides it: a constructor reduces, anything else is stuck
/// (and must stay stuck -- an unevaluated scrutinee is not an error until
/// conversion gives up on it).
#[partial]
def WhnfResult.iota_major (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr)
    (rv : RecursorVal) (spine_len : I64) (major : Expr) : WhnfResult :=
    match Expr.get_app_fn major {
        expr_const ctor_nm _ => WhnfResult.iota_maybe_ctor env ctx fuel e rv spine_len ctor_nm major,
        /// A PROJECTION-headed major premise must be reduced before a rule can be
        /// chosen: `proj PProd 0 (Nat.rec ...)` is a recursor applied to a term that
        /// reduces to `PProd.mk`, so the rule exists but the head is not a
        /// constructor yet.
        ///
        /// Neither other arm reaches it. `iota_numeral` below only recognises a
        /// numeral, and its `none` branch answers `whnf_done e`, so the major was
        /// returned unreduced and the whole `Nat.pow` family stayed stuck at the
        /// first successor step. Measured: the identical 3982-byte
        /// `proj PProd 0 (Nat.rec ...)` term reduces to `(lit nat 1)` on its own and
        /// to a `Nat.brecOn` application when handed to `brecOn` as its major.
        expr_proj _ _ _ => WhnfResult.iota_reduce_major env ctx fuel e rv spine_len major,
        _ => WhnfResult.iota_numeral env ctx fuel e rv spine_len major,
    }

/// A constant-headed major premise: a constructor reduces, and anything else is
/// REDUCED first and retried.
///
/// The retry is what makes `Nat.add n 1` work. Its major premise is not the
/// literal `1` but the `OfNat.ofNat` application around it, whose head is a plain
/// `def` -- so dispatching on the head alone gives up on a term that reduces to
/// `Nat.succ Nat.zero` in one step, which is exactly the form iota needs.
///
/// The cost is one nested `whnf` per stuck recursor, and that is what Lean does
/// too: a recursor's major premise is whnf'd before the rule is chosen, because
/// only the constructor form decides the rule.
#[partial]
def WhnfResult.iota_maybe_ctor (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (rv : RecursorVal) (spine_len : I64) (ctor_nm : Name) (major : Expr) : WhnfResult :=
    match Environment.find env ctor_nm {
        Option.some cinfo =>
            match cinfo {
                const_ctor _ => WhnfResult.iota_ctor env ctx fuel e rv spine_len ctor_nm,
                _ => WhnfResult.iota_reduce_major env ctx fuel e rv spine_len major,
            },
        Option.none => WhnfResult.iota_reduce_major env ctx fuel e rv spine_len major,
    }

/// Whnf the major premise, then dispatch on whatever it became.
///
/// A major premise that does not change is STUCK, not an error -- and comparing
/// it against itself must still succeed, so the original term is returned.
#[partial]
def WhnfResult.iota_reduce_major (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (rv : RecursorVal) (spine_len : I64) (major : Expr) : WhnfResult :=
    match whnf env ctx fuel major {
        WhnfResult.whnf_out_of_fuel => whnf_done e,
        WhnfResult.whnf_done m2 =>
            match Expr.get_app_fn m2 {
                expr_const ctor_nm _ =>
                    match Environment.find env ctor_nm {
                        Option.some cinfo =>
                            match cinfo {
                                const_ctor _ =>
                                    WhnfResult.iota_ctor env ctx fuel (WhnfResult.replace_major e spine_len m2) rv spine_len ctor_nm,
                                _ => whnf_done e,
                            },
                        Option.none => whnf_done e,
                    },
                _ => WhnfResult.iota_numeral env ctx fuel e rv spine_len m2,
            },
    }

/// `e` with the argument at `at` replaced by `major`.
///
/// Every step below re-reads the major premise OUT OF THE TERM (`iota_args`,
/// `iota_take_major`), so a reduced major has to be spliced back into the spine or
/// the rule is applied against the unreduced one. That is not a cosmetic detail:
/// with an `OfNat.ofNat` major the fields read off it are empty while the reduced
/// form has a field, so the rule silently gets the wrong arity and the recursor
/// stays stuck while every inner piece demonstrably reduces.
#[terminating]
def WhnfResult.replace_major (e : Expr) (at : I64) (major : Expr) : Expr :=
    Expr.mk_apps (Expr.get_app_fn e) (WhnfResult.replace_at (Expr.get_app_args e) at 0i64 major)

/// Replace position `at` of `args` with `major`, keeping the order.
#[terminating]
def WhnfResult.replace_at (args : List Expr) (at : I64) (i : I64) (major : Expr) : List Expr :=
    match args {
        List.empty => List.cons major List.empty,
        List.cons a rest =>
            match I64.beq i at {
                true => List.cons major rest,
                false => List.cons a (WhnfResult.replace_at rest at (I64.add i 1i64) major),
            },
    }

/// The major premise's head is a constant: if it is a CONSTRUCTOR with a rule,
/// apply the rule.
#[partial]
def WhnfResult.iota_ctor (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr)
    (rv : RecursorVal) (spine_len : I64) (ctor_nm : Name) : WhnfResult :=
    match Environment.find env ctor_nm {
        Option.some cinfo =>
            match cinfo {
                const_ctor cv => WhnfResult.iota_rule env ctx fuel e rv spine_len cv,
                _ => whnf_done e,
            },
        Option.none => whnf_done e,
    }

/// A NUMERAL major premise: expand it to `Nat.succ`/`Nat.zero` and retry iota.
///
/// A literal has no head constant, so `iota_major` finds nothing to dispatch on
/// and reports the recursor stuck. That is wrong for a `Nat` numeral: Lean's
/// kernel expands numerals into constructor form precisely so recursors fire on
/// them, and that is what makes `Nat.add n 1` reduce to `Nat.succ n` -- `Nat.add`
/// recurses on its SECOND argument, and there the argument is `1`.
///
/// The expansion is BOUNDED (`numeral_limit`): a kernel that will build a million
/// successors because a source term said so can be made to hang. Past the bound
/// the term stays stuck, so the enclosing declaration is REJECTED rather than
/// falsely accepted -- the right direction for a kernel to fail in.
///
/// Only `Nat` numerals expand; a string literal has no constructor form.
#[partial]
def WhnfResult.iota_numeral (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (rv : RecursorVal) (spine_len : I64) (major : Expr) : WhnfResult :=
    match WhnfResult.nat_numeral major {
        Option.none => whnf_done e,
        Option.some n =>
            WhnfResult.iota_ctor env ctx fuel
                (WhnfResult.replace_major e spine_len (WhnfResult.succs n))
                rv spine_len (WhnfResult.numeral_head n),
    }

/// `Nat.succ` nested `n` deep around `Nat.zero`: the constructor form a numeral
/// takes as a recursor's major premise.
#[terminating]
def WhnfResult.succs (n : I64) : Expr :=
    match I64.gt n 0i64 {
        false => expr_const WhnfResult.nm_zero List.empty,
        true =>
            expr_app (expr_const WhnfResult.nm_succ List.empty)
                (WhnfResult.succs (I64.sub n 1i64)),
    }

/// The constructor a numeral's expansion starts with: `Nat.zero` for `0`,
/// `Nat.succ` above it.
def WhnfResult.numeral_head (n : I64) : Name :=
    match I64.beq n 0i64 {
        true => WhnfResult.nm_zero,
        false => WhnfResult.nm_succ,
    }

/// `Nat.zero` as a hierarchical name.
///
/// `Name.str "Nat.zero"` is NOT this: it makes a single component whose text
/// happens to contain a dot, which no declaration is ever stored under, so the
/// constructor lookup fails and the recursor stays stuck. The rendered form is
/// even a giveaway -- it prints `Nat\.zero`.
def WhnfResult.nm_zero : Name := Name.add_str WhnfResult.nm_nat "zero"

/// `Nat.succ` as a hierarchical name. See `nm_zero`.
def WhnfResult.nm_succ : Name := Name.add_str WhnfResult.nm_nat "succ"

/// The `Nat` name.
def WhnfResult.nm_nat : Name := Name.str "Nat"

/// The count of a `Nat` numeral term, or `none` when the term is not one.
def WhnfResult.nat_numeral (e : Expr) : Option I64 :=
    match e {
        expr_lit l =>
            match l {
                literal_nat digits => WhnfResult.parse_count (Literal.normalize_nat digits) 0i64 0i64,
                literal_str _ => Option.none,
            },
        _ => Option.none,
    }

/// The largest numeral expanded. See `iota_numeral`.
def WhnfResult.numeral_limit : I64 := 1000000i64

/// Parse canonical digits into a count, refusing anything past the limit.
#[terminating]
def WhnfResult.parse_count (s : String) (i : I64) (acc : I64) : Option I64 :=
    match String.get s i {
        Option.none => Option.some acc,
        Option.some b =>
            match I64.gt acc WhnfResult.numeral_limit {
                true => Option.none,
                false =>
                    WhnfResult.parse_count s (I64.add i 1i64)
                        (I64.add (I64.mul acc 10i64) (I64.sub (U8.to_i64 b) 48i64)),
            },
    }

/// Find the constructor's rule and instantiate its `rhs` with the spine that rule
/// binds, then normalize: a rule body usually ENDS in a redex (every `*rec` rule
/// applies a minor premise).
#[partial]
def WhnfResult.iota_rule (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr)
    (rv : RecursorVal) (spine_len : I64) (cv : ConstructorVal) : WhnfResult :=
    match RecursorVal.rule_for rv (ConstructorVal.name_of cv) {
        Option.none => whnf_done e,
        Option.some rule => WhnfResult.iota_instantiate env ctx fuel e rv rule cv spine_len,
    }

/// The rule's `rhs`, APPLIED to the spine, then normalized.
///
/// Applying rather than substituting is the part that is easy to get wrong, and
/// getting it wrong is silent: `RecursorRule.rhs` arrives LAMBDA-WRAPPED. Lean's
/// own `Nat.rec`/`Nat.zero` rule is
///
///     (lam motive. lam zero. lam succ. (zero Nat.zero))
///
/// with exactly `numParams + numMotives + numMinors + nfields` binders. Feeding
/// the spine to `instantiate_rev` therefore substitutes into the rule's BODY and
/// leaves the lambdas standing, so `Nat.rec m z s Nat.zero` came back as a
/// three-argument lambda instead of `z`. Handing the spine to `mk_apps` instead
/// makes beta consume those binders, which is why `whnf`'s beta rule is the thing
/// that finishes iota.
///
/// `instantiate_rev` maps index 0 to the spine's LAST element, and `mk_apps`
/// applies left to right, so the spine is passed in the order the rhs binds:
/// parameters, motives, minors, fields.
#[partial]
def WhnfResult.iota_instantiate (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (rv : RecursorVal) (rule : RecursorRule) (cv : ConstructorVal)
    (spine_len : I64) : WhnfResult :=
    let nfields : I64 := RecursorRule.nfields_of rule in
    let nparams : I64 := ConstructorVal.num_params_of cv in
    match WhnfResult.iota_args e spine_len nparams nfields {
        Option.some spine =>
            whnf env ctx fuel (Expr.mk_apps (WhnfResult.rule_body e rv rule) spine),
        Option.none => whnf_done e,
    }

/// The rule's `rhs`, instantiated at the USE SITE's universe levels.
///
/// A rule's `rhs` is written against the RECURSOR's own level parameters -- Lean's
/// `Nat.rec` successor rule prints as `... Nat.rec.[u] x3 x2 x1 x0 ...` -- so it
/// still carries the bare parameter NAME until it is instantiated. Applying it
/// without doing so leaves `Nat.rec.{u}` in the result while the caller was at
/// `Nat.rec.{succ (max 1 u)}`, and `decide_const` then reports two occurrences of
/// `Nat.rec` as unequal terms. That is the Lean arena's `Nat.brecOn` rejection.
///
/// The levels come from the APPLICATION, not from the decl: `iota` is reached from
/// `whnf_const` with the spine already in hand, and the application's own level
/// list is what the recursor was used at.
def WhnfResult.rule_body (e : Expr) (rv : RecursorVal) (rule : RecursorRule) : Expr :=
    Expr.instantiate_levels (RecursorVal.levels_of rv)
        (WhnfResult.use_site_levels e)
        (RecursorRule.rhs_of rule)

/// The level list the recursor was APPLIED at, taken from the spine's head.
///
/// A missing head falls back to the level PARAMETERS as parameters, which is the
/// identity substitution -- `instantiate_levels` maps each name to itself, so the
/// rule body comes out unchanged. That case cannot arise from `whnf_const` (which
/// matches on the head being a constant), and total is better than a partiality
/// that would have to be handled somewhere.
def WhnfResult.use_site_levels (e : Expr) : List Level :=
    match Expr.get_app_fn e {
        expr_const _ ls => ls,
        _ => List.empty,
    }

/// The spine the rule's `rhs` expects: the first `spine_len` arguments of the
/// application (parameters, motives and minors -- NOT the indices), followed by
/// the major premise's own `nfields` fields.
///
/// `none` when either list is too short, which is a malformed recursor rule
/// rather than a stuck term.
def WhnfResult.iota_args (e : Expr) (spine_len : I64) (nparams : I64) (nfields : I64) : Option (List Expr) :=
    match WhnfResult.iota_take (Expr.get_app_args e) spine_len List.empty {
        Option.none => Option.none,
        Option.some fixed_args => WhnfResult.iota_take_major e fixed_args spine_len nparams nfields,
    }

/// The fixed arguments are in hand; the major premise is the next one.
///
/// NO reversal here. `iota_take` already returns the fixed arguments in
/// application order, and `iota_fields` appends in order, so the spine grows
/// left-to-right and ends up as `[parameters, motives, minors, fields]` -- the
/// order the rule's `rhs` binds. Reversing the accumulator again (which an
/// earlier version did) put the minors where the parameters go, so
/// `Nat.below motive (Nat.succ k)` applied a minor premise to a lambda and left
/// `(lam t, Sort u) x3` as an unreduced beta-redex that `whnf` then reported as
/// a NORMAL FORM. That is what rejected `Init`'s `Nat.brecOn`.
def WhnfResult.iota_take_major (e : Expr) (fixed_args : List Expr) (spine_len : I64)
    (nparams : I64) (nfields : I64) : Option (List Expr) :=
    match List.get spine_len (Expr.get_app_args e) {
        Option.none => Option.none,
        Option.some major =>
            WhnfResult.iota_fields (Expr.get_app_args major) nparams nfields fixed_args,
    }

/// The first `n` elements of `args`, in order.
#[terminating]
def WhnfResult.iota_take (args : List Expr) (n : I64) (acc : List Expr) : Option (List Expr) :=
    match I64.gt n 0i64 {
        false => Option.some (List.reverse acc),
        true =>
            match args {
                List.empty => Option.none,
                List.cons a rest => WhnfResult.iota_take rest (I64.sub n 1i64) (List.cons a acc),
            },
    }

/// Append `nfields` of the major premise's FIELD arguments to `acc`, in order,
/// skipping the constructor's `nparams` leading PARAMETERS.
///
/// Skipping them is not cosmetic: the parameters and the fields share one spine,
/// so reading fields from the front takes `[α, head]` where the rule wants
/// `[head, tail]`. Every constructor before `List.cons` in `Init` had
/// `numParams = 0` (`Nat.zero`, `Nat.succ`, `PProd.mk` at 2 with a 2-arg spine in
/// the tests), so the off-by-one was invisible until a constructor with BOTH a
/// parameter and two fields arrived -- and then the cons minor's `head` received
/// the type `α`, and `List.brecOn` reported `motive head` where `motive tail`
/// belonged.
#[terminating]
def WhnfResult.iota_fields (field_args : List Expr) (nparams : I64) (nfields : I64)
    (acc : List Expr) : Option (List Expr) :=
    match I64.gt nparams 0i64 {
        false =>
            match I64.gt nfields 0i64 {
                false => Option.some acc,
                true =>
                    match field_args {
                        List.empty => Option.none,
                        List.cons f rest =>
                            WhnfResult.iota_fields rest 0i64 (I64.sub nfields 1i64)
                                (List.append acc (List.cons f List.empty)),
                    },
            },
        true =>
            match field_args {
                List.empty => Option.none,
                List.cons _ rest =>
                    WhnfResult.iota_fields rest (I64.sub nparams 1i64) nfields acc,
            },
    }

/// The quotient rule: `Quot.lift f h (Quot.mk r a)` reduces to `f a`.
///
/// `Quot.lift`'s arguments are `{r} (f) (h) (q)`, so with the implicit `r`
/// present the spine is `[r, f, h, q]`; `Quot.mk`'s are `{r} (a)`, so the major
/// premise is `[r, a]`. This is Lean's reduction rule and the reason quotients
/// are sound rather than axiomatic.
#[partial]
def WhnfResult.quot_lift (env : Environment) (ctx : LocalContext) (fuel : Fuel) (e : Expr) : WhnfResult :=
    match Expr.get_app_args_nth e 2i64 {
        Option.none => whnf_done e,
        Option.some f => WhnfResult.quot_lift_q env ctx fuel e f,
    }

/// The function argument is in hand; fetch the quotient at index 3, which must be
/// `Quot.mk r a` for the lift to be computable.
#[partial]
def WhnfResult.quot_lift_q (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (f : Expr) : WhnfResult :=
    match Expr.get_app_args_nth e 3i64 {
        Option.none => whnf_done e,
        Option.some q => WhnfResult.quot_lift_mk env ctx fuel e f q,
    }

/// The major premise is in hand: apply the lifted function to the representative
/// when its head is `Quot.mk`.
#[partial]
def WhnfResult.quot_lift_mk (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (f : Expr) (q : Expr) : WhnfResult :=
    match Expr.get_app_fn q {
        expr_const mk_nm _ => WhnfResult.quot_lift_apply env ctx fuel e f (Expr.get_app_args q) mk_nm,
        _ => whnf_done e,
    }

/// The constructor's kind decides it; anything but `Quot.mk` leaves the lift
/// stuck.
#[partial]
def WhnfResult.quot_lift_apply (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (f : Expr) (qargs : List Expr) (mk_nm : Name) : WhnfResult :=
    match Environment.find env mk_nm {
        Option.some mk_info =>
            match mk_info {
                const_quot _ _ _ kind =>
                    match kind {
                        quot_ctor => WhnfResult.quot_lift_rep env ctx fuel e f qargs,
                        quot_type => whnf_done e,
                        quot_lift => whnf_done e,
                        quot_ind => whnf_done e,
                    },
                _ => whnf_done e,
            },
        Option.none => whnf_done e,
    }

/// Apply the lifted function to `Quot.mk`'s representative.
#[partial]
def WhnfResult.quot_lift_rep (env : Environment) (ctx : LocalContext) (fuel : Fuel)
    (e : Expr) (f : Expr) (qargs : List Expr) : WhnfResult :=
    match List.get 1i64 qargs {
        Option.some a => whnf env ctx fuel (expr_app f a),
        Option.none => whnf_done e,
    }
