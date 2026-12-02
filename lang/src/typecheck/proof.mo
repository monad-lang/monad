/// Discharging an implicit proof obligation at a call site.
///
/// A def may declare an implicit binder whose domain is an indexed
/// proposition, e.g. `Slice.get`'s `{pf : Fits i n}` (`init/src/view.mo`).
/// The call proves it by INHABITING it: the proposition's constructors are
/// the relation, so a proof exists exactly when a constructor can be built
/// whose declared return matches the goal and whose premises are themselves
/// provable. That is the eliminator's index inversion run the other way
/// (`lang/typecheck/ctor_refine.mo`), not a check keyed on a type name or an
/// attribute.
///
/// `Fits i n` is `pub def Fits (i n : Nat) : Prop := Lt i n`, so the goal is
/// a `def` ALIAS the first `whnf` delta/beta-reduces to the real family
/// (`Lt`, `init/src/prelude.mo`). The first application argument is the
/// INDEX expression and the last is the bound; the convention that ties the
/// proof to the arguments is unchanged (the index value is the call's first
/// explicit `Nat` argument, see `nat_param_position` below). Replacing the
/// index binder with that argument and then deciding the result is the whole
/// rule.
///
/// ## What this deliberately does not do
///
/// - No proof TERM is built. Implicit arguments are never elaborated or
///   passed (a def's compiled arity counts explicit lambdas only), so the
///   decision is observationally identical to filling the binder, and proof
///   erasure / proof irrelevance is not needed for it.
/// - A solution that only holds under a CASE SPLIT (`solve_ctor` returning a
///   refinement for a bound-variable index) is rejected: at a call site the
///   index is a value, not a skolem.
/// - An `#[opaque]` inductive is never searched (its witness is the one
///   thing opacity exists to keep unnameable), and an unindexed family
///   (`Eq`, `True`, `NonEmpty`, `Sigma`'s `dpair`) has no constructors that
///   an index could select, so it is not a decision this rule makes.
/// - The elaboration pass is skipped by the caller: a hard error there
///   leaves the declaration un-elaborated, and the check pass reports it.
use lang::types {
    DebugName, Identifier, InductConstructor, Inductive, LocalScope, NamePath, Param, Scope,
    SortLevel, Term, TypeError, has_attr, sentinel, show_identifier, term_peel,
}
use lib::scope {
    CallSpine, flatten_call_spine, rebuild_call, scope_find_inductive,
}
use lib::typecheck::ctor_refine {
    IndexMatch, IndexSolution, MatchEnv, has_refinement, index_locals, index_positions,
    lookup_subst, refine_field_types, solve_ctor,
}
use lib::typecheck::nat_literal {is_nat_type_name, nat_literal_term, nat_value_of}
use lib::typecheck::whnf {whnf}

/// A search outcome. `refuted` means every constructor clashes on the goal's
/// indices (the proposition is false there); `undecided` means some index is
/// not a value the walk can commit to.
pub type ProofResult {
    proved,
    refuted,
    undecided,
}

/// No local bindings: a CALLEE-SIDE domain names only the callee's own
/// implicit binders and globals, so a caller local must not shadow a head
/// name while the alias is unfolded.
def no_locals : LocalScope := { vars := List.empty, parent := Option.none }

/// Check every proof obligation of one call. `domains` are the implicit
/// binders' domains, already substituted with the call's solved type
/// variables and retagged (`infer.mo`'s `proof_domains`); `params` are the
/// callee's explicit parameter types in order, `elab_args` its checked
/// arguments in the same order. On success the index BINDER (the free name
/// the domain's first argument spells) is returned bound to the numeral the
/// call proved, which types `Slice.split`'s halves at the call site.
pub def discharge_proof_obligations
    (domains : List (Pair Identifier Term))
    (params : List Term)
    (elab_args : List Term)
    (scope : Scope)
    (locals : LocalScope)
    : Result TypeError (List (Pair Identifier Term)) :=
    match domains {
        List.empty => Result.ok List.empty,
        List.cons _ _ =>
            match nat_param_position params 0 {
                // A PARTIAL application has not supplied the index yet: the
                // residual function's stored form drops the proof binder, so
                // there is nothing to check here either.
                Option.none => discharge_go domains Option.none scope locals List.empty,
                Option.some j =>
                    match nth_arg elab_args j {
                        Option.none => Result.ok List.empty,
                        Option.some arg => discharge_go domains (Option.some arg) scope locals List.empty,
                    },
            },
    }

#[terminating]
def discharge_go
    (domains : List (Pair Identifier Term))
    (index_arg : Option Term)
    (scope : Scope)
    (locals : LocalScope)
    (acc : List (Pair Identifier Term))
    : Result TypeError (List (Pair Identifier Term)) :=
    match domains {
        List.empty => Result.ok (List.reverse acc),
        List.cons p rest =>
            match p {
                Pair.pair _name domain =>
                    match discharge_one domain index_arg scope locals {
                        Result.err e => Result.err e,
                        Result.ok bindings => discharge_go rest index_arg scope locals (List.append bindings acc),
                    },
            },
    }

/// One `Fits i n`-shaped domain: substitute the call's index argument for
/// the index binder, normalize the goal, and decide it.
def discharge_one
    (domain : Term)
    (index_arg : Option Term)
    (scope : Scope)
    (locals : LocalScope)
    : Result TypeError (List (Pair Identifier Term)) :=
    match flatten_call_spine domain {
        CallSpine.mk head args =>
            match args {
                List.cons first rest =>
                    let substituted : Term := substitute_index head first rest index_arg in
                    let goal : Term := normalize_goal substituted scope locals in
                    match prove goal (goal_fuel goal scope locals) scope locals {
                        ProofResult.proved => Result.ok (index_binding first index_arg scope locals),
                        ProofResult.refuted => Result.err (TypeError.proof_not_holding substituted),
                        ProofResult.undecided =>
                            match classify_undecided substituted scope locals {
                                Option.some e => Result.err e,
                                Option.none => Result.err (TypeError.proof_undecided substituted),
                            },
                    },
                List.empty => Result.ok List.empty,
            },
    }

/// The domain with the index binder replaced by the call's index argument.
/// Only a bare free variable is a binder: a non-variable first argument
/// (`Fits (Nat.succ i) n`) is not a shape the convention supports, so it is
/// decided as written (and will not be provable unless it is closed).
def substitute_index (head : Term) (first : Term) (rest : List Term) (index_arg : Option Term) : Term :=
    match bare_var_name first {
        Option.none => rebuild_call head (List.cons first rest),
        Option.some _ =>
            match index_arg {
                Option.none => rebuild_call head (List.cons first rest),
                Option.some arg => rebuild_call head (List.cons arg rest),
            },
    }

/// The index binder's return-type binding: the free name the first argument
/// spells, bound to the numeral the argument reduces to. A first argument
/// that is already a numeral was solved from the expected return type, so
/// the return type is already substituted and no binding is added.
def index_binding (first : Term) (index_arg : Option Term) (scope : Scope) (locals : LocalScope)
    : List (Pair Identifier Term) :=
    match index_arg {
        Option.none => List.empty,
        Option.some arg =>
            match bare_var_name first {
                Option.none => List.empty,
                Option.some id =>
                    match nat_value_reduced arg scope locals {
                        Option.some n => List.cons (Pair.pair id (nat_literal_term n)) List.empty,
                        Option.none => List.cons (Pair.pair id arg) List.empty,
                    },
            },
    }

/// A bare free variable's name: the sentinel-headed, named `Term.var` a
/// signature binder reference arrives as (a `sig_tv_<n>` placeholder, or a
/// name the parser left).
def bare_var_name (t : Term) : Option Identifier :=
    match term_peel t {
        Term.var idx dbg =>
            if I64.beq idx sentinel
            then match dbg {
                DebugName.named id => Option.some id,
                DebugName.unnamed => Option.none,
            }
            else Option.none,
        _ => Option.none,
    }

/// Which argument made the decision give up: the index (the first) or the
/// bound (the last) is not reducible to a numeral.
def classify_undecided (goal : Term) (scope : Scope) (locals : LocalScope)
    : Option TypeError :=
    match flatten_call_spine goal {
        CallSpine.mk _ args =>
            match args {
                List.empty => Option.none,
                List.cons first _rest =>
                    if is_none (nat_value_reduced first scope locals)
                    then Option.some (TypeError.proof_index_not_static goal first)
                    else match last_arg args {
                        Option.none => Option.none,
                        Option.some bound =>
                            if is_none (nat_value_reduced bound scope locals)
                            then Option.some (TypeError.proof_bound_not_static goal bound)
                            else Option.none,
                    },
            },
    }

#[terminating]
def last_arg (args : List Term) : Option Term :=
    match args {
        List.empty => Option.none,
        List.cons a rest =>
            match last_arg rest {
                Option.some b => Option.some b,
                Option.none => Option.some a,
            },
    }

def is_none (o : Option A) : Bool :=
    match o {
        Option.none => true,
        Option.some _ => false,
    }

// --- The decision -------------------------------------------------------------

/// Prove `goal` (an indexed proposition) by building any constructor whose
/// declared return matches, recursively proving its proof-typed fields.
#[terminating]
def prove (goal : Term) (fuel : I64) (scope : Scope) (locals : LocalScope) : ProofResult :=
    if I64.lt fuel 0 then ProofResult.undecided
    else
        let g : Term := normalize_goal goal scope locals in
        match proof_inductive g scope {
            Option.none => ProofResult.undecided,
            Option.some ind => try_ctors ind ind.constructors g (I64.sub fuel 1) scope locals,
        }

#[terminating]
def try_ctors
    (ind : Inductive)
    (ctors : List InductConstructor)
    (goal : Term)
    (fuel : I64)
    (scope : Scope)
    (locals : LocalScope)
    : ProofResult :=
    match ctors {
        List.empty => ProofResult.refuted,
        List.cons c rest =>
            match ctor_result ind c goal fuel scope locals {
                ProofResult.proved => ProofResult.proved,
                ProofResult.refuted => try_ctors ind rest goal fuel scope locals,
                ProofResult.undecided =>
                    match try_ctors ind rest goal fuel scope locals {
                        ProofResult.refuted => ProofResult.undecided,
                        ProofResult.proved => ProofResult.proved,
                        ProofResult.undecided => ProofResult.undecided,
                    },
            },
    }

/// One constructor against the goal. A solved index match with no refinement
/// is the only usable one; its fields split into proof premises (recursed)
/// and data parameters the solution fixed (a constructor field the index
/// pattern did not name cannot be built from the goal).
#[terminating]
def ctor_result
    (ind : Inductive)
    (c : InductConstructor)
    (goal : Term)
    (fuel : I64)
    (scope : Scope)
    (locals : LocalScope)
    : ProofResult :=
    let positions : List I64 := index_positions ind in
    let env : MatchEnv := {
        locals := List.append (index_locals ind positions) (param_names c.params),
        binders := List.empty,
        scope := scope,
        skolem_suffix := "proof",
    } in
    match solve_ctor env ind c goal {
        IndexMatch.impossible => ProofResult.refuted,
        IndexMatch.unknown => ProofResult.undecided,
        IndexMatch.solved s =>
            if has_refinement s
            then ProofResult.undecided
            else fields_result c.params (refine_field_types ind goal s (param_types c.params)) s fuel scope locals,
    }

#[terminating]
def fields_result
    (params : List Param)
    (fts : List Term)
    (s : IndexSolution)
    (fuel : I64)
    (scope : Scope)
    (locals : LocalScope)
    : ProofResult :=
    match params {
        List.empty => ProofResult.proved,
        List.cons p rest =>
            match fts {
                List.empty => ProofResult.undecided,
                List.cons ft frest =>
                    if is_proof_goal ft scope locals then
                        match prove ft (I64.sub fuel 1) scope locals {
                            ProofResult.proved => fields_result rest frest s fuel scope locals,
                            ProofResult.refuted => ProofResult.refuted,
                            ProofResult.undecided => ProofResult.undecided,
                        }
                    else match lookup_subst p.name s.subst {
                        Option.some _ => fields_result rest frest s fuel scope locals,
                        Option.none => ProofResult.undecided,
                    },
            },
    }

/// Is `t` an indexed proposition, i.e. a goal `prove` can decide? The head
/// must resolve (through a def alias) to an inductive that fixes header
/// positions in its constructors' returns, is not `#[opaque]`, and lives in
/// `Prop`.
def is_proof_goal (t : Term) (scope : Scope) (locals : LocalScope) : Bool :=
    match proof_inductive (whnf scope locals t) scope {
        Option.some _ => true,
        Option.none => false,
    }

/// `proof_inductive` with the arguments in the caller's locals (the goal
/// carries call-site terms, unlike the callee-side domain the prefilter
/// sees). Named so the two entry points cannot drift apart.
def proof_inductive (t : Term) (scope : Scope) : Option Inductive :=
    match type_head_name t {
        Option.none => Option.none,
        Option.some id =>
            match scope_find_inductive (NamePath.mk (List.cons id List.empty)) scope {
                Result.ok ind => if indexed_prop ind then Option.some ind else Option.none,
                Result.err _ => Option.none,
            },
    }

def indexed_prop (ind : Inductive) : Bool :=
    Bool.not (List.is_empty (index_positions ind))
        && Bool.not (has_attr (Identifier.id "opaque") ind.attrs)
        && is_prop_sort ind.typ

def is_prop_sort (t : Term) : Bool :=
    match term_peel t {
        Term.sort level =>
            match level {
                SortLevel.concrete n => I64.beq n 0,
                _ => false,
            },
        _ => false,
    }

/// Is this implicit domain an obligation a call must discharge? Same gate as
/// `prove`, on a CALLEE-SIDE type: its names are the callee's own leading
/// implicit binders and globals, so it is reduced with an empty local scope
/// (a caller local of the same name must not suppress the alias unfolding).
pub def is_proof_domain (domain : Term) (scope : Scope) : Bool :=
    match proof_inductive (whnf scope no_locals domain) scope {
        Option.some _ => true,
        Option.none => false,
    }

// --- Normalization ------------------------------------------------------------

/// `whnf` exposes the family behind a def alias, but it is WEAK-HEAD: the
/// rigid family head leaves its arguments alone, so `Nat.sub 4 2` (a def
/// call) is still a redex. Each argument is therefore reduced on its own and
/// rewritten to the canonical unary chain `solve_ctor` matches.
def normalize_goal (goal : Term) (scope : Scope) (locals : LocalScope) : Term :=
    match flatten_call_spine (whnf scope locals goal) {
        CallSpine.mk head args => rebuild_call head (List.map (fn (a : Term) => normalize_arg a scope locals) args),
    }

def normalize_arg (a : Term) (scope : Scope) (locals : LocalScope) : Term :=
    match nat_value_reduced a scope locals {
        Option.some n => nat_literal_term n,
        Option.none => a,
    }

/// A `Nat` term as an `I64`: read as written first (a literal, a
/// `Nat.of_i64` application, a `zero`/`succ` chain), and only then reduced
/// with `whnf` (a constant def, `Nat.sub 4 2`). The ORDER matters: an
/// already-known literal must not be put through reduction to be read.
def nat_value_reduced (t : Term) (scope : Scope) (locals : LocalScope) : Option I64 :=
    match nat_value_of t {
        Option.some n => Option.some n,
        Option.none => nat_value_of (whnf scope locals t),
    }

/// The search budget. A legal chain for `Lt i n` is at most one `lt_succ` per
/// unit of the index, so the largest numeral in the goal bounds it; the
/// constant covers the two constructors tried at each level. A cyclic proof
/// family burns the budget and fails closed.
def goal_fuel (goal : Term) (scope : Scope) (locals : LocalScope) : I64 :=
    match flatten_call_spine goal {
        CallSpine.mk _ args => I64.add 16 (I64.mul 4 (max_nat_arg args scope locals)),
    }

#[terminating]
def max_nat_arg (args : List Term) (scope : Scope) (locals : LocalScope) : I64 :=
    match args {
        List.empty => 0,
        List.cons a rest =>
            let m : I64 := max_nat_arg rest scope locals in
            match nat_value_reduced a scope locals {
                Option.some n => if I64.gt n m then n else m,
                Option.none => m,
            },
    }

// --- Small helpers ------------------------------------------------------------

/// A constructor's own parameter names: its index patterns mention them
/// (`Nat.succ a`), and `match_index` only binds a name it is told is a
/// constructor variable.
#[terminating]
def param_names (params : List Param) : List Identifier :=
    match params {
        List.empty => List.empty,
        List.cons p rest => List.cons p.name (param_names rest),
    }

/// A constructor's declared field types, as written: name-keyed free
/// references, which is what `refine_field_types`'s substitution rewrites.
/// (Not `infer.mo`'s `types_from_params`, which turns earlier field
/// references into de Bruijn indices this substitution cannot name.)
#[terminating]
def param_types (params : List Param) : List Term :=
    match params {
        List.empty => List.empty,
        List.cons p rest => List.cons p.type_ (param_types rest),
    }

/// Position of the first explicit parameter declared `Nat` -- the index
/// argument by convention (see this module's header). A qualified spelling
/// (`prelude::Nat`) is accepted like `infer.mo`'s own numeric retag target.
#[terminating]
def nat_param_position (params : List Term) (i : I64) : Option I64 :=
    match params {
        List.empty => Option.none,
        List.cons p rest =>
            match type_head_name p {
                Option.some id =>
                    if is_nat_type_name (show_identifier id)
                    then Option.some i
                    else nat_param_position rest (I64.add i 1),
                Option.none => nat_param_position rest (I64.add i 1),
            },
    }

/// `args[j]`, or `Option.none` when the call has not applied that many.
#[terminating]
def nth_arg (args : List Term) (j : I64) : Option Term :=
    match args {
        List.empty => Option.none,
        List.cons a rest =>
            if I64.beq j 0 then Option.some a else nth_arg rest (I64.sub j 1),
    }

/// A type's head name: the bare or qualified `Term.var` its application
/// spine ends at, peeled of `ctx`. A local copy of `infer.mo`'s
/// `type_head_name`, which this module cannot import (cycle).
#[partial]
def type_head_name (t : Term) : Option Identifier :=
    match t {
        Term.ctx _loc inner => type_head_name inner,
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id => Option.some id,
                DebugName.unnamed => Option.none,
            },
        Term.app f _ => type_head_name f,
        _ => Option.none,
    }
