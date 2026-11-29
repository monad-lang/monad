/// Discharging a `#[fits]` obligation at a call site.
///
/// `Fits i n` (`init/src/view.mo`) is the erased, opaque proof a STATIC
/// `Slice` index carries: `Slice.get`/`set`/`split` declare an implicit
/// `{pf : Fits i n}`, and the call path proves it by computation from the
/// literal index argument, so no runtime bounds check is needed. The one
/// relation is STRICT (`i < n`); `split`'s inclusive `i <= n` is spelled
/// `Fits i (Nat.succ n)`, which the same rule reduces.
///
/// This module is called from `try_type_check_def_call`
/// (`lang/typecheck/infer.mo`) with the implicit binder DOMAINS already
/// substituted with the call's solved type variables and retagged
/// (`retag_when_indexed`, so a literal reintroduced by substitution is a
/// `Nat.of_i64` application `whnf`/`nat_value_of` can reduce). It is
/// handed only domains whose head is a `#[fits]` type, so it does no
/// marker lookup of its own.
///
/// ## What a call proves
///
/// A def signature like
///
///     def Slice.get {n : Nat} {i : Nat} {pf : Fits i n} (s : Slice n A) (idx : Nat)
///
/// is checked per call by:
///
/// 1. reading the index argument -- the first explicit parameter whose
///    declared type is `Nat`, paired with the elaborated argument at the
///    same position. A `#[fits_index]` per-parameter attribute would be
///    more explicit, but the Rust bootstrap host's parameter parser has no
///    attribute slot (`rust/core/src/parser.rs`'s `def_param`), and
///    `init/` is in the compiler-source surface, so the convention is the
///    cross-host one.
/// 2. reducing both the index argument and the domain's LAST argument (the
///    bound) to `I64`s: `nat_value_of` reads the literal/of_i64/chain
///    shapes directly, and `whnf` supplies the rest (a constant
///    `def zero : Nat := 0`, `Nat.sub 4 2`) -- `nat_literal.mo`.
/// 3. requiring `index < bound`.
///
/// On success the index BINDER (the sentinel name the first argument
/// spells, `i`) is returned bound to the canonical literal chain. The
/// caller applies that to the call's return type, which is what types
/// `Slice.split s 2`'s halves `Slice 2 A` / `Slice (Nat.sub 4 2) A` at
/// the call site even though `i` appears in no argument type.
///
/// ## What it deliberately does not do
///
/// - `scope.elaboration_pass` is skipped entirely (by the caller): a hard
///   error there leaves the declaration un-elaborated, and the check pass
///   reports it anyway.
/// - A partial application (`Slice.get s`) has no index argument yet and
///   returns no bindings; the residual function's stored form drops the
///   proof binder, so a later `g 1` is unchecked. The in-bounds natives
///   trap on a violated invariant, so that gap is a crash, not an
///   out-of-bounds read.
/// - A non-binary `#[fits]` type (anything but `Fits i n`) is skipped: the
///   rule knows one shape.
use lang::types {
    DebugName.named, DebugName.unnamed, Identifier, LocalScope, Scope, ScopeData, Term, TypeError,
    fits_set_member, show_identifier,
}
use lib::scope {scope_globals}
use lib::typecheck::nat_literal {is_nat_type_name, nat_literal_term, nat_value_of}
use lib::typecheck::whnf {whnf}

/// Check every `#[fits]` obligation of one call. `domains` are the
/// implicit binders' domains, already substituted and retagged (see this
/// module's header); `params` are the callee's explicit parameter types in
/// order, `elab_args` its checked arguments in the same order.
pub def check_fits_obligations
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
                Option.none => fits_domains_go domains Option.none scope locals List.empty,
                // A PARTIAL application has not supplied the index yet: the
                // residual function's stored form drops the proof binder, so
                // there is nothing to check here either. Skipping is what
                // keeps `let g := Slice.get s` legal.
                Option.some j =>
                    match nth_arg elab_args j {
                        Option.none => Result.ok List.empty,
                        Option.some arg => fits_domains_go domains (Option.some arg) scope locals List.empty,
                    },
            },
    }

#[partial]
def fits_domains_go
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
                    match check_one domain index_arg scope locals {
                        Result.err e => Result.err e,
                        Result.ok bindings => fits_domains_go rest index_arg scope locals (List.append bindings acc),
                    },
            },
    }

/// One `Fits i n` domain: `i` is the first application argument, `n` the
/// last (the bound). A domain of another arity -- a `#[fits]` type that is
/// not binary -- is not a shape this rule knows, so it proves nothing.
def check_one
    (domain : Term)
    (index_arg : Option Term)
    (scope : Scope)
    (locals : LocalScope)
    : Result TypeError (List (Pair Identifier Term)) :=
    match apply_args domain List.empty {
        List.cons index_expr rest =>
            match rest {
                List.cons bound trailing =>
                    match trailing {
                        List.empty => check_bound index_expr bound index_arg scope locals,
                        List.cons _ _ => Result.ok List.empty,
                    },
                List.empty => Result.ok List.empty,
            },
        List.empty => Result.ok List.empty,
    }

/// The binary `Fits i n` case proper (see `check_one`).
def check_bound
    (index_expr : Term)
    (bound : Term)
    (index_arg : Option Term)
    (scope : Scope)
    (locals : LocalScope)
    : Result TypeError (List (Pair Identifier Term)) :=
    match index_arg {
        Option.none => Result.err (TypeError.fits_index_not_static index_expr),
        Option.some arg =>
            match nat_value_reduced arg scope locals {
                Option.none => Result.err (TypeError.fits_index_not_static arg),
                Option.some i =>
                    match nat_value_reduced bound scope locals {
                        Option.none => Result.err (TypeError.fits_bound_not_static bound),
                        Option.some n =>
                            if I64.lt i n then
                                bind_index index_expr i
                            else Result.err (TypeError.fits_out_of_bounds i n),
                    },
            },
    }

/// A `Nat` term as an `I64`: read as written first (a literal, a
/// `Nat.of_i64` application, or a `zero`/`succ` chain -- the shapes
/// `nat_value_of` counts, var-headed or resolved), and only then reduced
/// with `whnf` (a constant def, `Nat.sub 4 2`). The ORDER matters: an
/// already-known literal must not be put through reduction to be read.
def nat_value_reduced (t : Term) (scope : Scope) (locals : LocalScope) : Option I64 :=
    match nat_value_of t {
        Option.some n => Option.some n,
        Option.none => nat_value_of (whnf scope locals t),
    }

/// The index binder binding a discharged obligation contributes to the
/// call's return type. The index expression must be the bare binder the
/// domain's index position spells (`{i : Nat} ... Fits i n`) -- whatever
/// `sig_tvars_go` left there, a sentinel name or its `sig_tv_k` placeholder.
/// That is the only shape v1 produces; an expression (`Nat.succ i`) would
/// need a substitution this module deliberately cannot import
/// (`subst_typevars_term` lives in `infer.mo`, which imports this file).
def bind_index (index_expr : Term) (i : I64) : Result TypeError (List (Pair Identifier Term)) :=
    match index_expr {
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id => Result.ok [Pair.pair id (nat_literal_term i)],
                DebugName.unnamed => Result.ok List.empty,
            },
        _ => Result.err (TypeError.fits_index_not_static index_expr),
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

/// An application spine's arguments in order (`Fits i n` -> `[i, n]`).
#[terminating]
def apply_args (t : Term) (acc : List Term) : List Term :=
    match t {
        Term.ctx _loc inner => apply_args inner acc,
        Term.app f a => apply_args f (List.cons a acc),
        _ => acc,
    }

/// Is this implicit domain a `#[fits]` type's application? The caller
/// (`infer.mo`) uses this to pre-filter, so the marker table is consulted
/// once per implicit binder rather than once per obligation.
pub def is_fits_domain (domain : Term) (scope : Scope) : Bool :=
    let sd : ScopeData := scope_globals scope in
    match type_head_name domain {
        Option.none => false,
        Option.some id => fits_set_member (show_identifier id) sd.fits_types,
    }
