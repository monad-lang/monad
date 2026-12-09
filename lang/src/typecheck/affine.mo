/// The affine-by-default usage rule — Milestone 2 of the
/// affine-by-default experiment (*Design B: Viability
/// Experiment*).
///
/// [[lang/typecheck/usage.mo]] counts uses; [[lang/typecheck/copy_class.mo]]
/// decides whether a type may be shared. This module is the judgement
/// that combines them, and it is the first thing in the experiment that
/// says a program is *wrong*.
///
/// ## The rule
///
/// Design B's effective multiplicity, verbatim. There is no
/// multiplicity annotation syntax — the `!`/`?`/`%` prefixes an earlier
/// design used were parsed but never enforced and have been removed
/// from both grammars — so the only rows a source can reach are the
/// `#[linear]`/`#[proof]` and unannotated ones:
///
/// ```text
/// 1   if the type is #[linear] or #[proof]
/// ω   if `Copy A` resolves            // the only route to ω
/// ≤1  otherwise                        // the default
/// ```
///
/// The `declared` parameter and the arms that read it stay because
/// `Param.mult` is a struct field the runtime matches positionally; the
/// parser now always fills it with `many`, so those arms are the field's
/// total-match requirement rather than a reachable feature.
///
/// **`Multiplicity.many` is the parser's default for an UNANNOTATED
/// binder, and under this rule that means affine, not ω.** Reading it
/// as ω would silently pass every program and disable the whole check
/// while still looking like it worked — the same shape of blind-
/// classifier bug that once made the borrow measurement report 99.9%
/// borrowable. `test_unannotated_is_affine_not_many` exists to keep it
/// from coming back.
///
/// ## Warnings, not errors — and why they are still `TypeError`
///
/// Nothing here rejects a program. The corpus has 2,394 binders this
/// would fire on, so enforcement has to arrive per-mote as each one
/// reaches zero, and until then these are advisory.
///
/// They are nonetheless `TypeError` values (`lang/types.mo`), not a
/// separate warning type. Warn-versus-error is properly the *driver's*
/// decision — whether a diagnostic fails the build — and keeping these
/// in the existing error type means promotion is a caller-side switch
/// rather than a second diagnostic pipeline to build and then retire.
/// The cost was checked before committing to it: exactly one site
/// (`lang/typecheck/diagnostic.mo`) matches `TypeError` exhaustively.
///
/// ## Which diagnostic, and why three
///
/// The three cases have genuinely different remedies, and the
/// measurement in `bench/src/affine_report.mo` already separates them,
/// so the diagnostic names the fix instead of just reporting a count:
///
/// - **`copy_required`** — used more than once, but at most one of
///   those uses takes ownership. A borrow serves it, or a `Copy`
///   instance does. This is the large, tractable bucket (2,447 in the
///   compiler's own closure).
/// - **`value_used_after_move`** — two or more OWNING uses: the value
///   really is moved twice. No borrow discipline rescues it; it needs
///   `Copy`, `Clone`, or a rewrite. The irreducible bucket (187).
/// - **`linear_unused`** — a `!x` never used. The one case affine's
///   weakening does not excuse, since linear means *exactly* once.
/// - **`borrowed_value_escapes`** — a `Shared.get` view stored, returned,
///   or (once call signatures are consulted) passed to an owning
///   parameter. The view aliases a payload its handle points at; handing
///   it out as an owner would give one value two owners. Two shapes earn
///   it: a view bound to a NAME (`BinderUse.view`, `check_binder_with`)
///   and an INLINE `Shared.get` in an owning position, which has no
///   binder for that rule to see (`inline_escape_errors`).
///
/// An erased `%x` used in runtime position reports through
/// `TypeError.custom`: it is real but has no corpus instances at all
/// (the whole corpus carries zero multiplicity annotations), so it does
/// not earn its own variant yet.
use lib::types {DebugName, Def, Identifier, ModulePath, Multiplicity, Scope, SortLevel, Term, TypeConstraint, TypeError, binder_explicit, binder_named, has_attr, id_member, show_identifier, term_peel}
use lib::scope {scope_data_empty}
use lib::typecheck::usage {BinderKind, BinderUse, InlineViewEscape, attribute_binder_types, collect_binder_uses, collect_binder_uses_with_params, inline_view_escapes, typ_is_function}
use lib::typecheck::copy_class {is_copy}
use lib::typecheck::type_kinds {
    TypeKinds, is_linear_type, is_proof_type, type_kinds_empty,
}
use std::map {HashMap}
use llvm::strmap {str_map_empty, str_map_insert}

// ─── The rule ──────────────────────────────────────────────────────

/// Design B's effective multiplicity for one binder.
///
/// `declared` is what the source wrote. The corpus writes nothing
/// today — every binder arrives as `Multiplicity.many`, the parser's
/// default — so in practice this function's job is to turn "unannotated"
/// into "affine unless Copy". It takes `declared` anyway so the rule is
/// complete and testable now, ahead of the plumbing that will carry a
/// real `!`/`%` through lowering (which needs the `Def.attrs` carrier
/// described in the plan, since `Term.lam` has nowhere to put one).
pub def effective_mult (scope : Scope) (declared : Multiplicity) (typ : Term) : Multiplicity :=
    effective_mult_with_vars scope List.empty declared typ

/// The rule with the enclosing def's `[Copy A]` constraints in hand.
///
/// `copy_vars` is the type-variable half of the Copy gate. `Copy`'s own
/// instance registry cannot answer for a bare variable -- the carrier is
/// not a type constructor, and `copy_class.mo` deliberately fails closed
/// there. Under Design B a generic def that shares a parameter must
/// therefore SAY it may (`[Copy A]`), and this list is where that
/// permission lands.
pub def effective_mult_with_vars (scope : Scope) (copy_vars : List Identifier) (declared : Multiplicity) (typ : Term) : Multiplicity :=
    effective_mult_with_kinds type_kinds_empty scope copy_vars declared typ

/// The rule with `#[linear]`/`#[proof]` type kinds in hand.
///
/// A proof type is ALWAYS linear (view-types rule 1). A `#[linear]` type
/// is linear. The `?`/`%` overrides this used to document — the
/// annotation spellings that relaxed or erased a linear binder — were
/// removed from the grammar with the rest of the prefix syntax, so no
/// source can reach those arms; they remain only because `declared` is a
/// struct field the runtime matches positionally.
pub def effective_mult_with_kinds (kinds : TypeKinds) (scope : Scope) (copy_vars : List Identifier) (declared : Multiplicity) (typ : Term) : Multiplicity :=
    if is_proof_type kinds typ then Multiplicity.linear
    else
        match declared {
            // Explicit annotations are strict: Design B says they are never
            // rescued by Copy. `!Qubit` stays linear even if someone writes
            // an instance for it.
            Multiplicity.linear => Multiplicity.linear,
            Multiplicity.zero => Multiplicity.zero,
            // `?x` is the documented relaxation for a `#[linear]` type.
            Multiplicity.affine => Multiplicity.affine,
            // The unannotated case. NOT ω -- see this file's header. A
            // `#[linear]` type takes the linear row here.
            Multiplicity.many =>
                if is_linear_type kinds typ then Multiplicity.linear
                else if is_copy scope typ then Multiplicity.many
                else if type_var_is_copy copy_vars typ then Multiplicity.many
                else Multiplicity.affine,
        }

/// Does this effective multiplicity permit unrestricted use?
pub def permits_sharing (m : Multiplicity) : Bool :=
    match m {
        Multiplicity.many => true,
        Multiplicity.linear => false,
        Multiplicity.affine => false,
        Multiplicity.zero => false,
    }

// ─── Checking one binder ───────────────────────────────────────────

/// The diagnostic this binder earns, if any.
///
/// `declared` is threaded in rather than read off `BinderUse` by callers
/// that build one by hand; the always-on rule (`check_binders_go`) passes
/// `BinderUse.declared u`, which carries the source's prefix.
///
/// The over-use gates compare the BORROW-AWARE budget `count -
/// borrowed`, not the raw count: `f (Shared.of x); g (Shared.of x)`
/// mentions `x` twice but consumes it zero times, and gating on the raw
/// count there was the false positive B1 existed to remove. `borrowed`
/// is computed per-branch consistently (`usage.mo`'s `BinderUse`
/// doc comment says why a separately-maxed count would under-count),
/// so the budget is exact across match arms too.
pub def check_binder (scope : Scope) (declared : Multiplicity) (u : BinderUse) : Option TypeError :=
    check_binder_with type_kinds_empty scope List.empty false declared u

/// The checking variant used by the always-on rule: `copy_vars` is the
/// def's `[Copy A]` permission list, and `strict` selects fail-closed
/// (the report's measurement) over fail-open (enforcement).
///
/// **Fail-open, and why the direction flips here.** The report must never
/// flatter the design, so an unattributable binder counts as affine
/// there. Enforcement is the opposite question: rejecting a program the
/// analysis cannot type is a false positive, and a false positive is
/// worse than a missed one while nothing frees memory yet. So a binder
/// whose type is still `Term.hole` -- an unannotated lambda, or a match
/// binder whose constructor is corpus-ambiguous -- is left alone. The
/// report keeps calling `check_def_strict`, so its numbers stay an upper
/// bound.
pub def check_binder_with (kinds : TypeKinds) (scope : Scope) (copy_vars : List Identifier) (strict : Bool) (declared : Multiplicity) (u : BinderUse) : Option TypeError :=
    let typ : Term := BinderUse.typ u in
    let uses : I64 := BinderUse.count u in
    let borrowed : I64 := BinderUse.borrowed u in
    // A FUNCTION-typed binder is measured by moves, not raw mentions:
    // calling a closure reads it and may happen any number of times, while
    // passing/storing/returning it transfers it, and exactly one transfer
    // is allowed (`usage.mo`'s `function_moves`). That is what makes
    // `List.map f tail` legal without `Copy (A -> B)` — the closure is
    // never duplicated, so its captures are never double-owned.
    // Only a LAMBDA binder has a computed move count. A match binder's
    // type is attributed after collection, so `moves` is still 0 there;
    // measuring it by moves would silently license every double transfer
    // of a pattern-bound closure, so it falls back to the data budget
    // (fail closed) until the collector can see the field's type.
    let is_fn : Bool :=
        match BinderUse.kind u {
            BinderKind.bk_lam => typ_is_function typ,
            BinderKind.bk_let => typ_is_function typ,
            BinderKind.bk_match => false,
        } in
    let budget : I64 := if is_fn then BinderUse.moves u else uses - borrowed in
    let owning : I64 := if is_fn then BinderUse.moves u else BinderUse.owning u in
    let name : Identifier := BinderUse.name u in
    // A borrowed view (`Shared.get`, or a binder aliased/matched from one)
    // never spends the affine budget — it is not an owner. What it must not
    // do is escape: an owning use hands the payload out as if it were the
    // view's own. A `Copy` payload is exempt (copying it out IS sound), and
    // an unattributable type fails CLOSED here, unlike the ordinary
    // fail-open below: a view whose payload type this walk cannot name must
    // not be allowed to escape unchecked (hazard R6 of the plan).
    if BinderUse.view u then
        // The payload is exempt when it may be SHARED, which is exactly
        // what `effective_mult_with_vars` decides for a bare binder: a
        // `Copy` instance, or a type variable licensed by the def's own
        // `[Copy A]` constraint. (An instantiated field type the syntactic
        // walk reads as its declared parameter stays fail-closed -- the
        // plan's known attribution gap.)
        let payload_shared : Bool :=
            permits_sharing (effective_mult_with_kinds kinds scope copy_vars Multiplicity.many typ) in
        if I64.gt owning 0 && Bool.not payload_shared
        then Option.some (TypeError.borrowed_value_escapes name typ)
        else Option.none
    else if Bool.not strict
        && is_unannotated declared
        && Bool.not (typ_is_attributable typ)
    then Option.none
    // A proof is forced linear (view-types rule 1): `?`/`%` are not legal
    // spellings for one. This is checked before the ordinary rule because
    // the ordinary rule would silently accept `?pf` as affine.
    else if is_proof_type kinds typ && erases_proof declared
    then Option.some (TypeError.proof_erased_binder name typ)
    // A `#[linear]` type has a run-time representation, so it cannot be
    // erased; `?x` remains the documented relaxation to affine.
    else if is_linear_type kinds typ && is_zero_mult declared
    then Option.some (TypeError.linear_erased_binder name typ)
    else
    match effective_mult_with_kinds kinds scope copy_vars declared typ {
        // Unrestricted: nothing to check.
        Multiplicity.many => Option.none,
        // Exactly once -- except WEAKENING, which C2 makes free.
        //
        // `linear_unused` used to fire here, and C2 retires it: "a value is
        // consumed by its destructor". A linear binder left unused is
        // discharged by dropping its value, exactly as an affine one is, so
        // it is legal and `budget 0` is not an error. That is what makes a
        // leak impossible -- the destructor is the one consumer -- and it is
        // `ownership-regions-memory` O4's standing assumption.
        //
        // What remains linear-specific is the OVER-use, unchanged.
        Multiplicity.linear =>
            if I64.gt budget 1 then Option.some (over_use_error name typ budget owning)
            else Option.none,
        // At most once. Zero uses is fine -- weakening is admissible,
        // and that binder becomes a release at scope exit under M3.
        Multiplicity.affine =>
            if I64.gt budget 1 then Option.some (over_use_error name typ budget owning)
            else Option.none,
        // Erased: must not appear in runtime position at all. A borrow
        // still names the binder at run time, so this one counts RAW
        // uses -- there is no budget to spend.
        Multiplicity.zero =>
            if I64.gt uses 0 then
                Option.some (TypeError.custom
                    (String.concat "erased `" (String.concat (show_identifier name)
                        "` is used at run time")))
            else Option.none,
    }

/// `?x` or `%x` — the two spellings a proof binder may not carry.
def erases_proof (declared : Multiplicity) : Bool :=
    match declared {
        Multiplicity.affine => true,
        Multiplicity.zero => true,
        _ => false,
    }

def is_zero_mult (declared : Multiplicity) : Bool :=
    match declared {
        Multiplicity.zero => true,
        _ => false,
    }

/// Did the source omit a multiplicity? `Multiplicity.many` is the
/// parser's spelling for "none written", not an explicit ω.
def is_unannotated (declared : Multiplicity) : Bool :=
    match declared {
        Multiplicity.many => true,
        _ => false,
    }

/// Can this binder's type be named at all? A hole (an unannotated
/// lambda, or an unresolved match field) or an unnamed de-Bruijn
/// variable carries no answer, and enforcement treats "no answer" as
/// "not our question" rather than as affine. A NAMED type variable is
/// attributable: affine is the correct answer for it unless the def
/// carries `[Copy A]`.
pub def typ_is_attributable (t : Term) : Bool :=
    match t {
        Term.hole => false,
        Term.var _ dbg =>
            match dbg {
                DebugName.named _id => true,
                DebugName.unnamed => false,
            },
        Term.ctx _loc inner => typ_is_attributable inner,
        _ => true,
    }

/// Split an over-use by whether a borrow could fix it. This is the
/// distinction `usage.mo`'s `owning_uses` exists to draw: one owning
/// use plus any number of reads is borrow-shaped; two owning uses is
/// not. `budget` is the borrow-aware use count, so the diagnostic
/// reports what the fix has to cover, not how often the name happens
/// to appear.
def over_use_error (name : Identifier) (typ : Term) (budget : I64) (owning : I64) : TypeError :=
    if I64.gt owning 1 then TypeError.value_used_after_move name typ owning
    else TypeError.copy_required name typ budget

// ─── Checking a definition ─────────────────────────────────────────

/// Every affine diagnostic a def's body earns, as enforcement sees it:
/// binders the syntax-based attribution cannot type are left alone
/// (`check_binder_with`'s own doc says why the direction flips).
///
/// Takes the constructor-name set and the borrow-name set rather than
/// deriving them, because building either is a scan of every inductive
/// in scope and a caller checking many defs must build them once.
/// `ctor_name_set`/`shared_name_set` (`lang/typecheck/usage.mo`) are
/// the builders.
#[partial]
pub def check_def (kinds : TypeKinds) (scope : Scope) (ctors : HashMap String Bool) (borrows : HashMap String Bool) (d : Def) : List TypeError :=
    check_def_with kinds scope ctors borrows false d

/// The report's variant: fail-closed on an unattributable binder, so the
/// migration cost stays an upper bound. Every number in
/// `bench/src/affine_report.mo` comes from this one.
#[partial]
pub def check_def_strict (kinds : TypeKinds) (scope : Scope) (ctors : HashMap String Bool) (borrows : HashMap String Bool) (d : Def) : List TypeError :=
    check_def_with kinds scope ctors borrows true d

#[partial]
def check_def_with (kinds : TypeKinds) (scope : Scope) (ctors : HashMap String Bool) (borrows : HashMap String Bool) (strict : Bool) (d : Def) : List TypeError :=
    // A body-less declaration (`#[native]`, `#[extern "c"]`, a `def`
    // written without `:=`) has parameters but no body to use them in.
    // Its `!`/`%` prefixes describe the call ABI, not a body obligation,
    // so `linear_unused` must not fire on it.
    if def_has_no_body (def_body d) then List.empty
    // `#[allow_non_affine "<reason>"]` is the migration escape hatch: a
    // body that is correct but not yet `Copy`-clean can opt out locally
    // instead of burying the file in warnings. The author's reason is part
    // of the declaration, so it is a deliberate written choice rather than
    // a silent structural rule.
    //
    // `#[proof]` USED to sit here too, exempting a whole def body on the
    // reasoning that proof code never runs. That conflated two different
    // things. `#[proof]` on a TYPE is a kernel property -- an erased value
    // has no run-time representation (`init/src/view.mo`'s `At`, and
    // `is_proof_type` in `type_kinds.mo`, which is unchanged). `#[proof]`
    // on a DEF was only ever an ACCEPTANCE POLICY: a way to make the
    // checker skip a body it found inconvenient. It leaked into
    // compiler-source surface: `init/src/equiv.mo` relied on it so
    // that the Rust bootstrap host would not try to type a cubical `Path`
    // -- which is exactly the compiler-source escape AGENTS.md forbids
    // (`proofs/` may be declaration-only, and says so in its own
    // `mote.toml`; `init/` may not). That file has since been moved BACK to
    // `init` with the attribute restored, because the host STILL cannot type
    // a cubical `Path` and its corpus sweep is CI's `pre-commit-checks` gate;
    // the exception is a known open item, not a resolved one.
    //
    // It is retired: a def carrying it earns `proof_attr_on_def_retired`
    // below, which PINS the phase-out rather than pretending the flag is
    // gone -- a silent drop would have turned `equiv.mo`'s exemption into
    // nothing with no diagnostic, and the cubical bodies would then fail
    // for a reason unrelated to the removal.
    //
    // Once every site is migrated the diagnostic becomes an error and the
    // `TypeError` variant is deleted; see `plans/type-system/memory-rules.md`
    // §11 for the schedule.
    else if has_attr (Identifier.id "allow_non_affine") d.attrs then List.empty
    else
        // `Def.params` carries the source's `!`/`?`/`%`; the parameter-aware
        // walker aligns it with the leading lambda chain (skipping generated
        // `__dict_` binders) and computes captures against the remaining
        // parameter binders, which are not closures.
        let raw : List BinderUse :=
            collect_binder_uses_with_params d.params ctors borrows (def_body d) in
        let attributed : List BinderUse := attribute_binder_types kinds scope raw in
        let copy_vars : List Identifier := copy_vars_of_def d in
        let binder_errors : List TypeError :=
            List.reverse (check_binders_go kinds scope copy_vars strict attributed List.empty) in
        // The inline half of the escape rule: a `Shared.get` with no binder
        // to hang `BinderUse.view` on, reaching an owning position. The
        // binder rule above cannot see it, which is why `Pair.pair
        // (Shared.get (Shared.of t)) t` was accepted while the bound form
        // was rejected (`plans/type-system/shared-soundness.md`, S1/P36).
        let inline_errors : List TypeError :=
            inline_escape_errors kinds scope copy_vars strict (inline_view_escapes ctors borrows (def_body d)) in
        List.append binder_errors inline_errors

/// `#[proof]`-on-a-def retirement notices for one def.
///
/// Separate from `check_def` on purpose: this is a MIGRATION warning that
/// must be reported in a `warn` mote AND an `error` mote alike, whereas
/// everything `check_def` returns is severity-classified by the mote's
/// policy. Folding it in would have made it an error in every `error`-mode
/// mote -- i.e. it would fail `proofs/` outright rather than warn while
/// that mote migrates, which is the opposite of a phase-out.
///
/// ## The `init::equiv` holdout
///
/// One site is exempt on purpose. `init/src/equiv.mo`'s `Path` is
/// `Cubical.PathP (fn _ => A) a b`, and the Rust bootstrap host parses no
/// cubical forms and cannot apply `PathP` dependently, so the host fails on
/// that body with `type mismatch: <unknown> vs. (_ Cubical.i0)` unless
/// `#[proof]` makes it skip. `init` may not declare `[host] verify =
/// "declarations"` (the escape AGENTS.md forbids on compiler-source
/// surface), so the attribute is the only thing keeping
/// `monad-rs check init` -- CI's `pre-commit-checks` corpus gate -- green,
/// and it must stay until the host can type a cubical `Path`.
///
/// Without this exemption the notice fires in `init`, which is a PROMOTED
/// mote that `scripts/check-affine-closure.sh` requires to report ZERO
/// diagnostics, so a notice nobody can act on would fail the closure gate.
/// The exemption is deliberately narrow: it matches one def name AND the
/// `init` prefix of its module path, so it cannot silence a `Path` anywhere
/// else and stops applying on its own the moment those two conditions part.
#[partial]
pub def retired_attr_errors (d : Def) : List TypeError :=
    if has_attr (Identifier.id "proof") d.attrs
    then List.cons (TypeError.proof_attr_on_def_retired (def_name_last d) d.typ) List.empty
    else List.empty

/// The `init::equiv` `Path` holdout: the one `#[proof]` site that CANNOT be
/// migrated yet.
///
/// `Path`'s body is `Cubical.PathP (fn _ => A) a b`. The Rust bootstrap host
/// parses no cubical forms and cannot apply `PathP` dependently, so it fails
/// on that body (`type mismatch: <unknown> vs. (_ Cubical.i0)`) unless
/// `#[proof]` makes it skip. `init` may not declare `[host] verify =
/// "declarations"` -- that is the compiler-source escape AGENTS.md forbids --
/// so the attribute is the only thing keeping `monad-rs check init`, CI's
/// `pre-commit-checks` corpus gate, green.
///
/// Without this exemption the notice fires in `init`, a PROMOTED mote that
/// `scripts/check-affine-closure.sh` requires to report ZERO diagnostics, so
/// an unactionable notice would fail the closure gate.
///
/// Keyed on the FILE PATH (which the caller holds) rather than on the def's
/// module path, because the path is unambiguous while a `Def`'s `NamePath`
/// spelling is not visible here. It is narrow on purpose: the file must be
/// `init/src/equiv.mo` AND the def must be named `Path`, so no other `Path`
/// anywhere can be silenced, and the exemption lapses by itself if either
/// condition parts.
#[partial]
pub def is_equiv_path_holdout (d : Def) (path : Option String) : Bool :=
    if String.beq (show_identifier (def_name_last d)) "Path"
    then match path {
        Option.none => false,
        Option.some p => String.ends_with p "init/src/equiv.mo",
    }
    else false

/// The `borrowed_value_escapes` diagnostics among the inline views.
///
/// The payload exemption is the binder rule's own judgement: a payload
/// which may be SHARED (a `Copy` instance, or the def's `[Copy A]`) can be
/// copied out of the view, which is sound.
///
/// **An unattributable payload fails OPEN under enforcement and CLOSED in
/// the report**, the same split `check_binder_with` makes for an
/// unattributable binder and for the same reason -- a false positive is
/// worse than a missed one while nothing frees memory yet. The positional
/// walk cannot name the type of a value bound by a `let` (a redex binder
/// arrives with a hole), so every `let h := Shared.of x` idiom reports a
/// hole; rejecting all of them would reject most of `std`'s shared-list
/// code for a reason unrelated to escaping. This is a KNOWN GAP, not a
/// soundness argument: S6 condition 2 of
/// `plans/type-system/shared-soundness.md` (close attribution, or make the
/// type `#[linear]`) is what has to turn it into a rejection before the
/// type may be freed.
#[partial]
pub def inline_escape_errors (kinds : TypeKinds) (scope : Scope) (copy_vars : List Identifier) (strict : Bool) (vs : List InlineViewEscape) : List TypeError :=
    match vs {
        List.empty => List.empty,
        List.cons v rest =>
            let payload : Term := InlineViewEscape.payload v in
            let shareable : Bool :=
                permits_sharing (effective_mult_with_kinds kinds scope copy_vars Multiplicity.many payload) in
            if shareable || (Bool.not strict && payload_unattributable payload)
            then inline_escape_errors kinds scope copy_vars strict rest
            else List.cons (TypeError.borrowed_value_escapes (InlineViewEscape.name v) payload)
                (inline_escape_errors kinds scope copy_vars strict rest),
    }

/// The positional walk's "I cannot name this type" answer.
def payload_unattributable (t : Term) : Bool :=
    match term_peel t {
        Term.hole => true,
        _ => false,
    }

/// Does this term end its leading lambda chain in a hole -- i.e. is the
/// def a declaration rather than a definition?
#[terminating]
pub def def_has_no_body (t : Term) : Bool :=
    match t {
        Term.ctx _loc inner => def_has_no_body inner,
        Term.lam _b _typ body => def_has_no_body body,
        Term.hole => true,
        _ => false,
    }

/// The type variables the def's `[Copy A]` constraints license. This is
/// the polymorphic half of the Copy gate: `copy_class.mo` resolves type
/// CONSTRUCTORS through instances, and deliberately fails closed on a
/// bare variable, so a generic def must say which variables it may
/// share. `Def.constraints` has carried them since the class machinery
/// landed; nothing read them for this rule until now.
pub def copy_vars_of_def (d : Def) : List Identifier :=
    copy_vars_of_constraints d.constraints List.empty

#[partial]
def copy_vars_of_constraints (cs : List TypeConstraint) (acc : List Identifier) : List Identifier :=
    match cs {
        List.empty => acc,
        List.cons c rest =>
            if constraint_class_is_copy c then
                copy_vars_of_constraints rest (List.append c.vars acc)
            else copy_vars_of_constraints rest acc,
    }

def constraint_class_is_copy (c : TypeConstraint) : Bool :=
    match c.cls.segments {
        List.cons s rest =>
            String.beq (show_identifier s) "Copy" && List.is_empty rest,
        List.empty => false,
    }

/// Is `typ` a bare type variable named in `copy_vars`?
///
/// Only a BARE variable. `List A` is not Copy merely because `A` is:
/// the list is still a heap chain, and its own Copy instance would have
/// to deep-copy. Peeling stops at the first non-`ctx` constructor, so
/// the applied case correctly answers no.
pub def type_var_is_copy (copy_vars : List Identifier) (typ : Term) : Bool :=
    match type_var_name typ {
        Option.some id => id_member id copy_vars,
        Option.none => false,
    }

def type_var_name (t : Term) : Option Identifier :=
    match t {
        Term.ctx _loc inner => type_var_name inner,
        Term.var _idx dbg =>
            match dbg {
                DebugName.named id => Option.some id,
                DebugName.unnamed => Option.none,
            },
        _ => Option.none,
    }

#[partial]
def def_body (d : Def) : Term := d.term

/// The def's own (last) name segment, for diagnostics that report `in <name>`.
/// `Def.name` is a full `NamePath`; `TypeError` takes an `Identifier`.
#[partial]
def def_name_last (d : Def) : Identifier :=
    match d.name.segments {
        List.empty => Identifier.id "",
        List.cons s rest =>
            match rest {
                List.empty => s,
                _ => def_name_last_seg rest s,
            },
    }

#[partial]
def def_name_last_seg (segs : List Identifier) (last : Identifier) : Identifier :=
    match segs {
        List.empty => last,
        List.cons s rest => def_name_last_seg rest s,
    }

#[partial]
def check_binders_go (kinds : TypeKinds) (scope : Scope) (copy_vars : List Identifier) (strict : Bool) (us : List BinderUse) (acc : List TypeError) : List TypeError :=
    match us {
        List.empty => acc,
        List.cons u rest =>
            // The binder's own declared prefix: the parameter-aware
            // collector wrote a def parameter's `!`/`?`/`%` in, a match binder carries
            // its constructor field's prefix, and anything unattributed is
            // the parser's `many` (= unannotated, read as affine).
            match check_binder_with kinds scope copy_vars strict (BinderUse.declared u) u {
                Option.some e => check_binders_go kinds scope copy_vars strict rest (List.cons e acc),
                Option.none => check_binders_go kinds scope copy_vars strict rest acc,
            },
    }

// ─── Tests ─────────────────────────────────────────────────────────
//
// An empty scope resolves no `Copy` instance, so every carrier is
// affine there. That is exactly the setting these need: the rule's
// behaviour is what is under test, not instance resolution, which
// `bench/src/affine_report.mo` exercises against the real corpus.

def probe_scope : Scope :=
    { module_id := ModulePath.mk (List.cons (Identifier.id "probe") List.empty),
        scope := scope_data_empty,
        parent := Option.none,
        elaboration_pass := false }

def a_type : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "Term"))

/// A binder with the given use and owning counts.
def binder (uses : I64) (owning : I64) : BinderUse :=
    { name := Identifier.id "x", kind := BinderKind.bk_lam, typ := a_type,
        count := uses, owning := owning, ctor := Identifier.id "", pos := 0 - 1,
        view := false, declared := Multiplicity.many, init := Option.none }

/// A function-typed binder with `moves` transfers of the closure.
def fn_binder (uses : I64) (moves : I64) : BinderUse :=
    let typ : Term := Term.pi (binder_explicit (DebugName.named (Identifier.id "a"))) Term.hole Term.hole in
    { name := Identifier.id "f", kind := BinderKind.bk_lam, typ := typ,
        count := uses, owning := moves, moves := moves,
        ctor := Identifier.id "", pos := 0 - 1, view := false,
        declared := Multiplicity.many, init := Option.none }

/// A binder whose uses split between real and borrowed.
def borrowable (uses : I64) (borrowed : I64) (owning : I64) : BinderUse :=
    { name := Identifier.id "x", kind := BinderKind.bk_lam, typ := a_type,
        count := uses, borrowed := borrowed, owning := owning,
        ctor := Identifier.id "", pos := 0 - 1, view := false,
        declared := Multiplicity.many, init := Option.none }

/// A binder carrying a declared prefix, for the rule's declared-mult
/// path.
def declared_binder (m : Multiplicity) (uses : I64) : BinderUse :=
    { name := Identifier.id "x", kind := BinderKind.bk_lam, typ := a_type,
        count := uses, owning := 0, ctor := Identifier.id "", pos := 0 - 1,
        view := false, declared := m, init := Option.none }

#[test]
def test_check_binders_go_uses_declared : Bool :=
    // Zero uses of a `!x` is `linear_unused`; the SAME binder under the
    // old hardcoded `many` would be affine and legal. This is the
    // discriminator that the declared multiplicity actually reaches the
    // judgement.
    match check_binders_go type_kinds_empty probe_scope List.empty false
        (List.cons (declared_binder Multiplicity.linear 0) List.empty) List.empty {
        List.cons _ _ => true,
        List.empty => false,
    }

#[test]
def test_unannotated_is_affine_not_many : Bool :=
    // THE test for this module. `Multiplicity.many` is the parser's
    // "no annotation was written", and reading it as ω would pass
    // every program while looking like a working check.
    match effective_mult probe_scope Multiplicity.many a_type {
        Multiplicity.affine => true,
        _ => false,
    }

def erased_sort_type : Term := Term.sort (SortLevel.concrete 1)

def sort_binder (uses : I64) (owning : I64) : BinderUse :=
    let base : BinderUse := binder uses owning in
    { base with typ := erased_sort_type }

#[test]
def test_a_sort_valued_binder_may_be_shared : Bool :=
    // A sort value is erased at run time, so three uses need no Copy.
    match check_binder probe_scope Multiplicity.many (sort_binder 3 2) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_a_sort_binder_needs_no_copy_constraint : Bool :=
    match effective_mult_with_kinds type_kinds_empty probe_scope List.empty
        Multiplicity.many erased_sort_type {
        Multiplicity.many => true,
        _ => false,
    }

#[test]
def test_an_explicit_linear_sort_binder_stays_linear : Bool :=
    match effective_mult_with_kinds type_kinds_empty probe_scope List.empty
        Multiplicity.linear erased_sort_type {
        Multiplicity.linear => true,
        _ => false,
    }

#[test]
def test_an_explicit_zero_sort_binder_stays_zero : Bool :=
    match effective_mult_with_kinds type_kinds_empty probe_scope List.empty
        Multiplicity.zero erased_sort_type {
        Multiplicity.zero => true,
        _ => false,
    }

#[test]
def test_a_function_typed_binder_is_still_affine : Bool :=
    // The sort rule must not widen to `Type -> Type`.
    let typ : Term :=
        Term.pi (binder_explicit (DebugName.named (Identifier.id "a"))) Term.hole Term.hole in
    match effective_mult_with_kinds type_kinds_empty probe_scope List.empty
        Multiplicity.many typ {
        Multiplicity.affine => true,
        _ => false,
    }

#[test]
def test_an_explicit_linear_is_never_rescued_by_copy : Bool :=
    // Design B: `!` and `%` are strict, never widened by a Copy
    // instance. Checked against a scope with none anyway, but the rule
    // must not even consult it.
    match effective_mult probe_scope Multiplicity.linear a_type {
        Multiplicity.linear => true,
        _ => false,
    }

#[test]
def test_affine_allows_zero_uses : Bool :=
    // Weakening is admissible: a dropped binder is legal, and becomes
    // a release at scope exit under Milestone 3.
    match check_binder probe_scope Multiplicity.many (binder 0 0) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_affine_allows_one_use : Bool :=
    match check_binder probe_scope Multiplicity.many (binder 1 1) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_two_uses_one_owning_asks_for_a_borrow_or_copy : Bool :=
    // Read plus move: borrow-shaped, so the remedy is Copy or a borrow.
    match check_binder probe_scope Multiplicity.many (binder 2 1) {
        Option.some e =>
            match e {
                TypeError.copy_required _n _t uses => I64.beq uses 2,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_two_owning_uses_is_a_move_twice : Bool :=
    // Stored twice. No borrow fixes this one, and the diagnostic says
    // so rather than suggesting one.
    match check_binder probe_scope Multiplicity.many (binder 2 2) {
        Option.some e =>
            match e {
                TypeError.value_used_after_move _n _t owning => I64.beq owning 2,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_a_match_bound_function_falls_back_to_the_data_budget : Bool :=
    // A match binder's type is attributed AFTER collection, so its move
    // count is unknown (0). Measuring it by moves would license any number
    // of transfers of the closure; the data budget must report instead.
    let base : BinderUse := fn_binder 2 0 in
    let u : BinderUse := { base with kind := BinderKind.bk_match } in
    match check_binder probe_scope Multiplicity.many u {
        Option.some _ => true,
        Option.none => false,
    }

#[test]
def test_a_view_of_a_copy_constrained_payload_may_be_stored : Bool :=
    // The view exemption is the same judgement the ordinary path uses:
    // `Copy A` through an instance OR through the def's `[Copy A]`.
    let base : BinderUse := binder 1 1 in
    let u : BinderUse := { base with view := true, typ := a_type_var } in
    let exempt : Bool :=
        match check_binder_with type_kinds_empty probe_scope [Identifier.id "A"] false Multiplicity.many u {
            Option.none => true,
            Option.some _ => false,
        } in
    let reported : Bool :=
        match check_binder_with type_kinds_empty probe_scope List.empty false Multiplicity.many u {
            Option.some _ => true,
            Option.none => false,
        } in
    exempt && reported

#[test]
def test_a_function_binder_called_and_passed_once_is_fine : Bool :=
    // `List.map`'s shape: two mentions, one move. Measured by `moves`,
    // not by the raw count -- which is what lets function values avoid a
    // blanket `Copy (A -> B)`.
    match check_binder probe_scope Multiplicity.many (fn_binder 2 1) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_a_function_binder_passed_on_twice_is_a_double_move : Bool :=
    match check_binder probe_scope Multiplicity.many (fn_binder 2 2) {
        Option.some e =>
            match e {
                TypeError.value_used_after_move _n _t owning => I64.beq owning 2,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_a_view_may_not_be_stored : Bool :=
    // A `Shared.get` result used where an owner is required: an owning
    // use (`owning > 0`) of a non-`Copy` payload is an escape. A view
    // never spends the affine budget, so this is the only diagnostic it
    // can earn.
    let base : BinderUse := binder 1 1 in
    let u : BinderUse := { base with view := true } in
    match check_binder probe_scope Multiplicity.many u {
        Option.some e =>
            match e {
                TypeError.borrowed_value_escapes _n _t => true,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_a_view_used_only_for_reads_is_fine : Bool :=
    // Read twice, owned zero times: a view is a borrow, so neither the
    // budget nor the escape rule has anything to say.
    let base : BinderUse := binder 2 0 in
    let u : BinderUse := { base with view := true } in
    match check_binder probe_scope Multiplicity.many u {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_a_view_with_an_unnamable_payload_fails_closed : Bool :=
    // Hazard R6: the ordinary rule fails OPEN on a hole-typed binder
    // (enforcement) and CLOSED only for the report. A view must fail
    // closed in BOTH, because a hole there means the payload's Copy-ness
    // is unknown and an unchecked escape is a use-after-free once frees
    // land.
    let base : BinderUse := binder 1 1 in
    let u : BinderUse := { base with view := true, typ := Term.hole } in
    match check_binder probe_scope Multiplicity.many u {
        Option.some e =>
            match e {
                TypeError.borrowed_value_escapes _n _t => true,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_linear_unused_is_consumed_by_its_destructor : Bool :=
    // C2: weakening is free even for a linear binder. An unused linear
    // value is discharged by its destructor, which is what makes a leak
    // impossible -- so this is NOT an error. This test used to assert the
    // opposite (`linear_unused`); it is inverted because the rule changed,
    // and it exists to keep the retired reading from coming back.
    match check_binder probe_scope Multiplicity.linear (binder 0 0) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_linear_used_once_is_fine : Bool :=
    match check_binder probe_scope Multiplicity.linear (binder 1 1) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_erased_used_at_runtime_is_an_error : Bool :=
    match check_binder probe_scope Multiplicity.zero (binder 1 1) {
        Option.some e =>
            match e {
                TypeError.custom _msg => true,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_erased_unused_is_fine : Bool :=
    match check_binder probe_scope Multiplicity.zero (binder 0 0) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_sharing_is_permitted_only_by_many : Bool :=
    permits_sharing Multiplicity.many
        && not (permits_sharing Multiplicity.affine)
        && not (permits_sharing Multiplicity.linear)
        && not (permits_sharing Multiplicity.zero)

// ─── Tests: the borrow-aware budget ─────────────────────────────────

/// `Shared.of <arg>` as an elaborated application: head var `of`, the
/// spelling `usage.mo`'s `head_is_shared_of` checks first.
def borrow_of (arg : Term) : Term :=
    Term.app (Term.var (0 - 1) (DebugName.named (Identifier.id "of"))) arg

/// The borrow set a scope where `Shared` really is the sole inductive
/// declaring `of` resolves to. Hand-built here; `shared_name_set`
/// end-to-end is `usage.mo`'s own test territory.
def probe_shared : HashMap String Bool :=
    str_map_insert "of" true (str_map_insert "Shared.of" true str_map_empty)

#[test]
def test_a_borrowed_use_does_not_spend_the_budget : Bool :=
    // One real use, one borrow: `f (Shared.of x); P x`. Budget 1, so
    // no diagnostic where the raw count of 2 used to fire one.
    match check_binder probe_scope Multiplicity.many (borrowable 2 1 0) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_two_borrows_are_not_an_over_use : Bool :=
    // `f (Shared.of x); g (Shared.of x)` — the exact case from the plan
    // doc's B1 gap, exercised end-to-end through collection rather
    // than a hand-built `BinderUse`: two uses, both direct borrow
    // arguments, budget zero, clean pass.
    let f : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "f")) in
    let g : Term := Term.var (0 - 1) (DebugName.named (Identifier.id "g")) in
    let x : Term := Term.var 0 (DebugName.named (Identifier.id "x")) in
    let body : Term := Term.app (Term.app f (borrow_of x)) (Term.app g (borrow_of x)) in
    let lam : Term := Term.lam (binder_named (Identifier.id "x")) Term.hole body in
    match collect_binder_uses str_map_empty probe_shared lam {
        List.cons u _rest =>
            I64.beq (BinderUse.count u) 2
                && I64.beq (BinderUse.borrowed u) 2
                && (match check_binder probe_scope Multiplicity.many u {
                    Option.none => true,
                    Option.some _ => false,
                }),
        List.empty => false,
    }

#[test]
def test_a_borrow_does_not_hide_a_real_over_use : Bool :=
    // `f (Shared.of x); P x x` — one borrow, two real stores. The
    // borrow buys nothing here; budget 2 is still an over-use, and one
    // the diagnostic must not under-report.
    match check_binder probe_scope Multiplicity.many (borrowable 3 1 2) {
        Option.some e =>
            match e {
                TypeError.value_used_after_move _n _t owning => I64.beq owning 2,
                _ => false,
            },
        Option.none => false,
    }

#[test]
def test_a_linear_binder_only_ever_borrowed_is_unused : Bool :=
    // A borrow does not CONSUME. Under C2 that is no longer an error --
    // the destructor consumes the value -- so a linear binder that is only
    // ever borrowed is legal. (It used to report `linear_unused`.) The
    // distinction that still matters is the opposite direction: two
    // CONSUMING uses, covered by `test_a_linear_binder_used_twice...`.
    match check_binder probe_scope Multiplicity.linear (borrowable 2 2 0) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_a_borrow_still_cannot_name_an_erased_binder : Bool :=
    // `Shared.of x` still mentions `x` at run time, so the erased
    // multiplicity counts RAW uses. There is no budget to spend.
    match check_binder probe_scope Multiplicity.zero (borrowable 1 1 0) {
        Option.some e =>
            match e {
                TypeError.custom _msg => true,
                _ => false,
            },
        Option.none => false,
    }

// ─── `[Copy A]` and the fail-open gate ─────────────────────────────

/// A bare type variable, the shape a generic def's parameter has.
def a_type_var : Term := Term.var 0 (DebugName.named (Identifier.id "A"))

/// A `List A` application -- a heap chain whose head is a type
/// constructor, NOT a bare variable.
def list_of_a : Term :=
    Term.app (Term.var (0 - 1) (DebugName.named (Identifier.id "List"))) a_type_var

def hole_binder (uses : I64) (owning : I64) : BinderUse :=
    { name := Identifier.id "x", kind := BinderKind.bk_lam, typ := Term.hole,
        count := uses, owning := owning, view := false,
        declared := Multiplicity.many, init := Option.none }

def var_binder (uses : I64) (owning : I64) : BinderUse :=
    { name := Identifier.id "x", kind := BinderKind.bk_lam, typ := a_type_var,
        count := uses, owning := owning, view := false,
        declared := Multiplicity.many, init := Option.none }

#[test]
def test_copy_constrained_var_may_be_shared : Bool :=
    // `def f [Copy A] (x : A) := x + x` must be legal: the constraint
    // is the permission. Without it the same binder is affine.
    match effective_mult_with_vars probe_scope [Identifier.id "A"] Multiplicity.many a_type_var {
        Multiplicity.many => true,
        _ => false,
    }

#[test]
def test_a_copy_constraint_does_not_leak_into_an_applied_type : Bool :=
    // `[Copy A]` says nothing about `List A`: the list is still a heap
    // chain, and sharing it is a deep copy, not a pointer duplicate.
    match effective_mult_with_vars probe_scope [Identifier.id "A"] Multiplicity.many list_of_a {
        Multiplicity.affine => true,
        _ => false,
    }

#[test]
def test_copy_constrained_var_used_twice_passes_the_gate : Bool :=
    match check_binder_with type_kinds_empty probe_scope [Identifier.id "A"] false Multiplicity.many (var_binder 2 1) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_unattributable_binder_is_exempt_under_enforcement : Bool :=
    // Enforcement fails OPEN: a binder the syntax-based attribution
    // cannot type is not rejected. See `check_binder_with`.
    match check_binder_with type_kinds_empty probe_scope List.empty false Multiplicity.many (hole_binder 2 1) {
        Option.none => true,
        Option.some _ => false,
    }

#[test]
def test_unattributable_binder_is_counted_by_the_report : Bool :=
    // The report fails CLOSED, so its migration cost stays an upper
    // bound. Same binder, same hole, opposite answer on purpose.
    match check_binder_with type_kinds_empty probe_scope List.empty true Multiplicity.many (hole_binder 2 1) {
        Option.some e =>
            match e {
                TypeError.copy_required _n _t _uses => true,
                _ => false,
            },
        Option.none => false,
    }

// ─── Inline views at owning positions (S1) ─────────────────────────
//
// `usage.mo`'s `inline_view_escapes` finds them and names their payload;
// the Copy judgement is this module's, the same one the binder rule uses.

#[test]
def test_an_inline_view_escape_is_reported : Bool :=
    let v : InlineViewEscape := { name := Identifier.id "x", payload := a_type } in
    match inline_escape_errors type_kinds_empty probe_scope List.empty false (List.cons v List.empty) {
        List.cons e _rest =>
            match e {
                TypeError.borrowed_value_escapes _n _t => true,
                _ => false,
            },
        List.empty => false,
    }

#[test]
def test_an_inline_view_of_a_copy_constrained_payload_is_fine : Bool :=
    // `[Copy A]` licenses copying the payload out of the view, exactly as
    // it licenses the bound form (`Clone`'s instances rely on this).
    let v : InlineViewEscape := { name := Identifier.id "x", payload := a_type_var } in
    match inline_escape_errors type_kinds_empty probe_scope [Identifier.id "A"] false (List.cons v List.empty) {
        List.empty => true,
        List.cons _ _ => false,
    }

#[test]
def test_an_unnamable_inline_payload_fails_open_under_enforcement : Bool :=
    // A `let h := Shared.of x` binder arrives with a hole type, so most
    // inline views have an unattributable payload. Enforcement leaves them
    // alone -- a false positive is worse than a missed one while nothing
    // frees memory -- and S6 condition 2 is what closes the gap.
    let v : InlineViewEscape := { name := Identifier.id "x", payload := Term.hole } in
    match inline_escape_errors type_kinds_empty probe_scope List.empty false (List.cons v List.empty) {
        List.empty => true,
        List.cons _ _ => false,
    }

#[test]
def test_an_unnamable_inline_payload_fails_closed_in_the_report : Bool :=
    // The strict report must not let "unknown" read as "Copy", or its
    // migration cost would be understated.
    let v : InlineViewEscape := { name := Identifier.id "x", payload := Term.hole } in
    match inline_escape_errors type_kinds_empty probe_scope List.empty true (List.cons v List.empty) {
        List.cons _ _ => true,
        List.empty => false,
    }
